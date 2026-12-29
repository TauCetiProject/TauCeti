/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.PDE.ConservationLaws.EntropyPair
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.DifferentialForm.SimplyConnected

/-!
# The compatibility criterion for entropies

Let `f = (fⱼ)ⱼ` be the flux of a system of conservation laws `∂ₜu + Σⱼ ∂ⱼfⱼ(u) = 0` with states
in a real normed space `E`. A function `η` is an entropy of the system when it has entropy
fluxes `qⱼ` with `Dqⱼ = Dη ∘ Dfⱼ` (`TauCeti.IsEntropyPair`). So `η` is an entropy exactly when
each one-form `u ↦ Dη(u) ∘ Dfⱼ(u)` is exact. Its derivative is
`(v, w) ↦ D²η(u)(v, Dfⱼ(u) w) + Dη(u)(D²fⱼ(u)(v, w))`, whose second term is symmetric, so for
`C²` data the one-form is closed exactly when the bilinear forms `D²η(u)(Dfⱼ(u) ·, ·)` are
symmetric. By the Poincaré lemma on simply connected open sets
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`) a closed form is
exact there; nonempty star-shaped sets are simply connected (`StarConvex.isSimplyConnected`).
Together with the Friedrichs–Lax symmetry `TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv`
this characterizes the entropies of a system on a simply connected open set of states by a
pointwise linear condition on `D²η`: a single linear second-order equation for `η` for two
equations in one space dimension, and an overdetermined system for three or more. On such a set
the entropy fluxes are unique up to additive constants
(`TauCeti.IsEntropyPair.exists_eqOn_entropyFlux_add`, as simply connected sets are
path-connected, hence preconnected).

## Main results

* `TauCeti.exists_isEntropyPair_of_isSymm_hessian_comp_fderiv`: on a simply connected open set,
  a `Cʳ⁺¹` function `η` (`r ≥ 1`) whose Hessian symmetrizes every `Dfⱼ` is an entropy of a `Cʳ⁺¹`
  flux, with `Cʳ⁺¹` entropy fluxes.
* `TauCeti.exists_isEntropyPair_iff`: **the compatibility criterion**, for `C²` data on a simply
  connected open set `η` is an entropy if and only if every `D²η(u)(Dfⱼ(u) ·, ·)` is symmetric.

## References

* K. O. Friedrichs, P. D. Lax, *Systems of conservation equations with a convex extension*,
  Proc. Nat. Acad. Sci. U.S.A. 68 (1971), 1686–1688.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016,
  Chapters 1 and 3.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {f : ι → E → E}
  {U : Set E} {η : E → ℝ}

/-- The derivative of the one-form `u ↦ Dη(u) ∘ Dg(u)` is symmetric at a point where `η` and `g`
are `C²` and the Hessian of `η` symmetrizes `Dg`. -/
private theorem fderiv_fderiv_comp_fderiv_symm {g : E → E} {u : E} {n : ℕ∞ω}
    (hn : 2 ≤ n) (hη : ContDiffAt ℝ n η u) (hg : ContDiffAt ℝ n g u)
    (hsymm : ∀ v w, fderiv ℝ (fderiv ℝ η) u (fderiv ℝ g u v) w =
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ g u w) v) (v w : E) :
    fderiv ℝ (fun y ↦ (fderiv ℝ η y).comp (fderiv ℝ g y)) u v w =
      fderiv ℝ (fun y ↦ (fderiv ℝ η y).comp (fderiv ℝ g y)) u w v := by
  have h1 : (1 : ℕ∞ω) + 1 ≤ n := by rw [one_add_one_eq_two]; exact hn
  have hη' := (hη.fderiv_right h1).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right h1).differentiableAt one_ne_zero
  have hηs := hη.isSymmSndFDerivAt (by simpa using hn)
  have hgs := hg.isSymmSndFDerivAt (by simpa using hn)
  rw [fderiv_clm_comp hη' hg']
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  rw [hgs v w, hηs v (fderiv ℝ g u w), ← hsymm v w, hηs (fderiv ℝ g u v) w]

/-- **Construction of entropy fluxes.** Let `U` be open and simply connected, and let `η` and
every flux component `fⱼ` be `Cʳ⁺¹` on `U` with `r ≥ 1`. If at every `u ∈ U` the Hessian of `η`
symmetrizes every flux Jacobian, `D²η(u)(Dfⱼ(u) v, w) = D²η(u)(Dfⱼ(u) w, v)`, then `η` is an
entropy of `f` on `U`, with entropy fluxes `qⱼ` that are `Cʳ⁺¹` on `U`. Each `qⱼ` is a primitive
of the closed one-form `u ↦ Dη(u) ∘ Dfⱼ(u)`. -/
theorem exists_isEntropyPair_of_isSymm_hessian_comp_fderiv (hUo : IsOpen U)
    (hU : IsSimplyConnected U) {r : ℕ∞} (hr : 1 ≤ r) (hη : ContDiffOn ℝ (r + 1) η U)
    (hf : ∀ j, ContDiffOn ℝ (r + 1) (f j) U)
    (hsymm : ∀ u ∈ U, ∀ j v w, fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u v) w =
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u w) v) :
    ∃ q : ι → E → ℝ, IsEntropyPair f U η q ∧ ∀ j, ContDiffOn ℝ (r + 1) (q j) U := by
  have h2 : (2 : ℕ∞ω) ≤ r + 1 := by
    rw [← one_add_one_eq_two]; gcongr; exact_mod_cast hr
  have h1 : (r : ℕ∞ω) + 1 ≠ 0 := (lt_of_lt_of_le (by norm_num) h2).ne'
  have hpot (j : ι) : ∃ S : E → ℝ, ContDiffOn ℝ (r + 1) S U ∧
      ∀ u ∈ U, HasFDerivAt S ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u :=
    hU.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hUo hr
      ((hη.fderiv_of_isOpen hUo le_rfl).clm_comp ((hf j).fderiv_of_isOpen hUo le_rfl))
      fun u hu ↦ fderiv_fderiv_comp_fderiv_symm h2 (hη.contDiffAt (hUo.mem_nhds hu))
        ((hf j).contDiffAt (hUo.mem_nhds hu)) (hsymm u hu j)
  choose q hq hqU using hpot
  refine ⟨q, isEntropyPair_iff.2 fun u hu ↦ ?_, hq⟩
  have hu' := hUo.mem_nhds hu
  exact ⟨(hη.contDiffAt hu').differentiableAt h1,
    fun j ↦ ⟨((hf j).contDiffAt hu').differentiableAt h1, hqU j u hu⟩⟩

/-- **The compatibility criterion.** Let `U` be open and simply connected, and let `η` and every
flux component `fⱼ` be `C²` on `U`. Then `η` is an entropy of `f` on `U`, that is, it has entropy
fluxes, if and only if at every `u ∈ U` the Hessian of `η` symmetrizes every flux Jacobian:
`D²η(u)(Dfⱼ(u) v, w) = D²η(u)(Dfⱼ(u) w, v)`. The forward direction is the Friedrichs–Lax
symmetry `TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv`; the converse is
`TauCeti.exists_isEntropyPair_of_isSymm_hessian_comp_fderiv`, which also makes the fluxes `C²`. -/
theorem exists_isEntropyPair_iff (hUo : IsOpen U) (hU : IsSimplyConnected U)
    (hη : ContDiffOn ℝ 2 η U) (hf : ∀ j, ContDiffOn ℝ 2 (f j) U) :
    (∃ q, IsEntropyPair f U η q) ↔ ∀ u ∈ U, ∀ j v w,
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u v) w =
        fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u w) v := by
  refine ⟨fun ⟨q, h⟩ u hu j v w ↦ h.isSymm_hessian_comp_fderiv (hUo.mem_nhds hu)
    (((hf j).continuousOn_fderiv_of_isOpen hUo (by norm_num)).continuousAt (hUo.mem_nhds hu)) v w,
    fun hsymm ↦ ?_⟩
  obtain ⟨q, hq, -⟩ := exists_isEntropyPair_of_isSymm_hessian_comp_fderiv hUo hU le_rfl
    (r := 1) (hη.of_le (by norm_num)) (fun j ↦ (hf j).of_le (by norm_num)) hsymm
  exact ⟨q, hq⟩

end TauCeti
