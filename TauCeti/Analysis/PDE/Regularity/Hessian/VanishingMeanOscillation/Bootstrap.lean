/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Regularity
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.PDE.Regularity.Hessian.Bootstrap
import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Extension
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import TauCeti.Analysis.Sobolev.Wkp.Restriction.Comparison
import TauCeti.Topology.Sets.Opens

/-!
# Interior `W^{2,q}` regularity of strong solutions for VMO coefficients

Let `F` be a finite-dimensional real inner product space of dimension `n`, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have a principal coefficient `A` of vanishing mean oscillation on `F`, bounded and uniformly
elliptic almost everywhere on an open set `Ω ⊆ F`, neither symmetric nor continuous in general, and
lower-order coefficients `b`, `c` that are measurable and locally bounded on `Ω`. Let `1 < p` and
`q < ∞`. This file proves that the regularity of a strong solution of `L u = f` is governed by `f`
alone:

* if `u` is a local `W^{2,p}` strong solution on `Ω` and `f ∈ L^q_loc(Ω)`, then `u` is in
  `W^{2,q}(U)`, and solves the equation there, for every open `U` with compact closure in `Ω`
  (in the `TauCeti.PDE` namespace,
  `exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`);
* for `u ∈ W^{2,p}(Ω)` the `W^{2,q}(U)` function has the weak Hessian of `u` (in the
  `TauCeti.PDE` namespace,
  `exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memVMO_of_memLpLoc`);
* if moreover `n < q`, then the precise representative of `u`, which agrees with `u` almost
  everywhere on `Ω`, is `C¹` on `Ω`, with derivative Hölder continuous of exponent `1 - n / q` on
  compact subsets of `Ω` (in the `TauCeti.PDE` namespace,
  `contDiffOn_preciseRepresentative_of_memVMO` and
  `exists_holderOnWith_fderiv_preciseRepresentative_of_memVMO`).

The interior theorem of `Hessian/VanishingMeanOscillation/Regularity.lean` assumes in addition that
`u` and `∇u` lie in `L^q(Ω)`, and that `A` is bounded and elliptic on all of `F`. The bootstrap
(`PDE.exists_finset_forall_exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq`)
removes the first assumption. The second is removed by replacing `A` by a coefficient of vanishing
mean oscillation that is bounded and elliptic everywhere and equals `A` almost everywhere on `Ω`
(`TauCeti.PDE.exists_memVMO_forall_elliptic_and_ae_eq`). On balls, the estimate that goes with this
regularity is in `Hessian/VanishingMeanOscillation/InteriorEstimate.lean`.

Vanishing mean oscillation cannot be dropped in dimension `n ≥ 2`. For `0 < γ < 1` the function
`‖x‖ ^ γ` is a strong solution of a homogeneous equation with bounded, measurable, uniformly
elliptic coefficients, and it lies in `W^{2,p}` near the origin exactly for `p < n / (2 - γ)`
(`TauCeti.PDE.exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *Interior `W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. 40 (1991), 149–168.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations 32 (2007), 453–475, Theorem 2.6.
-/

public section

open MeasureTheory Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Omega : Opens F} {A : F → F →L[ℝ] F} {lam Lam : ℝ} {b : F → F} {c f : F → ℝ}

/-- **Interior `W^{2,q}` regularity of local strong solutions for VMO coefficients.** Let
`1 < p ≤ ∞` and `1 ≤ q < ∞`, and let `Ω` be open. Let `A` have vanishing mean oscillation, with
`‖A(x)‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω` and all `ξ`, `0 < λ`; `A(x)` need
not be symmetric. Let `b` and `c` be locally bounded and `f` locally in `L^q` on `Ω`. If `u` is a
local `W^{2,p}` strong solution of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` on `Ω`, that is, near every
point of `Ω` it agrees almost everywhere with a `W^{2,p}` function solving the equation, then on
every open `U` with compact closure in `Ω` it agrees almost everywhere with some `v ∈ W^{2,q}(U)`
solving the equation. -/
theorem exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hq_top : q ≠ ⊤) (hvmo : MemVMO A volume) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam)
    (hb : MemLpLoc ∞ (Omega : Set F) b) (hc : MemLpLoc ∞ (Omega : Set F) c)
    (hf : MemLpLoc q (Omega : Set F) f) {u : F → ℝ}
    (hu : ∀ x ∈ Omega, ∃ V : Opens F, x ∈ V ∧ ∃ v : Wkp (volume : Measure F) V p 2,
      Wkp.value 2 v =ᵐ[volume.restrict (V : Set F)] u ∧
      ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) +
        ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y)
    {U : Opens F} (hUc : IsCompact (closure (U : Set F))) (hUΩ : closure (U : Set F) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure F) U q 2,
      Wkp.value 2 v =ᵐ[volume.restrict (U : Set F)] u ∧
      ∀ᵐ y ∂volume.restrict (U : Set F), traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) +
        ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y := by
  obtain ⟨S, hS, H⟩ :=
    exists_finset_forall_exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq (E := F)
      (p := p) (q := q) hq_top
  refine H (fun t ht _ V _ hVΩ w g hg hw hgw heq x hx => ?_) hb hc hf hu hUc hUΩ
  obtain ⟨hpt, htq⟩ := hS t ht
  obtain ⟨B, hxB, hBV, hBc⟩ := Opens.exists_mem_and_isCompact_closure hx
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- In dimension zero every function is constant.
    obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := volume) (p := t) hBc 2
      (g := fun _ => Wkp.value 2 w 0) contDiffOn_const
    exact ⟨B, hxB, subset_closure.trans hBV, v,
      hv.trans (.of_forall fun y => congrArg (Wkp.value 2 w) (Subsingleton.elim 0 y))⟩
  -- On `Ω` the coefficient agrees with one that is elliptic on the whole space.
  obtain ⟨A', hvmo', hbdd', hell', hA'⟩ :=
    exists_memVMO_forall_elliptic_and_ae_eq hvmo hlam.le hbdd hell
  have heq' : ∀ᵐ y ∂volume.restrict (V : Set F),
      traceCLM ℝ F (A' y ∘L Wkp.iteratedGradient 1 w y) = g y := by
    filter_upwards [heq, ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hA']
      with y hy hyA
    rw [hyA, hy]
  obtain ⟨v, hv, -⟩ :=
    exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset hp
      (hpt.trans_lt (htq.trans_lt hq_top.lt_top)).ne (hp.trans_le hpt)
      (htq.trans_lt hq_top.lt_top).ne hvmo' hlam hell' hbdd' w hg hw hgw heq' hBc hBV
  exact ⟨B, hxB, subset_closure.trans hBV, v, hv⟩

/-- **Interior `W^{2,q}` regularity of `W^{2,p}` strong solutions for VMO coefficients.** Let
`1 < p ≤ ∞` and `1 ≤ q < ∞`, and let `Ω` be open. Let `A` have vanishing mean oscillation, with
`‖A(x)‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω` and all `ξ`, `0 < λ`; `A(x)` need
not be symmetric. Let `b` and `c` be locally bounded and `f` locally in `L^q` on `Ω`. If
`u ∈ W^{2,p}(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`, then on every
open `U` with compact closure in `Ω` some `v ∈ W^{2,q}(U)` has the value and the weak Hessian of
`u`. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memVMO_of_memLpLoc
    (hp : 1 < p) (hq_top : q ≠ ⊤) (hvmo : MemVMO A volume) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam)
    (hb : MemLpLoc ∞ (Omega : Set F) b) (hc : MemLpLoc ∞ (Omega : Set F) c)
    (hf : MemLpLoc q (Omega : Set F) f) (u : Wkp (volume : Measure F) Omega p 2)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x)
    {U : Opens F} (hUc : IsCompact (closure (U : Set F))) (hUΩ : closure (U : Set F) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure F) U q 2,
      Wkp.value 2 v =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u ∧
        Wkp.iteratedGradient 1 v =ᵐ[volume.restrict (U : Set F)] Wkp.iteratedGradient 1 u := by
  obtain ⟨v, hv, -⟩ :=
    exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO hp hq_top hvmo
      hlam hell hbdd hb hc hf (fun x hx => ⟨Omega, hx, u, .rfl, heq⟩) hUc hUΩ
  exact ⟨v, hv,
    Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le le_rfl (subset_closure.trans hUΩ) 1 hv⟩

/-! ### Hölder continuity of the gradient -/

/-- **Strong solutions for VMO coefficients are `C¹`.** Under the hypotheses of
`TauCeti.PDE.exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`,
if `q` exceeds the dimension, then the precise representative of the local strong solution `u`,
which agrees with `u` almost everywhere on `Ω`
(`TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`), is continuously differentiable on
`Ω`, however small `p > 1` is. -/
theorem contDiffOn_preciseRepresentative_of_memVMO (hp : 1 < p)
    (hq : (finrank ℝ F : ℝ≥0∞) < q) (hq_top : q ≠ ⊤) (hvmo : MemVMO A volume) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam)
    (hb : MemLpLoc ∞ (Omega : Set F) b) (hc : MemLpLoc ∞ (Omega : Set F) c)
    (hf : MemLpLoc q (Omega : Set F) f) {u : F → ℝ}
    (hu : ∀ x ∈ Omega, ∃ V : Opens F, x ∈ V ∧ ∃ v : Wkp (volume : Measure F) V p 2,
      Wkp.value 2 v =ᵐ[volume.restrict (V : Set F)] u ∧
      ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) +
        ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y) :
    ContDiffOn ℝ 1 (preciseRepresentative volume u) Omega := by
  intro x hx
  obtain ⟨V, hxV, hVΩ, hVc⟩ := Opens.exists_mem_and_isCompact_closure hx
  obtain ⟨v, hv, -⟩ :=
    exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO hp hq_top hvmo
      hlam hell hbdd hb hc hf hu hVc hVΩ
  exact (((Wkp.contDiffOn_preciseRepresentative hq 1 v).congr fun z hz =>
    (preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds hz) hv).symm).contDiffAt
      (V.isOpen.mem_nhds hxV)).contDiffWithinAt

/-- **Interior `C^{1,1-n/q}` regularity for VMO coefficients.** Under the hypotheses of
`TauCeti.PDE.exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`,
if `q` exceeds the dimension `n`, then the derivative of the precise representative of the local
strong solution `u` is Hölder continuous with exponent `1 - n / q` on every compact subset
of `Ω`. -/
theorem exists_holderOnWith_fderiv_preciseRepresentative_of_memVMO (hp : 1 < p)
    (hq : (finrank ℝ F : ℝ≥0∞) < q) (hq_top : q ≠ ⊤) (hvmo : MemVMO A volume) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam)
    (hb : MemLpLoc ∞ (Omega : Set F) b) (hc : MemLpLoc ∞ (Omega : Set F) c)
    (hf : MemLpLoc q (Omega : Set F) f) {u : F → ℝ}
    (hu : ∀ x ∈ Omega, ∃ V : Opens F, x ∈ V ∧ ∃ v : Wkp (volume : Measure F) V p 2,
      Wkp.value 2 v =ᵐ[volume.restrict (V : Set F)] u ∧
      ∀ᵐ y ∂volume.restrict (V : Set F), traceCLM ℝ F (A y ∘L Wkp.iteratedGradient 1 v y) +
        ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y)
    {K : Set F} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ F / q).toNNReal
      (fderiv ℝ (preciseRepresentative volume u)) K := by
  obtain ⟨V, hKV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  obtain ⟨v, hv, -⟩ :=
    exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq_of_memVMO hp hq_top hvmo
      hlam hell hbdd hb hc hf hu hVc hVΩ
  obtain ⟨C, hC⟩ := Wkp.exists_holderOnWith_fderiv_preciseRepresentative_of_isCompact hq v hK hKV
  refine ⟨C, hC.congr fun x hx => (Filter.EventuallyEq.fderiv_eq ?_).symm⟩
  filter_upwards [V.isOpen.mem_nhds (hKV hx)] with z hz
  exact (preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds hz) hv).symm

end TauCeti.PDE
