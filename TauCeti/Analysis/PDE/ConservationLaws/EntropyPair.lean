/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.ExactPullback

/-!
# Entropy pairs of systems of conservation laws

A system of conservation laws `∂ₜu + Σⱼ ∂ⱼfⱼ(u) = 0` has states in a real normed space `E` and a
flux `f = (fⱼ)ⱼ`, a family of maps `E → E`. An *entropy pair* on a set of states `U` is a scalar
function `η`, the entropy, with scalar functions `qⱼ`, the entropy fluxes, such that
`Dqⱼ(u) = Dη(u) ∘ Dfⱼ(u)` at every `u ∈ U`; in coordinates this is `∇qⱼ = Dfⱼᵀ∇η`. Along classical
solutions an entropy pair is itself conserved, `∂ₜη(u) + Σⱼ ∂ⱼqⱼ(u) = 0`. For a convex entropy
`η` (or for every pair in a family of convex entropy pairs), the inequality
`∂ₜη(u) + Σⱼ ∂ⱼqⱼ(u) ≤ 0` in the sense of distributions is the admissibility criterion for weak
solutions; the predicate defined here imposes no convexity. The compatibility of `η` with `f`
forces a symmetry: by the Friedrichs–Lax theorem the bilinear form `D²η(u)(Dfⱼ(u) ·, ·)` is
symmetric, so an entropy with positive definite Hessian `D²η(u)` symmetrizes the system.

## Main definitions

* `TauCeti.IsEntropyPair f U η q`: `(η, q)` is an entropy pair of the flux `f` on `U`, unfolded
  by `TauCeti.isEntropyPair_iff`.

## Main results

* `TauCeti.IsEntropyPair.fderiv_comp_add_sum_eq_zero`: along a solution differentiable at a point,
  `∂ₜη(u) + Σⱼ ∂ⱼqⱼ(u) = 0` there; `TauCeti.IsEntropyPair.deriv_comp_add_deriv_comp_eq_zero` is
  the one-dimensional form with partial derivatives only.
* `TauCeti.IsEntropyPair.add`, `TauCeti.IsEntropyPair.const_smul`: the entropy pairs of a flux
  form a vector space, containing the linear entropies `(ℓ, ℓ ∘ fⱼ)`
  (`TauCeti.isEntropyPair_continuousLinearMap`).
* `TauCeti.IsEntropyPair.contDiffOn_entropyFlux`: on an open set, the entropy fluxes are as
  regular as the entropy and the flux.
* `TauCeti.IsEntropyPair.exists_eqOn_entropyFlux_add`: on a connected open set the entropy fluxes
  of an entropy are unique up to additive constants.
* `TauCeti.IsEntropyPair.fderiv_fderiv_entropyFlux_apply`: the second derivative of an entropy
  flux, `D²qⱼ(v, w) = D²η(v, Dfⱼ w) + Dη(D²fⱼ(v, w))`.
* `TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv`: **Friedrichs–Lax**, the symmetry
  `D²η(u)(Dfⱼ(u) v, w) = D²η(u)(Dfⱼ(u) w, v)`. Only the continuity of `Dfⱼ` at `u` is assumed,
  and no convexity. `TauCeti.IsEntropyPair.hessian_apply_fderiv_apply` restates it as the
  self-adjointness `D²η(u)(v, Dfⱼ(u) w) = D²η(u)(Dfⱼ(u) v, w)`.
* `TauCeti.exists_isEntropyPair_quadratic_iff`: for a linear flux `fⱼ = Aⱼ` and a symmetric
  bilinear form `S`, the quadratic function `u ↦ S(u, u)/2` is an entropy exactly when every
  `S(Aⱼ ·, ·)` is symmetric, with entropy fluxes `u ↦ S(u, Aⱼu)/2`
  (`TauCeti.isEntropyPair_quadratic`). So a quadratic entropy with positive definite `S` is a
  symmetrizer.
* `TauCeti.isEntropyPair_pSystem`: the mechanical energy `u²/2 + P(v)` with `P′ = -p` and the flux
  `p(v)u` form an entropy pair of the p-system `v_t - u_x = 0`, `u_t + p(v)_x = 0`.
* `TauCeti.isEntropyPair_shallowWater`: the energy `m²/(2h) + gh²/2` and the flux
  `m³/(2h²) + ghm` form an entropy pair of the shallow water equations.

## References

* K. O. Friedrichs, P. D. Lax, *Systems of conservation equations with a convex extension*,
  Proc. Nat. Acad. Sci. U.S.A. 68 (1971), 1686–1688.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016,
  Chapters 1 and 3.
* D. Serre, *Systems of Conservation Laws*, volume 1, Cambridge University Press, 1999.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- `(η, q)` is an **entropy pair** of the flux `f = (fⱼ)ⱼ` on the set of states `U`: at every
`u ∈ U` the entropy `η` and every component `fⱼ` are differentiable, and the entropy flux `qⱼ` has
derivative `Dη(u) ∘ Dfⱼ(u)`, the coordinate-free form of `∇qⱼ = Dfⱼᵀ∇η`. -/
def IsEntropyPair (f : ι → E → E) (U : Set E) (η : E → ℝ) (q : ι → E → ℝ) : Prop :=
  ∀ u ∈ U, DifferentiableAt ℝ η u ∧ ∀ j, DifferentiableAt ℝ (f j) u ∧
    HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u

/-- The defining condition of an entropy pair: `(η, q)` is an entropy pair of `f` on `U` exactly
when at every `u ∈ U` the entropy and every flux component are differentiable and
`Dqⱼ(u) = Dη(u) ∘ Dfⱼ(u)`. -/
theorem isEntropyPair_iff {f : ι → E → E} {U : Set E} {η : E → ℝ} {q : ι → E → ℝ} :
    IsEntropyPair f U η q ↔ ∀ u ∈ U, DifferentiableAt ℝ η u ∧ ∀ j, DifferentiableAt ℝ (f j) u ∧
      HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u :=
  Iff.rfl

namespace IsEntropyPair

variable {f : ι → E → E} {U V : Set E} {η η' : E → ℝ} {q q' : ι → E → ℝ} {u : E}

/-- An entropy pair from given derivatives: if `η` has derivative `η'(u)`, every `fⱼ` has
derivative `f'ⱼ(u)` and every `qⱼ` has derivative `η'(u) ∘ f'ⱼ(u)` at each `u ∈ U`, then `(η, q)`
is an entropy pair of `f` on `U`. -/
theorem of_hasFDerivAt {η' : E → E →L[ℝ] ℝ} {f' : ι → E → E →L[ℝ] E}
    (hη : ∀ u ∈ U, HasFDerivAt η (η' u) u) (hf : ∀ j, ∀ u ∈ U, HasFDerivAt (f j) (f' j u) u)
    (hq : ∀ j, ∀ u ∈ U, HasFDerivAt (q j) ((η' u).comp (f' j u)) u) :
    IsEntropyPair f U η q := fun u hu ↦
  ⟨(hη u hu).differentiableAt, fun j ↦ ⟨(hf j u hu).differentiableAt, by
    rw [(hη u hu).fderiv, (hf j u hu).fderiv]; exact hq j u hu⟩⟩

/-- The entropy of an entropy pair on `U` is differentiable at every point of `U`. -/
theorem differentiableAt (h : IsEntropyPair f U η q) (hu : u ∈ U) :
    DifferentiableAt ℝ η u :=
  (h u hu).1

/-- Every component of the flux is differentiable at every point of `U`. -/
theorem differentiableAt_flux (h : IsEntropyPair f U η q) (hu : u ∈ U) (j : ι) :
    DifferentiableAt ℝ (f j) u :=
  ((h u hu).2 j).1

/-- The entropy flux `qⱼ` has derivative `Dη(u) ∘ Dfⱼ(u)` at every `u ∈ U`. -/
theorem hasFDerivAt (h : IsEntropyPair f U η q) (hu : u ∈ U) (j : ι) :
    HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u :=
  ((h u hu).2 j).2

/-- Every entropy flux is differentiable at every point of `U`. -/
theorem differentiableAt_entropyFlux (h : IsEntropyPair f U η q) (hu : u ∈ U) (j : ι) :
    DifferentiableAt ℝ (q j) u :=
  (h.hasFDerivAt hu j).differentiableAt

/-- The derivative of an entropy flux is `Dqⱼ(u) = Dη(u) ∘ Dfⱼ(u)`. -/
theorem fderiv_entropyFlux (h : IsEntropyPair f U η q) (hu : u ∈ U) (j : ι) :
    fderiv ℝ (q j) u = (fderiv ℝ η u).comp (fderiv ℝ (f j) u) :=
  (h.hasFDerivAt hu j).fderiv

/-- **Regularity of entropy fluxes.** On an open set on which the entropy and the flux component
`fⱼ` are of class `C^(n+1)`, the entropy flux `qⱼ` is of class `C^(n+1)`, since its derivative
`Dη ∘ Dfⱼ` is of class `Cⁿ`. -/
theorem contDiffOn_entropyFlux (h : IsEntropyPair f U η q) (hU : IsOpen U) {n : ℕ∞} {j : ι}
    (hη : ContDiffOn ℝ (n + 1) η U) (hf : ContDiffOn ℝ (n + 1) (f j) U) :
    ContDiffOn ℝ (n + 1) (q j) U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun u hu ↦ (h.differentiableAt_entropyFlux hu j).differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  exact ((hη.fderiv_of_isOpen hU le_rfl).clm_comp (hf.fderiv_of_isOpen hU le_rfl)).congr
    fun u hu ↦ h.fderiv_entropyFlux hu j

/-- An entropy pair on `U` is an entropy pair on every subset of `U`. -/
theorem mono (h : IsEntropyPair f U η q) (hVU : V ⊆ U) : IsEntropyPair f V η q :=
  fun u hu ↦ h u (hVU hu)

/-- Entropy pairs of a flux add. -/
theorem add (h : IsEntropyPair f U η q) (h' : IsEntropyPair f U η' q') :
    IsEntropyPair f U (η + η') (q + q') := by
  refine of_hasFDerivAt (η' := fun u ↦ fderiv ℝ η u + fderiv ℝ η' u)
    (f' := fun j u ↦ fderiv ℝ (f j) u)
    (fun u hu ↦ (h.differentiableAt hu).hasFDerivAt.add
      (h'.differentiableAt hu).hasFDerivAt)
    (fun j u hu ↦ (h.differentiableAt_flux hu j).hasFDerivAt) fun j u hu ↦ ?_
  rw [ContinuousLinearMap.add_comp]
  exact (h.hasFDerivAt hu j).add (h'.hasFDerivAt hu j)

/-- A constant multiple of an entropy pair is an entropy pair. -/
theorem const_smul (h : IsEntropyPair f U η q) (c : ℝ) : IsEntropyPair f U (c • η) (c • q) := by
  refine of_hasFDerivAt (η' := fun u ↦ c • fderiv ℝ η u) (f' := fun j u ↦ fderiv ℝ (f j) u)
    (fun u hu ↦ (h.differentiableAt hu).hasFDerivAt.const_smul c)
    (fun j u hu ↦ (h.differentiableAt_flux hu j).hasFDerivAt) fun j u hu ↦ ?_
  rw [ContinuousLinearMap.smul_comp]
  exact (h.hasFDerivAt hu j).const_smul c

/-- **Uniqueness of entropy fluxes.** On a connected open set, two families of entropy fluxes of
the same entropy differ by constants. -/
theorem exists_eqOn_entropyFlux_add (h : IsEntropyPair f U η q) (h' : IsEntropyPair f U η q')
    (hU : IsOpen U) (hU' : IsPreconnected U) (j : ι) : ∃ c, EqOn (q' j) (q j · + c) U :=
  hU.exists_eq_add_of_fderiv_eq hU'
    (fun _ hu ↦ (h'.differentiableAt_entropyFlux hu j).differentiableWithinAt)
    (fun _ hu ↦ (h.differentiableAt_entropyFlux hu j).differentiableWithinAt)
    fun _ hu ↦ by rw [h.fderiv_entropyFlux hu, h'.fderiv_entropyFlux hu]

/-! ### Conservation of entropy along classical solutions -/

/-- The pointwise entropy identity: for all `a` and `bⱼ`,
`Dη(u) a + Σⱼ Dqⱼ(u) bⱼ = Dη(u) (a + Σⱼ Dfⱼ(u) bⱼ)`. -/
theorem fderiv_entropy_add_sum [Fintype ι] (h : IsEntropyPair f U η q) (hu : u ∈ U) (a : E)
    (b : ι → E) :
    fderiv ℝ η u a + ∑ j, fderiv ℝ (q j) u (b j) =
      fderiv ℝ η u (a + ∑ j, fderiv ℝ (f j) u (b j)) := by
  simp [h.fderiv_entropyFlux hu, map_sum]

/-- **Conservation of entropy along classical solutions.** Let `u : F → E` be differentiable at
`p` with `u p ∈ U`, and let `τ` and `ξⱼ` be the time and space directions of the space-time `F`.
If `u` solves `∂_τ u + Σⱼ ∂_{ξⱼ} fⱼ(u) = 0` at `p`, then `∂_τ η(u) + Σⱼ ∂_{ξⱼ} qⱼ(u) = 0` at `p`. -/
theorem fderiv_comp_add_sum_eq_zero [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : IsEntropyPair f U η q) {u : F → E} {p : F}
    (hu : DifferentiableAt ℝ u p) (hup : u p ∈ U) (τ : F) (ξ : ι → F)
    (hsol : fderiv ℝ u p τ + ∑ j, fderiv ℝ (f j ∘ u) p (ξ j) = 0) :
    fderiv ℝ (η ∘ u) p τ + ∑ j, fderiv ℝ (q j ∘ u) p (ξ j) = 0 := by
  simp only [fderiv_comp p (h.differentiableAt_flux hup _) hu,
    fderiv_comp p (h.differentiableAt hup) hu,
    fderiv_comp p (h.differentiableAt_entropyFlux hup _) hu,
    ContinuousLinearMap.comp_apply] at hsol ⊢
  rw [h.fderiv_entropy_add_sum hup, hsol, map_zero]

/-- **Conservation of entropy along classical solutions, in one space dimension.** If at `(t, x)`
the partial derivatives of `u : ℝ → ℝ → E` exist and `u_t + Df(u) u_x = 0`, then
`η(u)_t + q(u)_x = 0` at `(t, x)`. Only partial derivatives are used. -/
theorem deriv_comp_add_deriv_comp_eq_zero {f : E → E} {q : E → ℝ}
    (h : IsEntropyPair (fun _ : Fin 1 ↦ f) U η fun _ ↦ q) {u : ℝ → ℝ → E} {t x : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hux : DifferentiableAt ℝ (fun y ↦ u t y) x)
    (hU : u t x ∈ U)
    (hsol : deriv (fun s ↦ u s x) t + fderiv ℝ f (u t x) (deriv (fun y ↦ u t y) x) = 0) :
    deriv (fun s ↦ η (u s x)) t + deriv (fun y ↦ q (u t y)) x = 0 := by
  have h₁ := (h.differentiableAt hU).hasFDerivAt.comp_hasDerivAt t hut.hasDerivAt
  have h₂ := (h.hasFDerivAt hU 0).comp_hasDerivAt x hux.hasDerivAt
  rw [Function.comp_def] at h₁ h₂
  rw [h₁.deriv, h₂.deriv, ContinuousLinearMap.comp_apply, ← map_add, hsol, map_zero]

/-! ### The Friedrichs–Lax symmetry -/

/-- On a neighbourhood of `u`, the derivative of an entropy flux is the map
`y ↦ Dη(y) ∘ Dfⱼ(y)`. -/
theorem fderiv_entropyFlux_eventuallyEq (h : IsEntropyPair f U η q) (hU : U ∈ 𝓝 u) (j : ι) :
    fderiv ℝ (q j) =ᶠ[𝓝 u] fun y ↦ (fderiv ℝ η y).comp (fderiv ℝ (f j) y) :=
  Filter.mem_of_superset hU fun _ hy ↦ h.fderiv_entropyFlux hy j

/-- On a neighbourhood of `u` on which `(η, q)` is an entropy pair, the derivative of an entropy
flux is differentiable at `u` if those of `η` and `fⱼ` are. -/
theorem differentiableAt_fderiv_entropyFlux (h : IsEntropyPair f U η q) (hU : U ∈ 𝓝 u) (j : ι)
    (hη : DifferentiableAt ℝ (fderiv ℝ η) u) (hf : DifferentiableAt ℝ (fderiv ℝ (f j)) u) :
    DifferentiableAt ℝ (fderiv ℝ (q j)) u :=
  (hη.clm_comp hf).congr_of_eventuallyEq (h.fderiv_entropyFlux_eventuallyEq hU j)

/-- **The second derivative of an entropy flux.** On a neighbourhood of `u` on which `(η, q)` is
an entropy pair, if `Dη` and `Dfⱼ` are differentiable at `u`, then
`D²qⱼ(u)(v, w) = D²η(u)(v, Dfⱼ(u) w) + Dη(u)(D²fⱼ(u)(v, w))`. -/
theorem fderiv_fderiv_entropyFlux_apply (h : IsEntropyPair f U η q) (hU : U ∈ 𝓝 u) (j : ι)
    (hη : DifferentiableAt ℝ (fderiv ℝ η) u) (hf : DifferentiableAt ℝ (fderiv ℝ (f j)) u)
    (v w : E) :
    fderiv ℝ (fderiv ℝ (q j)) u v w =
      fderiv ℝ (fderiv ℝ η) u v (fderiv ℝ (f j) u w) +
        fderiv ℝ η u (fderiv ℝ (fderiv ℝ (f j)) u v w) := by
  rw [(h.fderiv_entropyFlux_eventuallyEq hU j).fderiv_eq, fderiv_clm_comp hη hf]
  simp [add_comm]

/-- **Friedrichs–Lax.** If `(η, q)` is an entropy pair of `f` on a neighbourhood of `u` and `Dfⱼ`
is continuous at `u`, then the bilinear form `D²η(u)(Dfⱼ(u) ·, ·)` is symmetric:
`D²η(u)(Dfⱼ(u) v, w) = D²η(u)(Dfⱼ(u) w, v)`. No convexity is needed; when `D²η(u)` is positive
definite this says that `D²η(u)` symmetrizes the system at `u`. (Where `Dη` is not
differentiable at `u`, both sides are `0` by the convention for `fderiv`.) -/
theorem isSymm_hessian_comp_fderiv (h : IsEntropyPair f U η q) (hU : U ∈ 𝓝 u)
    {j : ι} (hf : ContinuousAt (fderiv ℝ (f j)) u) (v w : E) :
    fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u v) w =
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u w) v := by
  by_cases hη : DifferentiableAt ℝ (fderiv ℝ η) u
  swap
  · simp only [fderiv_zero_of_not_differentiableAt hη, zero_apply]
  have hsymm_η := second_derivative_symmetric_of_eventually
    (Filter.mem_of_superset hU fun y hy => (h.differentiableAt hy).hasFDerivAt) hη.hasFDerivAt
  have hq := sub_eq_sub_of_hasFDerivAt_comp_sub (Y := f j) (A := fderiv ℝ η) (Q := q j)
    (V := fun _ => (0 : E →L[ℝ] ℝ))
    (Filter.mem_of_superset hU fun y hy => (h.hasFDerivAt hy j).congr_fderiv (sub_zero _).symm)
    (Filter.mem_of_superset hU fun y hy => (h.differentiableAt_flux hy j).hasFDerivAt) hf
    hη.hasFDerivAt (hasFDerivAt_const _ u) w v
  simp only [zero_apply, sub_self, sub_eq_zero] at hq
  exact (hsymm_η _ _).trans (hq.trans (hsymm_η _ _))

/-- **The flux Jacobian is self-adjoint for the Hessian of the entropy.** If `(η, q)` is an
entropy pair of `f` on a neighbourhood of `u` and `Dfⱼ` is continuous at `u`, then
`D²η(u)(v, Dfⱼ(u) w) = D²η(u)(Dfⱼ(u) v, w)`. This is the Friedrichs–Lax symmetry
`TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv` combined with the symmetry of `D²η(u)`. -/
theorem hessian_apply_fderiv_apply (h : IsEntropyPair f U η q) (hU : U ∈ 𝓝 u) {j : ι}
    (hf : ContinuousAt (fderiv ℝ (f j)) u) (v w : E) :
    fderiv ℝ (fderiv ℝ η) u v (fderiv ℝ (f j) u w) =
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u v) w := by
  by_cases hη : DifferentiableAt ℝ (fderiv ℝ η) u
  swap
  · simp [fderiv_zero_of_not_differentiableAt hη]
  have hsymm := second_derivative_symmetric_of_eventually
    (Filter.mem_of_superset hU fun y hy ↦ (h.differentiableAt hy).hasFDerivAt) hη.hasFDerivAt
  rw [hsymm, h.isSymm_hessian_comp_fderiv hU hf]

end IsEntropyPair

/-- **Linear entropies.** For a continuous linear functional `ℓ`, the pair `(ℓ, ℓ ∘ fⱼ)` is an
entropy pair of every flux differentiable on `U`. Its entropy is not strictly convex. -/
theorem isEntropyPair_continuousLinearMap {f : ι → E → E} {U : Set E}
    (hf : ∀ j, ∀ u ∈ U, DifferentiableAt ℝ (f j) u) (ℓ : E →L[ℝ] ℝ) :
    IsEntropyPair f U ℓ fun j ↦ ℓ ∘ f j :=
  IsEntropyPair.of_hasFDerivAt (η' := fun _ ↦ ℓ) (f' := fun j u ↦ fderiv ℝ (f j) u)
    (fun _ _ ↦ ℓ.hasFDerivAt) (fun j u hu ↦ (hf j u hu).hasFDerivAt) fun j u hu ↦
      ℓ.hasFDerivAt.comp u (hf j u hu).hasFDerivAt

/-! ### Linear systems -/

section Linear

variable {S : E →L[ℝ] E →L[ℝ] ℝ}

/-- **Quadratic entropies of linear systems.** If `S` is a symmetric bilinear form and every
`S(Aⱼ ·, ·)` is symmetric, then `u ↦ S(u, u)/2` is an entropy of the linear flux `fⱼ = Aⱼ`, with
entropy fluxes `u ↦ S(u, Aⱼu)/2`. -/
theorem isEntropyPair_quadratic (hS : ∀ v w, S v w = S w v) {A : ι → E →L[ℝ] E}
    (hSA : ∀ j v w, S (A j v) w = S (A j w) v) (U : Set E) :
    IsEntropyPair (fun j ↦ A j) U (fun u ↦ S u u / 2) fun j u ↦ S u (A j u) / 2 := by
  refine IsEntropyPair.of_hasFDerivAt (η' := S) (f' := fun j _ ↦ A j)
    (fun u _ ↦ S.hasFDerivAt_apply_self_div_two_of_symm hS u) (fun j u _ ↦ (A j).hasFDerivAt)
    fun j u _ ↦ ?_
  have h := ((S.hasFDerivAt (x := u)).clm_apply (A j).hasFDerivAt).mul_const (2⁻¹ : ℝ)
  convert h using 1
  · simp [div_eq_mul_inv]
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_add, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply]
    rw [hS v (A j u), hSA j u v, hS (A j v) u]
    ring

/-- **Quadratic entropies and symmetrizers.** On a set of states with nonempty interior, the
quadratic function `u ↦ S(u, u)/2` of a symmetric bilinear form `S` is an entropy of the linear
flux `fⱼ = Aⱼ` exactly when every `S(Aⱼ ·, ·)` is symmetric; so when `S` is positive definite,
it is an entropy exactly when `S` symmetrizes the system. -/
theorem exists_isEntropyPair_quadratic_iff (hS : ∀ v w, S v w = S w v) {A : ι → E →L[ℝ] E}
    {U : Set E} (hU : (interior U).Nonempty) :
    (∃ q, IsEntropyPair (fun j ↦ A j) U (fun u ↦ S u u / 2) q) ↔
      ∀ j v w, S (A j v) w = S (A j w) v := by
  refine ⟨fun ⟨q, h⟩ j v w ↦ ?_, fun hSA ↦ ⟨_, isEntropyPair_quadratic hS hSA U⟩⟩
  obtain ⟨u, hu⟩ := hU
  have hη : fderiv ℝ (fun u ↦ S u u / 2) = S := funext (S.fderiv_apply_self_div_two_of_symm hS)
  have hA : fderiv ℝ (A j) = fun _ ↦ A j := funext fun _ ↦ (A j).fderiv
  have hsymm := h.isSymm_hessian_comp_fderiv (mem_interior_iff_mem_nhds.mp hu) (j := j)
    (by simp only [hA]; exact continuousAt_const) v w
  simpa [hη, hA, S.fderiv] using hsymm

end Linear

/-! ### The p-system -/

/-- **The mechanical energy of the p-system.** Let `p` be differentiable on a set `I` and let `P`
satisfy `P′ = -p` on `I`. On the states `(v, u)` with `v ∈ I`, the mechanical energy
`η(v, u) = u²/2 + P(v)` and the flux `q(v, u) = p(v) u` form an entropy pair of the p-system
`v_t - u_x = 0`, `u_t + p(v)_x = 0`, whose flux is `(v, u) ↦ (-u, p(v))`. -/
theorem isEntropyPair_pSystem {p P : ℝ → ℝ} {I : Set ℝ} (hp : ∀ v ∈ I, DifferentiableAt ℝ p v)
    (hP : ∀ v ∈ I, HasDerivAt P (-p v) v) :
    IsEntropyPair (fun _ : Fin 1 ↦ fun z : ℝ × ℝ ↦ (-z.2, p z.1)) (Prod.fst ⁻¹' I)
      (fun z ↦ z.2 ^ 2 / 2 + P z.1) fun _ z ↦ p z.1 * z.2 := by
  refine IsEntropyPair.of_hasFDerivAt
    (η' := fun z ↦ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ - p z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
    (f' := fun _ z ↦ (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv p z.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ))) ?_ ?_ ?_
  · intro z hz
    have hz₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
    have h₁ := (hz₂.mul hz₂).mul_const (2⁻¹ : ℝ)
    have h₂ := (hP z.1 hz).hasFDerivAt.comp z hasFDerivAt_fst
    convert h₁.add h₂ using 1 <;> ext <;> simp <;> ring
  · intro _ z hz
    exact hasFDerivAt_snd.neg.prodMk ((hp z.1 hz).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst)
  · intro _ z hz
    have h := (((hp z.1 hz).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    convert h using 1 <;> ext <;> simp

/-- **The energy of shallow water.** For the gravity constant `g`, on the states `(h, m)` with
depth `h > 0` and discharge `m`, the energy `η(h, m) = m²/(2h) + gh²/2` and the flux
`q(h, m) = m³/(2h²) + ghm` form an entropy pair of the shallow water equations
`h_t + m_x = 0`, `m_t + (m²/h + gh²/2)_x = 0`. -/
theorem isEntropyPair_shallowWater (g : ℝ) :
    IsEntropyPair (fun _ : Fin 1 ↦ fun z : ℝ × ℝ ↦ (z.2, z.2 ^ 2 / z.1 + g * z.1 ^ 2 / 2))
      {z | 0 < z.1} (fun z ↦ z.2 ^ 2 / (2 * z.1) + g * z.1 ^ 2 / 2)
      fun _ z ↦ z.2 ^ 3 / (2 * z.1 ^ 2) + g * z.1 * z.2 := by
  have hinv : ∀ z : ℝ × ℝ, 0 < z.1 →
      HasFDerivAt (fun z : ℝ × ℝ ↦ z.1⁻¹) ((ContinuousLinearMap.toSpanSingleton ℝ
        (-(z.1 ^ 2)⁻¹)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z := fun z hz ↦
    (hasFDerivAt_inv hz.ne').comp z hasFDerivAt_fst
  refine IsEntropyPair.of_hasFDerivAt
    (η' := fun z ↦ (-z.2 ^ 2 / (2 * z.1 ^ 2) + g * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (z.2 / z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (f' := fun _ z ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-(z.2 / z.1) ^ 2 + g * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (z.2 / z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ?_ ?_ ?_
  · intro z hz
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
    have h := (((h₂.mul h₂).mul (hinv z hz)).mul_const (2⁻¹ : ℝ)).add
      (((h₁.mul h₁).const_mul g).mul_const (2⁻¹ : ℝ))
    have hz' : z.1 ≠ 0 := hz.ne'
    convert h using 1 <;> ext <;> simp <;> field_simp <;> ring
  · intro _ z hz
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
    have hz' : z.1 ≠ 0 := hz.ne'
    convert h₂.prodMk (((h₂.mul h₂).mul (hinv z hz)).add
      (((h₁.mul h₁).const_mul g).mul_const (2⁻¹ : ℝ))) using 1 <;> ext <;> simp <;>
      field_simp <;> ring
  · intro _ z hz
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
    have hz' : z.1 ≠ 0 := hz.ne'
    convert ((((h₂.mul h₂).mul h₂).mul ((hinv z hz).mul (hinv z hz))).mul_const (2⁻¹ : ℝ)).add
      ((h₁.const_mul g).mul h₂) using 1 <;> ext <;> simp <;> field_simp <;> ring

/-- Burgers' equation `∂ₜu + ∂ₓ(u²/2) = 0` has the entropy pair `(u²/2, u³/3)`. -/
example : IsEntropyPair (fun (_ : Fin 1) (u : ℝ) => u ^ 2 / 2) Set.univ (fun u => u ^ 2 / 2)
    (fun _ u => u ^ 3 / 3) := by
  have hsq (u : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u :=
    ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
  refine isEntropyPair_iff.2 fun u _ =>
    ⟨(hsq u).differentiableAt, fun _ => ⟨(hsq u).differentiableAt, ?_⟩⟩
  rw [hasFDerivAt_iff_hasDerivAt, (hsq u).hasFDerivAt.fderiv]
  exact ((hasDerivAt_pow 3 u).div_const 3).congr_deriv (by norm_num [sq])

end TauCeti
