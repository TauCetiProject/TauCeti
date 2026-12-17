/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Coordinates
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Yang–Mills fields in the temporal gauge: propagation of the constraint

The coordinate curvature and covariant derivative are defined in
`TauCeti.Analysis.PDE.YangMills.Coordinates`. For the structure group `U(r)`, potentials take
values in the matrix algebra `Matrix (Fin r) (Fin r) ℂ`, with skew-Hermitian values imposed
separately.

In the temporal gauge `A_0 = 0` the Yang–Mills equation is the evolution system
`∂_t²A_k = ∑_j D_jF_{jk}` together with the constraint `𝒞 = ∑_j D_j∂_tA_j = 0`. The constraint is
propagated: for a potential that is `C³` on `I × ℝ^d` and satisfies the evolution system,
`∂_t𝒞 = ∑_j D_j∂_t²A_j = ∑_{j,k} D_jD_kF_{kj} = 0`, the last identity by the Ricci identity and
the antisymmetry of `F`. So if `I` is an open interval (open and preconnected), the constraint holds
on `I` as soon as it holds at one time, pointwise in space.

## Main results

* `TauCeti.GeometricWaveEquations.hasDerivAt_sum_covDeriv_deriv`: for a `C³` potential,
  `∂_t(∑_j D_j∂_tA_j) = ∑_j D_j∂_t²A_j`.
* `TauCeti.GeometricWaveEquations.sum_covDeriv_deriv_eq_zero_of_evolution`: propagation of the
  constraint for solutions of the evolution system.
* `TauCeti.GeometricWaveEquations.IsTemporalYangMills`: a smooth `U(r)` Yang–Mills field on
  `I × ℝ³` in the temporal gauge, with matrices carrying the Frobenius norm, and
  `TauCeti.GeometricWaveEquations.isTemporalYangMills_iff_of_isPreconnected`: on an open
  preconnected `I`, it is a smooth skew-Hermitian solution of the evolution system that satisfies
  the constraint at one time.

## References

* D. M. Eardley and V. Moncrief, *The global existence of Yang–Mills–Higgs fields in
  4-dimensional Minkowski space. I. Local existence and smoothness properties*, Comm. Math. Phys.
  83 (1982), 171–191: the evolution system and the constraint, (2.14)–(2.15).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix

namespace TauCeti.GeometricWaveEquations

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-! ### Propagation of the constraint -/

section Propagation

variable {n : WithTop ℕ∞} {I : Set ℝ} {A : ℝ → EuclideanSpace ℝ ι → ι → 𝔸}

/-- For a potential that is `C³` on `I × ℝ^d`, `I` open, the time derivative of the constraint
term `D_j∂_tA_j` is `D_j∂_t²A_j`. -/
theorem hasDerivAt_covDeriv_deriv (hI : IsOpen I)
    (hA : ContDiffOn ℝ n (Function.uncurry A) (I ×ˢ univ)) (hn : 3 ≤ n) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    HasDerivAt (fun s ↦ covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x)
      (covDeriv (A t) j (fun y ↦ deriv (deriv fun σ ↦ A σ y j) t) x) t := by
  have hU : I ×ˢ (univ : Set (EuclideanSpace ℝ ι)) ∈ 𝓝 (t, x) :=
    (hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  have h3 := (hA.contDiffAt hU).of_le hn
  have he : ContDiffAt ℝ 2 (Function.uncurry fun s y ↦ deriv (fun σ ↦ A σ y j) s) (t, x) :=
    (contDiffAt_pi.1 h3 j).contDiffAt_deriv_fst (by norm_num)
  -- The spatial derivative of `∂_tA_j` and the time derivative commute.
  have h1 := hasDerivAt_fderivWithin_slice (s := univ)
    (F := Function.uncurry fun s y ↦ deriv (fun σ ↦ A σ y j) s)
    (by simpa [minSmoothness_of_isRCLikeNormedField, contDiffWithinAt_univ] using he)
    uniqueDiffOn_univ
    (by simp) (mem_univ x)
  simp only [fderivWithin_univ, Function.uncurry_apply_pair] at h1
  have h1 := h1.clm_apply (hasDerivAt_const t (EuclideanSpace.single j 1))
  simp only [map_zero, add_zero] at h1
  -- The time derivatives of `A_j(·, x)` and `∂_tA_j(·, x)`.
  have hAj : HasDerivAt (fun s ↦ A s x j) (deriv (fun σ ↦ A σ x j) t) t := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (differentiableAt_pi.1 (h3.differentiableAt (by simp)) j).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hEj : HasDerivAt (fun s ↦ deriv (fun σ ↦ A σ x j) s)
      (deriv (deriv fun σ ↦ A σ x j) t) t := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (he.differentiableAt (by simp)).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have h2 := (hAj.fun_mul hEj).fun_sub (hEj.fun_mul hAj)
  have hfun : (fun s ↦ covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x) =
      fun s ↦ fderiv ℝ (fun y ↦ deriv (fun σ ↦ A σ y j) s) x (EuclideanSpace.single j 1) +
        (A s x j * deriv (fun σ ↦ A σ x j) s - deriv (fun σ ↦ A σ x j) s * A s x j) := by
    funext s
    rw [covDeriv_def, partialDeriv_def]
  rw [hfun]
  convert h1.fun_add h2 using 1
  rw [covDeriv_def, partialDeriv_def]
  noncomm_ring

/-- For a potential that is `C³` on `I × ℝ^d`, `I` open, the constraint
`𝒞 = ∑_j D_j∂_tA_j` has time derivative `∑_j D_j∂_t²A_j`. -/
theorem hasDerivAt_sum_covDeriv_deriv (hI : IsOpen I)
    (hA : ContDiffOn ℝ n (Function.uncurry A) (I ×ˢ univ)) (hn : 3 ≤ n) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ∑ j, covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x)
      (∑ j, covDeriv (A t) j (fun y ↦ deriv (deriv fun σ ↦ A σ y j) t) x) t :=
  HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_covDeriv_deriv hI hA hn ht x j

/-- **Propagation of the constraint.** Let `I` be open and preconnected and let the potential
`A` be `C³` on `I × ℝ^d` and satisfy the evolution system `∂_t²A_k = ∑_j D_jF_{jk}` of the
Yang–Mills equation in the temporal gauge. If the constraint `∑_j D_j∂_tA_j = 0` holds at a point
`x` at one time `t₀ ∈ I`, it holds at `x` at every time of `I`. -/
theorem sum_covDeriv_deriv_eq_zero_of_evolution (hI : IsOpen I) (hI' : IsPreconnected I)
    (hA : ContDiffOn ℝ n (Function.uncurry A) (I ×ˢ univ)) (hn : 3 ≤ n)
    (hev : ∀ t ∈ I, ∀ x k, deriv (deriv fun s ↦ A s x k) t =
      ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : EuclideanSpace ℝ ι}
    (h₀ : ∑ j, covDeriv (A t₀) j (fun y ↦ deriv (fun s ↦ A s y j) t₀) x = 0) {t : ℝ}
    (ht : t ∈ I) : ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0 := by
  have hderiv (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun s ↦ ∑ j, covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x) 0 s := by
    have h := hasDerivAt_sum_covDeriv_deriv hI hA hn hs x
    have hAs : ContDiffAt ℝ 3 (A s) x :=
      (hA.contDiffAt_timeSlice (hI.prod isOpen_univ) ⟨hs, mem_univ x⟩).of_le hn
    simp only [hev s hs] at h
    rwa [sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero hAs le_rfl] at h
  rw [← h₀]
  exact hI.is_const_of_deriv_eq_zero hI' (fun s hs ↦ (hderiv s hs).differentiableAt
    |>.differentiableWithinAt) (fun s hs ↦ (hderiv s hs).deriv) ht ht₀

end Propagation

/-! ### Yang–Mills fields with structure group `U(r)` -/

section UnitaryGroup

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

variable (r : ℕ) in
/-- A smooth solution on `I × ℝ³` of the Yang–Mills equation with structure group `U(r)` in the
temporal gauge `A₀ = 0`: the potential is skew-Hermitian, `∂_t²A_k = Σ_j D_jF_{jk}`, and the
constraint `Σ_j D_j∂_tA_j = 0` holds. Matrices carry the Frobenius norm. Time derivatives are
two-sided, so `I` should be open. -/
def IsTemporalYangMills (I : Set ℝ) (A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x,
    (∀ j, (A t x j)ᴴ = -A t x j) ∧
    (∀ k, deriv (deriv fun s ↦ A s x k) t =
      ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
    ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0

variable {r : ℕ}

theorem isTemporalYangMills_def (I : Set ℝ) (A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ) :
    IsTemporalYangMills r I A ↔ ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x,
      (∀ j, (A t x j)ᴴ = -A t x j) ∧
      (∀ k, deriv (deriv fun s ↦ A s x k) t =
        ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
      ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0 :=
  Iff.rfl

/-- On an open preconnected set of times `I`, a smooth skew-Hermitian solution of the evolution
system `∂_t²A_k = Σ_j D_jF_{jk}` is a Yang–Mills field in the temporal gauge as soon as the
constraint `Σ_j D_j∂_tA_j = 0` holds at one time `t₀ ∈ I`. -/
theorem isTemporalYangMills_iff_of_isPreconnected {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ} :
    IsTemporalYangMills r I A ↔ ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ x, (∀ j, (A t x j)ᴴ = -A t x j) ∧
        ∀ k, deriv (deriv fun s ↦ A s x k) t =
          ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
      ∀ x, ∑ j, covDeriv (A t₀) j (fun y ↦ deriv (fun s ↦ A s y j) t₀) x = 0 := by
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun t ht x ↦ ⟨(h t ht x).1, (h t ht x).2.1⟩, fun x ↦ (h t₀ ht₀ x).2.2⟩
  · rintro ⟨hA, h, h₀⟩
    refine ⟨hA, fun t ht x ↦ ⟨(h t ht x).1, (h t ht x).2, ?_⟩⟩
    exact sum_covDeriv_deriv_eq_zero_of_evolution hI hI' hA (by norm_cast)
      (fun t ht x ↦ (h t ht x).2) ht₀ (h₀ x) ht

end UnitaryGroup

end TauCeti.GeometricWaveEquations
