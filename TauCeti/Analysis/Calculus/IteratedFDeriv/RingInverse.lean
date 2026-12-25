/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# Derivatives of ring inverses

Let `R` be a normed algebra over `𝕜` in which geometric series of small elements are summable, for
instance a complete one. The ring inverse has derivatives of every order controlled by its value: at
a unit `x`, the `m`-th derivative of `Ring.inverse` has norm at most `m ! ‖x⁻¹‖ ^ (m + 1)`
(`TauCeti.norm_iteratedFDeriv_ringInverse_le`). Its derivative `h ↦ -x⁻¹ h x⁻¹` is a bilinear
expression in the inverse, so the Leibniz rule bounds the derivative of order `m + 1` by
`∑ᵢ (m choose i) (i ! ‖x⁻¹‖ ^ (i + 1)) ((m - i) ! ‖x⁻¹‖ ^ (m - i + 1)) = (m + 1) ! ‖x⁻¹‖ ^ (m + 2)`.
The bound is uniform over the units with inverses of bounded norm, which is what estimates of
the derivatives of an inverse map `f⁻¹`, whose derivative is `(Df ∘ f⁻¹)⁻¹`, need.

For an affine family `y ↦ a + Λ y` with `Λ : E →L[𝕜] R`, the `m`-th derivative of
`y ↦ (a + Λ y)⁻¹` at a point where `a + Λ y` is a unit has norm at most
`m ! ‖Λ‖ ^ m ‖(a + Λ y)⁻¹‖ ^ (m + 1)` (`TauCeti.norm_iteratedFDeriv_ringInverse_add_le`).
Invertibility is needed only at the evaluation point, because the units of `R` form an open set.
For a Hermitian matrix family `A + Λ y` and a nonreal `z`, the resolvent `(A + Λ y - z)⁻¹` has
norm at most `|Im z|⁻¹`, so the bound is uniform in `y`. Such uniform bounds on second
derivatives are what Gaussian interpolation, as in
`TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`, needs to compare the
expected resolvent traces of random matrices with Gaussian entries of different covariances.

A family of operators `F` with `F (x + η) ∘ (1 + Λ η) = F x` for `η` near `0` and a linear `Λ`, such
as the inverses of an affine family `x ↦ A + B x` near a point where `A + B x` is invertible (with
`Λ η = B η F x`), is `F x ∘ (1 + Λ η)⁻¹` near `x`
(`TauCeti.eventuallyEq_comp_ringInverse`). So its `k`-th derivative has norm at most
`k ! ‖F x‖ ‖Λ‖ ^ k` (`TauCeti.norm_iteratedFDeriv_le_of_comp_one_add`); this also covers compressed
inverses, which satisfy such a resolvent identity without being inverses themselves.

## Main results

* `TauCeti.norm_iteratedFDeriv_ringInverse_le`: the `m`-th derivative of `Ring.inverse` at a unit
  `x` has norm at most `m ! ‖x⁻¹‖ ^ (m + 1)`.
* `TauCeti.norm_iteratedFDeriv_ringInverse_add_le`: the `m`-th derivative of `y ↦ (a + Λ y)⁻¹` has
  norm at most `m ! ‖Λ‖ ^ m ‖(a + Λ y)⁻¹‖ ^ (m + 1)`.
* `TauCeti.norm_iteratedFDeriv_le_of_comp_one_add`: if `F (x + η) ∘ (1 + Λ η) = F x` for `η`
  near `0` and a linear `Λ`, the `k`-th derivative of `F` at `x` has norm at most
  `k ! ‖F x‖ ‖Λ‖ ^ k`.
-/

public section

open ContinuousLinearMap Filter Set
open scoped Nat
open scoped Topology

namespace TauCeti

variable {𝕜 E R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]

/-- The Leibniz bound for the derivatives of `fderiv Ring.inverse`, which is
`y ↦ (h ↦ -y⁻¹ h y⁻¹)` on the units: a bilinear expression in the inverse. -/
private theorem norm_iteratedFDeriv_fderiv_ringInverse_le (m : ℕ) (x : Rˣ) :
    ‖iteratedFDeriv 𝕜 m (fderiv 𝕜 (Ring.inverse : R → R)) x‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv 𝕜 i (Ring.inverse : R → R) x‖ *
        ‖iteratedFDeriv 𝕜 (m - i) (Ring.inverse : R → R) x‖ := by
  set U : Set R := {y | IsUnit y}
  have hU : IsOpen U := Units.isOpen
  have hx : (x : R) ∈ U := x.isUnit
  -- Instance search does not reach the norm of the trilinear map `B` on its own, so the
  -- normed structure of `R →L[𝕜] R →L[𝕜] R` is supplied first.
  let _ : SeminormedAddCommGroup (R →L[𝕜] R →L[𝕜] R) := inferInstance
  let _ : NormedSpace 𝕜 (R →L[𝕜] R →L[𝕜] R) := inferInstance
  set B : R →L[𝕜] R →L[𝕜] R →L[𝕜] R := -mulLeftRight 𝕜 R
  have hD : EqOn (fderiv 𝕜 Ring.inverse) (fun y ↦ B (Ring.inverse y) (Ring.inverse y)) U := by
    rintro _ ⟨u, rfl⟩
    rw [(hasFDerivAt_ringInverse u).fderiv]
    ext t
    simp [B]
  have hinv : ContDiffOn 𝕜 ⊤ (Ring.inverse : R → R) U := by
    rintro _ ⟨u, rfl⟩
    exact (contDiffAt_ringInverse 𝕜 u).contDiffWithinAt
  have hB : ‖B‖ ≤ 1 := by
    rw [norm_neg]
    exact opNorm_mulLeftRight_le 𝕜 R
  rw [← iteratedFDerivWithin_of_isOpen m hU hx, iteratedFDerivWithin_congr hD hx]
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hinv hinv hU.uniqueDiffOn hx
    (by exact_mod_cast le_top)).trans ?_
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ by positivity) hB

/-- **Derivatives of the ring inverse.** At a unit `x`, the `m`-th derivative of `Ring.inverse`
has norm at most `m ! ‖x⁻¹‖ ^ (m + 1)`. -/
theorem norm_iteratedFDeriv_ringInverse_le (m : ℕ) (x : Rˣ) :
    ‖iteratedFDeriv 𝕜 m (Ring.inverse : R → R) x‖ ≤ m ! * ‖(↑x⁻¹ : R)‖ ^ (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero => simp
  | succ m =>
  set b := ‖(↑x⁻¹ : R)‖
  rw [← norm_iteratedFDeriv_fderiv]
  refine (norm_iteratedFDeriv_fderiv_ringInverse_le m x).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv 𝕜 i Ring.inverse (x : R)‖ *
        ‖iteratedFDeriv 𝕜 (m - i) Ring.inverse (x : R)‖
      ≤ ∑ _i ∈ Finset.range (m + 1), (m ! : ℝ) * b ^ (m + 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc (m.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i Ring.inverse (x : R)‖ *
              ‖iteratedFDeriv 𝕜 (m - i) Ring.inverse (x : R)‖
            ≤ (m.choose i : ℝ) * (i ! * b ^ (i + 1)) * ((m - i) ! * b ^ (m - i + 1)) := by
              gcongr
              · exact ih i (by omega)
              · exact ih (m - i) (by omega)
          _ = ((m.choose i * i ! * (m - i) ! : ℕ) : ℝ) * b ^ (i + 1 + (m - i + 1)) := by
              push_cast
              ring
          _ = (m ! : ℝ) * b ^ (m + 2) := by
              rw [Nat.choose_mul_factorial_mul_factorial him,
                show i + 1 + (m - i + 1) = m + 2 by omega]
    _ = (m + 1)! * b ^ (m + 1 + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
        push_cast
        ring

/-- **Derivatives of an inverse along an affine family.** At a point where `a + Λ x` is a unit,
the `m`-th derivative of `y ↦ (a + Λ y)⁻¹` has norm at most
`m ! ‖Λ‖ ^ m ‖(a + Λ x)⁻¹‖ ^ (m + 1)`. -/
theorem norm_iteratedFDeriv_ringInverse_add_le (m : ℕ) (a : R) (Λ : E →L[𝕜] R) {x : E}
    (hx : IsUnit (a + Λ x)) :
    ‖iteratedFDeriv 𝕜 m (fun y ↦ Ring.inverse (a + Λ y)) x‖ ≤
      m ! * ‖Λ‖ ^ m * ‖Ring.inverse (a + Λ x)‖ ^ (m + 1) := by
  -- The family is `r ↦ (a + r)⁻¹`, smooth on the open set where `a + r` is a unit, after `Λ`.
  set f : R → R := fun r ↦ Ring.inverse (a + r)
  set U : Set R := {r | IsUnit (a + r)}
  have hU : IsOpen U := Units.isOpen.preimage (continuous_const_add a)
  have hf : ContDiffOn 𝕜 ⊤ f U := fun r hr ↦
    (ContDiffAt.inverse (contDiffAt_const.add contDiffAt_id) hr).contDiffWithinAt
  have hD := Λ.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn
    (hU.preimage Λ.continuous).uniqueDiffOn hx (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m (hU.preimage Λ.continuous) hx,
    iteratedFDerivWithin_of_isOpen m hU hx, iteratedFDeriv_comp_add_left] at hD
  obtain ⟨u, hu⟩ := hx
  have hinv := norm_iteratedFDeriv_ringInverse_le (𝕜 := 𝕜) m u
  rw [← Ring.inverse_unit, hu] at hinv
  calc ‖iteratedFDeriv 𝕜 m (f ∘ Λ) x‖
      ≤ ‖iteratedFDeriv 𝕜 m Ring.inverse (a + Λ x)‖ * ‖Λ‖ ^ m := by
        rw [hD]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
          (by rw [Fin.prod_const])
    _ ≤ m ! * ‖Ring.inverse (a + Λ x)‖ ^ (m + 1) * ‖Λ‖ ^ m := by gcongr
    _ = _ := by ring

/-! ### Families that satisfy a resolvent identity -/

section Resolvent

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] [HasSummableGeomSeries (W →L[𝕜] W)] {F : E → W →L[𝕜] V} {x : E}
  {Λ : E →L[𝕜] W →L[𝕜] W}

/-- A family with `F (x + η) (1 + Λ η) = F x` for `η` near `0` is `F x (1 + Λ η)⁻¹` near `x`. -/
theorem eventuallyEq_comp_ringInverse (h : ∀ᶠ η in 𝓝 0, F (x + η) ∘L (1 + Λ η) = F x) :
    (fun η ↦ F (x + η)) =ᶠ[𝓝 0] compL 𝕜 W W V (F x) ∘ fun η ↦ Ring.inverse (1 + Λ η) := by
  have hU : ∀ᶠ η in 𝓝 (0 : E), IsUnit (1 + Λ η) :=
    (Units.isOpen.preimage (by fun_prop : Continuous fun η ↦ 1 + Λ η)).mem_nhds (by simp)
  filter_upwards [hU, h] with η hη h
  have hη' : (1 + Λ η) ∘L Ring.inverse (1 + Λ η) = 1 := Ring.mul_inverse_cancel _ hη
  rw [Function.comp_apply, compL_apply, ← h, comp_assoc, hη', one_def, comp_id]

/-- **Derivatives of a family that satisfies a resolvent identity.** If `F (x + η) (1 + Λ η) = F x`
for `η` near `0`, with `Λ` linear, then `‖D^k F(x)‖ ≤ k! ‖F x‖ ‖Λ‖ ^ k`. -/
theorem norm_iteratedFDeriv_le_of_comp_one_add
    (h : ∀ᶠ η in 𝓝 0, F (x + η) ∘L (1 + Λ η) = F x) (k : ℕ) :
    ‖iteratedFDeriv 𝕜 k F x‖ ≤ k ! * ‖F x‖ * ‖Λ‖ ^ k := by
  have h1 : IsUnit (1 + Λ 0) := by simp
  have hs : ContDiffAt 𝕜 k (fun η ↦ Ring.inverse (1 + Λ η)) 0 :=
    ContDiffAt.inverse (by fun_prop) h1
  have hinv : ‖Ring.inverse (1 + Λ 0)‖ ≤ 1 := by
    rw [map_zero, add_zero, Ring.inverse_one]
    exact norm_id_le
  have hD := (eventuallyEq_comp_ringInverse h).iteratedFDeriv (𝕜 := 𝕜) k |>.eq_of_nhds
  rw [iteratedFDeriv_comp_add_left, add_zero] at hD
  rw [hD]
  calc _ ≤ ‖compL 𝕜 W W V (F x)‖ * ‖iteratedFDeriv 𝕜 k (fun η ↦ Ring.inverse (1 + Λ η)) 0‖ :=
        norm_iteratedFDeriv_comp_left _ hs le_rfl
    _ ≤ ‖F x‖ * (k ! * ‖Λ‖ ^ k * 1 ^ (k + 1)) := by
        gcongr
        · exact norm_compL_apply_le _
        · exact (norm_iteratedFDeriv_ringInverse_add_le k 1 Λ h1).trans (by gcongr)
    _ = _ := by ring

end Resolvent

end TauCeti
