/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Derivatives of ring inverses

Let `R` be a normed algebra over `𝕜` in which geometric series of small elements are summable, for
instance a complete one. For an affine family `y ↦ a + Λ y` with `Λ : E →L[𝕜] R`, the ring inverse
`f y = (a + Λ y)⁻¹` has derivative `h ↦ -f y (Λ h) f y` at every point where `a + Λ y` is a unit
(`HasFDerivAt.ringInverse`), and its second derivative there has norm at most
`2 ‖Λ‖² ‖(a + Λ y)⁻¹‖³`, since it is `(h, k) ↦ f y (Λ h) f y (Λ k) f y + f y (Λ k) f y (Λ h) f y`.
Invertibility is needed only at the evaluation point, because the units of `R` form an open set.

For a Hermitian matrix family `A + Λ y` and a nonreal `z`, the resolvent `(A + Λ y - z)⁻¹` has
norm at most `|Im z|⁻¹`, so the bound is uniform in `y`. Such uniform bounds on second
derivatives are what Gaussian interpolation, as in
`TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`, needs to compare the
expected resolvent traces of random matrices with Gaussian entries of different covariances.

The inverse itself has derivatives of every order controlled by its value: at a unit `x`, the
`m`-th derivative of `Ring.inverse` has norm at most `m ! ‖x⁻¹‖ ^ (m + 1)`
(`TauCeti.norm_iteratedFDeriv_ringInverse_le`). Its derivative `h ↦ -x⁻¹ h x⁻¹` is a bilinear
expression in the inverse, so the Leibniz rule bounds the derivative of order `m + 1` by
`∑ᵢ (m choose i) (i ! ‖x⁻¹‖ ^ (i + 1)) ((m - i) ! ‖x⁻¹‖ ^ (m - i + 1)) = (m + 1) ! ‖x⁻¹‖ ^ (m + 2)`.
The bound is uniform over the units with inverses of bounded norm, which is what estimates of
the derivatives of an inverse map `f⁻¹`, whose derivative is `(Df ∘ f⁻¹)⁻¹`, need.

## Main results

* `TauCeti.norm_iteratedFDeriv_two_ringInverse_add_le`: the second derivative has norm at most
  `2 ‖Λ‖² ‖(a + Λ y)⁻¹‖³`.
* `TauCeti.norm_iteratedFDeriv_ringInverse_le`: the `m`-th derivative of `Ring.inverse` at a unit
  `x` has norm at most `m ! ‖x⁻¹‖ ^ (m + 1)`.
-/

public section

open ContinuousLinearMap Filter Set
open scoped Nat
open scoped Topology

namespace TauCeti

variable {𝕜 E R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]

/-- **Second derivative of an inverse along an affine family.** At a point where `a + Λ x` is a
unit, the second derivative of `y ↦ (a + Λ y)⁻¹` has norm at most `2 ‖Λ‖² ‖(a + Λ x)⁻¹‖³`. -/
theorem norm_iteratedFDeriv_two_ringInverse_add_le (a : R) (Λ : E →L[𝕜] R) {x : E}
    (hx : IsUnit (a + Λ x)) :
    ‖iteratedFDeriv 𝕜 2 (fun y ↦ Ring.inverse (a + Λ y)) x‖ ≤
      2 * ‖Λ‖ ^ 2 * ‖Ring.inverse (a + Λ x)‖ ^ 3 := by
  set f : E → R := fun y ↦ Ring.inverse (a + Λ y)
  set M := mulLeftRight 𝕜 R
  -- Near `x` the family takes unit values, so its derivative is given by the same formula.
  have hU : ∀ᶠ y in 𝓝 x, IsUnit (a + Λ y) :=
    (Units.isOpen.preimage (by fun_prop : Continuous fun y ↦ a + Λ y)).mem_nhds hx
  have hdf : fderiv 𝕜 f =ᶠ[𝓝 x] fun y ↦ -(M (f y) (f y)).comp Λ :=
    hU.mono fun y hy ↦ ((Λ.hasFDerivAt.const_add a).ringInverse hy).fderiv
  have hfx := (Λ.hasFDerivAt.const_add a).ringInverse hx
  have hD := ((M.hasFDerivAt_of_bilinear hfx hfx).clm_comp (hasFDerivAt_const Λ x)).fun_neg
  have hf' : ‖-(M (f x) (f x)).comp Λ‖ ≤ ‖f x‖ ^ 2 * ‖Λ‖ := by
    rw [norm_neg, sq]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _) (norm_nonneg _))
  rw [← norm_fderiv_fderiv, hdf.fderiv_eq, hD.fderiv]
  refine opNorm_le_bound _ (by positivity) fun h ↦ ?_
  set g := (-(M (f x) (f x)).comp Λ) h
  have hg : ‖g‖ ≤ ‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖ := (le_opNorm _ h).trans (by gcongr)
  simp only [neg_apply, add_apply, comp_apply, compL_apply, flip_apply, comp_zero,
    zero_add, precompR_apply, precompL_apply, norm_neg]
  calc ‖(M (f x) g + M g (f x)).comp Λ‖
      ≤ (‖f x‖ * ‖g‖ + ‖g‖ * ‖f x‖) * ‖Λ‖ :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
          (add_le_add (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _)
            (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _))) (norm_nonneg _))
    _ ≤ (‖f x‖ * (‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖) + ‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖ * ‖f x‖) * ‖Λ‖ := by gcongr
    _ = 2 * ‖Λ‖ ^ 2 * ‖f x‖ ^ 3 * ‖h‖ := by ring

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

end TauCeti
