/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
public import TauCeti.Analysis.CStarAlgebra.Category.QSystem
public import TauCeti.CategoryTheory.Dagger.Frobenius.Connected
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Connected Q-systems in C*-tensor categories

Let `Q` be a dagger Frobenius object of a C*-tensor category, with multiplication `m` and unit `i`,
and suppose that `Q` is connected: every morphism `𝟙_ C ⟶ Q` is a multiple of `i`. Then `m m†` is
the scalar `‖m‖ ^ 2`, so a nonzero `Q` becomes a Q-system after rescaling by `‖m‖`. The self-duality
of `Q` with copairing `m†i` is standard, without any normalisation of `m` or `i` and without a
condition on the endomorphisms of the tensor unit.

The copairing `m†i` bounds the intrinsic dimension of `Q` by `(‖i‖ ‖m‖) ^ 2`, and by `‖i‖ ^ 2` for
a Q-system. These bounds do not use connectedness.

## Main declarations

* `TauCeti.CStarCategory.dagger_mul_comp_mul_eq_norm_sq_smul_id`: `m m† = ‖m‖ ^ 2` for a connected
  dagger Frobenius object.
* `TauCeti.CStarCategory.isQSystem_rescale_norm_mul`: rescaling by `‖m‖` gives a Q-system.
* `TauCeti.CStarCategory.isStandard_exactPairing`: a connected dagger Frobenius object is standard.
* `TauCeti.CStarCategory.intrinsicDimension_le_norm_one_mul_norm_mul_sq`,
  `TauCeti.CStarCategory.intrinsicDimension_le_norm_one_sq`: the bounds for intrinsic dimension.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.3 and Remark 3.10.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti.CStarCategory

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [DaggerMonoidalCategory C]

/-! ### Bounds for intrinsic dimension -/

section Dimension

variable (Q : C) [MonObj Q]

/-- The intrinsic dimension of a dagger Frobenius object with multiplication `m` and unit `i` is at
most `(‖i‖ ‖m‖) ^ 2`. This bound does not change when `Q` is rescaled. -/
theorem intrinsicDimension_le_norm_one_mul_norm_mul_sq [DaggerFrobeniusObj Q] :
    intrinsicDimension Q ≤ (‖η[Q]‖ * ‖μ[Q]‖) ^ 2 := by
  have h := (DaggerFrobeniusObj.exactPairing
    Q).intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation
  rw [DaggerFrobeniusObj.exactPairing_coevaluation,
    DaggerFrobeniusObj.exactPairing_evaluation] at h
  have h1 : ‖η[Q] ≫ dagger μ[Q]‖ ≤ ‖η[Q]‖ * ‖μ[Q]‖ := by
    simpa only [norm_dagger] using norm_comp_le η[Q] (dagger μ[Q])
  have h2 : ‖μ[Q] ≫ dagger η[Q]‖ ≤ ‖η[Q]‖ * ‖μ[Q]‖ := by
    simpa only [norm_dagger, mul_comm] using norm_comp_le μ[Q] (dagger η[Q])
  rw [sq]
  exact h.trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

/-- The intrinsic dimension of a Q-system with unit `i` is at most `‖i‖ ^ 2`. -/
theorem intrinsicDimension_le_norm_one_sq [IsQSystem Q] :
    intrinsicDimension Q ≤ ‖η[Q]‖ ^ 2 := by
  by_cases hQ : IsZero Q
  · rw [intrinsicDimension_eq_zero_of_isZero hQ]
    positivity
  · simpa [norm_mul_eq_one Q hQ] using intrinsicDimension_le_norm_one_mul_norm_mul_sq Q

end Dimension

/-! ### Connected dagger Frobenius objects -/

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] (Q : C) [h : MonObj Q]
  [DaggerFrobeniusObj Q]

/-- For a connected dagger Frobenius object with multiplication `m`, the composite `m m†` is the
scalar `‖m‖ ^ 2`. -/
theorem dagger_mul_comp_mul_eq_norm_sq_smul_id
    (hQ : Function.Surjective fun c : ℂ => c • η[Q]) :
    dagger μ[Q] ≫ μ[Q] = (‖μ[Q]‖ : ℂ) ^ 2 • 𝟙 Q := by
  obtain ⟨c, hc⟩ := hQ (η[Q] ≫ dagger μ[Q] ≫ μ[Q])
  exact dagger_comp_self_eq_norm_sq_smul_id_of_eq_smul
    ((DaggerFrobeniusObj.dagger_mul_comp_mul_eq_smul_id_iff Q).2 hc.symm)

omit [DaggerMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerFrobeniusObj Q] in
/-- The multiplication of a nonzero monoid object has nonzero norm. -/
theorem norm_mul_ne_zero (hQ : ¬IsZero Q) : ‖μ[Q]‖ ≠ 0 := by
  rwa [Ne, CStarCategory.norm_eq_zero, MonObj.mul_eq_zero_iff]

/-- A nonzero connected dagger Frobenius object with multiplication `m`, rescaled by `‖m‖`, is a
Q-system. -/
theorem isQSystem_rescale_norm_mul (hQ : Function.Surjective fun c : ℂ => c • η[Q])
    (hQ₀ : ¬IsZero Q) :
    @IsQSystem _ _ _ _ Q
      (h.rescale (Units.mk0 (‖μ[Q]‖ : ℂ) (Complex.ofReal_ne_zero.2 (norm_mul_ne_zero Q hQ₀)))) :=
  DaggerFrobeniusObj.isQSystem_rescale Q _
    (by simpa [sq] using dagger_mul_comp_mul_eq_norm_sq_smul_id Q hQ)

/-- **A connected dagger Frobenius object of a C*-tensor category is standard.** If every morphism
`𝟙_ C ⟶ Q` is a multiple of the unit `i`, then the self-duality of `Q` with copairing `m†i` is a
standard solution of the conjugate equations. -/
theorem isStandard_exactPairing (hQ : Function.Surjective fun c : ℂ => c • η[Q]) :
    (DaggerFrobeniusObj.exactPairing Q).IsStandard := by
  by_cases hQ₀ : IsZero Q
  · exact (DaggerFrobeniusObj.isStandard_exactPairing_iff Q).2 fun f => by
      rw [hQ₀.eq_of_src (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q])]
  have : Mono (dagger μ[Q] ≫ μ[Q]) := by
    refine Preadditive.mono_of_cancel_zero _ fun g hg => ?_
    rw [dagger_mul_comp_mul_eq_norm_sq_smul_id Q hQ, Linear.comp_smul, Category.comp_id] at hg
    exact (smul_eq_zero_iff_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_mul_ne_zero Q hQ₀)))).1 hg
  exact DaggerFrobeniusObj.isStandard_exactPairing_of_mono Q hQ

end TauCeti.CStarCategory
