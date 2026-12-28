/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.QSystem
public import TauCeti.CategoryTheory.Dagger.Frobenius.Connected
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Connected Q-systems in C*-tensor categories

Let `Q` be a dagger Frobenius object of a C*-tensor category, with multiplication `m` and unit `i`,
and suppose that `Q` is connected: every morphism `𝟙_ C ⟶ Q` is a multiple of `i`. Then `m m†` is
the scalar `‖m‖ ^ 2`, so a nonzero `Q` becomes a Q-system after rescaling by `‖m‖`. The self-duality
of `Q` with copairing `m†i` is standard, without any normalisation of `m` or `i` and without a
condition on the endomorphisms of the tensor unit. So the intrinsic dimension of `Q` is
`(‖i‖ ‖m‖) ^ 2`, which is `‖i‖ ^ 2` for a Q-system.

## Main declarations

* `TauCeti.CStarCategory.dagger_mul_comp_mul_eq_norm_sq_smul_id`: `m m† = ‖m‖ ^ 2` for a connected
  dagger Frobenius object.
* `TauCeti.CStarCategory.isQSystem_rescale_norm_mul`: rescaling by `‖m‖` gives a Q-system.
* `TauCeti.CStarCategory.isStandard_exactPairing_of_surjective`: a connected dagger
  Frobenius object is standard.
* `TauCeti.CStarCategory.intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_surjective`,
  `TauCeti.CStarCategory.intrinsicDimension_eq_norm_one_sq_of_surjective`: a connected dagger
  Frobenius object has intrinsic dimension `(‖i‖ ‖m‖) ^ 2`, and a connected Q-system `‖i‖ ^ 2`.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.3, Corollary 3.9 and Remark 3.10.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti.CStarCategory

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [DaggerMonoidalCategory C]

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
theorem isStandard_exactPairing_of_surjective
    (hQ : Function.Surjective fun c : ℂ => c • η[Q]) :
    (DaggerFrobeniusObj.exactPairing Q).IsStandard := by
  have : Mono (dagger μ[Q] ≫ μ[Q]) := by
    by_cases hQ₀ : IsZero Q
    · exact ⟨fun _ _ _ => hQ₀.eq_of_tgt _ _⟩
    · have := invertibleOfNonzero
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_mul_ne_zero Q hQ₀)))
      rw [dagger_mul_comp_mul_eq_norm_sq_smul_id Q hQ]
      infer_instance
  exact DaggerFrobeniusObj.isStandard_exactPairing_of_mono_of_surjective Q hQ

/-- A connected dagger Frobenius object with multiplication `m` and unit `i` has intrinsic dimension
`(‖i‖ ‖m‖) ^ 2`. -/
theorem intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_surjective
    (hQ : Function.Surjective fun c : ℂ => c • η[Q]) :
    intrinsicDimension Q = (‖η[Q]‖ * ‖μ[Q]‖) ^ 2 :=
  intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_isStandard
    (isStandard_exactPairing_of_surjective Q hQ)
    (dagger_mul_comp_mul_eq_norm_sq_smul_id Q hQ)

omit [DaggerFrobeniusObj Q] in
/-- **The intrinsic dimension of a connected Q-system with unit `i` is `‖i‖ ^ 2`.** -/
theorem intrinsicDimension_eq_norm_one_sq_of_surjective [IsQSystem Q]
    (hQ : Function.Surjective fun c : ℂ => c • η[Q]) :
    intrinsicDimension Q = ‖η[Q]‖ ^ 2 :=
  intrinsicDimension_eq_norm_one_sq_of_isStandard (isStandard_exactPairing_of_surjective Q hQ)

end TauCeti.CStarCategory
