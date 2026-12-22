/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal
public import TauCeti.CategoryTheory.Dagger.QSystem.Rescale
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Q-systems in C*-tensor categories

In a C*-tensor category the Frobenius equations of a Q-system are a consequence of the other axioms:
a monoid object `Q` with multiplication `m` is a Q-system exactly when `m m† = 1`.

Consequently a monoid object with `m m† = d` for some `d > 0` becomes a Q-system after rescaling by
`√d`, without assuming the Frobenius equations. In the other direction, if the endomorphisms of the
tensor unit are scalars, then a nonzero Q-system with unit `i` has `i†i = d` for the scalar
`d = ‖i‖ ^ 2 ≥ 1`, so that `TauCeti.rescale_sqrt_inv_one_comp_dagger` and
`TauCeti.IsQSystem.dagger_rescale_sqrt_inv_mul_comp` rescale it to have isometric unit and
`m m† = d`.

## Main declarations

* `TauCeti.IsQSystem.rescale_sqrt`, `TauCeti.rescale_sqrt_one_comp_dagger`: from the unit-isometric
  convention `i†i = 1`, `m m† = d` to the separable one `i†i = d`, `m m† = 1`.
* `TauCeti.IsQSystem.dagger_rescale_sqrt_inv_mul_comp`, `TauCeti.rescale_sqrt_inv_one_comp_dagger`:
  from the separable to the unit-isometric convention.
* `TauCeti.CStarCategory.isQSystem_iff`: the Frobenius equations follow from `m m† = 1`.
* `TauCeti.CStarCategory.isQSystem_rescale_sqrt`: they also follow from `m m† = d`, after rescaling.
* `TauCeti.CStarCategory.one_comp_dagger_one`, `TauCeti.CStarCategory.one_le_norm_one`: over a
  scalar unit `i†i` is the scalar `‖i‖ ^ 2`, and `1 ≤ ‖i‖` for a nonzero Q-system.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.7.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

universe v u

namespace TauCeti

/-! ### The separable and the unit-isometric conventions -/

section Sqrt

/-- The square root of a positive real number, as an invertible complex number. -/
noncomputable def sqrtUnit (d : ℝ) (hd : 0 < d) : ℂˣ :=
  Units.mk0 ((√d : ℝ) : ℂ) (by exact_mod_cast (Real.sqrt_pos.2 hd).ne')

/-- The value of `TauCeti.sqrtUnit`. -/
@[simp] theorem val_sqrtUnit (d : ℝ) (hd : 0 < d) : (sqrtUnit d hd : ℂ) = (√d : ℝ) := (rfl)

/-- The invertible scalar `√d` is self-adjoint with square `d`. -/
theorem star_sqrtUnit_mul_self {d : ℝ} (hd : 0 < d) :
    star (sqrtUnit d hd : ℂ) * sqrtUnit d hd = d := by
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [Preadditive C]
  [Linear ℂ C] [DaggerLinear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (Q : C) [h : MonObj Q] {d : ℝ} (hd : 0 < d)

/-- From the unit-isometric to the separable convention: a dagger Frobenius object with `m m† = d`,
rescaled by `√d`, is a Q-system. -/
theorem IsQSystem.rescale_sqrt [DaggerFrobeniusObj Q]
    (hm : dagger μ[Q] ≫ μ[Q] = (d : ℂ) • 𝟙 Q) :
    @IsQSystem _ _ _ _ Q (h.rescale (sqrtUnit d hd)) :=
  IsQSystem.rescale Q _ (by rw [hm, star_sqrtUnit_mul_self])

/-- From the unit-isometric to the separable convention: if `i†i = 1`, then after rescaling by `√d`
one has `i†i = d`. -/
theorem rescale_sqrt_one_comp_dagger (hi : η[Q] ≫ dagger η[Q] = 𝟙 (𝟙_ C)) :
    (h.rescale (sqrtUnit d hd)).one ≫ dagger (h.rescale (sqrtUnit d hd)).one =
      (d : ℂ) • 𝟙 (𝟙_ C) := by
  rw [rescale_one_comp_dagger_rescale_one, hi, mul_comm, star_sqrtUnit_mul_self]

/-- From the separable to the unit-isometric convention: a Q-system rescaled by `(√d)⁻¹` has
`m m† = d`. -/
theorem IsQSystem.dagger_rescale_sqrt_inv_mul_comp [IsQSystem Q] :
    dagger (h.rescale (sqrtUnit d hd)⁻¹).mul ≫ (h.rescale (sqrtUnit d hd)⁻¹).mul =
      (d : ℂ) • 𝟙 Q := by
  rw [IsQSystem.dagger_rescale_inv_mul_comp_rescale_inv_mul, star_sqrtUnit_mul_self]

/-- From the separable to the unit-isometric convention: if `i†i = d`, then after rescaling by
`(√d)⁻¹` the unit is an isometry. -/
theorem rescale_sqrt_inv_one_comp_dagger (hi : η[Q] ≫ dagger η[Q] = (d : ℂ) • 𝟙 (𝟙_ C)) :
    (h.rescale (sqrtUnit d hd)⁻¹).one ≫ dagger (h.rescale (sqrtUnit d hd)⁻¹).one = 𝟙 (𝟙_ C) :=
  rescale_inv_one_comp_dagger_eq_id Q _ (by rw [hi, star_sqrtUnit_mul_self])

end Sqrt

namespace CStarCategory

/-! ### Q-systems in C*-tensor categories -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section

variable [DaggerMonoidalCategory C] (Q : C) [h : MonObj Q]

omit [MonoidalLinear ℂ C] in
/-- In a C*-tensor category, a monoid object is a Q-system exactly when its multiplication `m`
satisfies `m m† = 1`: the Frobenius equations follow. -/
theorem isQSystem_iff : IsQSystem Q ↔ dagger μ[Q] ≫ μ[Q] = 𝟙 Q :=
  ⟨fun _ => IsQSystem.dagger_mul_comp_mul Q,
    IsQSystem.of_dagger_mul_comp_mul Q fun _ => dagger_comp_self_eq_zero.1⟩

/-- From the unit-isometric to the separable convention: a monoid object of a C*-tensor category
with `m m† = d` for some `d > 0`, rescaled by `√d`, is a Q-system. The Frobenius equations are not
assumed. -/
theorem isQSystem_rescale_sqrt {d : ℝ} (hd : 0 < d)
    (hm : dagger μ[Q] ≫ μ[Q] = (d : ℂ) • 𝟙 Q) :
    @IsQSystem _ _ _ _ Q (h.rescale (sqrtUnit d hd)) :=
  @IsQSystem.of_dagger_mul_comp_mul _ _ _ _ Q (h.rescale (sqrtUnit d hd)) _ _ _ _
    (fun _ => dagger_comp_self_eq_zero.1)
    (dagger_rescale_mul_comp_rescale_mul_eq_id Q _ (by rw [hm, star_sqrtUnit_mul_self]))

/-- The unit of a nonzero Q-system has norm at least `1`. -/
theorem one_le_norm_one [IsQSystem Q] (hQ : ¬IsZero Q) : 1 ≤ ‖η[Q]‖ := by
  have hm : ‖μ[Q]‖ ≤ 1 := by
    have h1 := norm_dagger_comp_self μ[Q]
    rw [IsQSystem.dagger_mul_comp_mul, norm_id hQ] at h1
    nlinarith [norm_nonneg μ[Q]]
  calc
    1 = ‖(λ_ Q).inv ≫ η[Q] ▷ Q ≫ μ[Q]‖ := by rw [MonObj.one_mul, Iso.inv_hom_id, norm_id hQ]
    _ = ‖η[Q] ▷ Q ≫ μ[Q]‖ := (isUnitary_leftUnitor_inv Q).norm_comp_left _
    _ ≤ ‖η[Q] ▷ Q‖ * ‖μ[Q]‖ := norm_comp_le _ _
    _ ≤ ‖η[Q]‖ * 1 :=
      mul_le_mul (norm_whiskerRight_le _ Q) hm (norm_nonneg _) (norm_nonneg _)
    _ = ‖η[Q]‖ := mul_one _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- If the endomorphisms of the tensor unit are scalars, then `i†i` is the scalar `‖i‖ ^ 2`. By
`TauCeti.CStarCategory.one_le_norm_one` it is at least `1` for a nonzero Q-system, which can then be
rescaled to have isometric unit. -/
theorem one_comp_dagger_one (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    η[Q] ≫ dagger η[Q] = ((‖η[Q]‖ ^ 2 : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
  simpa using self_comp_dagger_eq_norm_sq_smul_id η[Q] hC

end

end CStarCategory

end TauCeti
