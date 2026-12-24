/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Hom
public import TauCeti.CategoryTheory.Monoidal.Mon.Rescale
import Mathlib.Tactic.Ring

/-!
# Rescaling Q-systems

Rescale the unit of a monoid object `Q` by an invertible scalar `c` and its multiplication by `c⁻¹`.
This preserves the Frobenius equations. It multiplies `m m†` by `c⁻¹ (c⁻¹)*` and `i†i` by `c c*`,
and does not change the pairing `i†m` when `c` is self-adjoint.

So a dagger Frobenius object with `m m† = c* c`, rescaled by `c`, is a Q-system. For `c = √d` with
`d > 0` this takes the convention with isometric unit, `i†i = 1` and `m m† = d`, to the separable
one, `i†i = d` and `m m† = 1`; rescaling by `c⁻¹` goes back. These square roots are taken in
`TauCeti.Analysis.CStarAlgebra.Category.QSystem`.

## Main declarations

* `TauCeti.DaggerFrobeniusObj.rescale`: the Frobenius equations are preserved.
* `TauCeti.DaggerFrobeniusObj.isQSystem_rescale`: from `m m† = c* c` to a Q-system.
* `TauCeti.rescale_inv_one_comp_dagger_eq_id`: from `i†i = c* c` to an isometric unit.
* `TauCeti.dagger_rescale_mul_comp_rescale_mul`, `TauCeti.rescale_one_comp_dagger_rescale_one`,
  `TauCeti.rescale_mul_comp_dagger_rescale_one`: the effect on `m m†`, `i†i` and `i†m`.
* `TauCeti.IsQSystemHom.rescale`: the rescaled morphisms `(d * c⁻¹) • f`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [Preadditive C]
  {R : Type*} [CommSemiring R] [StarRing R] [Linear R C] [DaggerLinear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

section

variable {Q : C} [h : MonObj Q] (c : Rˣ)

/-- Rescaling by `c` multiplies `m m†` by `(c⁻¹)* c⁻¹`. -/
theorem dagger_rescale_mul_comp_rescale_mul :
    dagger (h.rescale c).mul ≫ (h.rescale c).mul =
      (star (↑c⁻¹ : R) * ↑c⁻¹) • (dagger μ[Q] ≫ μ[Q]) := by
  simp [smul_smul, mul_comm]

/-- Rescaling by `c` multiplies `i†i` by `c c*`. -/
theorem rescale_one_comp_dagger_rescale_one :
    (h.rescale c).one ≫ dagger (h.rescale c).one =
      ((c : R) * star (c : R)) • (η[Q] ≫ dagger η[Q]) := by
  simp [smul_smul, mul_comm]

/-- Rescaling by a self-adjoint scalar does not change the pairing `i†m`. -/
theorem rescale_mul_comp_dagger_rescale_one (hc : star (c : R) = c) :
    (h.rescale c).mul ≫ dagger (h.rescale c).one = μ[Q] ≫ dagger η[Q] := by
  simp [smul_smul, hc]

variable (Q)

/-- Rescaling preserves the Frobenius equations. -/
theorem DaggerFrobeniusObj.rescale [DaggerFrobeniusObj Q] :
    @DaggerFrobeniusObj _ _ _ _ Q (h.rescale c) := by
  refine @DaggerFrobeniusObj.mk _ _ _ _ Q (h.rescale c) ?_
  simp [smul_smul, mul_comm, DaggerFrobeniusObj.mul_comp_dagger_mul Q]

/-- If `m m† = c* c`, then rescaling by `c` gives `m m† = 1`. -/
theorem dagger_rescale_mul_comp_rescale_mul_eq_id
    (hc : dagger μ[Q] ≫ μ[Q] = (star (c : R) * c) • 𝟙 Q) :
    dagger (h.rescale c).mul ≫ (h.rescale c).mul = 𝟙 Q := by
  rw [dagger_rescale_mul_comp_rescale_mul, hc, smul_smul, mul_mul_mul_comm, ← star_mul']
  simp

/-- A dagger Frobenius object with `m m† = c* c`, rescaled by `c`, is a Q-system. -/
theorem DaggerFrobeniusObj.isQSystem_rescale [DaggerFrobeniusObj Q]
    (hc : dagger μ[Q] ≫ μ[Q] = (star (c : R) * c) • 𝟙 Q) :
    @IsQSystem _ _ _ _ Q (h.rescale c) :=
  @IsQSystem.mk _ _ _ _ Q (h.rescale c) (DaggerFrobeniusObj.rescale Q c)
    (dagger_rescale_mul_comp_rescale_mul_eq_id Q c hc)

/-- A Q-system rescaled by `c⁻¹` has `m m† = c* c`. -/
theorem IsQSystem.dagger_rescale_inv_mul_comp_rescale_inv_mul [IsQSystem Q] :
    dagger (h.rescale c⁻¹).mul ≫ (h.rescale c⁻¹).mul = (star (c : R) * c) • 𝟙 Q := by
  rw [dagger_rescale_mul_comp_rescale_mul, IsQSystem.dagger_mul_comp_mul, inv_inv]

/-- If `i†i = c* c`, then rescaling by `c⁻¹` makes the unit an isometry, `i†i = 1`. -/
theorem rescale_inv_one_comp_dagger_eq_id
    (hc : η[Q] ≫ dagger η[Q] = (star (c : R) * c) • 𝟙 (𝟙_ C)) :
    (h.rescale c⁻¹).one ≫ dagger (h.rescale c⁻¹).one = 𝟙 (𝟙_ C) := by
  have hc' : star (↑c⁻¹ : R) * star (c : R) = 1 := by rw [← star_mul']; simp
  rw [rescale_one_comp_dagger_rescale_one, hc, smul_smul, mul_assoc, ← mul_assoc (star _), hc']
  simp

end

/-! ### Rescaling morphisms -/

/-- A morphism of Q-systems, multiplied by `d * c⁻¹`, is a morphism of Q-systems from the source
rescaled by `c` to the target rescaled by `d`. -/
theorem IsQSystemHom.rescale {P Q : C} [hP : MonObj P] [hQ : MonObj Q] (f : P ⟶ Q)
    [IsQSystemHom f] (c d : Rˣ) :
    @IsQSystemHom _ _ _ _ P Q (hP.rescale c) (hQ.rescale d) ((↑(d * c⁻¹) : R) • f) := by
  refine @IsQSystemHom.mk _ _ _ _ P Q (hP.rescale c) (hQ.rescale d) _ (IsMonHom.rescale f c d) ?_
  have hd : (d : R) * ↑d⁻¹ = 1 := by simp
  have hc : star (c : R) * star (↑c⁻¹ : R) = 1 := by rw [← star_mul']; simp
  simp only [MonObj.rescale_one, MonObj.rescale_mul, dagger_smul, Units.val_mul, star_mul',
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul, IsQSystemHom.whiskerRight_comp_pairing f]
  congr 1
  calc
    _ = ((d : R) * ↑d⁻¹) * (star (d : R) * ↑c⁻¹) := by ring
    _ = (star (c : R) * star (↑c⁻¹ : R)) * (star (d : R) * ↑c⁻¹) := by rw [hd, hc]
    _ = _ := by ring

end TauCeti
