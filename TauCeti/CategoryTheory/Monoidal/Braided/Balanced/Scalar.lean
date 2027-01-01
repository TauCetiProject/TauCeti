/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Linear.Automorphism
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic

/-!
# The scalar of the twist

Let `C` be a balanced `R`-linear category. On an object `X` whose endomorphisms are exactly the
scalars, for example a member of a split simple family, the twist is multiplication by a unit `θ_X`
of `R`. The balancing axiom `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ≫ β_{X,Y} ≫ β_{Y,X}` and the naturality of the
twist then determine the double braiding on the morphisms from `X ⊗ Y` to a third such object `Z`:
it acts on them as multiplication by `θ_Z θ_X⁻¹ θ_Y⁻¹`.

## Main definitions

* `TauCeti.BalancedCategory.twistScalar`: the unit `θ_X`.

## Main results

* `TauCeti.BalancedCategory.twistScalar_eq_iff`: the defining property of `θ_X`.
* `TauCeti.BalancedCategory.twist_zpow_hom_eq_twistScalar_zpow_smul`: the integer powers of the
  twist of `X` are multiplication by the powers of `θ_X`.
* `TauCeti.BalancedCategory.twistScalar_congr`: isomorphic objects have the same scalar.
* `TauCeti.BalancedCategory.twistScalar_unit`: the scalar of the tensor unit is `1`.
* `TauCeti.BalancedCategory.braiding_braiding_comp_eq_smul`: the double braiding on `X ⊗ Y ⟶ Z`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.10.1,
  p. 216, for twists.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, eq. (216), for the double braiding in terms of the twists.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti.BalancedCategory

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [BraidedCategory C] [BalancedCategory C] {X Y Z : C}
  (hX : Function.Bijective (algebraMap R (End X))) (hY : Function.Bijective (algebraMap R (End Y)))
  (hZ : Function.Bijective (algebraMap R (End Z)))

/-- The scalar of the twist on an object `X` whose endomorphisms are exactly the scalars: the unit
`θ_X` of `R` such that the twist of `X` is multiplication by `θ_X`. -/
def twistScalar : Rˣ :=
  (Aut.unitsEquivAut hX).symm (.of (twist.app X))

/-- The twist of `X` is multiplication by its scalar. -/
theorem twist_hom_app_eq_twistScalar_smul :
    twist.hom.app X = (twistScalar hX : R) • 𝟙 X := by
  simp [twistScalar]

/-- The inverse twist of `X` is multiplication by the inverse of the scalar of the twist. -/
theorem twist_inv_app_eq_twistScalar_inv_smul :
    twist.inv.app X = (((twistScalar hX)⁻¹ : Rˣ) : R) • 𝟙 X := by
  simp [twistScalar]

/-- For every integer `n`, the `n`-th power of the twist of `X` is multiplication by the `n`-th
power of its scalar. -/
theorem twist_zpow_hom_eq_twistScalar_zpow_smul (n : ℤ) :
    ((Aut.of (twist.app X) : Aut X) ^ n).asIso.hom = ((twistScalar hX ^ n : Rˣ) : R) • 𝟙 X := by
  -- `twist.app X` is an automorphism of `(𝟭 C).obj X`, which is `X` by definition.
  rw [← Aut.unitsEquivAut_apply_asIso_hom hX, map_zpow, twistScalar, MulEquiv.apply_symm_apply]

/-- The scalar of the twist is the only unit by which the twist multiplies. -/
theorem twistScalar_eq_iff {u : Rˣ} :
    twistScalar hX = u ↔ twist.hom.app X = (u : R) • 𝟙 X := by
  rw [twist_hom_app_eq_twistScalar_smul hX, ← End.algebraMap_asHom, ← End.algebraMap_asHom]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Units.ext (hX.injective (End.ext h))⟩

include hX in
/-- Isomorphic objects have the same scalar of the twist. -/
theorem twistScalar_congr (e : X ≅ Y) : twistScalar hX = twistScalar hY := by
  rw [twistScalar_eq_iff, ← cancel_mono e.hom, twist_hom_app_comp,
    twist_hom_app_eq_twistScalar_smul hY]
  simp

/-- The scalar of the twist on the tensor unit is `1`. -/
@[simp]
theorem twistScalar_unit (h : Function.Bijective (algebraMap R (End (𝟙_ C)))) :
    twistScalar h = 1 := by
  simp [twistScalar_eq_iff]

/-- **The double braiding in terms of the twists.** On morphisms `X ⊗ Y ⟶ Z`, where the
endomorphisms of `X`, `Y` and `Z` are exactly the scalars, the double braiding acts as
multiplication by `θ_Z θ_X⁻¹ θ_Y⁻¹`. -/
theorem braiding_braiding_comp_eq_smul [MonoidalPreadditive C] [MonoidalLinear R C]
    (g : X ⊗ Y ⟶ Z) : (β_ X Y).hom ≫ (β_ Y X).hom ≫ g =
      ((twistScalar hZ * (twistScalar hX)⁻¹ * (twistScalar hY)⁻¹ : Rˣ) : R) • g := by
  have h : ((twistScalar hX * twistScalar hY : Rˣ) : R) • ((β_ X Y).hom ≫ (β_ Y X).hom ≫ g) =
      (twistScalar hZ : R) • g := by
    have h' := twist_hom_app_comp g
    rw [twist_tensor, twist_hom_app_eq_twistScalar_smul hX, twist_hom_app_eq_twistScalar_smul hY,
      twist_hom_app_eq_twistScalar_smul hZ] at h'
    simpa [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      smul_smul, mul_comm] using h'
  rw [mul_assoc, ← mul_inv, mul_comm, Units.val_mul, mul_smul, ← h, smul_smul, Units.inv_mul,
    one_smul]

end TauCeti.BalancedCategory

end
