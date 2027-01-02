/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.SeparableClosure

/-!
# The Tate module of an abelian variety over a field

The integral Tate module is the inverse limit of the prime-power torsion of the points over the
separable closure, with multiplication by the prime as transition maps. A homomorphism of abelian
varieties acts by postcomposition on each torsion level and gives a continuous linear map on the
inverse limit. This map is injective if the homomorphism has finite kernel on points with values in
a separably closed extension of the ground field
(`AbelianVariety.tateMap_injective_of_finite_ker_mapHom`).

## References

* J. S. Milne, *Abelian Varieties* (2022), Remark 8.4.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The integral `ℓ`-adic Tate module, formed from the `ℓ`-power torsion in the points of `A`
over the separable closure. -/
noncomputable abbrev tateModule (A : AbelianVariety K) (ℓ : ℕ) :=
  TateModule ℓ (A.Points (SeparableClosure K))

variable {A B C : AbelianVariety K}

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The linear map on integral Tate modules induced by a homomorphism of abelian varieties. -/
noncomputable def tateMap (f : A ⟶ B) :
    A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ :=
  TateModule.mapLinearMap (Points.mapHom _ f)

/-- The Tate map acts by the homomorphism on separable-closure points. -/
theorem tateMap_apply (f : A ⟶ B) (x : A.tateModule ℓ) :
    tateMap ℓ f x = TateModule.map (Points.mapHom (SeparableClosure K) f) x :=
  TateModule.mapLinearMap_apply _ x

/-- On the `n`-th torsion level, the Tate map is postcomposition with the homomorphism. -/
@[simp]
theorem coe_proj_tateMap (f : A ⟶ B) (x : A.tateModule ℓ) (n : ℕ) :
    (TateModule.proj n (tateMap ℓ f x) : B.Points (SeparableClosure K)).toMul =
      (TateModule.proj n x : A.Points (SeparableClosure K)).toMul ≫ Hom.toOverHom f := by
  simp only [tateMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    Points.toMul_mapHom]

/-- **A homomorphism whose kernel has finitely many points with values in a separably closed
extension of the ground field has injective Tate map**, for every prime `ℓ`, including the
characteristic. -/
theorem tateMap_injective_of_finite_ker_mapHom (f : A ⟶ B) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Finite (Points.mapHom Ω f).ker] :
    Function.Injective (tateMap ℓ f) := by
  -- the points with values in the separable closure of `K` are among those with values in `Ω`
  let σ : SeparableClosure K →ₐ[K] Ω := IsSepClosed.lift
  have : Finite (Points.mapHom (SeparableClosure K) f).ker :=
    .of_injective _ (Points.kerMap_injective σ σ.toRingHom.injective f)
  simpa only [Function.Injective, tateMap_apply] using
    TateModule.map_injective_of_finite_ker (p := ℓ) (Points.mapHom (SeparableClosure K) f)

/-- The map on Tate modules is continuous for the inverse-limit topology. -/
theorem continuous_tateMap (f : A ⟶ B) :
    Continuous (tateMap ℓ f : A.tateModule ℓ → B.tateModule ℓ) :=
  (TateModule.continuous_map (p := ℓ) (Points.mapHom _ f)).congr
    fun x ↦ (TateModule.mapLinearMap_apply _ x).symm

/-- The identity of an abelian variety induces the identity on its Tate module. -/
@[simp]
theorem tateMap_id :
    tateMap ℓ (𝟙 A) = LinearMap.id := by
  ext x
  simp only [tateMap, TateModule.mapLinearMap_apply, Points.mapHom_id, TateModule.map_id,
    AddMonoidHom.id_apply, LinearMap.id_apply]

/-- The induced maps on Tate modules preserve composition. -/
@[simp]
theorem tateMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    tateMap ℓ (f ≫ g) = (tateMap ℓ g).comp (tateMap ℓ f) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [tateMap, LinearMap.comp_apply, TateModule.mapLinearMap_apply, Points.mapHom_comp]
  exact DFunLike.congr_fun (TateModule.map_comp (p := ℓ) (Points.mapHom _ g) (Points.mapHom _ f)) x

open scoped Hom in
/-- The pointwise product of abelian-variety homomorphisms induces the sum of their Tate maps. -/
@[simp]
theorem tateMap_mul (f g : A ⟶ B) :
    tateMap ℓ (f * g) = tateMap ℓ f + tateMap ℓ g := by
  apply LinearMap.ext
  intro x
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  -- Addition in the point group is multiplication in the group-object Hom.
  apply Additive.toMul.injective
  simp only [LinearMap.add_apply, map_add, AddSubgroup.coe_add]
  rw [coe_proj_tateMap, Hom.toOverHom_mul, MonObj.comp_mul]
  exact congrArg₂ (· * ·) (coe_proj_tateMap ℓ f x n).symm (coe_proj_tateMap ℓ g x n).symm

open scoped Hom in
/-- The zero homomorphism induces the zero map on Tate modules. -/
@[simp]
theorem tateMap_one :
    tateMap ℓ (1 : A ⟶ B) = 0 := by
  apply add_left_cancel (a := tateMap ℓ (1 : A ⟶ B))
  simpa only [one_mul, add_zero] using (tateMap_mul ℓ (1 : A ⟶ B) 1).symm

open scoped Hom in
/-- The Tate maps as an additive homomorphism out of the group of homomorphisms, written
additively. -/
noncomputable def tateMapAddMonoidHom :
    Additive (A ⟶ B) →+ (A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ) :=
  AddMonoidHom.mk' (fun f ↦ tateMap ℓ f.toMul) fun f g ↦ tateMap_mul ℓ f.toMul g.toMul

open scoped Hom in
/-- The bundled additive homomorphism evaluates to the Tate map of the homomorphism. -/
@[simp]
theorem tateMapAddMonoidHom_apply (f : Additive (A ⟶ B)) :
    tateMapAddMonoidHom ℓ f = tateMap ℓ f.toMul := by
  simp only [tateMapAddMonoidHom, AddMonoidHom.mk'_apply]

open scoped Hom in
/-- The inverse homomorphism induces the negated Tate map. -/
@[simp]
theorem tateMap_inv (f : A ⟶ B) :
    tateMap ℓ f⁻¹ = -tateMap ℓ f := by
  simpa only [tateMapAddMonoidHom_apply, toMul_neg, toMul_ofMul] using
    map_neg (tateMapAddMonoidHom (A := A) (B := B) ℓ) (Additive.ofMul f)

open scoped Hom in
/-- The quotient of homomorphisms induces the difference of Tate maps. -/
@[simp]
theorem tateMap_div (f g : A ⟶ B) :
    tateMap ℓ (f / g) = tateMap ℓ f - tateMap ℓ g := by
  simpa only [tateMapAddMonoidHom_apply, toMul_sub, toMul_ofMul] using
    map_sub (tateMapAddMonoidHom (A := A) (B := B) ℓ) (Additive.ofMul f) (Additive.ofMul g)

open scoped Hom in
/-- A natural power of a homomorphism induces the corresponding multiple of its Tate map. -/
@[simp]
theorem tateMap_pow (f : A ⟶ B) (m : ℕ) :
    tateMap ℓ (f ^ m) = m • tateMap ℓ f := by
  simpa only [tateMapAddMonoidHom_apply, toMul_nsmul, toMul_ofMul] using
    map_nsmul (tateMapAddMonoidHom (A := A) (B := B) ℓ) m (Additive.ofMul f)

open scoped Hom in
/-- An integer power of a homomorphism induces the corresponding multiple of its Tate map. -/
@[simp]
theorem tateMap_zpow (f : A ⟶ B) (m : ℤ) :
    tateMap ℓ (f ^ m) = m • tateMap ℓ f := by
  simpa only [tateMapAddMonoidHom_apply, toMul_zsmul, toMul_ofMul] using
    map_zsmul (tateMapAddMonoidHom (A := A) (B := B) ℓ) m (Additive.ofMul f)

/-- Multiplication by `n` on an abelian variety acts on its Tate module as multiplication by `n`. -/
@[simp]
theorem tateMap_mulBy (A : AbelianVariety K) (n : ℤ) :
    tateMap ℓ (mulBy A n) = n • LinearMap.id := by
  rw [mulBy_eq_zpow, tateMap_zpow, tateMap_id]

end TauCeti.AlgebraicGeometry.AbelianVariety
