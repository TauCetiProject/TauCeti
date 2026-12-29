/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.TensorPow
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The action of the Temperley–Lieb algebras on tensor powers

Let `F` be a strong monoidal functor from the Temperley–Lieb category `TauCeti.TLCat R δ` to a
monoidal category, and let `e` be an isomorphism from its value on `of 1` to an object `V`. Then
`F.obj (of n)` is isomorphic to the `n`-th tensor power of `V`. If the target is `R`-linear and `F`
is additive and `R`-linear, then transporting the action of `F` on endomorphisms along this
isomorphism gives an algebra homomorphism from the diagram algebra `TauCeti.TLAlg R δ n` to the
endomorphisms of the `n`-th tensor power of `V`.

## Main definitions

* `TauCeti.TLCat.objIsoTensorPow`: the isomorphism from `F.obj (of n)` to the tensor power.
* `TauCeti.TLCat.tensorPowAlgHom`: the action of the diagram algebra on the tensor power.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {C : Type*} [Category* C] [MonoidalCategory C]

section Iso

variable (F : TLCat R δ ⥤ C) [F.Monoidal] {V : C} (e : F.obj (of 1) ≅ V)

/-- A strong monoidal functor whose value on `of 1` is identified with `V` sends `of n` to the
`n`-th tensor power of `V`. -/
noncomputable def objIsoTensorPow (n : ℕ) : F.obj (of n) ≅ tensorPow V n :=
  mapObjIso F n ≪≫ tensorPowMapIso e n

theorem objIsoTensorPow_hom (n : ℕ) :
    (objIsoTensorPow F e n).hom = (mapObjIso F n).hom ≫ tensorPowMap e.hom n := by
  rw [objIsoTensorPow, Iso.trans_hom, tensorPowMapIso_hom]

theorem objIsoTensorPow_inv (n : ℕ) :
    (objIsoTensorPow F e n).inv = tensorPowMap e.inv n ≫ (mapObjIso F n).inv := by
  rw [objIsoTensorPow, Iso.trans_inv, tensorPowMapIso_inv]

variable {F e} in
/-- A monoidal natural transformation compatible with the identifications of the values on `of 1`
with `V` is compatible with the identifications of the values on `of n` with the tensor powers of
`V`. -/
@[reassoc]
theorem app_comp_objIsoTensorPow_hom {G : TLCat R δ ⥤ C} [G.Monoidal] {e' : G.obj (of 1) ≅ V}
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (h : τ.app (of 1) ≫ e'.hom = e.hom) (n : ℕ) :
    τ.app (of n) ≫ (objIsoTensorPow G e' n).hom = (objIsoTensorPow F e n).hom := by
  rw [objIsoTensorPow_hom, objIsoTensorPow_hom, mapObjIso_hom, mapObjIso_hom, Category.assoc,
    Category.assoc, ← τ.naturality_assoc, NatTrans.app_tensorPow_comp_mapTensorPowIso_hom_assoc,
    ← tensorPowMap_comp, h]

end Iso

section Linear

variable [Preadditive C] [CategoryTheory.Linear R C] (F : TLCat R δ ⥤ C) [F.Monoidal] [F.Additive]
  [F.Linear R] {V : C} (e : F.obj (of 1) ≅ V)

/-- **The action of the diagram algebra on the `n`-th tensor power** of `V`, given by an additive
`R`-linear strong monoidal functor whose value on `of 1` is identified with `V`. -/
noncomputable def tensorPowAlgHom (n : ℕ) : TLAlg R δ n →ₐ[R] End (tensorPow V n) :=
  AlgHom.ofLinearMap
    { toFun x := .of ((objIsoTensorPow F e n).inv ≫ F.map x.asHom ≫ (objIsoTensorPow F e n).hom)
      map_add' x y := End.ext (by simp)
      map_smul' r x := End.ext (by simp) }
    (End.ext (by simp)) fun x y => End.ext (by simp [End.mul_asHom])

@[simp]
theorem tensorPowAlgHom_asHom (n : ℕ) (x : TLAlg R δ n) :
    (tensorPowAlgHom F e n x).asHom =
      (objIsoTensorPow F e n).inv ≫ F.map x.asHom ≫ (objIsoTensorPow F e n).hom := (rfl)

/-- The action of the diagram algebra on the tensor power is faithful if the functor is. -/
theorem tensorPowAlgHom_injective [F.Faithful] (n : ℕ) :
    Function.Injective (tensorPowAlgHom F e n) := fun x y h => End.ext <| F.map_injective <| by
  simpa using congrArg End.asHom h

end Linear

end TauCeti.TLCat
