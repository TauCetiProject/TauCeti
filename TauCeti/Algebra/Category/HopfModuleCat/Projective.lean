/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.HopfAlgebra.Frobenius
public import TauCeti.Algebra.HopfAlgebra.Module.Projective
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.FactorThrough
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.Finiteness.Small

/-!
# Projective modules form a tensor ideal

Let `H` be a Hopf algebra over a field `k`. In the monoidal category `HopfModuleCat k H` of all
left `H`-modules, with the tensor product over `k` on which `H` acts through its coproduct, the
tensor product `P ⊗ M` of a projective module `P` with any module `M` is projective. When the
antipode is bijective, as it is for a finite-dimensional Hopf algebra, `M ⊗ P` is projective as
well. Consequently the morphisms factoring through a projective module form a tensor ideal
(`TauCeti.HopfModuleCat.projectiveIdeal`), so the tensor product descends to the quotient of
`HopfModuleCat k H` by the maps factoring through projectives. For a finite-dimensional Hopf
algebra that quotient is the stable module category, on which the tensor product of modules
induces a monoidal structure.

The module-theoretic input is `TauCeti.BialgebraModule.projective_tensor_left` and
`TauCeti.BialgebraModule.projective_tensor_right`. Categorical projectivity in
`HopfModuleCat k H`, whose category structure is that of `ModuleCat H`, is translated to module
projectivity (`TauCeti.HopfModuleCat.projective_iff_module_projective`) through Mathlib's
comparison in `ModuleCat H`. A projective `H`-module is always a projective object; the converse
asks that `H` be small relative to the universe of `k`, which holds for finite-dimensional `H`.

## Main declarations

* `TauCeti.HopfModuleCat.projective_iff_module_projective`: an object is projective exactly when
  it is a projective `H`-module.
* `TauCeti.HopfModuleCat.projective_of_module_projective`: a projective `H`-module is a projective
  object, registered as an instance.
* `TauCeti.HopfModuleCat.projective_tensorObj_left`,
  `TauCeti.HopfModuleCat.projective_tensorObj_right`: tensoring with a projective module on
  either side gives a projective module.
* `TauCeti.HopfModuleCat.projective_tensorObj_right_of_finiteDimensional`: for a
  finite-dimensional Hopf algebra the antipode is bijective (`TauCeti.antipode_bijective`), so
  `M ⊗ P` is projective with no further hypothesis, registered as an instance.
* `TauCeti.HopfModuleCat.projectiveIdeal`: the tensor ideal of morphisms factoring through a
  projective module, whose members are exactly the morphisms factoring through a projective module
  (`TauCeti.HopfModuleCat.mem_projectiveIdeal_iff`).
* `TauCeti.HopfModuleCat.tensorFiniteProjective`: the bifunctor `(P, M) ↦ P ⊗ M` from finitely
  generated projective modules and finite-dimensional modules to finitely generated projective
  modules.
* `TauCeti.HopfModuleCat.finiteProjectiveToFinite`: for a finite-dimensional algebra, the fully
  faithful inclusion of the finitely generated projective modules into the finite-dimensional ones.

## References

* M. Khovanov, *Hopfological algebra and categorification at a root of unity: the first steps*,
  J. Knot Theory Ramifications 25 (2016), Proposition 2.
* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), Lemma 2.3.
-/

public section

open CategoryTheory MonoidalCategory HopfAlgebra

universe u v

namespace TauCeti.HopfModuleCat

variable {k : Type u} {H : Type v} [Ring H]

-- `HopfModuleCat k H` is `ModuleCat H` with the same category instance, so this is Mathlib's
-- comparison in `ModuleCat H` applied to the underlying object.
/-- A projective `H`-module is a projective object of `HopfModuleCat k H`. -/
instance projective_of_module_projective (M : HopfModuleCat k H) [Module.Projective H M] :
    Projective M :=
  ModuleCat.projective_of_categoryTheory_projective (R := H) M

section Small

variable [Small.{u} H]

-- As above, this is Mathlib's comparison in `ModuleCat H` applied to the underlying object.
/-- An object of `HopfModuleCat k H` is projective exactly when it is a projective `H`-module. -/
theorem projective_iff_module_projective (M : HopfModuleCat k H) :
    Projective M ↔ Module.Projective H M :=
  ⟨fun _ ↦ ModuleCat.projective_of_module_projective (R := H) M,
    fun _ ↦ ModuleCat.projective_of_categoryTheory_projective (R := H) M⟩

variable [Field k] [_root_.HopfAlgebra k H]

/-- The tensor product `P ⊗ M` of a projective module `P` with any module `M` is projective. -/
instance projective_tensorObj_left (P M : HopfModuleCat k H) [Projective P] :
    Projective (P ⊗ M) := by
  have := (projective_iff_module_projective P).1 ‹_›
  rw [tensorObj_def, projective_iff_module_projective]
  infer_instance

/-- For a bijective antipode, the tensor product `M ⊗ P` of any module `M` with a projective
module `P` is projective. -/
theorem projective_tensorObj_right (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (M P : HopfModuleCat k H) [Projective P] : Projective (M ⊗ P) := by
  have := (projective_iff_module_projective P).1 ‹_›
  rw [tensorObj_def, projective_iff_module_projective]
  exact BialgebraModule.projective_tensor_right k H M P hS

/-- For a bijective antipode, the morphisms factoring through a projective module form a tensor
ideal of the category of all modules. -/
noncomputable def projectiveIdeal (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    MonoidalIdeal (HopfModuleCat k H) :=
  (isProjective (HopfModuleCat k H)).factorMonoidalIdeal
    (fun W Z (_ : Projective Z) ↦ projective_tensorObj_right hS W Z)
    (fun W Z (_ : Projective Z) ↦ projective_tensorObj_left Z W)

/-- The underlying morphism ideal of `projectiveIdeal` is generated by the morphisms factoring
through a projective module. -/
@[simp]
theorem projectiveIdeal_toMorphismIdeal (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    (projectiveIdeal hS).toMorphismIdeal = (isProjective (HopfModuleCat k H)).factorIdeal :=
  ObjectProperty.factorMonoidalIdeal_toMorphismIdeal _ _ _

/-- A morphism lies in `projectiveIdeal` exactly when it factors through a projective module. -/
theorem mem_projectiveIdeal_iff (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    {X Y : HopfModuleCat k H} (f : X ⟶ Y) :
    f ∈ (projectiveIdeal hS).toMorphismIdeal.hom X Y ↔ (isProjective _).FactorsThrough f := by
  simp

end Small

variable [Field k] [_root_.HopfAlgebra k H]

/-- Over a finite-dimensional Hopf algebra, the tensor product `M ⊗ P` of any module `M` with a
projective module `P` is projective: the antipode is bijective by `TauCeti.antipode_bijective`. -/
instance projective_tensorObj_right_of_finiteDimensional [FiniteDimensional k H]
    (M P : HopfModuleCat k H) [Projective P] : Projective (M ⊗ P) := by
  have := Module.Finite.small k H
  exact projective_tensorObj_right (antipode_bijective k H) M P

section FiniteProjective

variable (k : Type u) [Field k] (H : Type u) [Ring H] [_root_.HopfAlgebra k H]

variable {k H} in
/-- The tensor product `P ⊗ M` of a finitely generated projective module `P` and a
finite-dimensional module `M` over a Hopf algebra is finitely generated and projective. -/
theorem finiteProjectiveModules_tensorObj {P M : HopfModuleCat k H}
    (hP : finiteProjectiveModules H P) (hM : isFinite k H M) :
    finiteProjectiveModules H (P ⊗ M : HopfModuleCat k H) := by
  have hP' : Module.Finite H P ∧ Module.Projective H P := finiteProjectiveModules_iff.mp hP
  have := hP'.1
  have := hP'.2
  have : Module.Finite k M := hM
  rw [tensorObj_def]
  exact finiteProjectiveModules_iff.mpr
    ⟨BialgebraModule.finite_tensor_left, BialgebraModule.projective_tensor_left⟩

/-- The bifunctor `(P, M) ↦ P ⊗ M` for a finitely generated projective module `P` and a
finite-dimensional module `M` over a Hopf algebra, with values in the finitely generated projective
modules. It is the tensor product of `HopfModuleCat k H`. -/
noncomputable def tensorFiniteProjective : (finiteProjectiveModules H).FullSubcategory ⥤
    FiniteHopfModuleCat k H ⥤ (finiteProjectiveModules H).FullSubcategory :=
  Functor.curryObj <| (finiteProjectiveModules H).lift
    ((finiteProjectiveModules H).ι.prod (FiniteHopfModuleCat.toHopfModuleCat k H) ⋙
      tensor (HopfModuleCat k H))
    fun X ↦ finiteProjectiveModules_tensorObj X.1.property X.2.property

/-- The module underlying a value of `tensorFiniteProjective` is the tensor product in
`HopfModuleCat k H`. -/
@[simp]
theorem tensorFiniteProjective_obj_obj_obj (P : (finiteProjectiveModules H).FullSubcategory)
    (M : FiniteHopfModuleCat k H) :
    (((tensorFiniteProjective k H).obj P).obj M).obj =
      MonoidalCategoryStruct.tensorObj (C := HopfModuleCat k H) P.obj M.obj := (rfl)

/-- `tensorFiniteProjective` acts on maps in the second variable by left whiskering. -/
@[simp]
theorem tensorFiniteProjective_obj_map_hom (P : (finiteProjectiveModules H).FullSubcategory)
    {M N : FiniteHopfModuleCat k H} (g : M ⟶ N) :
    (((tensorFiniteProjective k H).obj P).map g).hom =
      eqToHom (tensorFiniteProjective_obj_obj_obj k H P M) ≫
        MonoidalCategoryStruct.whiskerLeft (C := HopfModuleCat k H) P.obj g.hom ≫
          eqToHom (tensorFiniteProjective_obj_obj_obj k H P N).symm := (rfl)

/-- `tensorFiniteProjective` acts on maps in the first variable by right whiskering. -/
@[simp]
theorem tensorFiniteProjective_map_app_hom {P Q : (finiteProjectiveModules H).FullSubcategory}
    (f : P ⟶ Q) (M : FiniteHopfModuleCat k H) :
    (((tensorFiniteProjective k H).map f).app M).hom =
      eqToHom (tensorFiniteProjective_obj_obj_obj k H P M) ≫
        MonoidalCategoryStruct.whiskerRight (C := HopfModuleCat k H) f.hom M.obj ≫
          eqToHom (tensorFiniteProjective_obj_obj_obj k H Q M).symm := (rfl)

instance (P : (finiteProjectiveModules H).FullSubcategory) :
    ((tensorFiniteProjective k H).obj P).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (MonoidalPreadditive.whiskerLeft_add (C := HopfModuleCat k H) f.hom g.hom)

instance (M : FiniteHopfModuleCat k H) : ((tensorFiniteProjective k H).flip.obj M).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (MonoidalPreadditive.add_whiskerRight (C := HopfModuleCat k H) f.hom g.hom)

end FiniteProjective

section FiniteProjectiveToFinite

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Algebra k H] [FiniteDimensional k H]

/-- Finitely generated projective modules over a finite-dimensional algebra are
finite-dimensional. -/
theorem finiteProjectiveModules_le_isFinite : finiteProjectiveModules H ≤ isFinite k H := by
  intro P hP
  let : Module k P := Module.compHom P (algebraMap k H)
  have : IsScalarTower k H P := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite H P := (finiteProjectiveModules_iff.mp hP).1
  exact Module.Finite.trans (R := k) H P

/-- The inclusion of the finitely generated projective modules over a finite-dimensional algebra
into the finite-dimensional modules. -/
noncomputable def finiteProjectiveToFinite :
    (finiteProjectiveModules H).FullSubcategory ⥤ FiniteHopfModuleCat k H :=
  ObjectProperty.ιOfLE (finiteProjectiveModules_le_isFinite k H)

/-- The inclusion keeps the underlying module. -/
@[simp]
theorem finiteProjectiveToFinite_obj_obj (P : (finiteProjectiveModules H).FullSubcategory) :
    ((finiteProjectiveToFinite k H).obj P).obj = P.obj := (rfl)

/-- The inclusion keeps the underlying linear maps. -/
@[simp]
theorem finiteProjectiveToFinite_map_hom {P Q : (finiteProjectiveModules H).FullSubcategory}
    (f : P ⟶ Q) :
    ((finiteProjectiveToFinite k H).map f).hom =
      eqToHom (finiteProjectiveToFinite_obj_obj k H P) ≫ f.hom ≫
        eqToHom (finiteProjectiveToFinite_obj_obj k H Q).symm := (rfl)

instance : (finiteProjectiveToFinite k H).Additive where

instance : (finiteProjectiveToFinite k H).Full :=
  ObjectProperty.full_ιOfLE (finiteProjectiveModules_le_isFinite k H)

instance : (finiteProjectiveToFinite k H).Faithful :=
  ObjectProperty.faithful_ιOfLE (finiteProjectiveModules_le_isFinite k H)

end FiniteProjectiveToFinite

end TauCeti.HopfModuleCat
