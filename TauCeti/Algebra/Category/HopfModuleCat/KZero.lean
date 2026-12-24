/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.HopfAlgebra.Module.Projective

/-!
# The action of `G₀` on `K₀` of the projective modules of a Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`, for example the group algebra
`k[G]` of a finite group. If `P` is a finitely generated projective `H`-module and `M` is a finitely
generated `H`-module, then `P ⊗ M`, the tensor product over `k` on which `H` acts through its
coproduct, is again finitely generated and projective
(`TauCeti.BialgebraModule.projective_tensor_left`). For `H = k[G]` the action is the diagonal one,
`g • (p ⊗ m) = g p ⊗ g m`.

The tensor product is exact in both variables, so `([P], [M]) ↦ [P ⊗ M]` is a biadditive map
`K₀(proj H) × G₀(mod H) → K₀(proj H)`, through which the classes of all finitely generated modules
act on the classes of the projective ones. The class of the trivial module acts as the identity.

## Main declarations

* `TauCeti.HopfModuleCat.tensorFiniteProjective`: the bifunctor `(P, M) ↦ P ⊗ M` from finitely
  generated projective modules and finitely generated modules to finitely generated projective
  modules.
* `TauCeti.HopfModuleCat.tensorProjectiveK0`: the biadditive map it induces on Grothendieck groups.
* `TauCeti.HopfModuleCat.tensorProjectiveK0_trivial`: the class of the trivial module acts as the
  identity.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  Chapter 14, for the Grothendieck groups `R_k(G)` and `P_k(G)` of all finitely generated and of the
  projective `k[G]`-modules.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.HopfModuleCat

variable (k : Type u) [Field k] (H : Type u) [Ring H] [_root_.HopfAlgebra k H]
  [FiniteDimensional k H]

variable {k H} in
/-- The tensor product `P ⊗ M` of a finitely generated projective module `P` and a finitely
generated module `M` over a finite-dimensional Hopf algebra is finitely generated and projective. -/
theorem finiteProjectiveModules_tensorObj {P M : HopfModuleCat k H}
    (hP : finiteProjectiveModules H P) (hM : ModuleCat.isFG H M) :
    finiteProjectiveModules H (P ⊗ M : HopfModuleCat k H) := by
  have hP' : Module.Finite H P ∧ Module.Projective H P := finiteProjectiveModules_iff.mp hP
  have := hP'.1
  have := hP'.2
  have : Module.Finite H M := (ModuleCat.isFG_iff _).mp hM
  have : Module.Finite k P := .trans H P
  have : Module.Finite k M := .trans H M
  rw [tensorObj_def]
  exact finiteProjectiveModules_iff.mpr
    ⟨Module.Finite.of_restrictScalars_finite k H (BialgebraModule.Tensor k H P M),
      BialgebraModule.projective_tensor_left⟩

/-- The bifunctor `(P, M) ↦ P ⊗ M` for a finitely generated projective module `P` and a finitely
generated module `M` over a finite-dimensional Hopf algebra, with values in the finitely generated
projective modules. It is the tensor product of `HopfModuleCat k H`. -/
@[expose]
def tensorFiniteProjective : (finiteProjectiveModules H).FullSubcategory ⥤
    FGModuleCat.{u} H ⥤ (finiteProjectiveModules H).FullSubcategory where
  obj P := (finiteProjectiveModules H).lift
    ((ModuleCat.isFG H).ι ⋙ tensorLeft (C := HopfModuleCat k H) P.obj)
    fun M ↦ finiteProjectiveModules_tensorObj P.property M.property
  map {P Q} f :=
    { app M := ObjectProperty.homMk
        (MonoidalCategoryStruct.whiskerRight (C := HopfModuleCat k H) (X₁ := P.obj) (X₂ := Q.obj)
          f.hom M.obj)
      naturality _ _ g := ObjectProperty.hom_ext _
        (whisker_exchange (C := HopfModuleCat k H) f.hom g.hom) }
  map_id P := NatTrans.ext <| funext fun M ↦ ObjectProperty.hom_ext _
    (id_whiskerRight (C := HopfModuleCat k H) P.obj M.obj)
  map_comp f g := NatTrans.ext <| funext fun M ↦ ObjectProperty.hom_ext _
    (comp_whiskerRight (C := HopfModuleCat k H) f.hom g.hom M.obj)

/-- The module underlying a value of `tensorFiniteProjective` is the tensor product in
`HopfModuleCat k H`. -/
@[simp]
theorem tensorFiniteProjective_obj_obj_obj (P : (finiteProjectiveModules H).FullSubcategory)
    (M : FGModuleCat.{u} H) :
    (((tensorFiniteProjective k H).obj P).obj M).obj =
      MonoidalCategoryStruct.tensorObj (C := HopfModuleCat k H) P.obj M.obj := rfl

/-- `tensorFiniteProjective` acts on maps in the second variable by left whiskering. -/
@[simp]
theorem tensorFiniteProjective_obj_map_hom (P : (finiteProjectiveModules H).FullSubcategory)
    {M N : FGModuleCat.{u} H} (g : M ⟶ N) :
    (((tensorFiniteProjective k H).obj P).map g).hom =
      MonoidalCategoryStruct.whiskerLeft (C := HopfModuleCat k H) P.obj g.hom := rfl

/-- `tensorFiniteProjective` acts on maps in the first variable by right whiskering. -/
@[simp]
theorem tensorFiniteProjective_map_app_hom {P Q : (finiteProjectiveModules H).FullSubcategory}
    (f : P ⟶ Q) (M : FGModuleCat.{u} H) :
    (((tensorFiniteProjective k H).map f).app M).hom =
      MonoidalCategoryStruct.whiskerRight (C := HopfModuleCat k H) f.hom M.obj := rfl

instance (P : (finiteProjectiveModules H).FullSubcategory) :
    ((tensorFiniteProjective k H).obj P).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (MonoidalPreadditive.whiskerLeft_add (C := HopfModuleCat k H) f.hom g.hom)

instance (M : FGModuleCat.{u} H) : ((tensorFiniteProjective k H).flip.obj M).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (MonoidalPreadditive.add_whiskerRight (C := HopfModuleCat k H) f.hom g.hom)

/-- Tensoring a fixed finitely generated projective module with short exact sequences of finitely
generated modules is exact. -/
theorem isConflationExact_tensorFiniteProjective_obj
    (P : (finiteProjectiveModules H).FullSubcategory) :
    (finiteModulesExactStructure H).IsConflationExact (finiteProjectiveModulesExactStructure H)
      ((tensorFiniteProjective k H).obj P) where
  map_conflation hS := (finiteProjectiveModulesExactStructure_conflation_iff H _).mpr
    (shortExact_map_tensorLeft ((finiteModulesExactStructure_conflation_iff H _).mp hS)
      (P.obj : HopfModuleCat k H))

/-- Tensoring short exact sequences of finitely generated projective modules with a fixed finitely
generated module is exact. -/
theorem isConflationExact_tensorFiniteProjective_flip_obj (M : FGModuleCat.{u} H) :
    (finiteProjectiveModulesExactStructure H).IsConflationExact
      (finiteProjectiveModulesExactStructure H) ((tensorFiniteProjective k H).flip.obj M) where
  map_conflation hS := (finiteProjectiveModulesExactStructure_conflation_iff H _).mpr
    (shortExact_map_tensorRight ((finiteProjectiveModulesExactStructure_conflation_iff H _).mp hS)
      (M.obj : HopfModuleCat k H))

/-- **The action of `G₀(mod H)` on `K₀(proj H)`** for a finite-dimensional Hopf algebra `H` over a
field `k`: the biadditive map `([P], [M]) ↦ [P ⊗ M]`, where `H` acts on `P ⊗ M` through its
coproduct. -/
def tensorProjectiveK0 : ExactK0.{u} (finiteProjectiveModulesExactStructure H) →+
    ExactK0.{u} (finiteModulesExactStructure H) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure H) :=
  ExactK0.map₂ (tensorFiniteProjective k H) (isConflationExact_tensorFiniteProjective_flip_obj k H)
    (isConflationExact_tensorFiniteProjective_obj k H)

/-- On classes of modules, `tensorProjectiveK0` is the class of the tensor product. -/
@[simp]
theorem tensorProjectiveK0_of_of (P : (finiteProjectiveModules H).FullSubcategory)
    (M : FGModuleCat.{u} H) :
    tensorProjectiveK0 k H (ExactK0.of P) (ExactK0.of M) =
      (ExactK0.of (((tensorFiniteProjective k H).obj P).obj M) :
        ExactK0.{u} (finiteProjectiveModulesExactStructure H)) :=
  ExactK0.map₂_of_of.{u, u, u} _ _ _ P M

/-- The class of the trivial module, `k` with `H` acting through its counit, acts on `K₀(proj H)`
as the identity. -/
@[simp]
theorem tensorProjectiveK0_trivial
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure H)) :
    tensorProjectiveK0 k H x (ExactK0.of (FGModuleCat.of H (BialgebraModule.Trivial k H))) = x := by
  refine DFunLike.congr_fun (f := (tensorProjectiveK0 k H).flip _) (g := .id _)
    (ExactK0.hom_ext fun P ↦ ?_) x
  rw [AddMonoidHom.flip_apply, tensorProjectiveK0_of_of]
  exact ExactK0.of_congr
    (ObjectProperty.isoMk _ (MonoidalCategoryStruct.rightUnitor (C := HopfModuleCat k H) P.obj))

end TauCeti.HopfModuleCat
