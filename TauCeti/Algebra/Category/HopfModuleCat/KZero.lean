/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Exact
public import TauCeti.Algebra.Category.HopfModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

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
act on the classes of the projective ones. The class of the trivial module acts as the identity, and
acting by `[M]` and then by `[N]` is acting by `[M ⊗ N]`.

## Main declarations

* `TauCeti.HopfModuleCat.tensorProjectiveK0`: the biadditive map induced by
  `TauCeti.HopfModuleCat.tensorFiniteProjective` on Grothendieck groups.
* `TauCeti.HopfModuleCat.tensorProjectiveK0_trivial`: the class of the trivial module acts as the
  identity.
* `TauCeti.HopfModuleCat.tensorProjectiveK0_tensorProjectiveK0_of`: the associativity law
  `([P] · [M]) · [N] = [P] · [M ⊗ N]`.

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

/-- Tensoring a fixed finitely generated projective module with short exact sequences of finitely
generated modules is exact. -/
theorem isConflationExact_tensorFiniteProjective_obj
    (P : (finiteProjectiveModules H).FullSubcategory) :
    (finiteModulesExactStructure H).IsConflationExact (finiteProjectiveModulesExactStructure H)
      ((tensorFiniteProjective k H).obj P) where
  map_conflation {S} hS := by
    let e : (tensorFiniteProjective k H).obj P ⋙ (finiteProjectiveModules H).ι ≅
        (ModuleCat.isFG H).ι ⋙ tensorLeft (C := HopfModuleCat k H) P.obj :=
      NatIso.ofComponents fun M ↦ eqToIso (tensorFiniteProjective_obj_obj_obj k H P M)
    have := Functor.preservesZeroMorphisms_of_iso e
    exact (finiteProjectiveModulesExactStructure_conflation_iff H _).mpr <|
      (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).mpr <|
        shortExact_map_tensorLeft ((finiteModulesExactStructure_conflation_iff H _).mp hS)
          (P.obj : HopfModuleCat k H)

/-- Tensoring short exact sequences of finitely generated projective modules with a fixed finitely
generated module is exact. -/
theorem isConflationExact_tensorFiniteProjective_flip_obj (M : FGModuleCat.{u} H) :
    (finiteProjectiveModulesExactStructure H).IsConflationExact
      (finiteProjectiveModulesExactStructure H) ((tensorFiniteProjective k H).flip.obj M) where
  map_conflation {S} hS := by
    let e : (tensorFiniteProjective k H).flip.obj M ⋙ (finiteProjectiveModules H).ι ≅
        (finiteProjectiveModules H).ι ⋙ tensorRight (C := HopfModuleCat k H) M.obj :=
      NatIso.ofComponents fun P ↦ eqToIso (tensorFiniteProjective_obj_obj_obj k H P M)
    have := Functor.preservesZeroMorphisms_of_iso e
    exact (finiteProjectiveModulesExactStructure_conflation_iff H _).mpr <|
      (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).mpr <|
        shortExact_map_tensorRight
          ((finiteProjectiveModulesExactStructure_conflation_iff H _).mp hS)
          (M.obj : HopfModuleCat k H)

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
  exact ExactK0.of_congr <| ObjectProperty.isoMk _ <|
    eqToIso (tensorFiniteProjective_obj_obj_obj k H P _) ≪≫
      MonoidalCategoryStruct.rightUnitor (C := HopfModuleCat k H) P.obj

/-- Acting by the class of `M` and then by the class of `N` is acting by the class of `M ⊗ N`. The
modules `M` and `N` are taken in the monoidal category `FiniteHopfModuleCat k H` of
finite-dimensional modules, which over `H` are the finitely generated ones. -/
theorem tensorProjectiveK0_tensorProjectiveK0_of
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure H)) (M N : FiniteHopfModuleCat k H) :
    tensorProjectiveK0 k H
        (tensorProjectiveK0 k H x (ExactK0.of ((FiniteHopfModuleCat.toFGModuleCat k H).obj M)))
        (ExactK0.of ((FiniteHopfModuleCat.toFGModuleCat k H).obj N)) =
      tensorProjectiveK0 k H x
        (ExactK0.of ((FiniteHopfModuleCat.toFGModuleCat k H).obj (M ⊗ N))) := by
  refine DFunLike.congr_fun
    (f := ((tensorProjectiveK0 k H).flip _).comp ((tensorProjectiveK0 k H).flip _))
    (g := (tensorProjectiveK0 k H).flip _) (ExactK0.hom_ext fun P ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, tensorProjectiveK0_of_of]
  refine ExactK0.of_congr <| ObjectProperty.isoMk _ <| eqToIso ?_ ≪≫
    MonoidalCategoryStruct.associator (C := HopfModuleCat k H) P.obj M.obj N.obj ≪≫ eqToIso ?_
  · simp only [tensorFiniteProjective_obj_obj_obj, FiniteHopfModuleCat.toFGModuleCat_obj_obj]
  · simp only [tensorFiniteProjective_obj_obj_obj, FiniteHopfModuleCat.toFGModuleCat_obj_obj]
    -- The tensor product of `FiniteHopfModuleCat k H` is by definition that of `HopfModuleCat k H`.
    rfl

end TauCeti.HopfModuleCat
