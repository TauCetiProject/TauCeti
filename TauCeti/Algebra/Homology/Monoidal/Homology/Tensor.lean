/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Homology and opcycles tensored with an object

Let `K` be a homological complex in a preadditive monoidal category `C`.  The homology object
`K.homology p` is the cokernel of the map `K.toCycles (c.prev p) p` from the chains of degree
`c.prev p` to the cycles of degree `p`.  If tensoring with an object `T` preserves this cokernel
(for instance, if it preserves all cokernels, as for modules over a commutative ring), then
`K.homology p ⊗ T` is the cokernel of `K.toCycles (c.prev p) p ▷ T`, and symmetrically
`T ⊗ K.homology p` is the cokernel of `T ◁ K.toCycles (c.prev p) p`.  As a consequence,
morphisms out of `K.homology p ⊗ L.homology q` are determined on tensor products of classes of
cycles. Right-exact tensoring also commutes naturally with the opcycles of a short complex.

## Main definitions and results

* `HomologicalComplex.homologyWhiskerRightIsCokernel` and
  `HomologicalComplex.homologyWhiskerLeftIsCokernel`: `K.homology p ⊗ T` and `T ⊗ K.homology p`
  are the cokernels of the boundaries tensored with `T`.
* `HomologicalComplex.homology_tensor_homology_hom_ext`: morphisms out of
  `K.homology p ⊗ L.homology q` are determined by their composites with
  `K.homologyπ p ⊗ₘ L.homologyπ q`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} {c : ComplexShape I} (K L : HomologicalComplex C c) (p q : I)
  [K.HasHomology p] [L.HasHomology q]

/-- If tensoring on the right with `T` preserves the cokernel of `K.toCycles (c.prev p) p`, then
`K.homology p ⊗ T` is the cokernel of the boundaries of `K` tensored with `T`. -/
def homologyWhiskerRightIsCokernel (T : C)
    [PreservesColimit (parallelPair (K.toCycles (c.prev p) p) 0) (tensorRight T)] :
    IsColimit (CokernelCofork.ofπ (K.homologyπ p ▷ T)
      (by simp [← comp_whiskerRight]) :
        Cofork (K.toCycles (c.prev p) p ▷ T) 0) :=
  isColimitCoforkMapOfIsColimit' (tensorRight T) _ (K.homologyIsCokernel (c.prev p) p rfl)

/-- If tensoring on the left with `T` preserves the cokernel of `K.toCycles (c.prev p) p`, then
`T ⊗ K.homology p` is the cokernel of the boundaries of `K` tensored with `T`. -/
def homologyWhiskerLeftIsCokernel (T : C)
    [PreservesColimit (parallelPair (K.toCycles (c.prev p) p) 0) (tensorLeft T)] :
    IsColimit (CokernelCofork.ofπ (T ◁ K.homologyπ p)
      (by simp [← whiskerLeft_comp]) :
        Cofork (T ◁ K.toCycles (c.prev p) p) 0) :=
  isColimitCoforkMapOfIsColimit' (tensorLeft T) _ (K.homologyIsCokernel (c.prev p) p rfl)

/-- Morphisms out of `K.homology p ⊗ L.homology q` are determined by their composites with the
tensor product of the projections from cycles, provided tensoring preserves the cokernels
presenting the two homology objects. -/
@[ext]
lemma homology_tensor_homology_hom_ext
    [PreservesColimit (parallelPair (L.toCycles (c.prev q) q) 0) (tensorLeft (K.homology p))]
    [PreservesColimit (parallelPair (K.toCycles (c.prev p) p) 0) (tensorRight (L.cycles q))]
    {T : C} {f g : K.homology p ⊗ L.homology q ⟶ T}
    (hfg : (K.homologyπ p ⊗ₘ L.homologyπ q) ≫ f = (K.homologyπ p ⊗ₘ L.homologyπ q) ≫ g) :
    f = g := by
  refine Cofork.IsColimit.hom_ext (L.homologyWhiskerLeftIsCokernel q (K.homology p)) ?_
  refine Cofork.IsColimit.hom_ext (K.homologyWhiskerRightIsCokernel p (L.cycles q)) ?_
  simpa [tensorHom_def] using hfg

end HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [MonoidalCategory C]

section

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensor a short complex on the left, as a functor of the tensor factor. Its components
are exposed and reducible during elaboration so that projection equations simplify with the
underlying tensor-product source and target types. -/
@[expose, implicit_reducible, simps! obj map_τ₁ map_τ₂ map_τ₃]
def tensorLeftFunctor (S : ShortComplex C) : C ⥤ ShortComplex C where
  obj M := S.map (tensorLeft M)
  map f := S.mapNatTrans ((curriedTensor C).map f)
  map_id M := by ext <;> simp
  map_comp f g := by ext <;> simp

end

variable [Abelian C] [MonoidalPreadditive C]
  [∀ M : C, PreservesFiniteColimits (tensorLeft M)]

/-- Right-exact tensoring commutes naturally with opcycles. -/
noncomputable def tensorLeftOpcyclesIso (S : ShortComplex C) :
    S.tensorLeftFunctor ⋙ opcyclesFunctor C ≅ tensorRight S.opcycles := by
  let e (M : C) : (S.map (tensorLeft M)).opcycles ≅ (tensorLeft M).obj S.opcycles :=
    ((S.map (tensorLeft M)).isoOpcyclesOfIsColimit
      (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))).symm
  have hp (M : C) : (S.map (tensorLeft M)).pOpcycles ≫ (e M).hom =
      (tensorLeft M).map S.pOpcycles :=
    (S.map (tensorLeft M)).pOpcycles_π_isoOpcyclesOfIsColimit_inv
      (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))
  refine NatIso.ofComponents e fun {M N} f ↦ ?_
  dsimp only [Functor.comp_map, tensorLeftFunctor, opcyclesFunctor]
  apply (cancel_epi (S.map (tensorLeft M)).pOpcycles).mp
  calc
    (S.map (tensorLeft M)).pOpcycles ≫ opcyclesMap (S.mapNatTrans ((curriedTensor C).map f)) ≫
        (e N).hom = (S.mapNatTrans ((curriedTensor C).map f)).τ₂ ≫
          (tensorLeft N).map S.pOpcycles := by simp only [p_opcyclesMap_assoc, hp]
    _ = (tensorLeft M).map S.pOpcycles ≫ (tensorRight S.opcycles).map f :=
      (((curriedTensor C).map f).naturality S.pOpcycles).symm
    _ = (S.map (tensorLeft M)).pOpcycles ≫ (e M).hom ≫
        (tensorRight S.opcycles).map f := by simp only [← Category.assoc, hp]

/-- The tensor–opcycles comparison sends the opcycles projection to its tensor. -/
@[simp]
lemma pOpcycles_tensorLeftOpcyclesIso_hom_app (S : ShortComplex C) (M : C) :
    (S.map (tensorLeft M)).pOpcycles ≫ S.tensorLeftOpcyclesIso.hom.app M =
      M ◁ S.pOpcycles := by
  exact (S.map (tensorLeft M)).pOpcycles_π_isoOpcyclesOfIsColimit_inv
    (CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel (tensorLeft M))

/-- The tensor–opcycles projection equation after postcomposition. -/
@[simp]
lemma pOpcycles_tensorLeftOpcyclesIso_hom_app_assoc (S : ShortComplex C) (M : C)
    {Y : C} (f : M ⊗ S.opcycles ⟶ Y) :
    (S.map (tensorLeft M)).pOpcycles ≫ S.tensorLeftOpcyclesIso.hom.app M ≫ f =
      (M ◁ S.pOpcycles) ≫ f := by
  -- The functor object types require more unfolding than the reassoc generator permits.
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ f) (S.pOpcycles_tensorLeftOpcyclesIso_hom_app M))

/-- The inverse tensor–opcycles comparison sends the tensored projection to the projection. -/
@[simp]
lemma whiskerLeft_pOpcycles_tensorLeftOpcyclesIso_inv_app (S : ShortComplex C) (M : C) :
    (M ◁ S.pOpcycles) ≫ S.tensorLeftOpcyclesIso.inv.app M =
      (S.map (tensorLeft M)).pOpcycles := by
  exact ((S.tensorLeftOpcyclesIso.app M).comp_inv_eq).mpr
    (S.pOpcycles_tensorLeftOpcyclesIso_hom_app M).symm

/-- The inverse tensor–opcycles projection equation after postcomposition. -/
@[simp]
lemma whiskerLeft_pOpcycles_tensorLeftOpcyclesIso_inv_app_assoc (S : ShortComplex C) (M : C)
    {Y : C} (f : (S.map (tensorLeft M)).opcycles ⟶ Y) :
    (M ◁ S.pOpcycles) ≫ S.tensorLeftOpcyclesIso.inv.app M ≫ f =
      (S.map (tensorLeft M)).pOpcycles ≫ f := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ f) (S.whiskerLeft_pOpcycles_tensorLeftOpcyclesIso_inv_app M))

end CategoryTheory.ShortComplex
