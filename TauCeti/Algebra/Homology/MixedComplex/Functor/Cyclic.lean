/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Basic
public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic

/-!
# Additive functors and the cyclic complex

Let `F : C ⥤ D` be an additive functor which preserves countable coproducts, for instance a left
adjoint such as extension of scalars. The cyclic complex `CC(M)` of a mixed complex `M` is the
direct sum `⊕_{i ≥ 0} M_{n - 2 i}` in degree `n`, so applying `F` to it gives the cyclic complex of
the mixed complex `F M` (`CategoryTheory.Functor.mapCyclicIso`).

The analogous statements for the negative and periodic cyclic complexes need a functor which
preserves countable products, which extension of scalars does not do in general; see
`TauCeti.Algebra.Homology.MixedComplex.Functor.NegativeCyclic` and
`TauCeti.Algebra.Homology.MixedComplex.Functor.Periodic`.

## Main definitions

* `CategoryTheory.Functor.mapCyclicIso`: the isomorphism `F (CC(M)) ≅ CC(F M)`.

## Main results

* `CategoryTheory.Functor.map_cyclicι_comp_mapCyclicIso_hom_f`: it is the identity on each column.
* `CategoryTheory.Functor.mapCyclicIso_hom_naturality`: it is natural in `M`.
* `CategoryTheory.Functor.map_toCyclic_comp_mapCyclicIso_hom`: it is compatible with the inclusion
  of the `u ^ 0`-column, the map `I` of Connes' `SBI` sequence.
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] [HasCoproductsOfShape ℕ C] [HasCoproductsOfShape ℕ D]
  [PreservesColimitsOfShape (Discrete ℕ) F] (M : MixedComplex C)

/-- The image under `F` of the term `CC(M)_n` is the coproduct of the images of its columns. -/
private noncomputable def isColimitMapCyclicCofan (n : ℤ) :
    IsColimit (Cofan.mk (F.obj (M.cyclic.X n)) fun i : ℕ ↦ F.map (M.cyclicι n i)) :=
  isColimitCofanMkObjOfIsColimit F _ _ (M.isColimitCyclicCofan n)

/-- The isomorphism `F (CC(M)_n) ≅ CC(F M)_n`, the identity on each column. -/
private noncomputable def mapCyclicXIso (n : ℤ) :
    F.obj (M.cyclic.X n) ≅ (F.mapMixedComplex.obj M).cyclic.X n :=
  (F.isColimitMapCyclicCofan M n).coconePointUniqueUpToIso
    ((F.mapMixedComplex.obj M).isColimitCyclicCofan n)

@[reassoc]
private lemma map_cyclicι_comp_mapCyclicXIso_hom (n : ℤ) (i : ℕ) :
    F.map (M.cyclicι n i) ≫ (F.mapCyclicXIso M n).hom = (F.mapMixedComplex.obj M).cyclicι n i :=
  (F.isColimitMapCyclicCofan M n).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩

/-- **Functors preserving countable coproducts commute with the cyclic complex**: the isomorphism
`F (CC(M)) ≅ CC(F M)` which is the identity on each column. -/
noncomputable def mapCyclicIso :
    (F.mapHomologicalComplex _).obj M.cyclic ≅ (F.mapMixedComplex.obj M).cyclic :=
  HomologicalComplex.Hom.isoOfComponents (F.mapCyclicXIso M) fun n m _ ↦ by
    refine Cofan.IsColimit.hom_ext (F.isColimitMapCyclicCofan M n) _ _ fun i ↦ ?_
    -- the terms and operators of `F.mapMixedComplex.obj M` are the images under `F` of those of `M`
    -- by definition, so `cyclicι_d_zero` and `cyclicι_d_succ` for it are the formulas needed here
    rcases i with _ | i
    · simp only [Cofan.mk_ι_app, Cofan.inj, mapHomologicalComplex_obj_d,
        map_cyclicι_comp_mapCyclicXIso_hom_assoc, ← F.map_comp_assoc, M.cyclicι_d_zero]
      rw [F.map_comp, Category.assoc, map_cyclicι_comp_mapCyclicXIso_hom]
      exact (F.mapMixedComplex.obj M).cyclicι_d_zero n m
    · simp only [Cofan.mk_ι_app, Cofan.inj, mapHomologicalComplex_obj_d,
        map_cyclicι_comp_mapCyclicXIso_hom_assoc, ← F.map_comp_assoc, M.cyclicι_d_succ]
      rw [F.map_add, F.map_comp, F.map_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        map_cyclicι_comp_mapCyclicXIso_hom, map_cyclicι_comp_mapCyclicXIso_hom]
      exact (F.mapMixedComplex.obj M).cyclicι_d_succ n m i

/-- On each column the isomorphism `F (CC(M)) ≅ CC(F M)` is the identity. -/
@[reassoc (attr := simp)]
lemma map_cyclicι_comp_mapCyclicIso_hom_f (n : ℤ) (i : ℕ) :
    F.map (M.cyclicι n i) ≫ (F.mapCyclicIso M).hom.f n = (F.mapMixedComplex.obj M).cyclicι n i :=
  F.map_cyclicι_comp_mapCyclicXIso_hom M n i

/-- On each column the inverse isomorphism `CC(F M) ≅ F (CC(M))` is the identity. -/
@[reassoc (attr := simp)]
lemma cyclicι_comp_mapCyclicIso_inv_f (n : ℤ) (i : ℕ) :
    (F.mapMixedComplex.obj M).cyclicι n i ≫ (F.mapCyclicIso M).inv.f n = F.map (M.cyclicι n i) :=
  (F.isColimitMapCyclicCofan M n).comp_coconePointUniqueUpToIso_inv
    ((F.mapMixedComplex.obj M).isColimitCyclicCofan n) ⟨i⟩

variable {M} {N : MixedComplex C}

/-- The isomorphism `F (CC(M)) ≅ CC(F M)` is natural in `M`. -/
@[reassoc]
lemma mapCyclicIso_hom_naturality (f : M ⟶ N) :
    (F.mapHomologicalComplex _).map (MixedComplex.cyclicMap f) ≫ (F.mapCyclicIso N).hom =
      (F.mapCyclicIso M).hom ≫ MixedComplex.cyclicMap (F.mapMixedComplex.map f) := by
  ext n : 1
  refine Cofan.IsColimit.hom_ext (F.isColimitMapCyclicCofan M n) _ _ fun i ↦ ?_
  simp only [Cofan.mk_ι_app, Cofan.inj, HomologicalComplex.comp_f, mapHomologicalComplex_map_f,
    map_cyclicι_comp_mapCyclicIso_hom_f_assoc, ← F.map_comp_assoc,
    MixedComplex.cyclicι_cyclicMap_f]
  rw [F.map_comp, Category.assoc, map_cyclicι_comp_mapCyclicIso_hom_f]
  -- the components of `F.mapMixedComplex.map f` are those of `f`, mapped by `F`, by definition
  exact (MixedComplex.cyclicι_cyclicMap_f (F.mapMixedComplex.map f) n i).symm

variable (M)

/-- The isomorphism `F (CC(M)) ≅ CC(F M)` is compatible with the inclusions of the
`u ^ 0`-column. -/
@[reassoc (attr := simp)]
lemma map_toCyclic_comp_mapCyclicIso_hom :
    (F.mapHomologicalComplex _).map M.toCyclic ≫ (F.mapCyclicIso M).hom =
      (F.mapMixedComplex.obj M).toCyclic := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, mapHomologicalComplex_map_f, MixedComplex.toCyclic_f,
    F.map_comp, Category.assoc, map_cyclicι_comp_mapCyclicIso_hom_f, HomologicalComplex.XIsoOfEq,
    eqToIso.hom, eqToHom_map]
  -- the complex underlying `F.mapMixedComplex.obj M` is the image of that of `M` by definition
  rfl

end CategoryTheory.Functor
