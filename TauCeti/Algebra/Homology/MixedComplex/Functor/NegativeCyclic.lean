/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence

/-!
# Additive functors and the negative cyclic complex

Let `F : C ⥤ D` be an additive functor and `M` a mixed complex in `C`. The negative cyclic complex
`CC⁻(M)` is the product `∏_{i ≥ 0} M_{n + 2 i}` in degree `n`, so the images under `F` of its
coefficients define a comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)`
(`CategoryTheory.Functor.mapNegativeCyclic`). It is an isomorphism if `F` preserves countable
products. Extension of scalars to an algebra which is a finitely presented module has this
property, but extension of scalars in general does not.

The cyclic complex is a direct sum instead, so functors which preserve countable coproducts commute
with it; see `TauCeti.Algebra.Homology.MixedComplex.Functor.Cyclic`.

## Main definitions

* `CategoryTheory.Functor.mapNegativeCyclic`: the comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)`.
* `CategoryTheory.Functor.mapNegativeCyclicIso`: it is an isomorphism if `F` preserves countable
  products.

## Main results

* `CategoryTheory.Functor.mapNegativeCyclic_f_π`: the coefficients of the comparison map.
* `CategoryTheory.Functor.mapNegativeCyclic_naturality`: it is natural in `M`.
* `CategoryTheory.Functor.mapNegativeCyclic_fromNegativeCyclic`,
  `CategoryTheory.Functor.map_negativeCyclicU_f_mapNegativeCyclic_f`: it is compatible with the
  projection onto the `u ^ 0`-coefficient and with multiplication by `u`.
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (M : MixedComplex C)

/-- The comparison map `F (CC⁻(M)_n) ⟶ CC⁻(F M)_n`, the identity on each coefficient. -/
private noncomputable def mapNegativeCyclicX (n : ℤ) :
    F.obj (M.negativeCyclic.X n) ⟶ (F.mapMixedComplex.obj M).negativeCyclic.X n :=
  (F.mapMixedComplex.obj M).negativeCyclicLift n fun i ↦ F.map (M.negativeCyclicπ n i)

@[reassoc]
private lemma mapNegativeCyclicX_π (n : ℤ) (i : ℕ) :
    F.mapNegativeCyclicX M n ≫ (F.mapMixedComplex.obj M).negativeCyclicπ n i =
      F.map (M.negativeCyclicπ n i) :=
  (F.mapMixedComplex.obj M).negativeCyclicLift_π _ _ _

/-- The comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)` for an additive functor `F`: its coefficient of
`u ^ i` is the image under `F` of that of `CC⁻(M)`. -/
noncomputable def mapNegativeCyclic :
    (F.mapHomologicalComplex _).obj M.negativeCyclic ⟶
      (F.mapMixedComplex.obj M).negativeCyclic where
  f := F.mapNegativeCyclicX M
  comm' n m _ := by
    -- the terms and operators of `F.mapMixedComplex.obj M` are the images under `F` of those of `M`
    -- by definition, so the formulas for its differential are the ones needed here
    ext (_ | i)
    · rw [Category.assoc, MixedComplex.negativeCyclic_d_π_zero, mapNegativeCyclicX_π_assoc,
        Category.assoc, mapNegativeCyclicX_π, mapHomologicalComplex_obj_d]
      have h := congrArg F.map (M.negativeCyclic_d_π_zero n m)
      rw [F.map_comp, F.map_comp] at h
      exact h.symm
    · rw [Category.assoc, MixedComplex.negativeCyclic_d_π_succ, Preadditive.comp_add,
        mapNegativeCyclicX_π_assoc, mapNegativeCyclicX_π_assoc, Category.assoc,
        mapNegativeCyclicX_π, mapHomologicalComplex_obj_d]
      have h := congrArg F.map (M.negativeCyclic_d_π_succ n m i)
      rw [F.map_comp, F.map_add, F.map_comp, F.map_comp] at h
      exact h.symm

/-- The coefficients of the comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)`. -/
@[reassoc (attr := simp)]
lemma mapNegativeCyclic_f_π (n : ℤ) (i : ℕ) :
    (F.mapNegativeCyclic M).f n ≫ (F.mapMixedComplex.obj M).negativeCyclicπ n i =
      F.map (M.negativeCyclicπ n i) :=
  F.mapNegativeCyclicX_π M n i

/-- The comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)` is an isomorphism if `F` preserves countable
products. -/
instance isIso_mapNegativeCyclic [PreservesLimitsOfShape (Discrete ℕ) F] :
    IsIso (F.mapNegativeCyclic M) := by
  have (n : ℤ) : IsIso ((F.mapNegativeCyclic M).f n) :=
    -- the term `CC⁻(M)_n` is the product `∏_{i ≥ 0} M_{n + 2 i}` and the comparison map is
    -- `piComparison` in degree `n`, by definition
    inferInstanceAs (IsIso (piComparison F fun i : ℕ ↦ M.complex.X (n + 2 * i)))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Functors preserving countable products commute with the negative cyclic complex**: the
isomorphism `F (CC⁻(M)) ≅ CC⁻(F M)` which is the identity on each coefficient. -/
noncomputable def mapNegativeCyclicIso [PreservesLimitsOfShape (Discrete ℕ) F] :
    (F.mapHomologicalComplex _).obj M.negativeCyclic ≅ (F.mapMixedComplex.obj M).negativeCyclic :=
  asIso (F.mapNegativeCyclic M)

/-- The isomorphism `F (CC⁻(M)) ≅ CC⁻(F M)` is the comparison map. -/
@[simp]
lemma mapNegativeCyclicIso_hom [PreservesLimitsOfShape (Discrete ℕ) F] :
    (F.mapNegativeCyclicIso M).hom = F.mapNegativeCyclic M :=
  (rfl)

/-- The inverse isomorphism `CC⁻(F M) ≅ F (CC⁻(M))` is the identity on each coefficient. -/
@[reassoc (attr := simp)]
lemma mapNegativeCyclicIso_inv_f_map_π [PreservesLimitsOfShape (Discrete ℕ) F] (n : ℤ) (i : ℕ) :
    (F.mapNegativeCyclicIso M).inv.f n ≫ F.map (M.negativeCyclicπ n i) =
      (F.mapMixedComplex.obj M).negativeCyclicπ n i := by
  have h := congrArg (fun φ ↦ φ.f n ≫ (F.mapMixedComplex.obj M).negativeCyclicπ n i)
    (F.mapNegativeCyclicIso M).inv_hom_id
  simp only [HomologicalComplex.comp_f, Category.assoc, mapNegativeCyclicIso_hom,
    mapNegativeCyclic_f_π, HomologicalComplex.id_f, Category.id_comp] at h
  -- the terms of `F.mapMixedComplex.obj M` are the images of those of `M` by definition
  exact h

variable {M} {N : MixedComplex C}

/-- The comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)` is natural in `M`. -/
@[reassoc]
lemma mapNegativeCyclic_naturality (f : M ⟶ N) :
    (F.mapHomologicalComplex _).map (MixedComplex.negativeCyclicMap f) ≫ F.mapNegativeCyclic N =
      F.mapNegativeCyclic M ≫ MixedComplex.negativeCyclicMap (F.mapMixedComplex.map f) := by
  ext n i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    mapNegativeCyclic_f_π, MixedComplex.negativeCyclicMap_f_π, mapNegativeCyclic_f_π_assoc,
    mapHomologicalComplex_map_f]
  have h := congrArg F.map (MixedComplex.negativeCyclicMap_f_π f n i)
  rw [F.map_comp, F.map_comp] at h
  -- the components of `F.mapMixedComplex.map f` are those of `f`, mapped by `F`, by definition
  exact h

variable (M)

/-- The comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)` is compatible with the projections onto the
`u ^ 0`-coefficient. -/
@[reassoc (attr := simp)]
lemma mapNegativeCyclic_fromNegativeCyclic :
    F.mapNegativeCyclic M ≫ (F.mapMixedComplex.obj M).fromNegativeCyclic =
      (F.mapHomologicalComplex _).map M.fromNegativeCyclic := by
  ext n : 1
  rw [HomologicalComplex.comp_f, MixedComplex.fromNegativeCyclic_f, mapNegativeCyclic_f_π_assoc,
    mapHomologicalComplex_map_f, MixedComplex.fromNegativeCyclic_f, F.map_comp]
  simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToHom_map]
  -- the complex underlying `F.mapMixedComplex.obj M` is the image of that of `M` by definition
  rfl

/-- The comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)` commutes with multiplication by `u`. -/
@[reassoc]
lemma map_negativeCyclicU_f_mapNegativeCyclic_f (n : ℤ) :
    F.map (M.negativeCyclicU.f n) ≫ (F.mapNegativeCyclic M).f n =
      (F.mapNegativeCyclic M).f (n + 2) ≫ (F.mapMixedComplex.obj M).negativeCyclicU.f n := by
  ext (_ | i)
  · rw [Category.assoc, Category.assoc, mapNegativeCyclic_f_π,
      MixedComplex.negativeCyclicU_f_π_zero, comp_zero]
    have h := congrArg F.map (M.negativeCyclicU_f_π_zero n)
    rw [F.map_comp, F.map_zero] at h
    exact h
  · rw [Category.assoc, Category.assoc, mapNegativeCyclic_f_π,
      MixedComplex.negativeCyclicU_f_π_succ, mapNegativeCyclic_f_π_assoc]
    have h := congrArg F.map (M.negativeCyclicU_f_π_succ n i)
    rw [F.map_comp, F.map_comp] at h
    simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToHom_map] at h ⊢
    exact h

end CategoryTheory.Functor
