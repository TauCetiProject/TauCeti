/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Total
public import TauCeti.AlgebraicTopology.CyclicObject.Additive

/-!
# Connes' operator on a cyclic object in chain complexes

For a cyclic object in unbounded chain complexes, its Hochschild differential and Connes' operator
are maps of chain complexes in each cyclic degree. Direct-sum totalization gives a mixed complex
with underlying differential `b_bar + (-1)^p d` in cyclic degree `p`. Its degree-one operator is
`(1 - T) s N` on each summand, where `T` is the signed rotation, `s` the extra degeneracy and `N`
the cyclic norm. This construction is natural in the cyclic object.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  [arXiv:1506.07123v2](https://arxiv.org/abs/1506.07123v2), §2.
-/

public section

open CategoryTheory Limits ComplexShape HomologicalComplex HomologicalComplex₂

namespace TauCeti.CyclicObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasCountableCoproducts C]

local notation "c" => ComplexShape.down ℤ
local notation "e" => embeddingDownNatDownInt

/-- The direct-sum total mixed complex of a cyclic object in unbounded chain complexes. -/
noncomputable abbrev totalMixedComplex (X : CyclicObject (ChainComplex C ℤ)) : MixedComplex C :=
  X.mixedComplex.total

variable (C) in
/-- Connes' mixed complex of a cyclic object in unbounded chain complexes, functorially in
the cyclic object. -/
-- Expose the object computation to type the map formula.
@[expose]
noncomputable def totalMixedComplexFunctor : CyclicObject (ChainComplex C ℤ) ⥤ MixedComplex C :=
  mixedComplexFunctor (ChainComplex C ℤ) ⋙ MixedComplex.totalFunctor C

variable (X : CyclicObject (ChainComplex C ℤ))

/-- The value of the total mixed complex functor on a cyclic object. -/
@[simp]
lemma totalMixedComplexFunctor_obj :
    (totalMixedComplexFunctor C).obj X = X.totalMixedComplex := (rfl)

/-- The total mixed complex functor acts by totalizing the induced map of mixed complexes. -/
@[simp]
lemma totalMixedComplexFunctor_map {X Y : CyclicObject (ChainComplex C ℤ)} (f : X ⟶ Y) :
    (totalMixedComplexFunctor C).map f = MixedComplex.totalMap (mixedComplexMap f) := (rfl)

/-- The term of cyclic degree `p` and internal degree `q` includes as a summand into total
degree `i = p + q`. -/
noncomputable def ιTotalMixedComplex {p : ℕ} {q i : ℤ} (h : (p : ℤ) + q = i) :
    (X.toPrecyclic.obj p).X q ⟶ X.totalMixedComplex.complex.X i :=
  (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f p)).inv.f q ≫
    ιTotal X.mixedComplex.complex c p q i (by simpa using h)

/-- On a summand of the total mixed complex, Connes' operator is the internal component of
the cyclic norm followed by the extra degeneracy and one minus the signed rotation. -/
@[reassoc (attr := simp)]
lemma ιTotalMixedComplex_B {p : ℕ} {q i j : ℤ} (hi : (p : ℤ) + q = i)
    (hj : (p : ℤ) + 1 + q = j) :
    X.ιTotalMixedComplex hi ≫ X.totalMixedComplex.B i j =
      ((X.toPrecyclic.cyclicNorm p).asHom ≫ X.extraDegeneracy p ≫
        (1 - X.toPrecyclic.cyclicOperator (p + 1)).asHom).f q ≫
        X.ιTotalMixedComplex (p := p + 1) (q := q) (by simpa using hj) := by
  have hB : X.mixedComplex.B p ((p : ℤ) + 1) = _ := X.mixedComplex_B p
  simp only [ιTotalMixedComplex, Category.assoc, MixedComplex.ι_total_B _ hi hj, hB,
    HomologicalComplex.comp_f, inv_hom_id_f_assoc]
  rfl

/-- The inclusion of a bidegree summand is natural in the cyclic object. -/
@[reassoc]
lemma ιTotalMixedComplex_map {X Y : CyclicObject (ChainComplex C ℤ)}
    (f : X ⟶ Y) {p : ℕ} {q i : ℤ} (h : (p : ℤ) + q = i) :
    X.ιTotalMixedComplex h ≫ ((totalMixedComplexFunctor C).map f).hom.f i =
      ((toPrecyclicMap f).app p).f q ≫ Y.ιTotalMixedComplex h := by
  let x := (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f p)).inv
  let y := (Y.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f p)).inv
  have hι := ιTotal_map X.mixedComplex.complex Y.mixedComplex.complex (mixedComplexMap f).hom
    c p q i (by simpa using h)
  have hf : x ≫ (mixedComplexMap f).hom.f p = (toPrecyclicMap f).app p ≫ y := by
    simp only [x, y, mixedComplexMap_hom, extendMap_f _ e (embeddingDownNatDownInt_f p),
      PrecyclicObject.hochschildComplexMap_f, Iso.inv_hom_id_assoc]
  have hfq := HomologicalComplex.congr_hom hf q
  simp only [HomologicalComplex.comp_f] at hfq
  rw [totalMixedComplexFunctor_map, MixedComplex.totalMap_hom]
  exact (Category.assoc _ _ _).trans
    ((congrArg (x.f q ≫ ·) hι).trans ((reassoc_of% hfq) _))

omit [HasCountableCoproducts C] in
/-- Vanishing in nonzero internal degrees passes to the mixed complex taken in the cyclic
direction. -/
private lemma isZero_mixedComplex_X_X
    (hX : ∀ (n : ℕ) (q : ℤ), q ≠ 0 → IsZero ((X.toPrecyclic.obj n).X q))
    (p q : ℤ) (hq : q ≠ 0) : IsZero ((X.mixedComplex.complex.X p).X q) := by
  obtain ⟨n, rfl⟩ | hp := (le_or_gt 0 p).imp_left Int.eq_ofNat_of_zero_le
  · exact (hX n q hq).of_iso ((eval C c q).mapIso
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)))
  · exact (eval C c q).map_isZero (X.isZero_mixedComplex_X_of_neg hp)

/-- If every term of a cyclic object is internally concentrated in degree zero, its total mixed
complex is the ordinary cyclic mixed complex of its degree-zero terms. -/
noncomputable def totalMixedComplexIsoOfIsZero
    (hX : ∀ (n : ℕ) (q : ℤ), q ≠ 0 → IsZero ((X.toPrecyclic.obj n).X q)) :
    X.totalMixedComplex ≅ (X.map (eval C c 0)).mixedComplex :=
  (X.mixedComplex.evalZeroIsoTotal (X.isZero_mixedComplex_X_X hX)).symm ≪≫
    X.mapMixedComplexIso (eval C c 0)

/-- Placing an ordinary cyclic object in internal degree zero recovers its mixed complex,
including Connes' operator. -/
noncomputable def totalMixedComplexSingleZeroIso (Y : CyclicObject C) :
    (Y.map (single C c 0)).totalMixedComplex ≅ Y.mixedComplex :=
  (Y.map (single C c 0)).totalMixedComplexIsoOfIsZero
    (fun n q hq ↦ isZero_single_obj_X c 0 (Y.toPrecyclic.obj n) q hq) ≪≫
    (mixedComplexFunctor C).mapIso
      ((eqToIso (Y.map_comp (single C c 0) (eval C c 0))).symm ≪≫
        ((whiskering C C).mapIso (singleCompEvalIsoSelf C c 0)).app Y ≪≫ eqToIso Y.map_id)

end TauCeti.CyclicObject
