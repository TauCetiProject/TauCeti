/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Total
public import TauCeti.AlgebraicTopology.CyclicObject.Map
public import TauCeti.AlgebraicTopology.CyclicObject.Normalized
import TauCeti.Algebra.Homology.TotalComplex.Homotopy

/-!
# The total mixed complex of a cyclic chain complex

Let `X` be a cyclic object in chain complexes indexed by `ℤ`. Its mixed complex is formed in the
category of chain complexes, so that it has a simplicial degree `r`, an inner degree `q`, and an
inner differential `d` which commutes with `b` and with Connes' operator `B`. Its total mixed
complex is the direct-sum total complex

`Tot_n = ⨁_{r + q = n} (X_r)_q`, with differential `b + (-1)^r d` and `B = (1 - T) s N`.

There is no sign in `B`. The simplicial degree of `B` is one, so `B` anticommutes with `(-1)^r d`.

When the chain complexes have terms in an abelian category, the same construction applies to the
normalized mixed complex, the quotient by the degenerate chains. The projection onto it induces a
homotopy equivalence of total complexes, with no boundedness assumption on `X`.

## Main definitions

* `TauCeti.CyclicObject.totalMixedComplex`: the total mixed complex, with the inclusions
  `TauCeti.CyclicObject.ιTotal` of the summands `(X_r)_q`.
* `TauCeti.CyclicObject.totalMixedComplexFunctor`: its functoriality in `X`.
* `TauCeti.CyclicObject.normalizedTotalMixedComplex`: its quotient by the degenerate chains.
* `TauCeti.CyclicObject.totalMixedComplexSingleIso`: for a cyclic object placed in inner degree
  zero, the total mixed complex is the mixed complex.

## Main results

* `TauCeti.CyclicObject.ιTotal_totalMixedComplex_d_succ`,
  `TauCeti.CyclicObject.ιTotal_totalMixedComplex_B`: the operators on a summand.
* `TauCeti.CyclicObject.quasiIso_normalizedTotalMixedComplexπ`: the total mixed complex is
  quasi-isomorphic to its normalized quotient.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, pp. 4-5.
-/

public section

open CategoryTheory Limits HomologicalComplex Simplicial
open ComplexShape (embeddingDownNatDownInt_f)

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace TauCeti.CyclicObject

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

section Total

variable (X : CyclicObject (ChainComplex C ℤ))
  [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)]

/-- **The total mixed complex** of a cyclic object `X` of chain complexes: in degree `n` it is
`⨁_{r + q = n} (X_r)_q`, with differential `b + (-1)^r d` and Connes' operator on every summand. -/
noncomputable abbrev totalMixedComplex : MixedComplex C := X.mixedComplex.total

/-- The inclusion of the summand `(X_r)_q` in degree `n = r + q` of the total mixed complex. -/
noncomputable def ιTotal (r : ℕ) (q n : ℤ) (h : r + q = n) :
    (X.toPrecyclic.obj r).X q ⟶ X.totalMixedComplex.complex.X n :=
  (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv.f q ≫
    HomologicalComplex₂.ιTotal X.mixedComplex.complex (ComplexShape.down ℤ) r q n h

/-- A morphism between terms of `X`, read on the terms of the extended Hochschild complexes, acts on
the summands of the total mixed complex by its components. -/
@[reassoc]
private lemma extendXIso_inv_f_comp_ιTotal {Y : CyclicObject (ChainComplex C ℤ)} {r r' : ℕ}
    (φ : Y.toPrecyclic.obj r ⟶ X.toPrecyclic.obj r') (q n : ℤ) (h : r' + q = n) :
    (Y.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv.f q ≫
        ((Y.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).hom ≫ φ ≫
          (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r')).inv).f q ≫
            HomologicalComplex₂.ιTotal X.mixedComplex.complex (ComplexShape.down ℤ) r' q n h =
      φ.f q ≫ X.ιTotal r' q n h := by
  rw [ιTotal, ← comp_f_assoc, Iso.inv_hom_id_assoc, comp_f, Category.assoc]

/-- The inclusions of the summands turn the inner differential of the bicomplex underlying the mixed
complex into that of `X`. -/
private lemma extendXIso_inv_f_comp_d_comp_ιTotal (r : ℕ) (q q' n : ℤ) (h : r + q' = n) :
    (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv.f q ≫
        (X.mixedComplex.complex.X r).d q q' ≫
          HomologicalComplex₂.ιTotal X.mixedComplex.complex (ComplexShape.down ℤ) r q' n h =
      (X.toPrecyclic.obj r).d q q' ≫ X.ιTotal r q' n h :=
  (X.toPrecyclic.hochschildComplex.extendXIso e
    (embeddingDownNatDownInt_f r)).inv.comm_assoc q q' _

variable {X} in
/-- Morphisms out of a term of the total mixed complex agree if they agree on all summands. -/
@[ext high]
lemma totalMixedComplex_hom_ext {A : C} {n : ℤ} {f g : X.totalMixedComplex.complex.X n ⟶ A}
    (h : ∀ (r : ℕ) (q : ℤ) (hrq : r + q = n), X.ιTotal r q n hrq ≫ f = X.ιTotal r q n hrq ≫ g) :
    f = g := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
  obtain ⟨r, rfl⟩ | hp := (le_or_gt 0 p).imp_left Int.eq_ofNat_of_zero_le
  · have h' := h r q hpq
    simp only [ιTotal, Category.assoc] at h'
    exact (cancel_epi _).1 h'
  · exact ((eval C _ q).map_isZero (X.isZero_mixedComplex_X_of_neg hp)).eq_of_src _ _

/-- In simplicial degree `r + 1`, the differential of the total mixed complex is
`b + (-1)^(r + 1) d`. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_d_succ (r : ℕ) (q n q' n' : ℤ) (h : (r + 1 : ℕ) + q = n)
    (hq : q' + 1 = q) (hn : n' + 1 = n) :
    X.ιTotal (r + 1) q n h ≫ X.totalMixedComplex.complex.d n n' =
      (X.toPrecyclic.hochschildBoundary r).f q ≫ X.ιTotal r q n' (by omega) +
        (r + 1 : ℤ).negOnePow • ((X.toPrecyclic.obj (r + 1)).d q q' ≫
          X.ιTotal (r + 1) q' n' (by omega)) := by
  have h' := X.mixedComplex.ιTotal_total_d (r + 1 : ℕ) q n r q' n' h (by simp) hq hn
  have hd : X.mixedComplex.complex.d (r + 1 : ℕ) r =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f (r + 1))).hom ≫
        X.toPrecyclic.hochschildBoundary r ≫
          (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv := by
    rw [← PrecyclicObject.hochschildComplex_d]
    exact extend_d_eq _ e _ _
  rw [ιTotal, Category.assoc, h', hd, Preadditive.comp_add, extendXIso_inv_f_comp_ιTotal,
    Linear.comp_units_smul, extendXIso_inv_f_comp_d_comp_ιTotal]
  simp

/-- In simplicial degree zero, the differential of the total mixed complex is the inner one. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_d_zero (q q' : ℤ) (hq : q' + 1 = q) :
    X.ιTotal 0 q q (by simp) ≫ X.totalMixedComplex.complex.d q q' =
      (X.toPrecyclic.obj 0).d q q' ≫ X.ιTotal 0 q' q' (by simp) := by
  have h' := X.mixedComplex.ιTotal_total_d (0 : ℕ) q q (-1) q' q' (by simp) (by simp) hq hq
  have hd : (X.mixedComplex.complex.d (0 : ℕ) (-1)).f q = 0 :=
    ((eval C _ q).map_isZero (X.isZero_mixedComplex_X_of_neg (by simp))).eq_of_tgt _ _
  rw [ιTotal, Category.assoc, h', hd]
  rw [zero_comp, zero_add, Linear.comp_units_smul, extendXIso_inv_f_comp_d_comp_ιTotal]
  simp

/-- On every summand, the operator `B` of the total mixed complex is Connes' operator
`(1 - T) s N`. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_B (r : ℕ) (q n m : ℤ) (h : r + q = n) (hm : n + 1 = m) :
    X.ιTotal r q n h ≫ X.totalMixedComplex.B n m =
      ((X.toPrecyclic.cyclicNorm r).asHom ≫ X.extraDegeneracy r ≫
        (1 - X.toPrecyclic.cyclicOperator (r + 1)).asHom).f q ≫
          X.ιTotal (r + 1) q m (by push_cast; omega) := by
  have h' := X.mixedComplex.ιTotal_total_B r q n (r + 1 : ℕ) m h (by simp) (by push_cast; omega)
  rw [ιTotal, Category.assoc, h', mixedComplex_B]
  exact X.extendXIso_inv_f_comp_ιTotal _ q m _

end Total

section Functoriality

variable {X Y Z : CyclicObject (ChainComplex C ℤ)}
  [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal Y.mixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal Z.mixedComplex.complex (ComplexShape.down ℤ)]

/-- The morphism of total mixed complexes induced by a morphism of cyclic objects. -/
noncomputable def totalMixedComplexMap (f : X ⟶ Y) : X.totalMixedComplex ⟶ Y.totalMixedComplex :=
  MixedComplex.totalMap (mixedComplexMap f)

/-- On the summand `(X_r)_q`, the induced morphism is the component of the given one. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalMixedComplexMap (f : X ⟶ Y) (r : ℕ) (q n : ℤ) (h : r + q = n) :
    X.ιTotal r q n h ≫ (totalMixedComplexMap f).hom.f n =
      ((toPrecyclicMap f).app r).f q ≫ Y.ιTotal r q n h := by
  rw [ιTotal, Category.assoc, totalMixedComplexMap, MixedComplex.totalMap_hom,
    HomologicalComplex₂.ιTotal_map, mixedComplexMap_hom,
    extendMap_f _ e (embeddingDownNatDownInt_f r), PrecyclicObject.hochschildComplexMap_f]
  exact Y.extendXIso_inv_f_comp_ιTotal _ q n h

@[simp]
lemma totalMixedComplexMap_id : totalMixedComplexMap (𝟙 X) = 𝟙 X.totalMixedComplex := by
  rw [totalMixedComplexMap, mixedComplexMap_id, MixedComplex.totalMap_id]

@[reassoc]
lemma totalMixedComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalMixedComplexMap (f ≫ g) = totalMixedComplexMap f ≫ totalMixedComplexMap g := by
  simp only [totalMixedComplexMap, mixedComplexMap_comp, MixedComplex.totalMap_comp]

variable (C) in
/-- The total mixed complex, as a functor on cyclic objects of chain complexes. -/
@[expose, simps]
noncomputable def totalMixedComplexFunctor
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    CyclicObject (ChainComplex C ℤ) ⥤ MixedComplex C where
  obj X := X.totalMixedComplex
  map f := totalMixedComplexMap f
  map_comp := totalMixedComplexMap_comp

end Functoriality

section Single

variable (X : CyclicObject C)

-- The terms of `X.map (single C _ 0)` are the stalks on those of `X` by definition.
attribute [local implicit_reducible] CyclicObject.map whiskering Functor.mapMixedComplex

instance hasTotal_map_single_mixedComplex : HomologicalComplex₂.HasTotal
    (X.map (single C (ComplexShape.down ℤ) 0)).mixedComplex.complex (ComplexShape.down ℤ) :=
  have := X.mixedComplex.hasTotal_single_mapMixedComplex_obj
  HomologicalComplex₂.hasTotal_of_iso
    (K := ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj X.mixedComplex).complex)
    ((MixedComplex.forget _).mapIso (X.mapMixedComplexIso (single C (ComplexShape.down ℤ) 0))) _

/-- **The total mixed complex in inner degree zero.** If a cyclic object `X` is regarded as a cyclic
object of chain complexes concentrated in degree zero, then its total mixed complex is the mixed
complex of `X`. -/
noncomputable def totalMixedComplexSingleIso :
    (X.map (single C (ComplexShape.down ℤ) 0)).totalMixedComplex ≅ X.mixedComplex where
  hom := MixedComplex.totalMap (X.mapMixedComplexIso _).inv ≫ X.mixedComplex.totalSingleIso.hom
  inv := X.mixedComplex.totalSingleIso.inv ≫ MixedComplex.totalMap (X.mapMixedComplexIso _).hom
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← MixedComplex.totalMap_comp, Iso.inv_hom_id,
      MixedComplex.totalMap_id]
  inv_hom_id := by
    rw [Category.assoc, ← MixedComplex.totalMap_comp_assoc, Iso.hom_inv_id,
      MixedComplex.totalMap_id, Category.id_comp, Iso.inv_hom_id]

/-- On the only nonzero summand in degree `r`, `totalMixedComplexSingleIso` is the identity of
`X_r`, up to the evaluation of the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalMixedComplexSingleIso_hom (r : ℕ) :
    (X.map (single C (ComplexShape.down ℤ) 0)).ιTotal r 0 r (add_zero _) ≫
        X.totalMixedComplexSingleIso.hom.hom.f r =
      (singleObjXSelf (ComplexShape.down ℤ) 0 (X.toPrecyclic.obj r)).hom ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv := by
  -- The bicomplex underlying the image of `X.mixedComplex` is `X.mixedComplex.complex.singleRow`.
  have h : HomologicalComplex₂.ιTotal
      ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj X.mixedComplex).complex
        (ComplexShape.down ℤ) r 0 r (add_zero _) ≫ X.mixedComplex.totalSingleIso.hom.hom.f r = _ :=
    X.mixedComplex.ιTotal_totalSingleIso_hom r
  rw [totalMixedComplexSingleIso, MixedComplex.comp_hom, comp_f, ιTotal, Category.assoc,
    MixedComplex.totalMap_hom, HomologicalComplex₂.ιTotal_map_assoc, h,
    mapMixedComplexIso_inv_hom_f, ← comp_f_assoc, Iso.inv_hom_id_assoc,
    single_map_f_self (B := X.mixedComplex.complex.X r)]
  simp

/-- The identification of the mixed complex of `X` with a total mixed complex is natural. -/
@[reassoc]
lemma totalMixedComplexSingleIso_hom_naturality {Y : CyclicObject C} (f : X ⟶ Y) :
    totalMixedComplexMap (X := X.map (single C (ComplexShape.down ℤ) 0))
        (Y := Y.map (single C (ComplexShape.down ℤ) 0))
        (((whiskering C _).obj (single C (ComplexShape.down ℤ) 0)).map f) ≫
        Y.totalMixedComplexSingleIso.hom =
      X.totalMixedComplexSingleIso.hom ≫ mixedComplexMap f := by
  rw [totalMixedComplexSingleIso, totalMixedComplexSingleIso, totalMixedComplexMap, Category.assoc,
    ← MixedComplex.totalSingleIso_hom_naturality, ← MixedComplex.totalMap_comp_assoc,
    ← MixedComplex.totalMap_comp_assoc, mapMixedComplexIso_inv_naturality]

end Single

end Preadditive

section Abelian

variable {A : Type*} [Category* A] [Abelian A] (X : CyclicObject (ChainComplex A ℤ))
  [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal X.normalizedMixedComplex.complex (ComplexShape.down ℤ)]

/-- The normalized total mixed complex of a cyclic object of chain complexes: the total mixed
complex of the quotient by the degenerate chains. -/
noncomputable abbrev normalizedTotalMixedComplex : MixedComplex A := X.normalizedMixedComplex.total

/-- The projection of the total mixed complex onto the normalized one. -/
noncomputable def normalizedTotalMixedComplexπ :
    X.totalMixedComplex ⟶ X.normalizedTotalMixedComplex :=
  MixedComplex.totalMap X.normalizedMixedComplexπ

@[simp]
lemma normalizedTotalMixedComplexπ_hom : X.normalizedTotalMixedComplexπ.hom =
    HomologicalComplex₂.total.map X.normalizedMixedComplexπ.hom (ComplexShape.down ℤ) :=
  MixedComplex.totalMap_hom _

/-- The projection onto the normalized total mixed complex is natural. -/
@[reassoc]
lemma normalizedTotalMixedComplexπ_naturality {Y : CyclicObject (ChainComplex A ℤ)}
    [HomologicalComplex₂.HasTotal Y.mixedComplex.complex (ComplexShape.down ℤ)]
    [HomologicalComplex₂.HasTotal Y.normalizedMixedComplex.complex (ComplexShape.down ℤ)]
    (f : X ⟶ Y) :
    X.normalizedTotalMixedComplexπ ≫ MixedComplex.totalMap (normalizedMixedComplexMap f) =
      totalMixedComplexMap f ≫ Y.normalizedTotalMixedComplexπ := by
  rw [normalizedTotalMixedComplexπ, normalizedTotalMixedComplexπ, totalMixedComplexMap,
    ← MixedComplex.totalMap_comp, ← MixedComplex.totalMap_comp, normalizedMixedComplexπ_naturality]

/-- The projection onto the normalized total mixed complex is a homotopy equivalence of the
underlying complexes. -/
noncomputable def normalizedTotalMixedComplexHomotopyEquiv :
    HomotopyEquiv X.totalMixedComplex.complex X.normalizedTotalMixedComplex.complex :=
  X.normalizedMixedComplexHomotopyEquiv.totalMap (ComplexShape.down ℤ)

@[simp]
lemma normalizedTotalMixedComplexHomotopyEquiv_hom :
    X.normalizedTotalMixedComplexHomotopyEquiv.hom = X.normalizedTotalMixedComplexπ.hom := by
  rw [normalizedTotalMixedComplexπ_hom, ← normalizedMixedComplexHomotopyEquiv_hom]
  exact HomotopyEquiv.totalMap_hom ..

/-- **The normalization theorem** for total mixed complexes: the projection onto the normalized
total mixed complex is a quasi-isomorphism. -/
lemma quasiIso_normalizedTotalMixedComplexπ :
    MixedComplex.quasiIso A X.normalizedTotalMixedComplexπ := by
  rw [MixedComplex.mem_quasiIso_iff, ← normalizedTotalMixedComplexHomotopyEquiv_hom]
  infer_instance

end Abelian

end TauCeti.CyclicObject
