/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Total
public import TauCeti.AlgebraicTopology.CyclicObject.Map
public import TauCeti.AlgebraicTopology.CyclicObject.Normalized
import TauCeti.Algebra.Homology.TotalComplex.Basic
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
* `TauCeti.CyclicObject.normalizedTotalMixedComplex`: its quotient by the degenerate chains, with
  the inclusions `TauCeti.CyclicObject.ιNormalizedTotal` of the summands `(N[X]_r)_q`.
* `TauCeti.CyclicObject.normalizedTotalMixedComplexDesc`: a morphism out of the total mixed complex
  which vanishes on the degeneracies factors through this quotient.
* `TauCeti.CyclicObject.normalizedTotalMixedComplexFunctor`: the functoriality of the normalized
  total mixed complex in `X`.
* `TauCeti.CyclicObject.totalMixedComplexSingleIso`: for a cyclic object placed in inner degree
  zero, the total mixed complex is the mixed complex.

## Main results

* `TauCeti.CyclicObject.ιTotal_totalMixedComplex_d_succ`,
  `TauCeti.CyclicObject.ιTotal_totalMixedComplex_B`: the operators on a summand.
* `TauCeti.CyclicObject.ιNormalizedTotal_normalizedTotalMixedComplex_d_succ`,
  `TauCeti.CyclicObject.ιNormalizedTotal_normalizedTotalMixedComplex_B`: the operators on a summand
  of the normalized quotient, where `B` is `s N`.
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

variable {C : Type*} [Category* C] [Preadditive C]

section Summands

/-! ### Summands of a bicomplex whose columns are identified with other complexes

The columns of the bicomplexes in this file are terms of extensions by zero, and are identified with
terms of `X` or of its normalized Moore complex. The lemmas of this section carry the formulas on
the summands of a total complex over such identifications. -/

variable {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
  [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]
  {M : MixedComplex (ChainComplex C ℤ)}
  [HomologicalComplex₂.HasTotal M.complex (ComplexShape.down ℤ)] {V W : ChainComplex C ℤ}

private lemma inv_f_comp_f_comp_ιTotal {U : ChainComplex C ℤ} {p : ℤ} (α : U ≅ V) (β : L.X p ≅ W)
    {φ : U ⟶ L.X p} {ψ : V ⟶ W} (h : φ = α.hom ≫ ψ ≫ β.inv) (q n : ℤ) (hn : p + q = n) :
    α.inv.f q ≫ φ.f q ≫ L.ιTotal (ComplexShape.down ℤ) p q n hn =
      ψ.f q ≫ β.inv.f q ≫ L.ιTotal (ComplexShape.down ℤ) p q n hn := by
  rw [h, ← comp_f_assoc, Iso.inv_hom_id_assoc, comp_f, Category.assoc]

private lemma inv_f_comp_ιTotal_map {φ : K ⟶ L} {p : ℤ} (α : K.X p ≅ V) (β : L.X p ≅ W)
    {ψ : V ⟶ W} (h : φ.f p = α.hom ≫ ψ ≫ β.inv) (q n : ℤ) (hn : p + q = n) :
    (α.inv.f q ≫ K.ιTotal (ComplexShape.down ℤ) p q n hn) ≫
        (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)).f n =
      ψ.f q ≫ β.inv.f q ≫ L.ιTotal (ComplexShape.down ℤ) p q n hn := by
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, inv_f_comp_f_comp_ιTotal α β h]

private lemma inv_f_comp_ιTotal_total_d_succ {r : ℕ} (α : M.complex.X (r + 1 : ℕ) ≅ V)
    (β : M.complex.X r ≅ W) {b : V ⟶ W} (hb : M.complex.d (r + 1 : ℕ) r = α.hom ≫ b ≫ β.inv)
    (q n q' n' : ℤ) (h : (r + 1 : ℕ) + q = n) (hq : q' + 1 = q) (hn : n' + 1 = n) :
    (α.inv.f q ≫ HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (r + 1 : ℕ) q n h) ≫
        M.total.complex.d n n' =
      b.f q ≫ β.inv.f q ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) r q n' (by simp; omega) +
        (r + 1 : ℤ).negOnePow • (V.d q q' ≫ α.inv.f q' ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (r + 1 : ℕ) q' n'
            (by simp; omega)) := by
  rw [Category.assoc, M.ιTotal_total_d (r + 1 : ℕ) q n r q' n' h (by simp) hq hn,
    Preadditive.comp_add, inv_f_comp_f_comp_ιTotal α β hb, Linear.comp_units_smul,
    α.inv.comm_assoc]
  simp

private lemma inv_f_comp_ιTotal_total_d_zero (hM : IsZero (M.complex.X (-1)))
    (α : M.complex.X (0 : ℕ) ≅ V) (q q' : ℤ) :
    (α.inv.f q ≫ HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (0 : ℕ) q q
        (by simp)) ≫ M.total.complex.d q q' =
      V.d q q' ≫ α.inv.f q' ≫
        HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (0 : ℕ) q' q' (by simp) := by
  by_cases hq : q' + 1 = q
  · have hd : (M.complex.d (0 : ℕ) (-1)).f q = 0 := ((eval C _ q).map_isZero hM).eq_of_tgt _ _
    rw [Category.assoc, M.ιTotal_total_d (0 : ℕ) q q (-1) q' q' (by simp) (by simp) hq hq, hd,
      zero_comp, zero_add, Linear.comp_units_smul, α.inv.comm_assoc]
    simp
  · rw [M.total.complex.shape _ _ hq, V.shape _ _ hq, comp_zero, zero_comp]

private lemma inv_f_comp_ιTotal_total_B {r : ℕ} (α : M.complex.X r ≅ V)
    (β : M.complex.X (r + 1 : ℕ) ≅ W) {b : V ⟶ W} (hb : M.B r (r + 1 : ℕ) = α.hom ≫ b ≫ β.inv)
    (q n m : ℤ) (h : r + q = n) (hm : n + 1 = m) :
    (α.inv.f q ≫ HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) r q n h) ≫
        M.total.B n m =
      b.f q ≫ β.inv.f q ≫
        HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (r + 1 : ℕ) q m
          (by simp; omega) := by
  rw [Category.assoc, M.ιTotal_total_B r q n (r + 1 : ℕ) m h (by push_cast; omega),
    inv_f_comp_f_comp_ιTotal α β hb]

end Summands

variable [HasZeroObject C]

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

/-- The inclusion of a summand is that of the total complex of the bicomplex underlying the mixed
complex, up to the identification of its column with a term of `X`. -/
lemma ιTotal_def (r : ℕ) (q n : ℤ) (h : r + q = n) : X.ιTotal r q n h =
    (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv.f q ≫
      HomologicalComplex₂.ιTotal X.mixedComplex.complex (ComplexShape.down ℤ) r q n h := (rfl)

variable {X} in
/-- Morphisms out of a term of the total mixed complex agree if they agree on all summands. -/
@[ext high]
lemma totalMixedComplex_hom_ext {A : C} {n : ℤ} {f g : X.totalMixedComplex.complex.X n ⟶ A}
    (h : ∀ (r : ℕ) (q : ℤ) (hrq : r + q = n), X.ιTotal r q n hrq ≫ f = X.ιTotal r q n hrq ≫ g) :
    f = g :=
  HomologicalComplex₂.total.hom_ext_of_isZero Nat.cast
    (fun p hp ↦ X.isZero_mixedComplex_X_of_neg (by have := hp p.toNat; omega)) fun r q hrq ↦ by
      simpa only [ιTotal_def, Category.assoc, cancel_epi] using h r q hrq

/-- In simplicial degree `r + 1`, the differential of the total mixed complex is
`b + (-1)^(r + 1) d`. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_d_succ (r : ℕ) (q n q' n' : ℤ) (h : (r + 1 : ℕ) + q = n)
    (hq : q' + 1 = q) (hn : n' + 1 = n) :
    X.ιTotal (r + 1) q n h ≫ X.totalMixedComplex.complex.d n n' =
      (X.toPrecyclic.hochschildBoundary r).f q ≫ X.ιTotal r q n' (by omega) +
        (r + 1 : ℤ).negOnePow • ((X.toPrecyclic.obj (r + 1)).d q q' ≫
          X.ιTotal (r + 1) q' n' (by omega)) := by
  simp only [ιTotal_def]
  exact inv_f_comp_ιTotal_total_d_succ _ _ (X.mixedComplex_d r) q n q' n' h hq hn

/-- In simplicial degree zero, the differential of the total mixed complex is the inner one. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_d_zero (q q' : ℤ) :
    X.ιTotal 0 q q (by simp) ≫ X.totalMixedComplex.complex.d q q' =
      (X.toPrecyclic.obj 0).d q q' ≫ X.ιTotal 0 q' q' (by simp) := by
  simp only [ιTotal_def]
  exact inv_f_comp_ιTotal_total_d_zero (X.isZero_mixedComplex_X_of_neg (by simp)) _ q q'

/-- On every summand, the operator `B` of the total mixed complex is Connes' operator
`(1 - T) s N`. -/
@[reassoc]
lemma ιTotal_totalMixedComplex_B (r : ℕ) (q n m : ℤ) (h : r + q = n) (hm : n + 1 = m) :
    X.ιTotal r q n h ≫ X.totalMixedComplex.B n m =
      ((X.toPrecyclic.cyclicNorm r).asHom ≫ X.extraDegeneracy r ≫
        (1 - X.toPrecyclic.cyclicOperator (r + 1)).asHom).f q ≫
          X.ιTotal (r + 1) q m (by push_cast; omega) := by
  simp only [ιTotal_def]
  exact inv_f_comp_ιTotal_total_B _ _ (X.mixedComplex_B r) q n m h hm

omit [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)] in
/-- Vanishing in nonzero internal degrees passes to the mixed complex taken in the cyclic
direction. -/
private lemma isZero_mixedComplex_X_X
    (hX : ∀ (n : ℕ) (q : ℤ), q ≠ 0 → IsZero ((X.toPrecyclic.obj n).X q))
    (p q : ℤ) (hq : q ≠ 0) : IsZero ((X.mixedComplex.complex.X p).X q) := by
  obtain ⟨n, rfl⟩ | hp := (le_or_gt 0 p).imp_left Int.eq_ofNat_of_zero_le
  · exact (hX n q hq).of_iso ((eval C (ComplexShape.down ℤ) q).mapIso
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)))
  · exact (eval C (ComplexShape.down ℤ) q).map_isZero (X.isZero_mixedComplex_X_of_neg hp)

/-- If every term of a cyclic object is internally concentrated in degree zero, its total mixed
complex is the ordinary cyclic mixed complex of its degree-zero terms. -/
noncomputable def totalMixedComplexIsoOfIsZero
    (hX : ∀ (n : ℕ) (q : ℤ), q ≠ 0 → IsZero ((X.toPrecyclic.obj n).X q)) :
    X.totalMixedComplex ≅ (X.map (eval C (ComplexShape.down ℤ) 0)).mixedComplex :=
  (X.mixedComplex.evalZeroIsoTotal (X.isZero_mixedComplex_X_X hX)).symm ≪≫
    X.mapMixedComplexIso (eval C (ComplexShape.down ℤ) 0)

end Total

section Functoriality

variable {X Y Z : CyclicObject (ChainComplex C ℤ)}
  [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal Y.mixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal Z.mixedComplex.complex (ComplexShape.down ℤ)]

/-- The morphism of total mixed complexes induced by a morphism of cyclic objects. -/
noncomputable def totalMixedComplexMap (f : X ⟶ Y) : X.totalMixedComplex ⟶ Y.totalMixedComplex :=
  MixedComplex.totalMap (mixedComplexMap f)

/-- The induced morphism of total mixed complexes is that of the induced morphism of mixed complexes
of chain complexes. -/
lemma totalMixedComplexMap_def (f : X ⟶ Y) :
    totalMixedComplexMap f = MixedComplex.totalMap (mixedComplexMap f) := (rfl)

/-- On the summand `(X_r)_q`, the induced morphism is the component of the given one. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalMixedComplexMap (f : X ⟶ Y) (r : ℕ) (q n : ℤ) (h : r + q = n) :
    X.ιTotal r q n h ≫ (totalMixedComplexMap f).hom.f n =
      ((toPrecyclicMap f).app r).f q ≫ Y.ιTotal r q n h := by
  rw [totalMixedComplexMap_def, MixedComplex.totalMap_hom, ιTotal_def, ιTotal_def]
  exact inv_f_comp_ιTotal_map _ _ (mixedComplexMap_hom_f f r) q n h

@[simp]
lemma totalMixedComplexMap_id : totalMixedComplexMap (𝟙 X) = 𝟙 X.totalMixedComplex := by
  rw [totalMixedComplexMap_def, mixedComplexMap_id, MixedComplex.totalMap_id]

@[reassoc]
lemma totalMixedComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalMixedComplexMap (f ≫ g) = totalMixedComplexMap f ≫ totalMixedComplexMap g := by
  simp only [totalMixedComplexMap_def, mixedComplexMap_comp, MixedComplex.totalMap_comp]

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

/-- The total mixed complex functor is the mixed complex functor followed by the total mixed complex
functor of mixed complexes of chain complexes. -/
lemma totalMixedComplexFunctor_eq
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    totalMixedComplexFunctor C = mixedComplexFunctor _ ⋙ MixedComplex.totalFunctor C :=
  -- `totalMixedComplexMap f` is `totalMap (mixedComplexMap f)` by definition.
  (rfl)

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

/-- The isomorphism `totalMixedComplexSingleIso` is induced by the comparison `mapMixedComplexIso`
for the functor `single C _ 0`, followed by `MixedComplex.totalSingleIso`. -/
lemma totalMixedComplexSingleIso_hom : X.totalMixedComplexSingleIso.hom =
    MixedComplex.totalMap (X.mapMixedComplexIso _).inv ≫ X.mixedComplex.totalSingleIso.hom := (rfl)

/-- The inverse of `totalMixedComplexSingleIso` is that of `MixedComplex.totalSingleIso`, followed
by the morphism induced by `mapMixedComplexIso`. -/
lemma totalMixedComplexSingleIso_inv : X.totalMixedComplexSingleIso.inv =
    X.mixedComplex.totalSingleIso.inv ≫ MixedComplex.totalMap (X.mapMixedComplexIso _).hom := (rfl)

/-- On the only nonzero summand in degree `r`, `totalMixedComplexSingleIso` is the identity of
`X_r`, up to the evaluation of the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalMixedComplexSingleIso_hom (r : ℕ) :
    (X.map (single C (ComplexShape.down ℤ) 0)).ιTotal r 0 r (add_zero _) ≫
        X.totalMixedComplexSingleIso.hom.hom.f r =
      (singleObjXSelf (ComplexShape.down ℤ) 0 (X.toPrecyclic.obj r)).hom ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv := by
  -- The evaluation of a stalk at zero is natural.
  have h : ((single C (ComplexShape.down ℤ) 0).map (X.toPrecyclic.hochschildComplex.extendXIso e
        (embeddingDownNatDownInt_f r)).inv).f 0 ≫
      (singleObjXSelf (ComplexShape.down ℤ) 0 (X.mixedComplex.complex.X r)).hom =
      (singleObjXSelf (ComplexShape.down ℤ) 0 (X.toPrecyclic.obj r)).hom ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).inv := by
    rw [single_map_f_self (B := X.mixedComplex.complex.X r)]
    simp
  simpa [totalMixedComplexSingleIso_hom, ιTotal_def] using h

/-- In degree `r`, the inverse of `totalMixedComplexSingleIso` is the inclusion of the only nonzero
summand, up to the evaluation of the stalk at zero. -/
@[simp]
lemma totalMixedComplexSingleIso_inv_hom_f (r : ℕ) : X.totalMixedComplexSingleIso.inv.hom.f r =
    (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f r)).hom ≫
      (singleObjXSelf (ComplexShape.down ℤ) 0 (X.toPrecyclic.obj r)).inv ≫
        (X.map (single C (ComplexShape.down ℤ) 0)).ιTotal r 0 r (add_zero _) := by
  have h : X.totalMixedComplexSingleIso.hom.hom.f r ≫ X.totalMixedComplexSingleIso.inv.hom.f r =
      𝟙 _ := by
    rw [← comp_f, ← MixedComplex.comp_hom, Iso.hom_inv_id, MixedComplex.id_hom, id_f]
  have h' := X.ιTotal_totalMixedComplexSingleIso_hom_assoc r
    (X.totalMixedComplexSingleIso.inv.hom.f r)
  rw [h, Category.comp_id] at h'
  rw [h', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The identification of the mixed complex of `X` with a total mixed complex is natural. -/
@[reassoc]
lemma totalMixedComplexSingleIso_hom_naturality {Y : CyclicObject C} (f : X ⟶ Y) :
    totalMixedComplexMap (X := X.map (single C (ComplexShape.down ℤ) 0))
        (Y := Y.map (single C (ComplexShape.down ℤ) 0))
        (((whiskering C _).obj (single C (ComplexShape.down ℤ) 0)).map f) ≫
        Y.totalMixedComplexSingleIso.hom =
      X.totalMixedComplexSingleIso.hom ≫ mixedComplexMap f := by
  rw [totalMixedComplexSingleIso_hom, totalMixedComplexSingleIso_hom, totalMixedComplexMap_def,
    Category.assoc, ← MixedComplex.totalSingleIso_hom_naturality,
    ← MixedComplex.totalMap_comp_assoc, ← MixedComplex.totalMap_comp_assoc,
    mapMixedComplexIso_inv_naturality]

end Single

end Preadditive

section Abelian

variable {A : Type*} [Category* A] [Abelian A] (X : CyclicObject (ChainComplex A ℤ))
  [HomologicalComplex₂.HasTotal X.normalizedMixedComplex.complex (ComplexShape.down ℤ)]

/-- The normalized total mixed complex of a cyclic object of chain complexes: the total mixed
complex of the quotient by the degenerate chains. -/
noncomputable abbrev normalizedTotalMixedComplex : MixedComplex A := X.normalizedMixedComplex.total

/-- The inclusion of the summand `(N[X]_r)_q` in degree `n = r + q` of the normalized total mixed
complex, where `N[X]` is the normalized Moore complex. -/
noncomputable def ιNormalizedTotal (r : ℕ) (q n : ℤ) (h : r + q = n) :
    (((AlgebraicTopology.normalizedMooreComplex _).obj X.toSimplicial).X r).X q ⟶
      X.normalizedTotalMixedComplex.complex.X n :=
  (X.normalizedMixedComplexXIso r).inv.f q ≫
    HomologicalComplex₂.ιTotal X.normalizedMixedComplex.complex (ComplexShape.down ℤ) r q n h

/-- The inclusion of a summand is that of the total complex of the bicomplex underlying the
normalized mixed complex, up to `normalizedMixedComplexXIso`. -/
lemma ιNormalizedTotal_def (r : ℕ) (q n : ℤ) (h : r + q = n) : X.ιNormalizedTotal r q n h =
    (X.normalizedMixedComplexXIso r).inv.f q ≫
      HomologicalComplex₂.ιTotal X.normalizedMixedComplex.complex (ComplexShape.down ℤ) r q n h :=
  (rfl)

variable {X} in
/-- Morphisms out of a term of the normalized total mixed complex agree if they agree on all
summands. -/
@[ext high]
lemma normalizedTotalMixedComplex_hom_ext {T : A} {n : ℤ}
    {f g : X.normalizedTotalMixedComplex.complex.X n ⟶ T}
    (h : ∀ (r : ℕ) (q : ℤ) (hrq : r + q = n),
      X.ιNormalizedTotal r q n hrq ≫ f = X.ιNormalizedTotal r q n hrq ≫ g) : f = g :=
  HomologicalComplex₂.total.hom_ext_of_isZero Nat.cast
    (fun p hp ↦ X.isZero_normalizedMixedComplex_X_of_neg (by have := hp p.toNat; omega))
    fun r q hrq ↦ by
      simpa only [ιNormalizedTotal_def, Category.assoc, cancel_epi] using h r q hrq

/-- In simplicial degree `r + 1`, the differential of the normalized total mixed complex is
`b + (-1)^(r + 1) d`, where `b` is the differential of the normalized Moore complex. -/
@[reassoc]
lemma ιNormalizedTotal_normalizedTotalMixedComplex_d_succ (r : ℕ) (q n q' n' : ℤ)
    (h : (r + 1 : ℕ) + q = n) (hq : q' + 1 = q) (hn : n' + 1 = n) :
    X.ιNormalizedTotal (r + 1) q n h ≫ X.normalizedTotalMixedComplex.complex.d n n' =
      (((AlgebraicTopology.normalizedMooreComplex _).obj X.toSimplicial).d (r + 1) r).f q ≫
          X.ιNormalizedTotal r q n' (by omega) +
        (r + 1 : ℤ).negOnePow •
          ((((AlgebraicTopology.normalizedMooreComplex _).obj X.toSimplicial).X (r + 1)).d q q' ≫
            X.ιNormalizedTotal (r + 1) q' n' (by omega)) := by
  simp only [ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_total_d_succ _ _ (X.normalizedMixedComplex_d r) q n q' n' h hq hn

/-- In simplicial degree zero, the differential of the normalized total mixed complex is the inner
one. -/
@[reassoc]
lemma ιNormalizedTotal_normalizedTotalMixedComplex_d_zero (q q' : ℤ) :
    X.ιNormalizedTotal 0 q q (by simp) ≫ X.normalizedTotalMixedComplex.complex.d q q' =
      (((AlgebraicTopology.normalizedMooreComplex _).obj X.toSimplicial).X 0).d q q' ≫
        X.ιNormalizedTotal 0 q' q' (by simp) := by
  simp only [ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_total_d_zero (X.isZero_normalizedMixedComplex_X_of_neg (by simp)) _ q q'

/-- On every summand, the operator `B` of the normalized total mixed complex is `s N`, on
representatives in the normalized Moore complex. -/
@[reassoc]
lemma ιNormalizedTotal_normalizedTotalMixedComplex_B (r : ℕ) (q n m : ℤ) (h : r + q = n)
    (hm : n + 1 = m) :
    X.ιNormalizedTotal r q n h ≫ X.normalizedTotalMixedComplex.B n m =
      (X.normalizedRetract.i.f r ≫ (X.toPrecyclic.cyclicNorm r).asHom ≫ X.extraDegeneracy r ≫
        X.normalizedRetract.r.f (r + 1)).f q ≫
          X.ιNormalizedTotal (r + 1) q m (by push_cast; omega) := by
  simp only [ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_total_B _ _ (X.normalizedMixedComplex_B r) q n m h hm

section Map

variable {X} {Y Z : CyclicObject (ChainComplex A ℤ)}
  [HomologicalComplex₂.HasTotal Y.normalizedMixedComplex.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal Z.normalizedMixedComplex.complex (ComplexShape.down ℤ)]

/-- The morphism of normalized total mixed complexes induced by a morphism of cyclic objects. -/
noncomputable def normalizedTotalMixedComplexMap (f : X ⟶ Y) :
    X.normalizedTotalMixedComplex ⟶ Y.normalizedTotalMixedComplex :=
  MixedComplex.totalMap (normalizedMixedComplexMap f)

/-- The induced morphism of normalized total mixed complexes is that of the induced morphism of
normalized mixed complexes of chain complexes. -/
lemma normalizedTotalMixedComplexMap_def (f : X ⟶ Y) :
    normalizedTotalMixedComplexMap f = MixedComplex.totalMap (normalizedMixedComplexMap f) := (rfl)

/-- On the summand `(N[X]_r)_q`, the induced morphism is the component of the induced morphism of
normalized Moore complexes. -/
@[reassoc (attr := simp)]
lemma ιNormalizedTotal_normalizedTotalMixedComplexMap (f : X ⟶ Y) (r : ℕ) (q n : ℤ)
    (h : r + q = n) :
    X.ιNormalizedTotal r q n h ≫ (normalizedTotalMixedComplexMap f).hom.f n =
      (((AlgebraicTopology.normalizedMooreComplex _).map f.toSimplicial).f r).f q ≫
        Y.ιNormalizedTotal r q n h := by
  rw [normalizedTotalMixedComplexMap_def, MixedComplex.totalMap_hom, ιNormalizedTotal_def,
    ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_map _ _ (normalizedMixedComplexMap_hom_f f r) q n h

@[simp]
lemma normalizedTotalMixedComplexMap_id :
    normalizedTotalMixedComplexMap (𝟙 X) = 𝟙 X.normalizedTotalMixedComplex := by
  rw [normalizedTotalMixedComplexMap_def, normalizedMixedComplexMap_id, MixedComplex.totalMap_id]

@[reassoc]
lemma normalizedTotalMixedComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    normalizedTotalMixedComplexMap (f ≫ g) =
      normalizedTotalMixedComplexMap f ≫ normalizedTotalMixedComplexMap g := by
  simp only [normalizedTotalMixedComplexMap_def, normalizedMixedComplexMap_comp,
    MixedComplex.totalMap_comp]

variable (A) in
/-- The normalized total mixed complex, as a functor on cyclic objects of chain complexes. -/
@[expose, simps]
noncomputable def normalizedTotalMixedComplexFunctor
    [∀ K : HomologicalComplex₂ A (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    CyclicObject (ChainComplex A ℤ) ⥤ MixedComplex A where
  obj X := X.normalizedTotalMixedComplex
  map f := normalizedTotalMixedComplexMap f
  map_comp := normalizedTotalMixedComplexMap_comp

/-- The normalized total mixed complex functor is the normalized mixed complex functor followed by
the total mixed complex functor of mixed complexes of chain complexes. -/
lemma normalizedTotalMixedComplexFunctor_eq
    [∀ K : HomologicalComplex₂ A (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    normalizedTotalMixedComplexFunctor A =
      normalizedMixedComplexFunctor _ ⋙ MixedComplex.totalFunctor A :=
  -- `normalizedTotalMixedComplexMap f` is `totalMap (normalizedMixedComplexMap f)` by definition.
  (rfl)

end Map

variable [HomologicalComplex₂.HasTotal X.mixedComplex.complex (ComplexShape.down ℤ)]

/-- The projection of the total mixed complex onto the normalized one. -/
noncomputable def normalizedTotalMixedComplexπ :
    X.totalMixedComplex ⟶ X.normalizedTotalMixedComplex :=
  MixedComplex.totalMap X.normalizedMixedComplexπ

/-- The projection onto the normalized total mixed complex is the morphism of total mixed complexes
induced by `normalizedMixedComplexπ`. -/
lemma normalizedTotalMixedComplexπ_def :
    X.normalizedTotalMixedComplexπ = MixedComplex.totalMap X.normalizedMixedComplexπ := (rfl)

/-- The chain map underlying the projection is the map of total complexes induced by
`normalizedMixedComplexπ`. -/
lemma normalizedTotalMixedComplexπ_hom : X.normalizedTotalMixedComplexπ.hom =
    HomologicalComplex₂.total.map X.normalizedMixedComplexπ.hom (ComplexShape.down ℤ) := by
  rw [normalizedTotalMixedComplexπ_def, MixedComplex.totalMap_hom]

/-- On the summand `(X_r)_q`, the projection onto the normalized total mixed complex is that of
`X_r` onto the term `N[X]_r` of the normalized Moore complex. -/
@[reassoc (attr := simp)]
lemma ιTotal_normalizedTotalMixedComplexπ (r : ℕ) (q n : ℤ) (h : r + q = n) :
    X.ιTotal r q n h ≫ X.normalizedTotalMixedComplexπ.hom.f n =
      (X.normalizedRetract.r.f r).f q ≫ X.ιNormalizedTotal r q n h := by
  rw [normalizedTotalMixedComplexπ_hom, ιTotal_def, ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_map _ _ (X.normalizedMixedComplexπ_hom_f r) q n h

/-- The projection onto the normalized total mixed complex is natural. -/
@[reassoc]
lemma normalizedTotalMixedComplexπ_naturality {Y : CyclicObject (ChainComplex A ℤ)}
    [HomologicalComplex₂.HasTotal Y.mixedComplex.complex (ComplexShape.down ℤ)]
    [HomologicalComplex₂.HasTotal Y.normalizedMixedComplex.complex (ComplexShape.down ℤ)]
    (f : X ⟶ Y) :
    X.normalizedTotalMixedComplexπ ≫ normalizedTotalMixedComplexMap f =
      totalMixedComplexMap f ≫ Y.normalizedTotalMixedComplexπ := by
  simp only [normalizedTotalMixedComplexπ_def, totalMixedComplexMap_def,
    normalizedTotalMixedComplexMap_def, ← MixedComplex.totalMap_comp,
    normalizedMixedComplexπ_naturality]

/-- The projection onto the normalized total mixed complex is a homotopy equivalence of the
underlying complexes. -/
noncomputable def normalizedTotalMixedComplexHomotopyEquiv :
    HomotopyEquiv X.totalMixedComplex.complex X.normalizedTotalMixedComplex.complex :=
  X.normalizedMixedComplexHomotopyEquiv.totalMap (ComplexShape.down ℤ)

@[simp]
lemma normalizedTotalMixedComplexHomotopyEquiv_hom :
    X.normalizedTotalMixedComplexHomotopyEquiv.hom = X.normalizedTotalMixedComplexπ.hom := by
  rw [normalizedTotalMixedComplexπ_hom, ← normalizedMixedComplexHomotopyEquiv_hom]
  -- `normalizedTotalMixedComplexHomotopyEquiv` is by definition a `HomotopyEquiv.totalMap`.
  exact HomotopyEquiv.totalMap_hom ..

/-- The inverse of `normalizedTotalMixedComplexHomotopyEquiv` is induced by that of
`normalizedMixedComplexHomotopyEquiv`. -/
lemma normalizedTotalMixedComplexHomotopyEquiv_inv :
    X.normalizedTotalMixedComplexHomotopyEquiv.inv =
      HomologicalComplex₂.total.map X.normalizedMixedComplexHomotopyEquiv.inv
        (ComplexShape.down ℤ) :=
  -- as above
  HomotopyEquiv.totalMap_inv ..

/-- On the summand `(N[X]_r)_q`, the inverse of `normalizedTotalMixedComplexHomotopyEquiv` is the
inclusion of the normalized Moore complex. -/
@[reassoc (attr := simp)]
lemma ιNormalizedTotal_normalizedTotalMixedComplexHomotopyEquiv_inv (r : ℕ) (q n : ℤ)
    (h : r + q = n) :
    X.ιNormalizedTotal r q n h ≫ X.normalizedTotalMixedComplexHomotopyEquiv.inv.f n =
      (X.normalizedRetract.i.f r).f q ≫ X.ιTotal r q n h := by
  rw [normalizedTotalMixedComplexHomotopyEquiv_inv, ιTotal_def, ιNormalizedTotal_def]
  exact inv_f_comp_ιTotal_map _ _ (X.normalizedMixedComplexHomotopyEquiv_inv_f r) q n h

/-- The inverse of `normalizedTotalMixedComplexHomotopyEquiv` is a section of the projection. -/
@[reassoc (attr := simp)]
lemma normalizedTotalMixedComplexHomotopyEquiv_inv_comp_π_hom :
    X.normalizedTotalMixedComplexHomotopyEquiv.inv ≫ X.normalizedTotalMixedComplexπ.hom = 𝟙 _ := by
  rw [normalizedTotalMixedComplexHomotopyEquiv_inv, normalizedTotalMixedComplexπ_hom,
    ← HomologicalComplex₂.total.map_comp, normalizedMixedComplexHomotopyEquiv_inv_comp_π_hom]
  -- The complex underlying `MixedComplex.total` is the total complex by definition
  -- (`MixedComplex.total_complex`).
  exact HomologicalComplex₂.total.map_id _ _

instance : Epi X.normalizedTotalMixedComplexπ.hom :=
  SplitEpi.epi ⟨_, X.normalizedTotalMixedComplexHomotopyEquiv_inv_comp_π_hom⟩

instance : Epi X.normalizedTotalMixedComplexπ :=
  -- `forget A` sends a morphism to the underlying chain map by definition (`forget_map`).
  (MixedComplex.forget A).epi_of_epi_map (inferInstanceAs (Epi X.normalizedTotalMixedComplexπ.hom))

/-- The projection onto the normalized total mixed complex vanishes on the degeneracies. -/
@[reassoc]
lemma σ_f_comp_ιTotal_normalizedTotalMixedComplexπ (r : ℕ) (i : Fin (r + 1)) (q n : ℤ)
    (h : (r + 1 : ℕ) + q = n) :
    (X.toSimplicial.σ i).f q ≫ X.ιTotal (r + 1) q n h ≫ X.normalizedTotalMixedComplexπ.hom.f n =
      0 := by
  rw [ιTotal_normalizedTotalMixedComplexπ, normalizedRetract_r_f, ← comp_f_assoc,
    (AlgebraicTopology.DoldKan.degeneraciesVanish_normalizedMooreComplexRetract_r_f _ _).σ_comp,
    zero_f, zero_comp]

section Desc

variable {X} {M : MixedComplex A} (f : X.totalMixedComplex ⟶ M)
  (hf : ∀ (r : ℕ) (i : Fin (r + 1)) (q n : ℤ) (h : (r + 1 : ℕ) + q = n),
    (X.toSimplicial.σ i).f q ≫ X.ιTotal (r + 1) q n h ≫ f.hom.f n = 0)

include hf in
private lemma normalizedTotalMixedComplexπ_hom_comp_inv_comp :
    X.normalizedTotalMixedComplexπ.hom ≫ X.normalizedTotalMixedComplexHomotopyEquiv.inv ≫ f.hom =
      f.hom := by
  ext n r q h
  rw [comp_f, comp_f, ιTotal_normalizedTotalMixedComplexπ_assoc,
    ιNormalizedTotal_normalizedTotalMixedComplexHomotopyEquiv_inv_assoc, normalizedRetract_r_f,
    normalizedRetract_i_f]
  refine (AlgebraicTopology.DoldKan.map_normalizedMooreComplexRetract_r_f_i_f_comp_eq_self_iff
    (eval A _ q) _).2 ?_
  cases r with
  | zero => simp
  | succ r =>
    -- The degeneracies of the simplicial object of the terms of degree `q` are by definition the
    -- components of those of `X` (`SimplicialObject.whiskering_obj_obj_σ`).
    exact (AlgebraicTopology.DoldKan.degeneraciesVanish_succ_iff _).2 (hf r · q n h)

/-- The normalized total mixed complex is the quotient by the degenerate chains: a morphism out of
the total mixed complex of a cyclic object which vanishes on the degeneracies factors through it. -/
noncomputable def normalizedTotalMixedComplexDesc : X.normalizedTotalMixedComplex ⟶ M :=
  MixedComplex.descOfSection X.normalizedTotalMixedComplexπ
    X.normalizedTotalMixedComplexHomotopyEquiv.inv
    X.normalizedTotalMixedComplexHomotopyEquiv_inv_comp_π_hom f
    (normalizedTotalMixedComplexπ_hom_comp_inv_comp f hf)

@[reassoc (attr := simp)]
lemma normalizedTotalMixedComplexπ_desc :
    X.normalizedTotalMixedComplexπ ≫ normalizedTotalMixedComplexDesc f hf = f := by
  rw [normalizedTotalMixedComplexDesc, MixedComplex.comp_descOfSection]

end Desc

/-- **The normalization theorem** for total mixed complexes: the projection onto the normalized
total mixed complex is a quasi-isomorphism. -/
lemma quasiIso_normalizedTotalMixedComplexπ :
    MixedComplex.quasiIso A X.normalizedTotalMixedComplexπ := by
  rw [MixedComplex.mem_quasiIso_iff, ← normalizedTotalMixedComplexHomotopyEquiv_hom]
  infer_instance

end Abelian

end TauCeti.CyclicObject
