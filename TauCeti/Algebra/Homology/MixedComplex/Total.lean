/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.Algebra.Homology.TotalComplex.SingleRow
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# The total mixed complex of a mixed complex of chain complexes

Let `M` be a mixed complex in the category of chain complexes indexed by `ℤ`. It has an outer
degree `p`, in which its operators `b` and `B` have degrees `-1` and `1`, and each `M_p` is a chain
complex, with an inner degree `q` and a differential `d`. The direct-sum total complex, with term
`⨁_{p + q = n} M_{p,q}` in degree `n` and differential `b + (-1)^p d`, is again a mixed complex,
with the operator `B` of `M` on every summand. There is no sign in `B`: as `B` commutes with `d` and
raises `p` by one, the two terms of `b B + B b` which contain `d` have the signs `(-1)^(p + 1)` and
`(-1)^p`, and cancel.

This is how the mixed complex of a cyclic object of chain complexes, such as the cyclic bar
construction of a differential graded algebra, becomes a mixed complex of modules.

## Main definitions

* `TauCeti.MixedComplex.total`: the total mixed complex.
* `TauCeti.MixedComplex.totalMap`, `TauCeti.MixedComplex.totalFunctor`: its functoriality.
* `TauCeti.MixedComplex.totalSingleIso`: a mixed complex in `C`, regarded as a mixed complex of
  chain complexes concentrated in degree zero, is its own total mixed complex.

## Main results

* `TauCeti.MixedComplex.ιTotal_total_B`: the operator `B` on a summand.
* `TauCeti.MixedComplex.ιTotal_total_d`: the differential on a summand.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, pp. 4-5.
-/

public section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace TauCeti.MixedComplex

variable {C : Type*} [Category* C] [Preadditive C]

section Total

variable (M : MixedComplex (ChainComplex C ℤ))
  [HomologicalComplex₂.HasTotal M.complex (ComplexShape.down ℤ)]

/-- The operator `B` of the total mixed complex, which is `B` on every summand. It is repeated in
the body of `total`, which is exposed and so cannot refer to a private definition. -/
private noncomputable def totalB (n m : ℤ) :
    (HomologicalComplex₂.total M.complex (ComplexShape.down ℤ)).X n ⟶
      (HomologicalComplex₂.total M.complex (ComplexShape.down ℤ)).X m :=
  HomologicalComplex₂.totalDesc M.complex fun p q _ ↦
    (M.B p (p + 1)).f q ≫ HomologicalComplex₂.ιTotalOrZero M.complex _ (p + 1) q m

@[reassoc]
private lemma ιTotal_totalB (p q n p' m : ℤ) (h : p + q = n) (hp : p + 1 = p') (hm : p' + q = m) :
    HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h ≫ M.totalB n m =
      (M.B p p').f q ≫
        HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p' q m hm := by
  subst hp
  rw [totalB, ι_totalDesc, ιTotalOrZero_eq _ _ _ _ _ hm]

@[reassoc]
private lemma ιTotal_total_d' (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) :
    HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h ≫
        (HomologicalComplex₂.total M.complex (ComplexShape.down ℤ)).d n n' =
      (M.complex.d p p').f q ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p' q n' (by simp; omega) +
        p.negOnePow • ((M.complex.X p).d q q' ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q' n' (by simp; omega)) := by
  rw [HomologicalComplex₂.ιTotal_total_d_of_rel M.complex _ (ComplexShape.down_mk p p' hp)
    (ComplexShape.down_mk q q' hq) h (by simp; omega)]
  simp

private lemma totalB_eq_zero (n m : ℤ) (h : n + 1 ≠ m) : M.totalB n m = 0 := by
  refine total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = n := hpq
  rw [totalB, ι_totalDesc, ιTotalOrZero_eq_zero _ _ _ _ _ (by simp; omega), comp_zero, comp_zero]

/-- **The total mixed complex** of a mixed complex `M` of chain complexes: the direct-sum total
complex of the underlying bicomplex, with the operator `B` of `M` on every summand. -/
-- The body is exposed so that the underlying complex is the total complex of the bicomplex.
@[expose, implicit_reducible]
noncomputable def total : MixedComplex C where
  complex := HomologicalComplex₂.total M.complex (ComplexShape.down ℤ)
  B n m := HomologicalComplex₂.totalDesc M.complex fun p q _ ↦
    (M.B p (p + 1)).f q ≫ HomologicalComplex₂.ιTotalOrZero M.complex _ (p + 1) q m
  shape_B n m h := by exact M.totalB_eq_zero n m h
  B_B n m l := by
    -- `totalB` is by definition the operator given in the field `B`.
    change M.totalB n m ≫ M.totalB m l = 0
    by_cases hm : n + 1 = m
    · by_cases hl : m + 1 = l
      · refine total.hom_ext _ fun p q hpq ↦ ?_
        have hpq' : p + q = n := hpq
        rw [M.ιTotal_totalB_assoc p q n (p + 1) m hpq rfl (by omega),
          M.ιTotal_totalB (p + 1) q m (p + 1 + 1) l _ rfl (by omega), ← comp_f_assoc, M.B_B]
        simp
      · rw [M.totalB_eq_zero m l hl, comp_zero]
    · rw [M.totalB_eq_zero n m hm, zero_comp]
  d_B_add_B_d n := by
    -- as above
    change _ ≫ M.totalB (n - 1) n + M.totalB n (n + 1) ≫ _ = 0
    refine total.hom_ext _ fun p q hpq ↦ ?_
    have hpq' : p + q = n := hpq
    rw [Preadditive.comp_add, comp_zero,
      M.ιTotal_total_d'_assoc p q n (p - 1) (q - 1) (n - 1) hpq (by omega)
        (by omega) (by omega),
      M.ιTotal_totalB_assoc p q n (p + 1) (n + 1) hpq rfl (by omega),
      M.ιTotal_total_d' (p + 1) q (n + 1) p (q - 1) n _ rfl (by omega) rfl,
      Preadditive.add_comp, Category.assoc, Linear.units_smul_comp, Category.assoc,
      M.ιTotal_totalB (p - 1) q (n - 1) p n _ (by omega) hpq',
      M.ιTotal_totalB p (q - 1) (n - 1) (p + 1) n _ rfl (by omega),
      Preadditive.comp_add, Linear.comp_units_smul, Int.negOnePow_succ]
    -- the terms without `d` cancel by `b B + B b = 0` in `M`, and those with `d` because `B` is a
    -- chain map
    have h₁ := congr(($(M.d_B_add_B_d p)).f q ≫
      HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n hpq)
    simp only [add_f_apply, comp_f, zero_f, Preadditive.add_comp, Category.assoc, zero_comp] at h₁
    rw [← (M.B p (p + 1)).comm_assoc, Units.neg_smul, add_add_add_comm, h₁, zero_add,
      add_neg_cancel]

/-- The complex underlying the total mixed complex is the total complex of the bicomplex. -/
@[simp]
lemma total_complex :
    M.total.complex = HomologicalComplex₂.total M.complex (ComplexShape.down ℤ) := rfl

/-- The inclusion of the summand `M_{p,q}` in the term of degree `n = p + q` of the total mixed
complex. -/
noncomputable def ιTotal (p q n : ℤ) (h : p + q = n) :
    (M.complex.X p).X q ⟶ M.total.complex.X n :=
  HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h

/-- The inclusions of the summands are those of the total complex of the bicomplex. -/
lemma ιTotal_def (p q n : ℤ) (h : p + q = n) :
    M.ιTotal p q n h = HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h := (rfl)

variable {M} in
/-- Morphisms out of a term of the total mixed complex agree if they agree on all summands. -/
@[ext]
lemma total_X_hom_ext {A : C} {n : ℤ} {f g : M.total.complex.X n ⟶ A}
    (h : ∀ (p q : ℤ) (hpq : p + q = n), M.ιTotal p q n hpq ≫ f = M.ιTotal p q n hpq ≫ g) :
    f = g :=
  total.hom_ext _ h

/-- The differential of the total mixed complex is `b + (-1)^p d` on the summand `M_{p,q}`. -/
@[reassoc]
lemma ιTotal_total_d (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q)
    (hn : n' + 1 = n) :
    M.ιTotal p q n h ≫ M.total.complex.d n n' =
      (M.complex.d p p').f q ≫ M.ιTotal p' q n' (by omega) +
        p.negOnePow • ((M.complex.X p).d q q' ≫ M.ιTotal p q' n' (by omega)) :=
  M.ιTotal_total_d' p q n p' q' n' h hp hq hn

/-- The operator `B` of the total mixed complex is that of `M` on every summand. -/
@[reassoc]
lemma ιTotal_total_B (p q n p' m : ℤ) (h : p + q = n) (hp : p + 1 = p') (hm : p' + q = m) :
    M.ιTotal p q n h ≫ M.total.B n m = (M.B p p').f q ≫ M.ιTotal p' q m hm :=
  M.ιTotal_totalB p q n p' m h hp hm

end Total

section Functoriality

variable {M N P : MixedComplex (ChainComplex C ℤ)}
  [HomologicalComplex₂.HasTotal M.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal N.complex (ComplexShape.down ℤ)]
  [HomologicalComplex₂.HasTotal P.complex (ComplexShape.down ℤ)]

/-- The morphism of total mixed complexes induced by a morphism of mixed complexes of chain
complexes. -/
noncomputable def totalMap (f : M ⟶ N) : M.total ⟶ N.total where
  hom := HomologicalComplex₂.total.map f.hom (ComplexShape.down ℤ)
  comm_B n m := by
    by_cases hm : n + 1 = m
    · refine total_X_hom_ext fun p q hpq ↦ ?_
      rw [ιTotal_total_B_assoc M p q n (p + 1) m hpq rfl (by omega), ιTotal_def, ιTotal_def,
        ιTotal_map, ιTotal_map_assoc, ← ιTotal_def, ← ιTotal_def,
        ιTotal_total_B N p q n (p + 1) m hpq rfl (by omega), ← comp_f_assoc, ← comp_f_assoc,
        f.comm_B]
    · rw [shape_B _ _ _ hm, shape_B _ _ _ hm, comp_zero, zero_comp]

/-- The chain map underlying `totalMap` is the map of total complexes. -/
@[simp]
lemma totalMap_hom (f : M ⟶ N) :
    (totalMap f).hom = HomologicalComplex₂.total.map f.hom (ComplexShape.down ℤ) := (rfl)

/-- On the summand `M_{p,q}`, the induced morphism is the component of the given one. -/
@[reassoc]
lemma ιTotal_totalMap (f : M ⟶ N) (p q n : ℤ) (h : p + q = n) :
    M.ιTotal p q n h ≫ (totalMap f).hom.f n = (f.hom.f p).f q ≫ N.ιTotal p q n h :=
  ιTotal_map ..

@[simp]
lemma totalMap_id : totalMap (𝟙 M) = 𝟙 M.total :=
  hom_ext (total.map_id _ _)

@[reassoc]
lemma totalMap_comp (f : M ⟶ N) (g : N ⟶ P) : totalMap (f ≫ g) = totalMap f ≫ totalMap g :=
  hom_ext (total.map_comp _ _ _)

variable (C) in
/-- The total mixed complex, as a functor on mixed complexes of chain complexes. -/
@[expose, simps]
noncomputable def totalFunctor
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    MixedComplex (ChainComplex C ℤ) ⥤ MixedComplex C where
  obj M := M.total
  map f := totalMap f
  map_comp := totalMap_comp

end Functoriality

section Single

variable [HasZeroObject C] (M : MixedComplex C)

instance hasTotal_single_mapMixedComplex_obj : HomologicalComplex₂.HasTotal
    ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M).complex (ComplexShape.down ℤ) :=
  -- The underlying bicomplex is that of the complex `M.complex` placed in row zero by definition.
  M.complex.hasTotal_singleRow

/-- A mixed complex `M`, regarded as a mixed complex of chain complexes concentrated in inner degree
zero, has `M` as its total mixed complex. -/
noncomputable def totalSingleIso :
    ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M).total ≅ M :=
  (isoMk M.complex.singleRowTotalIso.symm fun n m ↦ by
    by_cases hm : n + 1 = m
    · rw [Iso.symm_hom, singleRowTotalIso_inv_f, singleRowTotalIso_inv_f]
      have h : (singleObjXSelf (ComplexShape.down ℤ) 0 (M.complex.X n)).inv ≫
          ((single C (ComplexShape.down ℤ) 0).map (M.B n m)).f 0 =
            M.B n m ≫ (singleObjXSelf (ComplexShape.down ℤ) 0 (M.complex.X m)).inv := by
        simp [single_map_f_self]
      let M' := (single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M
      have h' := congrArg ((singleObjXSelf (ComplexShape.down ℤ) 0 (M.complex.X n)).inv ≫ ·)
        (M'.ιTotal_total_B n 0 n m m (add_zero n) hm (add_zero m))
      -- The bicomplex underlying `M'` is `M.complex.singleRow` by definition.
      exact (Category.assoc _ _ _).trans <| h'.trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ M'.ιTotal m 0 m (add_zero m)) h).trans (Category.assoc _ _ _)
    · rw [shape_B _ _ _ hm, shape_B _ _ _ hm, comp_zero, zero_comp]).symm

/-- The chain map underlying `totalSingleIso` is the isomorphism from the total complex of a complex
in row zero to that complex. -/
lemma totalSingleIso_hom_hom : M.totalSingleIso.hom.hom = M.complex.singleRowTotalIso.hom := (rfl)

/-- On the only nonzero summand, `totalSingleIso` evaluates the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalSingleIso_hom (n : ℤ) :
    ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M).ιTotal n 0 n (add_zero n) ≫
        M.totalSingleIso.hom.hom.f n =
      (singleObjXSelf (ComplexShape.down ℤ) 0 (M.complex.X n)).hom :=
  M.complex.ιTotal_singleRowTotalIso_hom_f n

/-- The identification of `M` with its total mixed complex is natural. -/
@[reassoc]
lemma totalSingleIso_hom_naturality {N : MixedComplex C} (f : M ⟶ N) :
    totalMap ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.map f) ≫ N.totalSingleIso.hom =
      M.totalSingleIso.hom ≫ f :=
  hom_ext (singleRowTotalIso_hom_naturality f.hom)

end Single

end TauCeti.MixedComplex
