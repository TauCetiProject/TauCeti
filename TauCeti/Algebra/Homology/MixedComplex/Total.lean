/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.Algebra.Homology.TotalComplex.SingleRow
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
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
* `TauCeti.MixedComplex.evalZeroIsoTotal`: evaluation in degree zero agrees with totalization
  whenever all other inner degrees vanish.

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

private lemma totalB_eq_zero (n m : ℤ) (h : n + 1 ≠ m) : M.totalB n m = 0 := by
  refine total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = n := by simpa using hpq
  rw [totalB, ι_totalDesc, ιTotalOrZero_eq_zero _ _ _ _ _ (by simp; omega), comp_zero, comp_zero]

@[reassoc]
private lemma ιTotal_totalB (p q n p' m : ℤ) (h : p + q = n) (hm : p' + q = m) :
    HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h ≫ M.totalB n m =
      (M.B p p').f q ≫
        HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p' q m hm := by
  by_cases hp : p + 1 = p'
  · subst hp
    rw [totalB, ι_totalDesc, ιTotalOrZero_eq _ _ _ _ _ hm]
  · rw [M.totalB_eq_zero n m (by omega), M.shape_B p p' hp, zero_f, zero_comp, comp_zero]

/-- **The total mixed complex** of a mixed complex `M` of chain complexes: the direct-sum total
complex of the underlying bicomplex, with the operator `B` of `M` on every summand. -/
-- The body is exposed so that the underlying complex is the total complex of the bicomplex.
@[expose, implicit_reducible]
noncomputable def total : MixedComplex C where
  complex := HomologicalComplex₂.total M.complex (ComplexShape.down ℤ)
  B n m := HomologicalComplex₂.totalDesc M.complex fun p q _ ↦
    (M.B p (p + 1)).f q ≫ HomologicalComplex₂.ιTotalOrZero M.complex _ (p + 1) q m
  shape_B n m h := by
    -- `totalB` is by definition the operator given in the field `B`.
    change M.totalB n m = 0
    exact M.totalB_eq_zero n m h
  B_B n m l := by
    -- as above
    change M.totalB n m ≫ M.totalB m l = 0
    by_cases hm : n + 1 = m
    · by_cases hl : m + 1 = l
      · refine total.hom_ext _ fun p q hpq ↦ ?_
        have hpq' : p + q = n := by simpa using hpq
        rw [M.ιTotal_totalB_assoc p q n (p + 1) m hpq (by omega),
          M.ιTotal_totalB (p + 1) q m (p + 1 + 1) l _ (by omega), ← comp_f_assoc, M.B_B]
        simp
      · rw [M.totalB_eq_zero m l hl, comp_zero]
    · rw [M.totalB_eq_zero n m hm, zero_comp]
  d_B_add_B_d n := by
    -- as above
    change _ ≫ M.totalB (n - 1) n + M.totalB n (n + 1) ≫ _ = 0
    refine total.hom_ext _ fun p q hpq ↦ ?_
    have hpq' : p + q = n := by simpa using hpq
    -- the terms without `d` cancel by `b B + B b = 0` in `M`
    have h₁ := congr(($(M.d_B_add_B_d p)).f q ≫
      HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n hpq)
    simp only [add_f_apply, comp_f, zero_f, Preadditive.add_comp, Category.assoc, zero_comp] at h₁
    -- and those with `d` because `B` is a chain map
    have h₂ := (M.B p (p + 1)).comm_assoc q (q - 1)
      (HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) (p + 1) (q - 1) n
        (by simp; omega))
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, comp_zero,
      Linear.units_smul_comp, Linear.comp_units_smul, Int.negOnePow_succ, Units.neg_smul,
      Preadditive.comp_neg,
      ιTotal_total_d_down_assoc M.complex p q n (p - 1) (q - 1) (n - 1) hpq (by omega)
        (by omega) (by omega),
      ιTotal_total_d_down M.complex (p + 1) q (n + 1) p (q - 1) n (by omega) rfl (by omega) rfl,
      M.ιTotal_totalB_assoc p q n (p + 1) (n + 1) hpq (by omega),
      M.ιTotal_totalB (p - 1) q (n - 1) p n (by omega) hpq',
      M.ιTotal_totalB p (q - 1) (n - 1) (p + 1) n (by omega) (by omega), h₂]
    grind

/-- The complex underlying the total mixed complex is the total complex of the bicomplex. -/
lemma total_complex :
    M.total.complex = HomologicalComplex₂.total M.complex (ComplexShape.down ℤ) := rfl

/-- The differential of the total mixed complex is `b + (-1)^p d` on the summand `M_{p,q}`. -/
@[reassoc]
lemma ιTotal_total_d (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q)
    (hn : n' + 1 = n) :
    HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h ≫
        M.total.complex.d n n' =
      (M.complex.d p p').f q ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p' q n' (by simp; omega) +
        p.negOnePow • ((M.complex.X p).d q q' ≫
          HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q' n' (by simp; omega)) :=
  -- The complex underlying `total` is the total complex by definition (`total_complex`).
  ιTotal_total_d_down M.complex p q n p' q' n' h hp hq hn

/-- The operator `B` of the total mixed complex is that of `M` on every summand. -/
@[reassoc]
lemma ιTotal_total_B (p q n p' m : ℤ) (h : p + q = n) (hm : p' + q = m) :
    HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p q n h ≫ M.total.B n m =
      (M.B p p').f q ≫ HomologicalComplex₂.ιTotal M.complex (ComplexShape.down ℤ) p' q m hm :=
  -- `totalB` is by definition the operator `B` of `total`.
  M.ιTotal_totalB p q n p' m h hm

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
    · refine total.hom_ext _ fun p q hpq ↦ ?_
      have hpq' : p + q = n := by simpa using hpq
      rw [ιTotal_total_B_assoc M p q n (p + 1) m hpq (by omega), ιTotal_map, ιTotal_map_assoc,
        ιTotal_total_B N p q n (p + 1) m hpq (by omega), ← comp_f_assoc, ← comp_f_assoc,
        f.comm_B]
    · rw [shape_B _ _ _ hm, shape_B _ _ _ hm, comp_zero, zero_comp]

/-- The chain map underlying `totalMap` is the map of total complexes. -/
@[simp]
lemma totalMap_hom (f : M ⟶ N) :
    (totalMap f).hom = HomologicalComplex₂.total.map f.hom (ComplexShape.down ℤ) := (rfl)

@[simp]
lemma totalMap_id : totalMap (𝟙 M) = 𝟙 M.total :=
  -- The chain map underlying `totalMap` is `total.map` by definition (`totalMap_hom`).
  hom_ext (total.map_id _ _)

@[reassoc]
lemma totalMap_comp (f : M ⟶ N) (g : N ⟶ P) : totalMap (f ≫ g) = totalMap f ≫ totalMap g :=
  -- as above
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

variable (C) in
/-- Forgetting the operator on the totalization recovers the totalization functor on bicomplexes. -/
lemma totalFunctor_comp_forget
    [∀ K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ),
      K.HasTotal (ComplexShape.down ℤ)] :
    totalFunctor C ⋙ forget C =
      forget (ChainComplex C ℤ) ⋙
        HomologicalComplex₂.totalFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)
          (ComplexShape.down ℤ) := (rfl)

end Functoriality

section EvalZero

local notation "c" => ComplexShape.down ℤ

variable (M : MixedComplex (ChainComplex C ℤ)) [HomologicalComplex₂.HasTotal M.complex c]

private lemma isIso_ιTotal_zero
    (hzero : ∀ p q, q ≠ 0 → IsZero ((M.complex.X p).X q)) (n : ℤ) :
    IsIso (ιTotal M.complex c n 0 n (by simp)) := by
  let K : HomologicalComplex₂ C c c := M.complex
  have hflip (q : ℤ) (hq : q ≠ 0) : IsZero (K.flip.X q) := by
    rw [IsZero.iff_id_eq_zero]
    ext p
    exact (hzero p q hq).eq_of_src _ _
  let := K.flip.isIso_ιTotal_of_isZero c 0 hflip
    (fun _ _ h ↦ by simpa using h) (q := n) (n := n) (by simp)
  have h : IsIso (K.flip.ιTotal c 0 n n (by simp) ≫ (K.totalFlipIso c).hom.f n) :=
    inferInstance
  simpa only [ιTotal_totalFlipIso_f_hom, ComplexShape.σ_down_ℤ, mul_zero, Int.negOnePow_zero,
    one_smul] using h

/-- If the internal chain complexes are concentrated in degree zero, evaluation in that
degree agrees with totalization. The comparison is the inclusion of the row in degree zero. -/
noncomputable def evalZeroIsoTotal (hzero : ∀ p q, q ≠ 0 → IsZero ((M.complex.X p).X q)) :
    (HomologicalComplex.eval C c 0).mapMixedComplex.obj M ≅ M.total :=
  isoMk (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ by
      let f := ιTotal M.complex c n 0 n (by simp)
      exact @asIso C _ _ _ f (isIso_ιTotal_zero M hzero n)) (by
    rintro _ j rfl
    have hd := M.ιTotal_total_d (j + 1) 0 (j + 1) j (-1) j (by simp) rfl (by simp) rfl
    have hvanish : (M.complex.X (j + 1)).d 0 (-1) = 0 :=
      (hzero _ _ (by omega : -1 ≠ (0 : ℤ))).eq_of_tgt _ _
    simp only [hvanish, zero_comp, smul_zero, add_zero] at hd
    exact hd)) <| by
      intro i j
      by_cases h : i + 1 = j
      · subst j
        exact M.ιTotal_total_B i 0 i (i + 1) (i + 1) (by simp) (by simp)
      · rw [M.total.shape_B i j h, Functor.mapMixedComplex_obj_B, M.shape_B i j h,
          Functor.map_zero, comp_zero]
        exact zero_comp.symm

variable (hzero : ∀ p q, q ≠ 0 → IsZero ((M.complex.X p).X q))

/-- The comparison includes the summand of internal degree zero. -/
@[simp]
lemma evalZeroIsoTotal_hom_f (n : ℤ) :
    (M.evalZeroIsoTotal hzero).hom.hom.f n = ιTotal M.complex c n 0 n (by simp) := (rfl)

variable {M} {N : MixedComplex (ChainComplex C ℤ)} [HomologicalComplex₂.HasTotal N.complex c]
  (hzeroN : ∀ p q, q ≠ 0 → IsZero ((N.complex.X p).X q))

/-- The degree-zero comparison is natural in the mixed complex. -/
@[reassoc]
lemma evalZeroIsoTotal_hom_naturality (f : M ⟶ N) :
    (HomologicalComplex.eval C c 0).mapMixedComplex.map f ≫ (N.evalZeroIsoTotal hzeroN).hom =
      (M.evalZeroIsoTotal hzero).hom ≫ totalMap f := by
  apply hom_ext
  ext n
  exact (ιTotal_map M.complex N.complex f.hom c n 0 n (by simp)).symm

end EvalZero

section Single

variable [HasZeroObject C] (M : MixedComplex C)

-- The bicomplex underlying the image of `M` under `single C _ 0` is `M.complex.singleRow`.
attribute [local implicit_reducible] Functor.mapMixedComplex

instance hasTotal_single_mapMixedComplex_obj : HomologicalComplex₂.HasTotal
    ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M).complex (ComplexShape.down ℤ) :=
  -- The underlying bicomplex is that of the complex `M.complex` placed in row zero by definition.
  M.complex.hasTotal_singleRow

/-- A mixed complex `M`, regarded as a mixed complex of chain complexes concentrated in inner degree
zero, has `M` as its total mixed complex. -/
noncomputable def totalSingleIso :
    ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M).total ≅ M :=
  (isoMk M.complex.singleRowTotalIso.symm fun n m ↦ by
    let M' := (single C (ComplexShape.down ℤ) 0).mapMixedComplex.obj M
    -- The bicomplex underlying `M'` is `M.complex.singleRow` (`mapMixedComplex_obj_complex`).
    have h : M.complex.singleRow.ιTotal (ComplexShape.down ℤ) n 0 n (add_zero n) ≫
        M'.total.B n m =
        ((single C (ComplexShape.down ℤ) 0).map (M.B n m)).f 0 ≫
          M.complex.singleRow.ιTotal (ComplexShape.down ℤ) m 0 m (add_zero m) :=
      M'.ιTotal_total_B n 0 n m m (add_zero n) (add_zero m)
    rw [Iso.symm_hom, singleRowTotalIso_inv_f, singleRowTotalIso_inv_f, Category.assoc, h,
      single_map_f_self]
    simp).symm

/-- The chain map underlying `totalSingleIso` is the isomorphism from the total complex of a complex
in row zero to that complex. -/
lemma totalSingleIso_hom_hom : M.totalSingleIso.hom.hom = M.complex.singleRowTotalIso.hom := (rfl)

/-- The chain map underlying the inverse of `totalSingleIso` is the isomorphism from a complex to
the total complex of that complex in row zero. -/
@[simp]
lemma totalSingleIso_inv_hom : M.totalSingleIso.inv.hom = M.complex.singleRowTotalIso.inv := (rfl)

/-- On the only nonzero summand, `totalSingleIso` evaluates the stalk at zero. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalSingleIso_hom (n : ℤ) :
    M.complex.singleRow.ιTotal (ComplexShape.down ℤ) n 0 n (add_zero n) ≫
        M.totalSingleIso.hom.hom.f n =
      (singleObjXSelf (ComplexShape.down ℤ) 0 (M.complex.X n)).hom :=
  -- The chain map underlying `totalSingleIso` is `singleRowTotalIso` by definition
  -- (`totalSingleIso_hom_hom`).
  M.complex.ιTotal_singleRowTotalIso_hom_f n

/-- The identification of `M` with its total mixed complex is natural. -/
@[reassoc]
lemma totalSingleIso_hom_naturality {N : MixedComplex C} (f : M ⟶ N) :
    totalMap ((single C (ComplexShape.down ℤ) 0).mapMixedComplex.map f) ≫ N.totalSingleIso.hom =
      M.totalSingleIso.hom ≫ f :=
  -- The underlying chain maps are those of `singleRowTotalIso` by definition
  -- (`totalSingleIso_hom_hom`).
  hom_ext (singleRowTotalIso_hom_naturality f.hom)

end Single

end TauCeti.MixedComplex
