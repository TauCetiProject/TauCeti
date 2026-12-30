/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.Algebra.Homology.TotalComplex.DownInt
public import TauCeti.Algebra.Homology.TotalComplex.Product
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly

/-!
# Direct-sum totalization of a mixed complex of chain complexes

A mixed complex of chain complexes has an outer differential `b`, an inner differential `d`,
and an outer operator `B` of degree one. In the direct-sum total complex, the differential
on the summand in bidegree `(p, q)` is `b + (-1)^p d`. The operator `B` acts with no additional
sign. It anticommutes with the signed inner differential because it raises the outer degree
by one. This gives a functor to mixed complexes, used to totalize Connes' operator on cyclic
objects in chain complexes.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  [arXiv:1506.07123v2](https://arxiv.org/abs/1506.07123v2), §2.
-/

public section

open CategoryTheory Limits HomologicalComplex₂ Preadditive

namespace TauCeti.MixedComplex

variable {C : Type*} [Category* C] [Preadditive C]

local notation "c" => ComplexShape.down ℤ

variable (M : MixedComplex (ChainComplex C ℤ)) [HasTotal M.complex c]

/-- The operator induced by the outer `B` on the direct sum in each total degree. -/
private noncomputable def totalB (i j : ℤ) :
    (HomologicalComplex₂.total M.complex c).X i ⟶ (HomologicalComplex₂.total M.complex c).X j :=
  totalDesc M.complex fun p q _ ↦
    (M.B p (p + 1)).f q ≫ ιTotalOrZero M.complex c (p + 1) q j

@[reassoc]
private lemma ι_totalB {p q i j : ℤ} (hi : p + q = i) (hj : p + 1 + q = j) :
    ιTotal M.complex c p q i (by simpa using hi) ≫ M.totalB i j =
      (M.B p (p + 1)).f q ≫ ιTotal M.complex c (p + 1) q j (by simpa using hj) := by
  rw [totalB, ι_totalDesc, ιTotalOrZero_eq _ _ _ _ _ (by simpa using hj)]

private lemma totalB_shape (i j : ℤ) (h : i + 1 ≠ j) : M.totalB i j = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hi : p + q = i := by simpa using hpq
  rw [totalB, ι_totalDesc, ιTotalOrZero_eq_zero _ _ _ _ _ (by simp; omega), comp_zero,
    comp_zero]

private lemma totalB_totalB (i j k : ℤ) : M.totalB i j ≫ M.totalB j k = 0 := by
  by_cases hj : i + 1 = j
  · by_cases hk : j + 1 = k
    · apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      have hi : p + q = i := by simpa using hpq
      rw [ι_totalB_assoc _ hi (by omega), ι_totalB _ (by omega) (by omega), ← Category.assoc,
        ← HomologicalComplex.comp_f, B_B, HomologicalComplex.zero_f, zero_comp, comp_zero]
    · rw [totalB_shape _ _ _ hk, comp_zero]
  · rw [totalB_shape _ _ _ hj, zero_comp]

private lemma total_d_totalB_add_totalB_total_d (i : ℤ) :
    (HomologicalComplex₂.total M.complex c).d i (i - 1) ≫ M.totalB (i - 1) i +
      M.totalB i (i + 1) ≫ (HomologicalComplex₂.total M.complex c).d (i + 1) i = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, p = r + 1 := ⟨p - 1, by omega⟩
  have hi : r + 1 + q = i := by simpa using hpq
  have h₁ : r + q = i - 1 := by omega
  have h₂ : r + 1 + 1 + q = i + 1 := by omega
  have h₃ : r + 1 + (q - 1) = i - 1 := by omega
  have h₄ : r + 1 + 1 + (q - 1) = i := by omega
  have hb := M.d_B_add_B_d_of_eq (i := r + 1) (j := r) (j' := r + 1 + 1) (k := r + 1)
    (by omega) rfl rfl
  have hbq := HomologicalComplex.congr_hom hb q
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.zero_f] at hbq
  have hleft := ιTotal_total_d_down_int_assoc M.complex hi rfl (by omega : r = r + 1 - 1)
    (rfl : q - 1 = q - 1) (M.totalB (i - 1) i)
  have hright := ιTotal_total_d_down_int M.complex h₂ (by omega : i = i + 1 - 1)
    (by omega : r + 1 = r + 1 + 1 - 1) (rfl : q - 1 = q - 1)
  simp only [comp_add, hleft, ι_totalB_assoc M hi h₂, Category.assoc, hright,
    add_comp, Linear.units_smul_comp, Linear.comp_units_smul,
    ι_totalB M h₁ hi, ι_totalB M h₃ h₄, comp_zero]
  -- The horizontal terms cancel by the outer mixed identity. The vertical terms differ in
  -- sign because B changes the outer degree, and B is a chain map for the inner differential.
  rw [add_add_add_comm, ← Category.assoc, ← Category.assoc, ← add_comp, hbq, zero_comp, zero_add]
  simp only [HomologicalComplex.Hom.comm_assoc, Int.negOnePow_succ, Units.neg_smul, add_neg_cancel]

/-- Direct-sum totalization of a mixed complex of chain complexes. The underlying complex
uses the usual signed bicomplex differential. The operator `B` increases the outer degree and
preserves the inner degree. -/
-- The underlying complex is definitionally the Mathlib totalization for the summand API.
@[expose, implicit_reducible]
noncomputable def total : MixedComplex C where
  complex := HomologicalComplex₂.total M.complex c
  B i j := totalDesc M.complex fun p q _ ↦
    (M.B p (p + 1)).f q ≫ ιTotalOrZero M.complex c (p + 1) q j
  shape_B := by exact totalB_shape M
  B_B := by exact totalB_totalB M
  d_B_add_B_d := by exact total_d_totalB_add_totalB_total_d M

/-- The underlying chain complex of the mixed totalization is Mathlib's bicomplex totalization. -/
@[simp]
lemma total_complex : M.total.complex = HomologicalComplex₂.total M.complex c := (rfl)

/-- On a summand in bidegree `(p,q)`, the total operator is the component of the outer `B`
into the summand in bidegree `(p+1,q)`. -/
@[reassoc (attr := simp)]
lemma ι_total_B {p q i j : ℤ} (hi : p + q = i) (hj : p + 1 + q = j) :
    ιTotal M.complex c p q i (by simpa using hi) ≫ M.total.B i j =
      (M.B p (p + 1)).f q ≫ ιTotal M.complex c (p + 1) q j (by simpa using hj) := by
  exact M.ι_totalB hi hj

variable {M} {N : MixedComplex (ChainComplex C ℤ)} [HasTotal N.complex c]

/-- The morphism on direct-sum totalizations induced by a morphism of mixed complexes of
chain complexes. -/
noncomputable def totalMap (f : M ⟶ N) : M.total ⟶ N.total where
  hom := HomologicalComplex₂.total.map f.hom c
  comm_B i j := by
    by_cases h : i + 1 = j
    · apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      have hi : p + q = i := by simpa using hpq
      have hj : p + 1 + q = j := by omega
      have hf := HomologicalComplex.congr_hom (f.comm_B p (p + 1)) q
      simp only [HomologicalComplex.comp_f] at hf
      simp only [ιTotal_map_assoc, ι_total_B_assoc _ hi hj,
        ι_total_B _ hi hj, ιTotal_map, reassoc_of% hf]
    · rw [N.total.shape_B i j h, M.total.shape_B i j h, comp_zero, zero_comp]

/-- On the underlying complexes, `totalMap` is Mathlib's bicomplex totalization map. -/
@[simp]
lemma totalMap_hom (f : M ⟶ N) :
    (totalMap f).hom = HomologicalComplex₂.total.map f.hom c := (rfl)

variable (C)

/-- Direct-sum totalization as a functor from mixed complexes of chain complexes. -/
-- Expose the functor so that its object computation types downstream map formulas.
@[expose]
noncomputable def totalFunctor [HasCountableCoproducts C] :
    MixedComplex (ChainComplex C ℤ) ⥤ MixedComplex C where
  obj M := M.total
  map f := totalMap f
  map_id M := by
    apply hom_ext
    simp only [totalMap_hom, id_hom]
    exact HomologicalComplex₂.total.map_id M.complex c
  map_comp f g := by
    apply hom_ext
    simp only [totalMap_hom, comp_hom]
    exact HomologicalComplex₂.total.map_comp f.hom g.hom c

/-- Forgetting the operator on the totalization recovers the totalization functor on bicomplexes. -/
lemma totalFunctor_comp_forget [HasCountableCoproducts C] :
    totalFunctor C ⋙ forget C =
      forget (ChainComplex C ℤ) ⋙ HomologicalComplex₂.totalFunctor C c c c := (rfl)

section EvalZero

variable {C} (M)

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
    have hd := ιTotal_total_d_down_int M.complex (p := j + 1) (q := 0) (p' := j) (q' := 0 - 1)
      (i := j + 1) (j := j) (by simp) (by omega) (by omega) rfl
    have hvanish : (M.complex.X (j + 1)).d 0 (0 - 1) = 0 :=
      (hzero _ _ (by omega : 0 - 1 ≠ (0 : ℤ))).eq_of_tgt _ _
    simp only [hvanish, zero_comp, smul_zero, add_zero] at hd
    exact hd)) <| by
      intro i j
      by_cases h : i + 1 = j
      · subst j
        exact ι_total_B M (p := i) (q := 0) (i := i) (j := i + 1) (by simp) (by simp)
      · rw [M.total.shape_B i j h, Functor.mapMixedComplex_obj_B, M.shape_B i j h,
          Functor.map_zero, comp_zero]
        exact zero_comp.symm

variable (hzero : ∀ p q, q ≠ 0 → IsZero ((M.complex.X p).X q))

/-- The comparison includes the summand of internal degree zero. -/
@[simp]
lemma evalZeroIsoTotal_hom_f (n : ℤ) :
    (M.evalZeroIsoTotal hzero).hom.hom.f n = ιTotal M.complex c n 0 n (by simp) := (rfl)

variable {M} (hzeroN : ∀ p q, q ≠ 0 → IsZero ((N.complex.X p).X q))

/-- The degree-zero comparison is natural in the mixed complex. -/
@[reassoc]
lemma evalZeroIsoTotal_hom_naturality (f : M ⟶ N) :
    (HomologicalComplex.eval C c 0).mapMixedComplex.map f ≫ (N.evalZeroIsoTotal hzeroN).hom =
      (M.evalZeroIsoTotal hzero).hom ≫ totalMap f := by
  apply hom_ext
  ext n
  exact (ιTotal_map M.complex N.complex f.hom c n 0 n (by simp)).symm

end EvalZero

end TauCeti.MixedComplex
