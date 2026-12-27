/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Homology.MixedComplex.HomologyB
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Mixed complexes concentrated in two consecutive degrees

Two maps `d : X₁ ⟶ X₀` and `β : X₀ ⟶ X₁` with `d β = 0` and `β d = 0` form a mixed complex with
`X₀` in degree `n`, `X₁` in degree `n + 1` and zero in the other degrees, whose operators `b` and
`B` are `d` and `β`. This file constructs it, on top of Mathlib's `HomologicalComplex.double`,
describes the morphisms out of it, and computes its homology for modules: the cokernel of `d` in
degree `n` and the kernel of `d` in degree `n + 1`, with Connes' operator induced by `β`.

## Main definitions

* `TauCeti.MixedComplex.double n d β`: the two-term mixed complex.
* `TauCeti.MixedComplex.doubleDesc`, `TauCeti.MixedComplex.doubleMap`: morphisms from a two-term
  mixed complex to a mixed complex and to another two-term mixed complex.
* `TauCeti.MixedComplex.doubleHomologyEquiv`, `TauCeti.MixedComplex.doubleHomologySuccEquiv`: the
  homology of a two-term mixed complex of modules.
* `TauCeti.MixedComplex.scalarDouble n h`: the two-term mixed complex of `k`-modules `k`, `k` given
  by two elements `a`, `b` of `k` with `a b = 0`.
* `TauCeti.MixedComplex.scalarDoubleHomologyEquiv`,
  `TauCeti.MixedComplex.scalarDoubleHomologySuccEquiv`: its homology is `k / a` in degree `n` and
  the `a`-torsion of `k` in degree `n + 1`.

## Main results

* `TauCeti.MixedComplex.isZero_homology_double`: the homology vanishes in the other degrees.
* `TauCeti.MixedComplex.doubleHomologySuccEquiv_homologyB`,
  `TauCeti.MixedComplex.scalarDoubleHomologySuccEquiv_homologyB`: Connes' operator on homology is
  induced by `β`, and is the multiplication by `b` for `scalarDouble`.
* `TauCeti.MixedComplex.quasiIso_doubleMap`: a criterion for a morphism of two-term mixed complexes
  of modules to be a quasi-isomorphism.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti.MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] {X₀ X₁ : C} (n : ℤ)
  (d : X₁ ⟶ X₀) (β : X₀ ⟶ X₁) (hdβ : d ≫ β = 0) (hβd : β ≫ d = 0)

private lemma down_rel (n : ℤ) : (ComplexShape.down ℤ).Rel (n + 1) n := rfl

/-- The mixed complex with `X₀` in degree `n`, `X₁` in degree `n + 1` and zero in the other degrees,
with `b` given by `d : X₁ ⟶ X₀` and `B` given by `β : X₀ ⟶ X₁`. -/
@[implicit_reducible]
noncomputable def double : MixedComplex C where
  complex := HomologicalComplex.double d (down_rel n)
  B i j :=
    if h : i = n ∧ j = n + 1 then
      (XIsoOfEq _ h.1).hom ≫ (doubleXIso₁ d (down_rel n) (by simp)).hom ≫ β ≫
        (doubleXIso₀ d (down_rel n)).inv ≫ (XIsoOfEq _ h.2).inv
    else 0
  shape_B i j h := dite_eq_right (by omega)
  B_B i j l := by
    by_cases h : i = n ∧ j = n + 1
    · rw [dite_eq_right (c := j = n ∧ l = n + 1) (by omega), comp_zero]
    · rw [dite_eq_right h, zero_comp]
  d_B_add_B_d i := by
    by_cases h₀ : i = n
    · subst h₀
      rw [dite_eq_right (c := i - 1 = i ∧ i = i + 1) (by omega), dite_eq_left ⟨rfl, rfl⟩,
        HomologicalComplex.double_d d (down_rel i) (by simp)]
      simp [reassoc_of% hβd]
    by_cases h₁ : i = n + 1
    · subst h₁
      obtain ⟨m, hm⟩ : ∃ m, m = n + 1 - 1 := ⟨_, rfl⟩
      rw [dite_eq_right (c := n + 1 = n ∧ n + 1 + 1 = n + 1) (by omega), ← hm]
      obtain rfl : m = n := by omega
      rw [dite_eq_left ⟨rfl, rfl⟩, HomologicalComplex.double_d d (down_rel m) (by simp)]
      simp [reassoc_of% hdβ]
    · exact (isZero_double_X d (down_rel n) i h₁ h₀).eq_of_src _ _

/-- The term of degree `n` of `double n d β` is `X₀`. -/
noncomputable def doubleXIso : (double n d β hdβ hβd).complex.X n ≅ X₀ :=
  doubleXIso₁ d (down_rel n) (by simp)

/-- The term of degree `n + 1` of `double n d β` is `X₁`. -/
noncomputable def doubleXSuccIso : (double n d β hdβ hβd).complex.X (n + 1) ≅ X₁ :=
  doubleXIso₀ d (down_rel n)

/-- The terms of `double n d β` vanish in the degrees other than `n` and `n + 1`. -/
lemma isZero_double_complex_X {i : ℤ} (h₀ : i ≠ n) (h₁ : i ≠ n + 1) :
    IsZero ((double n d β hdβ hβd).complex.X i) :=
  isZero_double_X d (down_rel n) i h₁ h₀

/-- The differential of `double n d β` in degree `n + 1` is `d`. -/
@[reassoc]
lemma double_complex_d :
    (double n d β hdβ hβd).complex.d (n + 1) n =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ d ≫ (doubleXIso n d β hdβ hβd).inv :=
  HomologicalComplex.double_d d (down_rel n) (by simp)

/-- The operator `B` of `double n d β` in degree `n` is `β`. -/
@[reassoc]
lemma double_B :
    (double n d β hdβ hβd).B n (n + 1) =
      (doubleXIso n d β hdβ hβd).hom ≫ β ≫ (doubleXSuccIso n d β hdβ hβd).inv := by
  refine (dite_eq_left (c := n = n ∧ n + 1 = n + 1) ⟨rfl, rfl⟩).trans ?_
  simp only [XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  rfl

section Desc

variable {n d β hdβ hβd} {M : MixedComplex C}

/-- Morphisms out of `double n d β` agree if they agree on `X₀` and `X₁`. -/
lemma double_hom_ext {f g : double n d β hdβ hβd ⟶ M}
    (h₀ : (doubleXIso n d β hdβ hβd).inv ≫ f.hom.f n =
      (doubleXIso n d β hdβ hβd).inv ≫ g.hom.f n)
    (h₁ : (doubleXSuccIso n d β hdβ hβd).inv ≫ f.hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).inv ≫ g.hom.f (n + 1)) : f = g :=
  hom_ext (from_double_hom_ext (hi₀₁ := down_rel n)
    ((cancel_epi (doubleXSuccIso n d β hdβ hβd).inv).1 h₁)
    ((cancel_epi (doubleXIso n d β hdβ hβd).inv).1 h₀))

variable (φ₀ : X₀ ⟶ M.complex.X n) (φ₁ : X₁ ⟶ M.complex.X (n + 1))
  (hd : φ₁ ≫ M.complex.d (n + 1) n = d ≫ φ₀) (hβ : φ₀ ≫ M.B n (n + 1) = β ≫ φ₁)
  (hd₀ : ∀ k, k + 1 = n → φ₀ ≫ M.complex.d n k = 0) (hB₁ : φ₁ ≫ M.B (n + 1) (n + 1 + 1) = 0)

variable (hdβ hβd) in
/-- The morphism of mixed complexes out of `double n d β` given by `φ₀ : X₀ ⟶ M_n` and
`φ₁ : X₁ ⟶ M_{n + 1}` which commute with `b` and `B`. -/
noncomputable def doubleDesc : double n d β hdβ hβd ⟶ M where
  hom := mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀
  comm_B i j := by
    by_cases hij : i + 1 = j
    swap
    · rw [shape_B _ _ _ hij, shape_B _ _ _ hij, comp_zero, zero_comp]
    subst j
    have h₁ : (mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀).f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ φ₁ := mkHomFromDouble_f₀ ..
    by_cases hi : i = n
    · subst i
      have h₀ : (mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀).f n =
        (doubleXIso n d β hdβ hβd).hom ≫ φ₀ := mkHomFromDouble_f₁ ..
      rw [double_B, h₀, h₁]
      simp [hβ]
    by_cases hi' : i = n + 1
    · subst i
      rw [h₁, Category.assoc, hB₁, comp_zero,
        (isZero_double_complex_X n d β hdβ hβd (i := n + 1 + 1) (by omega) (by omega)).eq_of_tgt
          ((double n d β hdβ hβd).B _ _) 0, zero_comp]
    · exact (isZero_double_X d (down_rel n) i hi' hi).eq_of_src _ _

/-- On `X₀`, the morphism `doubleDesc` is `φ₀`. -/
@[simp]
lemma doubleDesc_hom_f :
    (doubleDesc hdβ hβd φ₀ φ₁ hd hβ hd₀ hB₁).hom.f n = (doubleXIso n d β hdβ hβd).hom ≫ φ₀ :=
  mkHomFromDouble_f₁ (down_rel n) (by simp) φ₁ φ₀ hd hd₀

/-- On `X₁`, the morphism `doubleDesc` is `φ₁`. -/
@[simp]
lemma doubleDesc_hom_f_succ :
    (doubleDesc hdβ hβd φ₀ φ₁ hd hβ hd₀ hB₁).hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ φ₁ :=
  mkHomFromDouble_f₀ (down_rel n) (by simp) φ₁ φ₀ hd hd₀

end Desc

section Map

variable {Y₀ Y₁ : C} {n d β} {d' : Y₁ ⟶ Y₀} {β' : Y₀ ⟶ Y₁} (hdβ' : d' ≫ β' = 0) (hβd' : β' ≫ d' = 0)
  (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (hd : α₁ ≫ d' = d ≫ α₀) (hβ : α₀ ≫ β' = β ≫ α₁)

variable (n) in
/-- The morphism `double n d β ⟶ double n d' β'` given by maps `α₀ : X₀ ⟶ Y₀` and `α₁ : X₁ ⟶ Y₁`
which commute with the two operators. -/
noncomputable def doubleMap : double n d β hdβ hβd ⟶ double n d' β' hdβ' hβd' :=
  doubleDesc hdβ hβd (α₀ ≫ (doubleXIso n d' β' hdβ' hβd').inv)
    (α₁ ≫ (doubleXSuccIso n d' β' hdβ' hβd').inv) (by simp [double_complex_d, reassoc_of% hd])
    (by simp [double_B, reassoc_of% hβ])
    (fun _ _ ↦ (isZero_double_complex_X n d' β' hdβ' hβd' (by omega) (by omega)).eq_of_tgt _ _)
    ((isZero_double_complex_X n d' β' hdβ' hβd' (by omega) (by omega)).eq_of_tgt _ _)

/-- On `X₀`, the morphism `doubleMap` is `α₀`. -/
@[simp]
lemma doubleMap_hom_f :
    (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f n =
      (doubleXIso n d β hdβ hβd).hom ≫ α₀ ≫ (doubleXIso n d' β' hdβ' hβd').inv :=
  doubleDesc_hom_f ..

/-- On `X₁`, the morphism `doubleMap` is `α₁`. -/
@[simp]
lemma doubleMap_hom_f_succ :
    (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ α₁ ≫ (doubleXSuccIso n d' β' hdβ' hβd').inv :=
  doubleDesc_hom_f_succ ..

end Map

/-- The homology of `double n d β` vanishes in the degrees other than `n` and `n + 1`. -/
lemma isZero_homology_double {i : ℤ} [(double n d β hdβ hβd).complex.HasHomology i] (h₀ : i ≠ n)
    (h₁ : i ≠ n + 1) : IsZero ((double n d β hdβ hβd).complex.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_double_complex_X n d β hdβ hβd h₀ h₁)

/-! ### Two-term mixed complexes of modules -/

section ModuleCat

variable {R : Type*} [Ring R] {X₀ X₁ : ModuleCat.{v} R} (n : ℤ) (d : X₁ ⟶ X₀) (β : X₀ ⟶ X₁)
  (hdβ : d ≫ β = 0) (hβd : β ≫ d = 0)

private lemma double_complex_d_apply (x : (double n d β hdβ hβd).complex.X (n + 1)) :
    (doubleXIso n d β hdβ hβd).hom ((double n d β hdβ hβd).complex.d (n + 1) n x) =
      d ((doubleXSuccIso n d β hdβ hβd).hom x) := by
  simp only [← ModuleCat.comp_apply, double_complex_d, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private lemma double_complex_d_apply_eq_zero_iff (x : (double n d β hdβ hβd).complex.X (n + 1)) :
    (double n d β hdβ hβd).complex.d (n + 1) n x = 0 ↔
      d ((doubleXSuccIso n d β hdβ hβd).hom x) = 0 := by
  rw [← double_complex_d_apply]
  exact ((doubleXIso n d β hdβ hβd).toLinearEquiv.map_eq_zero_iff).symm

private lemma mem_range_double_complex_d_iff (x : (double n d β hdβ hβd).complex.X n) :
    x ∈ LinearMap.range ((double n d β hdβ hβd).complex.d (n + 1) n).hom ↔
      (doubleXIso n d β hdβ hβd).hom x ∈ LinearMap.range d.hom := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (double_complex_d_apply n d β hdβ hβd y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(doubleXSuccIso n d β hdβ hβd).inv y,
      (doubleXIso n d β hdβ hβd).toLinearEquiv.injective ?_⟩
    refine (double_complex_d_apply n d β hdβ hβd _).trans (Eq.trans ?_ hy)
    exact congr(d $((doubleXSuccIso n d β hdβ hβd).inv_hom_id_apply y))

private lemma double_complex_d_pred_apply (x : (double n d β hdβ hβd).complex.X n) :
    (double n d β hdβ hβd).complex.d n (n - 1) x = 0 :=
  have := ModuleCat.subsingleton_of_isZero
    (isZero_double_complex_X n d β hdβ hβd (i := n - 1) (by omega) (by omega))
  Subsingleton.elim _ _

private lemma mem_range_double_complex_d_succ_iff
    (x : (double n d β hdβ hβd).complex.X (n + 1)) :
    x ∈ LinearMap.range ((double n d β hdβ hβd).complex.d (n + 1 + 1) (n + 1)).hom ↔ x = 0 := by
  rw [(isZero_double_complex_X n d β hdβ hβd (i := n + 1 + 1) (by omega) (by omega)).eq_of_src
    ((double n d β hdβ hβd).complex.d (n + 1 + 1) (n + 1)) 0]
  simp

/-- The homology of `double n d β` in degree `n` is the cokernel of `d`. -/
noncomputable def doubleHomologyEquiv :
    (double n d β hdβ hβd).complex.homology n ≃ₗ[R] X₀ ⧸ LinearMap.range d.hom :=
  homologyLinearEquivOfSurjective _ (m := n - 1) (p := n + 1) (by simp) (by simp)
    ((LinearMap.range d.hom).mkQ ∘ₗ (doubleXIso n d β hdβ hβd).toLinearEquiv.toLinearMap ∘ₗ
      Submodule.subtype _)
    (fun y ↦ by
      obtain ⟨x, rfl⟩ := (LinearMap.range d.hom).mkQ_surjective y
      exact ⟨⟨(doubleXIso n d β hdβ hβd).inv x, double_complex_d_pred_apply ..⟩,
        congr((LinearMap.range d.hom).mkQ $((doubleXIso n d β hdβ hβd).inv_hom_id_apply x))⟩)
    (fun z ↦ by
      rw [mem_range_double_complex_d_iff]
      exact (Submodule.Quotient.mk_eq_zero _))

/-- The equivalence `doubleHomologyEquiv` sends the class of `z` to the class of the element of `X₀`
given by `z`. -/
@[simp]
lemma doubleHomologyEquiv_moduleCatKerHomologyClass {m : ℤ}
    (hm : (ComplexShape.down ℤ).next n = m)
    (z : LinearMap.ker ((double n d β hdβ hβd).complex.d n m).hom) :
    doubleHomologyEquiv n d β hdβ hβd
        ((double n d β hdβ hβd).complex.moduleCatKerHomologyClass hm z) =
      Submodule.Quotient.mk
        ((doubleXIso n d β hdβ hβd).hom (z : (double n d β hdβ hβd).complex.X n)) := by
  obtain rfl : m = n - 1 := by simp at hm; omega
  exact homologyLinearEquivOfSurjective_moduleCatKerHomologyClass ..

/-- The homology of `double n d β` in degree `n + 1` is the kernel of `d`. -/
noncomputable def doubleHomologySuccEquiv :
    (double n d β hdβ hβd).complex.homology (n + 1) ≃ₗ[R] LinearMap.ker d.hom :=
  homologyLinearEquivOfSurjective _ (m := n) (p := n + 1 + 1) (by simp) (by simp)
    (((doubleXSuccIso n d β hdβ hβd).toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
      fun z ↦ (double_complex_d_apply_eq_zero_iff n d β hdβ hβd z).1 z.property)
    (fun y ↦ by
      have h := (doubleXSuccIso n d β hdβ hβd).inv_hom_id_apply (y : X₁)
      exact ⟨⟨(doubleXSuccIso n d β hdβ hβd).inv y,
        (double_complex_d_apply_eq_zero_iff n d β hdβ hβd _).2 (by rw [h]; exact y.property)⟩,
        Subtype.ext h⟩)
    (fun z ↦ by
      rw [mem_range_double_complex_d_succ_iff, Subtype.ext_iff]
      exact (doubleXSuccIso n d β hdβ hβd).toLinearEquiv.map_eq_zero_iff)

/-- The equivalence `doubleHomologySuccEquiv` sends the class of `z` to the element of `X₁` given by
`z`. -/
@[simp]
lemma coe_doubleHomologySuccEquiv_moduleCatKerHomologyClass
    (hm : (ComplexShape.down ℤ).next (n + 1) = n)
    (z : LinearMap.ker ((double n d β hdβ hβd).complex.d (n + 1) n).hom) :
    (doubleHomologySuccEquiv n d β hdβ hβd
        ((double n d β hdβ hβd).complex.moduleCatKerHomologyClass hm z) : X₁) =
      (doubleXSuccIso n d β hdβ hβd).hom (z : (double n d β hdβ hβd).complex.X (n + 1)) :=
  congrArg Subtype.val (homologyLinearEquivOfSurjective_moduleCatKerHomologyClass ..)

/-- Connes' operator on the homology of `double n d β` sends the class of `x : X₀` to `β x`. -/
theorem doubleHomologySuccEquiv_homologyB (x : X₀) :
    ((doubleHomologySuccEquiv n d β hdβ hβd ((double n d β hdβ hβd).homologyB n (n + 1)
      ((doubleHomologyEquiv n d β hdβ hβd).symm (Submodule.Quotient.mk x))) :
        LinearMap.ker d.hom) : X₁) = β x := by
  have h := (doubleXIso n d β hdβ hβd).inv_hom_id_apply x
  have hx : (doubleHomologyEquiv n d β hdβ hβd).symm (Submodule.Quotient.mk x) =
      (double n d β hdβ hβd).complex.moduleCatKerHomologyClass (m := n - 1) (by simp)
        ⟨(doubleXIso n d β hdβ hβd).inv x, double_complex_d_pred_apply ..⟩ := by
    rw [LinearEquiv.symm_apply_eq, doubleHomologyEquiv_moduleCatKerHomologyClass]
    exact congr((LinearMap.range d.hom).mkQ $h).symm
  rw [hx, homologyB_moduleCatKerHomologyClass _ (by simp) (j' := n) (by simp),
    coe_doubleHomologySuccEquiv_moduleCatKerHomologyClass]
  have hB := ConcreteCategory.congr_hom
    (double_B n d β hdβ hβd =≫ (doubleXSuccIso n d β hdβ hβd).hom)
    ((doubleXIso n d β hdβ hβd).inv x)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hB
  exact hB.trans congr(β $h)

variable {n d β}

/-- A morphism of two-term mixed complexes of modules which induces bijections between the cokernels
and between the kernels of the differentials is a quasi-isomorphism. -/
theorem quasiIso_doubleMap {Y₀ Y₁ : ModuleCat.{v} R} {d' : Y₁ ⟶ Y₀} {β' : Y₀ ⟶ Y₁}
    (hdβ' : d' ≫ β' = 0) (hβd' : β' ≫ d' = 0) (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁)
    (hd : α₁ ≫ d' = d ≫ α₀) (hβ : α₀ ≫ β' = β ≫ α₁)
    (h₀ : ∀ x, α₀ x ∈ LinearMap.range d'.hom → x ∈ LinearMap.range d.hom)
    (h₀' : ∀ y, ∃ x, y - α₀ x ∈ LinearMap.range d'.hom)
    (h₁ : ∀ x, d x = 0 → α₁ x = 0 → x = 0)
    (h₁' : ∀ y, d' y = 0 → ∃ x, d x = 0 ∧ α₁ x = y) :
    quasiIso _ (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ) := by
  have hf (x : (double n d β hdβ hβd).complex.X n) : (doubleXIso n d' β' hdβ' hβd').hom
      ((doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f n x) =
        α₀ ((doubleXIso n d β hdβ hβd).hom x) := by
    simp only [doubleMap_hom_f, ← ModuleCat.comp_apply, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hf' (x : (double n d β hdβ hβd).complex.X (n + 1)) : (doubleXSuccIso n d' β' hdβ' hβd').hom
      ((doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f (n + 1) x) =
        α₁ ((doubleXSuccIso n d β hdβ hβd).hom x) := by
    simp only [doubleMap_hom_f_succ, ← ModuleCat.comp_apply, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [mem_quasiIso_iff, quasiIso_iff]
  intro i
  by_cases hi : i = n
  · subst i
    rw [moduleCat_quasiIsoAt_iff _ (p := n + 1) (m := n - 1) (by simp) (by simp)]
    refine ⟨fun y _ ↦ ?_, fun x _ b hb ↦ ?_⟩
    · obtain ⟨x, hx⟩ := h₀' ((doubleXIso n d' β' hdβ' hβd').hom y)
      refine ⟨(doubleXIso n d β hdβ hβd).inv x, double_complex_d_pred_apply .., ?_⟩
      refine (mem_range_double_complex_d_iff n d' β' hdβ' hβd' _).2 ?_
      rwa [map_sub, hf, Iso.inv_hom_id_apply]
    · refine (mem_range_double_complex_d_iff n d β hdβ hβd x).2 (h₀ _ ?_)
      rw [← hf]
      exact (mem_range_double_complex_d_iff n d' β' hdβ' hβd' _).1 ⟨b, hb⟩
  by_cases hi' : i = n + 1
  · subst i
    rw [moduleCat_quasiIsoAt_iff _ (p := n + 1 + 1) (m := n) (by simp) (by simp)]
    refine ⟨fun y hy ↦ ?_, fun x hx b hb ↦ ?_⟩
    · obtain ⟨x, hx, hxy⟩ := h₁' _ ((double_complex_d_apply_eq_zero_iff n d' β' hdβ' hβd' y).1 hy)
      refine ⟨(doubleXSuccIso n d β hdβ hβd).inv x,
        (double_complex_d_apply_eq_zero_iff n d β hdβ hβd _).2 (by rwa [Iso.inv_hom_id_apply]),
        (mem_range_double_complex_d_succ_iff n d' β' hdβ' hβd' _).2 (sub_eq_zero.2 ?_)⟩
      refine (doubleXSuccIso n d' β' hdβ' hβd').toLinearEquiv.injective (hxy.symm.trans ?_)
      exact ((hf' _).trans congr(α₁ $((doubleXSuccIso n d β hdβ hβd).inv_hom_id_apply x))).symm
    · refine (mem_range_double_complex_d_succ_iff n d β hdβ hβd x).2 ?_
      refine (doubleXSuccIso n d β hdβ hβd).toLinearEquiv.map_eq_zero_iff.1
        (h₁ _ ((double_complex_d_apply_eq_zero_iff n d β hdβ hβd x).1 hx) ?_)
      have h := (mem_range_double_complex_d_succ_iff n d' β' hdβ' hβd' _).1 ⟨b, hb⟩
      exact (hf' x).symm.trans (by rw [h, map_zero])
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (isZero_homology_double n d β hdβ hβd hi hi').isIso
      (isZero_homology_double n d' β' hdβ' hβd' hi hi') _

end ModuleCat

/-! ### Multiplication by scalars -/

section Scalar

variable {k : Type u} [CommRing k] (n : ℤ) {a b : k} (h : a * b = 0)

/-- The two-term mixed complex `a : k ⟶ k` in the degrees `n + 1` and `n`, with `B` the
multiplication by `b`, for elements `a`, `b` of a commutative ring `k` with `a b = 0`. -/
noncomputable abbrev scalarDouble : MixedComplex (ModuleCat.{u} k) :=
  double n (X₀ := .of k k) (X₁ := .of k k) (ModuleCat.ofHom (LinearMap.lsmul k k a))
    (ModuleCat.ofHom (LinearMap.lsmul k k b))
    (by ext; simp [mul_comm b, h]) (by ext; simp [h])

/-- The homology of `scalarDouble n h` in degree `n` is `k / a`. -/
noncomputable def scalarDoubleHomologyEquiv :
    (scalarDouble n h).complex.homology n ≃ₗ[k] k ⧸ Ideal.span {a} :=
  doubleHomologyEquiv .. ≪≫ₗ Submodule.quotEquivOfEq _ _ (by
    ext x
    simp [Ideal.mem_span_singleton', mul_comm a])

/-- The homology of `scalarDouble n h` in degree `n + 1` is the `a`-torsion of `k`. -/
noncomputable def scalarDoubleHomologySuccEquiv :
    (scalarDouble n h).complex.homology (n + 1) ≃ₗ[k] Submodule.torsionBy k k a :=
  doubleHomologySuccEquiv n (X₀ := .of k k) (X₁ := .of k k) .. ≪≫ₗ
    LinearEquiv.ofEq _ _ (by ext x; simp)

/-- Connes' operator on the homology of `scalarDouble n h` is the multiplication by `b`, from
`k / a` to the `a`-torsion of `k`. -/
@[simp]
theorem scalarDoubleHomologySuccEquiv_homologyB (x : k) :
    (scalarDoubleHomologySuccEquiv n h ((scalarDouble n h).homologyB n (n + 1)
      ((scalarDoubleHomologyEquiv n h).symm (Ideal.Quotient.mk _ x))) : k) = b * x :=
  doubleHomologySuccEquiv_homologyB n (X₀ := .of k k) (X₁ := .of k k) _ _ _ _ x

end Scalar

end TauCeti.MixedComplex
