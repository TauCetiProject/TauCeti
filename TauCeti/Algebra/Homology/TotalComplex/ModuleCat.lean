/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Algebra.Homology.TotalComplex.Product
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Module.Submodule.ISupRange
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Elements of total complexes of bicomplexes of modules

The term of degree `i₁₂` of the total complex of a bicomplex of modules `K` is the coproduct of the
modules `(K.X i₁).X i₂` over the bidegrees `(i₁, i₂)` of total degree `i₁₂`. So it is spanned by
their images, for bicomplexes of any shape, and additive properties of its elements can be checked
on the elements of each bidegree.

If both degrees are indexed by the same additive monoid, in which every element has finitely many
decompositions as a sum of two others, then an element of the total complex has a component in each
bidegree, given by the comparison map `HomologicalComplex₂.totalToTotalProduct` to the product total
complex followed by a projection `HomologicalComplex₂.πTotalProduct`. The element is the sum of its
components. Conversely a family of elements in all bidegrees gives an element of the total complex
in every degree `n`, which depends only on the entries on the diagonal `p + q = n`
(`HomologicalComplex₂.totalOfFamily`).

## Main definitions

* `HomologicalComplex₂.singleFamily`: the family with a single nonzero entry.
* `HomologicalComplex₂.totalOfFamily`: the element of the total complex given by a family.

## Main results

* `HomologicalComplex₂.total_induction`: induction on the elements of the total complex.
* `HomologicalComplex₂.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne`: an element of one
  bidegree has no component in another.
* `HomologicalComplex₂.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply`: an element of the total
  complex is the sum of its components.
* `HomologicalComplex₂.totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply`: the components of
  the element given by a family are the entries of the family.
* `HomologicalComplex₂.totalOfFamily_singleFamily`,
  `HomologicalComplex₂.totalOfFamily_singleFamily_of_ne`: a family with a single entry gives the
  image of that entry, or `0` in the degrees other than that of the entry.
* `HomologicalComplex₂.total_map_totalOfFamily`: a map of bicomplexes acts on the entries of a
  family.
* `HomologicalComplex₂.total_ext_components`: an element is determined by its components.
* `HomologicalComplex₂.totalOfFamily_surjective`, `HomologicalComplex₂.totalOfFamily_eq_iff`: every
  element is given by a family, and two families give the same element exactly when they agree on
  the diagonal.
* `HomologicalComplex₂.total_map_totalToTotalProduct_f_πTotalProduct_apply`: the components of the
  image of an element under a map of bicomplexes.
* `HomologicalComplex₂.total_d_totalToTotalProduct_f_πTotalProduct_down_apply`: the components of
  the differential of an element, for homological differentials and degrees in `ℕ`.
* `HomologicalComplex₂.d_πTotalProduct_totalToTotalProduct_eq_zero_of_d_eq_zero`,
  `HomologicalComplex₂.d_f_πTotalProduct_totalToTotalProduct_of_d_eq_zero`: the vertical and the
  horizontal differential of a component of a cycle.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ (ModuleCat.{v} R) c₁ c₂) {c₁₂ : ComplexShape I₁₂}
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- A property of the elements of degree `i₁₂` of the total complex which is additive holds for all
of them as soon as it holds for the elements of each bidegree `(i₁, i₂)` of total degree `i₁₂`. -/
@[elab_as_elim]
theorem total_induction {i₁₂ : I₁₂} {motive : (K.total c₁₂).X i₁₂ → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (ι : ∀ (i₁ : I₁) (i₂ : I₂) (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = i₁₂) (x : (K.X i₁).X i₂),
      motive ((K.ιTotal c₁₂ i₁ i₂ i₁₂ h).hom x)) (x : (K.total c₁₂).X i₁₂) : motive x :=
  TauCeti.iSup_range_induction _
    (TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit
      (K.toGradedObject.isColimitCofanMapObj (ComplexShape.π c₁ c₂ c₁₂) i₁₂))
    (fun ⟨⟨⟨i₁, i₂⟩, h⟩⟩ x ↦ ι i₁ i₂ h x) zero add x

section Components

variable {I : Type*} [AddMonoid I] [DecidableEq I] [Finset.HasAntidiagonal I] {c : ComplexShape I}
  [c.TensorSigns] (K : HomologicalComplex₂ (ModuleCat.{v} R) c c) [K.HasTotal c]
  [K.HasTotalProduct c]

omit [Finset.HasAntidiagonal I] in
/-- An element of bidegree `(p, q)` has the component `0` in every other bidegree `(p', q')`. -/
theorem πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne {n p q p' q' : I} (h : p + q = n)
    (h' : p' + q' = n) (hne : (p, q) ≠ (p', q')) (x : (K.X p).X q) :
    (K.πTotalProduct c p' q' n h').hom
      ((K.totalToTotalProduct.f n).hom ((K.ιTotal c p q n h).hom x)) = 0 := by
  exact (K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _ hne x).trans
    (by simp)

/-- An element of the total complex is the sum of its components. -/
theorem sum_ιTotal_πTotalProduct_totalToTotalProduct_apply (n : I) (x : (K.total c).X n) :
    ∑ i : Finset.antidiagonal n,
      (K.ιTotal c i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
        ((K.πTotalProduct c i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
          ((K.totalToTotalProduct.f n).hom x)) = x := by
  induction x using K.total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | ι s t h x =>
    rw [Finset.sum_eq_single ⟨(s, t), Finset.mem_antidiagonal.2 h⟩]
    · rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]
    · rintro ⟨⟨s', t'⟩, h'⟩ - hne
      rw [K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _
        fun he ↦ hne (Subtype.ext he.symm), map_zero]
    · simp

variable {K} in
/-- Two elements of the total complex with the same components are equal. -/
theorem total_ext_components {n : I} {x y : (K.total c).X n}
    (h : ∀ p q (hpq : p + q = n), (K.πTotalProduct c p q n hpq).hom
        ((K.totalToTotalProduct.f n).hom x) =
      (K.πTotalProduct c p q n hpq).hom ((K.totalToTotalProduct.f n).hom y)) : x = y := by
  rw [← K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n x,
    ← K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n y]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (h _ _ (Finset.mem_antidiagonal.1 i.property))

omit [Finset.HasAntidiagonal I] in
variable {K} in
/-- A map of bicomplexes acts on the component of bidegree `(p, q)` of an element of the total
complex through its own component of bidegree `(p, q)`. -/
theorem total_map_totalToTotalProduct_f_πTotalProduct_apply
    {L : HomologicalComplex₂ (ModuleCat.{v} R) c c} [L.HasTotal c] [L.HasTotalProduct c]
    (φ : L ⟶ K) {n p q : I} (h : p + q = n) (x : (L.total c).X n) :
    (K.πTotalProduct c p q n h).hom
        ((K.totalToTotalProduct.f n).hom (((total.map φ c).f n).hom x)) =
      ((φ.f p).f q).hom
        ((L.πTotalProduct c p q n h).hom ((L.totalToTotalProduct.f n).hom x)) := by
  have h' := congrArg (·.f n ≫ K.πTotalProduct c p q n h) (totalToTotalProduct_naturality φ)
  simp only [HomologicalComplex.comp_f, Category.assoc, totalProduct.map_f_πTotalProduct] at h'
  exact ConcreteCategory.congr_hom h' x

end Components

/-! ### Families of elements -/

section SingleFamily

variable [DecidableEq I₁] [DecidableEq I₂] (K : HomologicalComplex₂ (ModuleCat.{v} R) c₁ c₂)

/-- The family with the single entry `a`, at `(i, q)`. -/
def singleFamily (i : I₁) (q : I₂) (a : (K.X i).X q) : ∀ i q, (K.X i).X q :=
  Pi.single i (Pi.single q a)

/-- The entry of `HomologicalComplex₂.singleFamily` at its place. -/
@[simp]
lemma singleFamily_eq_same (i : I₁) (q : I₂) (a : (K.X i).X q) : K.singleFamily i q a i q = a := by
  simp [singleFamily]

/-- The other entries of `HomologicalComplex₂.singleFamily` vanish. -/
@[simp]
lemma singleFamily_eq_of_ne {i : I₁} {q : I₂} (a : (K.X i).X q) {i' : I₁} {q' : I₂}
    (h : i' ≠ i ∨ q' ≠ q) : K.singleFamily i q a i' q' = 0 := by
  by_cases hi : i' = i
  · subst hi
    simp [singleFamily, h.resolve_left (not_not_intro rfl)]
  · simp [singleFamily, hi]

end SingleFamily

section Families

variable {I : Type*} [AddMonoid I] [DecidableEq I] [Finset.HasAntidiagonal I] {c : ComplexShape I}
  [c.TensorSigns] (K : HomologicalComplex₂ (ModuleCat.{v} R) c c)

/-- The element of degree `n` of the total complex with the entries `z p q`, for `p + q = n`, of a
family `z` of elements in all bidegrees. -/
noncomputable def totalOfFamily (n : I) : (∀ p q, (K.X p).X q) →ₗ[R] (K.total c).X n where
  toFun z := ∑ i : Finset.antidiagonal n,
    (K.ιTotal c i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom (z i.val.1 i.val.2)
  map_add' z w := by simp [Finset.sum_add_distrib]
  map_smul' r z := by simp [Finset.smul_sum]

/-- `HomologicalComplex₂.totalOfFamily` as a sum over the summands of the total complex. -/
lemma totalOfFamily_apply (n : I) (z : ∀ p q, (K.X p).X q) :
    K.totalOfFamily n z = ∑ i : Finset.antidiagonal n,
      (K.ιTotal c i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
        (z i.val.1 i.val.2) := (rfl)

/-- A family with a single entry gives the image of that entry in the total complex. -/
@[simp]
lemma totalOfFamily_singleFamily (n p q : I) (h : p + q = n) (a : (K.X p).X q) :
    K.totalOfFamily n (K.singleFamily p q a) = (K.ιTotal c p q n h).hom a := by
  rw [totalOfFamily_apply, Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩]
  · simp
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    rw [K.singleFamily_eq_of_ne a, map_zero]
    by_contra! hc
    exact hne (Subtype.ext (Prod.ext hc.1 hc.2))
  · simp

/-- A family with a single entry outside the diagonal `p + q = n` gives the element `0` of degree
`n`. -/
@[simp]
lemma totalOfFamily_singleFamily_of_ne {n p q : I} (h : p + q ≠ n) (a : (K.X p).X q) :
    K.totalOfFamily n (K.singleFamily p q a) = 0 := by
  rw [totalOfFamily_apply]
  refine Finset.sum_eq_zero fun ⟨⟨p', q'⟩, h'⟩ _ ↦ ?_
  rw [K.singleFamily_eq_of_ne a, map_zero]
  by_contra! hc
  exact h (hc.1 ▸ hc.2 ▸ Finset.mem_antidiagonal.1 h')

/-- `HomologicalComplex₂.totalOfFamily` as a sum over the antidiagonal, with the inclusions of the
summands extended by zero to all bidegrees. -/
lemma totalOfFamily_eq_sum_antidiagonal (n : I) (z : ∀ p q, (K.X p).X q) :
    K.totalOfFamily n z =
      ∑ i ∈ Finset.antidiagonal n, (K.ιTotalOrZero c i.1 i.2 n).hom (z i.1 i.2) := by
  rw [totalOfFamily_apply, ← Finset.sum_coe_sort (Finset.antidiagonal n)
    fun i ↦ (K.ιTotalOrZero c i.1 i.2 n).hom (z i.1 i.2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [K.ιTotalOrZero_eq _ _ _ _ (Finset.mem_antidiagonal.1 i.property)]

/-- The component of bidegree `(p, q)`, for `p + q = n`, of the element of the total complex given
by a family is the entry of the family at `(p, q)`. -/
@[simp]
lemma totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply (n : I)
    (z : ∀ p q, (K.X p).X q) (p q : I) (h : p + q = n) :
    (K.πTotalProduct c p q n h).hom ((K.totalToTotalProduct.f n).hom (K.totalOfFamily n z)) =
      z p q := by
  rw [totalOfFamily_apply, map_sum, map_sum,
    Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩]
  · exact ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply ..
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    exact K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne (Finset.mem_antidiagonal.1 h') _
      (fun he ↦ hne (Subtype.ext he)) _
  · simp

variable {K} in
/-- A map of bicomplexes sends the element of the total complex given by a family to the element
given by the images of the entries. -/
@[simp]
lemma total_map_totalOfFamily {L : HomologicalComplex₂ (ModuleCat.{v} R) c c} (φ : K ⟶ L) (n : I)
    (z : ∀ p q, (K.X p).X q) :
    ((total.map φ c).f n).hom (K.totalOfFamily n z) =
      L.totalOfFamily n fun p q ↦ ((φ.f p).f q).hom (z p q) :=
  total_ext_components fun p q hpq ↦ by
    rw [total_map_totalToTotalProduct_f_πTotalProduct_apply,
      totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply,
      totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply]

/-- Every element of the total complex is given by a family of elements. -/
lemma totalOfFamily_surjective (n : I) : Function.Surjective (K.totalOfFamily n) := by
  intro x
  refine ⟨fun p q ↦ if h : p + q = n then (K.πTotalProduct c p q n h).hom
    ((K.totalToTotalProduct.f n).hom x) else 0, total_ext_components fun p q hpq ↦ ?_⟩
  rw [totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply, dite_eq_left hpq]

variable {K} in
/-- Two families give the same element of degree `n` of the total complex exactly when they agree on
the diagonal `p + q = n`. -/
lemma totalOfFamily_eq_iff {n : I} {z w : ∀ p q, (K.X p).X q} :
    K.totalOfFamily n z = K.totalOfFamily n w ↔ ∀ p q, p + q = n → z p q = w p q := by
  refine ⟨fun h p q hpq ↦ ?_, fun h ↦ total_ext_components fun p q hpq ↦ by simp [h p q hpq]⟩
  rw [← K.totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply n z p q hpq, h,
    totalToTotalProduct_f_πTotalProduct_totalOfFamily_apply]

end Families

/-- The component of bidegree `(p, q)` of the differential of an element of the total complex, for a
first-quadrant bicomplex with homological differentials: it is `d_h` of the component of bidegree
`(p + 1, q)` plus `(-1)ᵖ d_v` of the component of bidegree `(p, q + 1)`. -/
theorem total_d_totalToTotalProduct_f_πTotalProduct_down_apply
    (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    [K.HasTotal (ComplexShape.down ℕ)] [K.HasTotalProduct (ComplexShape.down ℕ)]
    (n p q : ℕ) (h : p + q = n)
    (x : (K.total (ComplexShape.down ℕ)).X (n + 1)) :
    (K.πTotalProduct (ComplexShape.down ℕ) p q n h).hom ((K.totalToTotalProduct.f n).hom
        (((K.total (ComplexShape.down ℕ)).d (n + 1) n).hom x)) =
      ((K.d (p + 1) p).f q).hom
          ((K.πTotalProduct (ComplexShape.down ℕ) (p + 1) q (n + 1) (by simp; omega)).hom
            ((K.totalToTotalProduct.f (n + 1)).hom x)) +
        (-1 : ℤ) ^ p • ((K.X p).d (q + 1) q).hom
          ((K.πTotalProduct (ComplexShape.down ℕ) p (q + 1) (n + 1) (by simp; omega)).hom
            ((K.totalToTotalProduct.f (n + 1)).hom x)) := by
  have h₀ := K.totalProduct_d_πTotalProduct (ComplexShape.down ℕ) (n + 1) n p q h
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl),
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl),
    πTotalProductOrZero_eq _ _ _ _ _ (by simp; omega),
    πTotalProductOrZero_eq _ _ _ _ _ (by simp; omega)] at h₀
  have h₁ := congrArg (fun f ↦ (K.totalToTotalProduct.f (n + 1) ≫ f).hom x) h₀
  rw [K.totalToTotalProduct.comm_assoc] at h₁
  simpa [Units.smul_def] using h₁

section Cycles

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] [K.HasTotalProduct (ComplexShape.down ℕ)]

/-- The component of a cycle in the column `p` is a vertical cycle, if the components in the column
`p + 1` vanish. -/
theorem d_πTotalProduct_totalToTotalProduct_eq_zero_of_d_eq_zero {n p q : ℕ}
    (hq : p + q = n + 1) {z : (K.total (ComplexShape.down ℕ)).X (n + 1)}
    (hd : ((K.total (ComplexShape.down ℕ)).d (n + 1) n).hom z = 0)
    (hz : ∀ q' (h : p + 1 + q' = n + 1),
      (K.πTotalProduct (ComplexShape.down ℕ) (p + 1) q' (n + 1) h).hom
        ((K.totalToTotalProduct.f (n + 1)).hom z) = 0) (q' : ℕ) :
    ((K.X p).d q q').hom ((K.πTotalProduct (ComplexShape.down ℕ) p q (n + 1) hq).hom
        ((K.totalToTotalProduct.f (n + 1)).hom z)) = 0 := by
  by_cases h : q' + 1 = q
  · subst h
    have := K.total_d_totalToTotalProduct_f_πTotalProduct_down_apply n p q' (by omega) z
    rw [hd, map_zero, map_zero, hz q' (by omega), map_zero, zero_add] at this
    have := congrArg ((-1 : ℤ) ^ p • ·) this
    simpa only [smul_zero, TauCeti.neg_one_pow_smul_neg_one_pow_smul] using this.symm
  · rw [(K.X p).shape _ _ h]
    simp

/-- The horizontal differential of the component of bidegree `(p + 1, q)` of a cycle is, up to sign,
the vertical differential of the component of bidegree `(p, q + 1)`. -/
theorem d_f_πTotalProduct_totalToTotalProduct_of_d_eq_zero {n p q : ℕ} (hq : p + 1 + q = n + 1)
    {z : (K.total (ComplexShape.down ℕ)).X (n + 1)}
    (hd : ((K.total (ComplexShape.down ℕ)).d (n + 1) n).hom z = 0) :
    ((K.d (p + 1) p).f q).hom ((K.πTotalProduct (ComplexShape.down ℕ) (p + 1) q (n + 1) hq).hom
        ((K.totalToTotalProduct.f (n + 1)).hom z)) =
      -((-1 : ℤ) ^ p • ((K.X p).d (q + 1) q).hom
        ((K.πTotalProduct (ComplexShape.down ℕ) p (q + 1) (n + 1) (by simp; omega)).hom
          ((K.totalToTotalProduct.f (n + 1)).hom z))) := by
  have := K.total_d_totalToTotalProduct_f_πTotalProduct_down_apply n p q (by omega) z
  rw [hd, map_zero, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

end Cycles

end HomologicalComplex₂
