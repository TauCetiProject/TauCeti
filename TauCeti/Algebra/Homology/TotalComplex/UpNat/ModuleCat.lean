/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.ModuleCat
public import TauCeti.Algebra.Homology.TotalComplex.UpNat.RowCoaugmentation
public import TauCeti.Algebra.Homology.TotalComplex.Zigzag

/-!
# Elements of total complexes of first-quadrant bicomplexes of modules

Let `K` be a bicomplex of modules indexed by `ℕ × ℕ` with cohomological differentials. This file
describes the differential of its total complex on elements: on an element `x` of bidegree `(s, t)`
it is `d_h x + (-1)ˢ d_v x` (`HomologicalComplex₂.total_d_ιTotal_apply`), the elementwise form of
`HomologicalComplex₂.ιTotal_total_d_up`. The decomposition of an element into its components holds
for bicomplexes of other shapes too, see
`HomologicalComplex₂.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply`.

An element of degree `n` of the total complex is given by a family of elements in all bidegrees, of
which only the entries on the diagonal `p + q = n` matter (`HomologicalComplex₂.totalOfFamily`).
Under this description the differential of the total complex is the operation
`HomologicalComplex₂.totalD` on families. So two classes on the two edges of `K` correspond under
`HomologicalComplex₂.edgeHomologyIso` exactly when they are joined by a zigzag of elements.

## Main definitions and results

* `HomologicalComplex₂.total_d_ιTotal_apply`: the differential on an element of one bidegree.
* `HomologicalComplex₂.totalOfFamily`: the element of the total complex given by a family.
* `HomologicalComplex₂.total_d_totalOfFamily`: the differential on families.
* `HomologicalComplex₂.edgeHomologyIso_hom_apply_eq_iff_zero`,
  `HomologicalComplex₂.edgeHomologyIso_hom_apply_eq_iff_succ`: the comparison of the two edges of a
  bicomplex on cocycles, in degree `0` and in positive degrees.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Section 9.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))

/-- The differential of the total complex on an element `x` of bidegree `(s, t)` is
`d_h x + (-1)ˢ d_v x`. -/
theorem total_d_ιTotal_apply (s t n : ℕ) (h : s + t = n) (x : (K.X s).X t) :
    ((K.total (up ℕ)).d n (n + 1)).hom ((K.ιTotal (up ℕ) s t n h).hom x) =
      (K.ιTotal (up ℕ) (s + 1) t (n + 1) (by simp; omega)).hom (((K.d s (s + 1)).f t).hom x) +
        (-1 : ℤ) ^ s • (K.ιTotal (up ℕ) s (t + 1) (n + 1) (by simp; omega)).hom
          (((K.X s).d t (t + 1)).hom x) :=
  congrArg (fun f ↦ f.hom x) (K.ιTotal_total_d_up s t n h)

/-! ### Families of elements -/

/-- The element of degree `n` of the total complex with the entries `z p q`, for `p + q = n`, of a
family `z` of elements in all bidegrees. -/
def totalOfFamily (n : ℕ) : (∀ p q, (K.X p).X q) →ₗ[R] (K.total (up ℕ)).X n where
  toFun z := ∑ i : Finset.antidiagonal n,
    (K.ιTotal (up ℕ) i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
      (z i.val.1 i.val.2)
  map_add' z w := by simp [Finset.sum_add_distrib]
  map_smul' r z := by simp [Finset.smul_sum]

/-- `HomologicalComplex₂.totalOfFamily` as a sum over the summands of the total complex. -/
lemma totalOfFamily_apply (n : ℕ) (z : ∀ p q, (K.X p).X q) :
    K.totalOfFamily n z = ∑ i : Finset.antidiagonal n,
      (K.ιTotal (up ℕ) i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
        (z i.val.1 i.val.2) := (rfl)

/-- `HomologicalComplex₂.totalOfFamily` as a sum over the antidiagonal, with the inclusions of the
summands extended by zero to all bidegrees. -/
private lemma totalOfFamily_eq_sum_antidiagonal (n : ℕ) (z : ∀ p q, (K.X p).X q) :
    K.totalOfFamily n z =
      ∑ i ∈ Finset.antidiagonal n, (K.ιTotalOrZero (up ℕ) i.1 i.2 n).hom (z i.1 i.2) := by
  rw [totalOfFamily_apply, ← Finset.sum_coe_sort (Finset.antidiagonal n)
    fun i ↦ (K.ιTotalOrZero (up ℕ) i.1 i.2 n).hom (z i.1 i.2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [K.ιTotalOrZero_eq _ _ _ _ (Finset.mem_antidiagonal.1 i.property)]

/-- Every element of the total complex is given by a family of elements. -/
lemma totalOfFamily_surjective (n : ℕ) : Function.Surjective (K.totalOfFamily n) := by
  classical
  intro x
  refine ⟨fun p q ↦ if h : p + q = n then (K.πTotalProduct (up ℕ) p q n h).hom
    ((K.totalToTotalProduct.f n).hom x) else 0, ?_⟩
  rw [totalOfFamily_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n x)
  rw [dite_eq_left (Finset.mem_antidiagonal.1 i.property)]

variable {K} in
/-- Two families give the same element of degree `n` of the total complex exactly when they agree on
the diagonal `p + q = n`. -/
lemma totalOfFamily_eq_iff {n : ℕ} {z w : ∀ p q, (K.X p).X q} :
    K.totalOfFamily n z = K.totalOfFamily n w ↔ ∀ p q, p + q = n → z p q = w p q := by
  refine ⟨fun h p q hpq ↦ ?_, fun h ↦ ?_⟩
  · rw [← K.sum_ιTotal_totalToTotalProduct_f_πTotalProduct_apply n z p q hpq,
      ← K.sum_ιTotal_totalToTotalProduct_f_πTotalProduct_apply n w p q hpq]
    exact congrArg (fun x ↦ (K.πTotalProduct (up ℕ) p q n hpq).hom
      ((K.totalToTotalProduct.f n).hom x)) h
  · rw [totalOfFamily_apply, totalOfFamily_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg _ (h _ _ (Finset.mem_antidiagonal.1 i.property))

/-- A family with a single entry gives the image of that entry in the total complex. -/
@[simp]
lemma totalOfFamily_singleFamily (n p q : ℕ) (h : p + q = n) (a : (K.X p).X q) :
    K.totalOfFamily n (K.singleFamily p q a) = (K.ιTotal (up ℕ) p q n h).hom a := by
  rw [totalOfFamily_apply, Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩]
  · simp
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    rw [K.singleFamily_eq_of_ne a, map_zero]
    by_contra! hc
    exact hne (Subtype.ext (Prod.ext hc.1 hc.2))
  · simp

/-- The differential of the total complex is `HomologicalComplex₂.totalD` on families. -/
theorem total_d_totalOfFamily (n : ℕ) (z : ∀ p q, (K.X p).X q) :
    ((K.total (up ℕ)).d n (n + 1)).hom (K.totalOfFamily n z) =
      K.totalOfFamily (n + 1) (K.totalD z) := by
  have h₁ : ((K.total (up ℕ)).d n (n + 1)).hom (K.totalOfFamily n z) =
      ∑ i ∈ Finset.antidiagonal n, ((K.ιTotalOrZero (up ℕ) (i.1 + 1) i.2 (n + 1)).hom
          (K.dh i.1 i.2 (z i.1 i.2)) +
        (K.ιTotalOrZero (up ℕ) i.1 (i.2 + 1) (n + 1)).hom (K.dv i.1 i.2 (z i.1 i.2))) := by
    rw [totalOfFamily_eq_sum_antidiagonal, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_antidiagonal.1 hi
    rw [K.ιTotalOrZero_eq _ _ _ _ hi, K.total_d_ιTotal_apply _ _ _ hi,
      K.ιTotalOrZero_eq _ _ _ _ (by simp; omega), K.ιTotalOrZero_eq _ _ _ _ (by simp; omega),
      dh_apply, dv_apply, map_zsmul]
  rw [h₁, totalOfFamily_eq_sum_antidiagonal]
  simp only [totalD_apply, map_add, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

/-! ### The comparison of the two edges on cocycles -/

section Edge

variable {K} {E B : CochainComplex (ModuleCat.{v} R) ℕ} {η : E ⟶ K.X 0} {hη : η ≫ K.d 0 1 = 0}
  {ε : B ⟶ K.flip.X 0} {hε : ε ≫ K.flip.d 0 1 = 0}
  [QuasiIso (K.totalCoaugmentation η hη)] [QuasiIso (K.totalRowCoaugmentation ε hε)]

/-- Classes `x` of a cocycle `e` and `y` of a cocycle `b` correspond under
`HomologicalComplex₂.edgeHomologyIso` exactly when the difference of the images of `e` and `b` has
class zero in the total complex. -/
private lemma edgeHomologyIso_hom_apply_eq_iff_mem {n : ℕ} {e : E.X n} {x : E.homology n}
    (hx : (e, x) ∈ E.moduleCatClassGraph n) {b : B.X n} {y : B.homology n}
    (hy : (b, y) ∈ B.moduleCatClassGraph n) :
    (K.edgeHomologyIso η hη ε hε n).hom x = y ↔
      (K.totalOfFamily n (K.singleFamily 0 n (η.f n e) - K.singleFamily n 0 (ε.f n b)), 0) ∈
        (K.total (up ℕ)).moduleCatClassGraph n := by
  have hx' := HomologicalComplex.map_mem_moduleCatClassGraph (K.totalCoaugmentation η hη) hx
  have hy' := HomologicalComplex.map_mem_moduleCatClassGraph (K.totalRowCoaugmentation ε hε) hy
  have hsub := Submodule.sub_mem _ hx' hy'
  have hfam : K.totalOfFamily n (K.singleFamily 0 n (η.f n e) - K.singleFamily n 0 (ε.f n b)) =
      (K.totalCoaugmentation η hη).f n e - (K.totalRowCoaugmentation ε hε).f n b := by
    rw [map_sub, K.totalOfFamily_singleFamily n 0 n (zero_add n),
      K.totalOfFamily_singleFamily n n 0 (add_zero n), totalCoaugmentation_f,
      totalRowCoaugmentation_f]
    -- a composite of morphisms of modules acts on elements by successive application
    rfl
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (K.totalRowCoaugmentation ε hε) n) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  rw [← hinj.eq_iff, ← ConcreteCategory.comp_apply, edgeHomologyIso_hom_comp_homologyMap,
    ← sub_eq_zero, hfam]
  exact ⟨fun h ↦ h ▸ hsub, HomologicalComplex.eq_of_mem_moduleCatClassGraph hsub⟩

/-- **The comparison of the two edges in degree `0`**: the classes of cocycles `e` of `E` and `b` of
`B` correspond exactly when `e` and `b` have the same image in `(K.X 0).X 0`. -/
theorem edgeHomologyIso_hom_apply_eq_iff_zero {e : E.X 0} {x : E.homology 0}
    (hx : (e, x) ∈ E.moduleCatClassGraph 0) {b : B.X 0} {y : B.homology 0}
    (hy : (b, y) ∈ B.moduleCatClassGraph 0) :
    (K.edgeHomologyIso η hη ε hε 0).hom x = y ↔ η.f 0 e = ε.f 0 b := by
  rw [edgeHomologyIso_hom_apply_eq_iff_mem hx hy,
    CochainComplex.mem_moduleCatClassGraph_zero_zero_iff, ← map_zero (K.totalOfFamily 0),
    totalOfFamily_eq_iff]
  constructor
  · intro h
    simpa [sub_eq_zero] using h 0 0 rfl
  · rintro h p q hpq
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simpa [sub_eq_zero] using h

/-- **The zigzag formula for the comparison of the two edges.** The classes of cocycles `e` of `E`
and `b` of `B` of degree `n + 1` correspond exactly when they are joined by a zigzag: elements
`z p q` of bidegree `(p, q)`, for `p + q = n`, such that `η e` is the vertical differential of
`z 0 n`, the horizontal differential of each entry cancels the signed vertical differential of the
next one, and `ε b` is minus the horizontal differential of `z n 0`. In other words, the images of
`e` and `b` in the total complex differ by the total differential of `z`. -/
theorem edgeHomologyIso_hom_apply_eq_iff_succ {n : ℕ} {e : E.X (n + 1)} {x : E.homology (n + 1)}
    (hx : (e, x) ∈ E.moduleCatClassGraph (n + 1)) {b : B.X (n + 1)} {y : B.homology (n + 1)}
    (hy : (b, y) ∈ B.moduleCatClassGraph (n + 1)) :
    (K.edgeHomologyIso η hη ε hε (n + 1)).hom x = y ↔
      ∃ z : ∀ p q, (K.X p).X q, η.f (n + 1) e = (K.X 0).d n (n + 1) (z 0 n) ∧
        (∀ p q, p + q + 1 = n → (K.d p (p + 1)).f (q + 1) (z p (q + 1)) =
          (-1 : ℤ) ^ p • (K.X (p + 1)).d q (q + 1) (z (p + 1) q)) ∧
        ε.f (n + 1) b = -(K.d n (n + 1)).f 0 (z n 0) := by
  rw [edgeHomologyIso_hom_apply_eq_iff_mem hx hy,
    CochainComplex.mem_moduleCatClassGraph_succ_zero_iff, (K.totalOfFamily_surjective n).exists]
  refine exists_congr fun z ↦ ?_
  have hd : (K.total (up ℕ)).d n (n + 1) (K.totalOfFamily n z) =
      K.totalOfFamily (n + 1) (K.totalD z) := K.total_d_totalOfFamily n z
  rw [hd, totalOfFamily_eq_iff]
  have h₁ : K.singleFamily (n + 1) 0 (ε.f (n + 1) b) 0 (n + 1) = 0 :=
    K.singleFamily_eq_of_ne _ (.inl (by simp))
  have h₂ : K.singleFamily 0 (n + 1) (η.f (n + 1) e) (n + 1) 0 = 0 :=
    K.singleFamily_eq_of_ne _ (.inl (by simp))
  have hdv (p q : ℕ) (a : (K.X (p + 1)).X q) :
      K.dv (p + 1) q a = -((-1 : ℤ) ^ p • (K.X (p + 1)).d q (q + 1) a) := by
    rw [dv_apply, pow_succ, mul_neg_one, neg_smul]
  constructor
  · refine fun h ↦ ⟨?_, fun p q hpq ↦ ?_, ?_⟩
    · simpa [h₁, dv_apply] using (h 0 (n + 1) (by simp)).symm
    · have h := h (p + 1) (q + 1) (by omega)
      rw [totalD_succ_succ, Pi.sub_apply, Pi.sub_apply, K.singleFamily_eq_of_ne _ (.inl (by simp)),
        K.singleFamily_eq_of_ne _ (.inr (by simp)), sub_zero, hdv, ← sub_eq_add_neg,
        sub_eq_zero] at h
      exact (K.dh_apply _).symm.trans h
    · have h := h (n + 1) 0 (by simp)
      simp only [totalD_succ_zero, Pi.sub_apply, h₂, singleFamily_eq_same, zero_sub] at h
      rw [← K.dh_apply, h, neg_neg]
  · rintro ⟨h₀, h, h'⟩ (_ | p) (_ | q) hpq
    · simp at hpq
    · obtain rfl : q = n := by omega
      simp [h₁, dv_apply, h₀]
    · obtain rfl : p = n := by omega
      simp only [totalD_succ_zero, Pi.sub_apply, h₂, singleFamily_eq_same, zero_sub, h', neg_neg]
      exact K.dh_apply _
    · rw [totalD_succ_succ, Pi.sub_apply, Pi.sub_apply, K.singleFamily_eq_of_ne _ (.inl (by simp)),
        K.singleFamily_eq_of_ne _ (.inr (by simp)), sub_zero, hdv, ← sub_eq_add_neg, sub_eq_zero]
      exact (K.dh_apply _).trans (h p q (by omega))

end Edge

end HomologicalComplex₂
