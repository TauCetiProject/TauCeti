/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Simplicial.RationalPoint
public import TauCeti.RingTheory.MilnorK.Homogeneous
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Polynomial.Laurent.Adjoin
import TauCeti.Algebra.Polynomial.Laurent.Augmentation
import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing

/-!
# The symbol map from Milnor K-theory to the diagonal of Bloch's higher Chow groups

Let `k` be a field and `z^n(k, •)` Bloch's cycle complex of `Spec k` in codimension `n`, which is
`Chow.simplicialCycleComplex k (Spec k) (-n)` in the grading by dimension. In degree `n` it consists
of zero-cycles on the algebraic `n`-simplex, and all of them are cycles of the complex. This file
constructs the homomorphism
`K_nᴹ(k) → H_n(z^n(k, •))`, `{g_0, …, g_{n-1}} ↦ [(t_0 : ⋯ : t_n)]`,
where `t` is the rational point with `g_i = -t_i / (t_{i+1} + ⋯ + t_n)`, for every field `k` and
every `n` (`Chow.milnorSymbolMap`). By the theorem of Nesterenko–Suslin and Totaro this is an
isomorphism; here only the map is constructed.

That the class of the point is additive in each entry and satisfies the Steinberg relation is shown
by explicit rational curves, all of them embeddings of the multiplicative group `𝔾ₘ` in a simplex:

* additivity comes from the hyperbolas in `IsReciprocal.add_eq_sum`;
* for the Steinberg relation, the curves `x ↦ q (x - a, -x, (x - 1) / x, y / x)` and
  `x ↦ q (x - a, -(x - 1)² / x, -1, y / x)` express the classes for `{a, 1 - a, …}` and
  `{1 - a, a, …}` by one additive function `z` of `1 - a`, as `-z(1 - a)` and `2 z(1 - a)`.
  Additivity of `z` then bounds the order of these classes by three, and the symbol `{-1, 2, …}`
  bounds it by two.

No extension of `k` and no transfer is used, so that the argument also covers the fields with two
and three elements. The other entries of the symbol are carried along by an induction in which the
sum of the coordinates is an arbitrary constant `e` instead of `1`: removing the first
coordinate changes this constant.

## Main declarations

* `Chow.symbolPoint`: the barycentric coordinates of the point of a symbol. The points of symbols
  without the entry `1` are the rational points off the faces and off the hyperplanes
  `t_i + ⋯ + t_n = 0` (`Chow.symbolPoint_ne_zero_iff`, `Chow.exists_symbolPoint_eq`).
* `Chow.diagonalClass`: the class in `H_n(z^n(k, •))` of a zero-cycle on the `n`-simplex, with
  `Chow.diagonalClass_surjective` and `Chow.diagonalClass_eq_zero_iff`.
* `Chow.milnorSymbolMap`: the symbol map, with its value on symbols
  `Chow.milnorSymbolMap_symbol`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* Yu. Nesterenko and A. Suslin, *Homology of the general linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145.
* B. Totaro, *Milnor K-theory is the simplest part of algebraic K-theory*, K-Theory 6 (1992),
  177–189.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Theorem 5.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial
open LaurentPolynomial (T C)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {m n : ℕ}

/-! ### Reciprocity on the multiplicative group -/

section Reciprocity

variable {M : Type*} [AddCommGroup M]

/-- A function `φ` on the tuples `(t_0, …, t_n)` of elements of `k` satisfies *reciprocity* for the
sum `e` if it vanishes on tuples with a zero entry, and if for every closed embedding
`t : 𝔾ₘ → 𝔸ⁿ⁺²` with image in the hyperplane `t_0 + ⋯ + t_{n+1} = e`, such that the zeros of each
coordinate `t_i` are rational and are not zeros of the other coordinates, the alternating sum over
`i` of the values of `φ` at the zeros of `t_i`, counted with multiplicity, is zero. -/
private structure IsReciprocal (e : k) (φ : (Fin (n + 1) → k) → M) : Prop where
  eq_zero {t : Fin (n + 1) → k} {i : Fin (n + 1)} (h : t i = 0) : φ t = 0
  sum_eq_zero {t : Fin (n + 2) → k[T;T⁻¹]} (ht : ∑ i, t i = C e)
    (hT : T 1 ∈ Algebra.adjoin k (Set.range t)) (hT' : T (-1) ∈ Algebra.adjoin k (Set.range t))
    {s : Fin (n + 2) → Multiset kˣ}
    (hs : ∀ i, Associated ((s i).map fun a : kˣ ↦ T 1 - C (a : k)).prod (t i))
    (hne : ∀ i, ∀ a ∈ s i, ∀ j ≠ i, laurentEval (R := k) a (t j) ≠ 0) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((s i).map fun a ↦ φ (laurentEval (R := k) a ∘ t ∘ i.succAbove)).sum = 0

omit [Field k] in
private lemma cons_comp_succAbove_zero (x : k) (t : Fin (n + 1) → k) :
    (Fin.cons x t : Fin (n + 2) → k) ∘ (0 : Fin (n + 2)).succAbove = t := by
  ext j; simp

omit [Field k] in
private lemma cons_comp_succAbove_succ (x : k) (t : Fin (n + 1) → k) (i : Fin (n + 1)) :
    (Fin.cons x t : Fin (n + 2) → k) ∘ i.succ.succAbove = Fin.cons x (t ∘ i.succAbove) := by
  ext j; cases j using Fin.cases <;> simp

/-- Fixing the first entry preserves reciprocity. -/
private lemma IsReciprocal.cons {e : k} {φ : (Fin (n + 2) → k) → M} (h : IsReciprocal e φ) (f : k) :
    IsReciprocal (e - f) fun t : Fin (n + 1) → k ↦ φ (Fin.cons f t) where
  eq_zero {t i} hi := h.eq_zero (i := i.succ) (by simpa using hi)
  sum_eq_zero {t} ht hT hT' {s} hs hne := by
    obtain rfl | hf := eq_or_ne f 0
    · have h0 (t : Fin (n + 1) → k) : φ (Fin.cons 0 t) = 0 := h.eq_zero (i := 0) rfl
      simp only [h0, Multiset.map_const', Multiset.sum_replicate, smul_zero, Finset.sum_const_zero]
    have hsub : Algebra.adjoin k (Set.range t) ≤
        Algebra.adjoin k (Set.range (Fin.cons (C f) t : Fin (n + 3) → k[T;T⁻¹])) :=
      Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩)
    have H := h.sum_eq_zero (t := Fin.cons (C f) t) (s := Fin.cons 0 s)
      (by rw [Fin.sum_univ_succ]; simp [ht]) (hsub hT) (hsub hT')
      (fun i ↦ by
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_zero, Multiset.map_zero, Multiset.prod_zero]
          exact associated_one_iff_isUnit.mpr (hf.isUnit.map C) |>.symm
        | succ i => simpa using hs i)
      (fun i a ha j hj ↦ by
        cases i using Fin.cases with
        | zero => simp at ha
        | succ i =>
          cases j using Fin.cases with
          | zero => simpa [-LaurentPolynomial.single_eq_C_mul_T] using hf
          | succ j => simpa using hne i a (by simpa using ha) j (by simpa using hj))
    rw [Fin.sum_univ_succ] at H
    simp only [Fin.cons_zero, Multiset.map_zero, Multiset.sum_zero, smul_zero, zero_add,
      Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      neg_eq_zero] at H
    rw [← H]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _ (Multiset.map_congr rfl
      fun a _ ↦ congrArg φ (funext fun j ↦ ?_)))
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.removeNth]

private lemma T_neg_one_mul_T_one : (T (-1) * T 1 : k[T;T⁻¹]) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

private lemma laurentEval_C_apply (a : kˣ) (x : k) : laurentEval (R := k) a (C x) = x := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Reciprocity for a curve with two coordinates `t₀`, `t₁`, followed by constant multiples of an
invertible function `u`. -/
private lemma IsReciprocal.sum_eq_sum {e : k} {φ : (Fin (m + 2) → k) → M} (h : IsReciprocal e φ)
    {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) {t₀ t₁ u : k[T;T⁻¹]}
    (hu : IsUnit u) (ht : t₀ + t₁ + u = C e) (hT : T 1 ∈ Algebra.adjoin k {t₁, u})
    (hT' : T (-1) ∈ Algebra.adjoin k {t₁, u}) {s₀ s₁ : Multiset kˣ}
    (hs₀ : Associated (s₀.map fun w : kˣ ↦ T 1 - C (w : k)).prod t₀)
    (hs₁ : Associated (s₁.map fun w : kˣ ↦ T 1 - C (w : k)).prod t₁)
    (h₀ : ∀ w ∈ s₀, laurentEval (R := k) w t₁ ≠ 0)
    (h₁ : ∀ w ∈ s₁, laurentEval (R := k) w t₀ ≠ 0) :
    (s₀.map fun w : kˣ ↦ φ (Fin.cons (laurentEval (R := k) w t₁)
        fun j ↦ laurentEval (R := k) w u * y j)).sum =
      (s₁.map fun w : kˣ ↦ φ (Fin.cons (laurentEval (R := k) w t₀)
        fun j ↦ laurentEval (R := k) w u * y j)).sum := by
  by_cases hy0 : ∃ j, y j = 0
  · obtain ⟨j, hj⟩ := hy0
    have h0 (x z : k) : φ (Fin.cons x fun j ↦ z * y j) = 0 := h.eq_zero (i := j.succ) (by simp [hj])
    simp only [h0, Multiset.map_const', Multiset.sum_replicate, smul_zero]
  push Not at hy0
  let t : Fin (m + 3) → k[T;T⁻¹] := Fin.cons t₀ (Fin.cons t₁ fun j ↦ C (y j) * u)
  have hval (w : kˣ) : laurentEval (R := k) w ∘ t = Fin.cons (laurentEval (R := k) w t₀)
      (Fin.cons (laurentEval (R := k) w t₁) fun j ↦ laurentEval (R := k) w u * y j) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) j <;>
    simp only [t, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, map_mul, laurentEval_C_apply,
      mul_comm (y _)]
  have htail (w : kˣ) (j) : laurentEval (R := k) w u * y j ≠ 0 :=
    mul_ne_zero (hu.map (laurentEval (R := k) w)).ne_zero (hy0 j)
  have hsum : ∑ j, C (y j) * u = u := by
    rw [← Finset.sum_mul, ← map_sum, hy, map_one, one_mul]
  have hle : Algebra.adjoin k {t₁, u} ≤ Algebra.adjoin k (Set.range t) := by
    refine Algebra.adjoin_le (Set.insert_subset (Algebra.subset_adjoin ⟨1, rfl⟩)
      (Set.singleton_subset_iff.mpr ?_))
    exact hsum ▸ sum_mem fun j _ ↦ Algebra.subset_adjoin ⟨j.succ.succ, by simp [t]⟩
  have H := h.sum_eq_zero (t := t) (s := Fin.cons s₀ (Fin.cons s₁ 0)) ?_ (hle hT) (hle hT') ?_ ?_
  · simpa only [Fin.sum_univ_succ (n := m + 2), Fin.sum_univ_succ (n := m + 1), Fin.cons_zero,
      Fin.cons_succ, Pi.zero_apply, Multiset.map_zero, Multiset.sum_zero, smul_zero,
      Finset.sum_const_zero, add_zero, Fin.val_zero, Fin.val_succ, pow_zero, zero_add, pow_one,
      one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero, ← Function.comp_assoc, hval,
      cons_comp_succAbove_zero, cons_comp_succAbove_succ] using H
  · simp only [t, Fin.sum_univ_succ (n := m + 2), Fin.sum_univ_succ (n := m + 1), Fin.cons_zero,
      Fin.cons_succ, hsum, ← ht, add_assoc]
  · exact Fin.cases hs₀ (Fin.cases hs₁ fun j ↦
      (associated_unit_mul_right _ _ (((hy0 j).isUnit.map C).mul hu)).trans (.of_eq (by simp [t])))
  · intro i w hwi j hj
    rw [← Function.comp_apply (f := laurentEval (R := k) w), hval]
    revert hwi hj
    refine Fin.cases (fun hwi ↦ ?_) (Fin.cases (fun hwi ↦ ?_) fun i hwi ↦ by simp at hwi) i
    · exact Fin.cases (fun h ↦ absurd rfl h) (Fin.cases (fun _ ↦ h₀ w hwi) fun j _ ↦ htail w j) j
    · exact Fin.cases (fun _ ↦ h₁ w hwi) (Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ htail w j) j

/-- **Addition along a hyperbola.** Fix `y` with sum `1` and let `a, b ≠ 0`. The first two
coordinates of the curve `(-(x - a) (x - b) / x, a b / x + e - a - b, x y)` vanish at `a` and `b`,
and at the elements `z` in the statement. -/
private lemma IsReciprocal.add_eq_sum {e : k} {φ : (Fin (m + 2) → k) → M} (h : IsReciprocal e φ)
    {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) {a b : kˣ} (ha : (a : k) ≠ e)
    (hb : (b : k) ≠ e) {z : Multiset kˣ}
    (hz : Associated (z.map fun w : kˣ ↦ T 1 - C (w : k)).prod
      (C (a * b : k) * T (-1) + C (e - a - b)))
    (hz' : ∀ w ∈ z, (a * b * (w : k)⁻¹ + (e - a - b) : k) = 0) :
    φ (Fin.cons (e - a) fun j ↦ a * y j) + φ (Fin.cons (e - b) fun j ↦ b * y j) =
      (z.map fun w : kˣ ↦ φ (Fin.cons (e - w) fun j ↦ w * y j)).sum := by
  have hYX := T_neg_one_mul_T_one (k := k)
  set t₁ : k[T;T⁻¹] := C (a * b : k) * T (-1) + C (e - a - b) with ht₁
  have hev₀ (w : kˣ) : laurentEval (R := k) w (-T (-1) * ((T 1 - C (a : k)) * (T 1 - C (b : k)))) =
      -(w : k)⁻¹ * ((w - a) * (w - b)) := by
    simp only [map_neg, map_mul, map_sub, laurentEval_C_apply, laurentEval_T, zpow_one,
      zpow_neg_one, Units.val_inv_eq_inv_val]
  have hev₁ (w : kˣ) : laurentEval (R := k) w t₁ = a * b * (w : k)⁻¹ + (e - a - b) := by
    simp only [ht₁, map_mul, map_add, laurentEval_C_apply, laurentEval_T, zpow_neg_one,
      Units.val_inv_eq_inv_val]
  have hevT (w : kˣ) : laurentEval (R := k) w (T 1) = w := by rw [laurentEval_T, zpow_one]
  have hw {w : kˣ} (hw : w ∈ z) : -(w : k)⁻¹ * ((w - a) * (w - b)) = e - w := by
    have := hz' w hw
    field_simp at this ⊢
    linear_combination -this
  have hva : (a * b * (a : k)⁻¹ + (e - a - b) : k) = e - a := by field_simp; ring
  have hvb : (a * b * (b : k)⁻¹ + (e - a - b) : k) = e - b := by field_simp; ring
  have H := h.sum_eq_sum hy (LaurentPolynomial.isUnit_T 1) (s₀ := {a, b}) (s₁ := z)
    (t₀ := -T (-1) * ((T 1 - C (a : k)) * (T 1 - C (b : k)))) (t₁ := t₁)
    (by simp only [ht₁, map_mul, map_sub]
        linear_combination (-(T 1) + C (a : k) + C (b : k)) * hYX)
    (Algebra.subset_adjoin (by simp)) ?_
    ((associated_unit_mul_right _ (-T (-1) : k[T;T⁻¹]) (LaurentPolynomial.isUnit_T (-1)).neg).trans
      (.of_eq (by simp))) hz ?_ ?_
  · simp only [hev₀, hev₁, hevT, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, hva, hvb] at H
    rw [H]
    exact congrArg _ (Multiset.map_congr rfl fun w hwz ↦ by rw [hw hwz])
  · have hC (x : k) : (C x : k[T;T⁻¹]) ∈ Algebra.adjoin k {t₁, T 1} :=
      Subalgebra.algebraMap_mem _ x
    have : (T (-1) : k[T;T⁻¹]) = C (↑a⁻¹ * ↑b⁻¹ : k) * (t₁ - C (e - a - b)) := by
      rw [ht₁, add_sub_cancel_right, ← mul_assoc, ← map_mul, mul_mul_mul_comm, a.inv_mul,
        b.inv_mul, mul_one, map_one, one_mul]
    exact this ▸ mul_mem (hC _) (sub_mem (Algebra.subset_adjoin (by simp)) (hC _))
  · intro w hwi
    obtain rfl | rfl : w = a ∨ w = b := by simpa using hwi
    · rw [hev₁, hva]
      exact sub_ne_zero.mpr ha.symm
    · rw [hev₁, hvb]
      exact sub_ne_zero.mpr hb.symm
  · intro w hwi h0
    rw [hev₀] at h0
    have hwe : e = w := sub_eq_zero.mp ((hw hwi).symm.trans h0)
    obtain h | h : (w : k) = a ∨ (w : k) = b := by simpa [sub_eq_zero] using h0
    · exact ha (h.symm.trans hwe.symm)
    · exact hb (h.symm.trans hwe.symm)

/-- **Addition along a hyperbola.** For fixed `y` with sum `1`, the value of `φ` at the point
`(e - 1/c, y/c)` is additive in `c` for the formal group law `c + d - e c d`. -/
private lemma IsReciprocal.map_add {e : k} {φ : (Fin (m + 2) → k) → M} (h : IsReciprocal e φ)
    {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) {c d : k} (hc : e * c ≠ 1) (hd : e * d ≠ 1) :
    φ (Fin.cons (e - (c + d - e * c * d)⁻¹) fun j ↦ (c + d - e * c * d)⁻¹ * y j) =
      φ (Fin.cons (e - c⁻¹) fun j ↦ c⁻¹ * y j) + φ (Fin.cons (e - d⁻¹) fun j ↦ d⁻¹ * y j) := by
  have hzero (x : k) : φ (Fin.cons x fun j ↦ (0 : k)⁻¹ * y j) = 0 :=
    h.eq_zero (i := Fin.succ 0) (by simp)
  obtain rfl | hc0 := eq_or_ne c 0
  · simp [hzero, -inv_zero]
  obtain rfl | hd0 := eq_or_ne d 0
  · simp [hzero, -inv_zero]
  obtain ⟨g, hg⟩ : ∃ g, g = c + d - e * c * d := ⟨_, rfl⟩
  have hge : e - c⁻¹ - d⁻¹ = -(g * (c⁻¹ * d⁻¹)) := by rw [hg]; field_simp; ring
  have key := @h.add_eq_sum _ _ _ _ _ _ _ _ hy (Units.mk0 _ (inv_ne_zero hc0))
    (Units.mk0 _ (inv_ne_zero hd0)) (by simpa using fun h ↦ hc (by simp [← h, hc0]))
    (by simpa using fun h ↦ hd (by simp [← h, hd0]))
  simp only [Units.val_mk0, hge] at key
  rw [← hg]
  have hu : IsUnit (C (c⁻¹ * d⁻¹) * T (-1) : k[T;T⁻¹]) :=
    ((mul_ne_zero (inv_ne_zero hc0) (inv_ne_zero hd0)).isUnit.map C).mul
      (LaurentPolynomial.isUnit_T (-1))
  obtain rfl | hg0 := eq_or_ne g 0
  · rw [hzero, @key 0 ((associated_unit_mul_right _ _ hu).trans (.of_eq (by simp))) (by simp)]
    rfl
  · rw [@key {Units.mk0 _ (inv_ne_zero hg0)} ?_ (by simp [mul_comm])]
    · simp
    · have h1 : (C g * C g⁻¹ : k[T;T⁻¹]) = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
      refine (associated_unit_mul_right _ _ ((hg0.isUnit.map C).mul hu).neg).trans (.of_eq ?_)
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Units.val_mk0, map_mul, map_neg]
      linear_combination (C c⁻¹ * C d⁻¹ * T (-1)) * h1 -
        (C g * C c⁻¹ * C d⁻¹) * T_neg_one_mul_T_one (k := k)

/-- Reciprocity for a curve with three coordinates `t₀`, `t₁`, `t₂`, followed by constant multiples
of `1/x`. -/
private lemma IsReciprocal.sum_sub_sum_add_sum_eq_zero {e : k} {φ : (Fin (m + 3) → k) → M}
    (h : IsReciprocal e φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) {q : k}
    {t₀ t₁ t₂ : k[T;T⁻¹]} (ht : t₀ + t₁ + t₂ + C q * T (-1) = C e)
    (hT : T 1 ∈ Algebra.adjoin k {t₀}) {s₀ s₁ s₂ : Multiset kˣ}
    (hs₀ : Associated (s₀.map fun w : kˣ ↦ T 1 - C (w : k)).prod t₀)
    (hs₁ : Associated (s₁.map fun w : kˣ ↦ T 1 - C (w : k)).prod t₁)
    (hs₂ : Associated (s₂.map fun w : kˣ ↦ T 1 - C (w : k)).prod t₂)
    (h₀ : ∀ w ∈ s₀, laurentEval (R := k) w t₁ ≠ 0 ∧ laurentEval (R := k) w t₂ ≠ 0)
    (h₁ : ∀ w ∈ s₁, laurentEval (R := k) w t₀ ≠ 0 ∧ laurentEval (R := k) w t₂ ≠ 0)
    (h₂ : ∀ w ∈ s₂, laurentEval (R := k) w t₀ ≠ 0 ∧ laurentEval (R := k) w t₁ ≠ 0) :
    (s₀.map fun w : kˣ ↦ φ (Fin.cons (laurentEval (R := k) w t₁)
        (Fin.cons (laurentEval (R := k) w t₂) fun j ↦ q * (w : k)⁻¹ * y j))).sum -
      (s₁.map fun w : kˣ ↦ φ (Fin.cons (laurentEval (R := k) w t₀)
        (Fin.cons (laurentEval (R := k) w t₂) fun j ↦ q * (w : k)⁻¹ * y j))).sum +
      (s₂.map fun w : kˣ ↦ φ (Fin.cons (laurentEval (R := k) w t₀)
        (Fin.cons (laurentEval (R := k) w t₁) fun j ↦ q * (w : k)⁻¹ * y j))).sum = 0 := by
  by_cases hqy : ∃ j, q * y j = 0
  · obtain ⟨j, hj⟩ := hqy
    have h0 (x x' z : k) : φ (Fin.cons x (Fin.cons x' fun j ↦ q * z * y j)) = 0 :=
      h.eq_zero (i := j.succ.succ) (by simp [mul_right_comm q z, hj])
    simp only [h0, Multiset.map_const', Multiset.sum_replicate, smul_zero, sub_zero, add_zero]
  push Not at hqy
  have hq : q ≠ 0 := left_ne_zero_of_mul (hqy 0)
  have hy0 (j) : y j ≠ 0 := right_ne_zero_of_mul (hqy j)
  let t : Fin (m + 4) → k[T;T⁻¹] :=
    Fin.cons t₀ (Fin.cons t₁ (Fin.cons t₂ fun j ↦ C (y j) * (C q * T (-1))))
  have hval (w : kˣ) : laurentEval (R := k) w ∘ t =
      Fin.cons (laurentEval (R := k) w t₀) (Fin.cons (laurentEval (R := k) w t₁)
        (Fin.cons (laurentEval (R := k) w t₂) fun j ↦ q * (w : k)⁻¹ * y j)) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_)) j <;>
    simp only [t, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, map_mul,
      laurentEval_C_apply, laurentEval_T, zpow_neg_one, Units.val_inv_eq_inv_val, mul_comm (y _)]
  have htail (w : kˣ) (j) : q * (w : k)⁻¹ * y j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq (inv_ne_zero w.ne_zero)) (hy0 j)
  have hsum : ∑ j, C (y j) * (C q * T (-1)) = (C q * T (-1) : k[T;T⁻¹]) := by
    rw [← Finset.sum_mul, ← map_sum, hy, map_one, one_mul]
  have H := h.sum_eq_zero (t := t) (s := Fin.cons s₀ (Fin.cons s₁ (Fin.cons s₂ 0))) ?_
    (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := t) 0)) hT) ?_ ?_ ?_
  · simpa only [Fin.sum_univ_succ (n := m + 3), Fin.sum_univ_succ (n := m + 2),
      Fin.sum_univ_succ (n := m + 1), Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
      Multiset.map_zero, Multiset.sum_zero, smul_zero, Finset.sum_const_zero, add_zero,
      Fin.val_zero, Fin.val_succ, pow_zero, zero_add, pow_one, one_smul, neg_smul,
      one_add_one_eq_two, even_two.neg_one_pow, ← Function.comp_assoc, hval,
      cons_comp_succAbove_zero, cons_comp_succAbove_succ, ← add_assoc, ← sub_eq_add_neg] using H
  · simp only [t, Fin.sum_univ_succ (n := m + 3), Fin.sum_univ_succ (n := m + 2),
      Fin.sum_univ_succ (n := m + 1), Fin.cons_zero, Fin.cons_succ, hsum, ← ht, add_assoc]
  · have h1 : (T (-1) : k[T;T⁻¹]) = C q⁻¹ * ∑ j : Fin (m + 1), t j.succ.succ.succ := by
      simp only [t, Fin.cons_succ, hsum]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
    exact h1 ▸ mul_mem (Subalgebra.algebraMap_mem _ q⁻¹)
      (sum_mem fun j _ ↦ Algebra.subset_adjoin ⟨_, rfl⟩)
  · refine Fin.cases hs₀ (Fin.cases hs₁ (Fin.cases hs₂ fun j ↦ ?_))
    exact (associated_unit_mul_right _ _ (((hy0 j).isUnit.map C).mul ((hq.isUnit.map C).mul
      (LaurentPolynomial.isUnit_T (-1))))).trans (.of_eq (by simp [t]))
  · intro i w hwi j hj
    rw [← Function.comp_apply (f := laurentEval (R := k) w), hval]
    revert hwi hj
    refine Fin.cases (fun hwi ↦ ?_) (Fin.cases (fun hwi ↦ ?_)
      (Fin.cases (fun hwi ↦ ?_) fun i hwi ↦ by simp at hwi)) i
    · exact Fin.cases (fun h ↦ absurd rfl h) (Fin.cases (fun _ ↦ (h₀ w hwi).1)
        (Fin.cases (fun _ ↦ (h₀ w hwi).2) fun j _ ↦ htail w j)) j
    · exact Fin.cases (fun _ ↦ (h₁ w hwi).1) (Fin.cases (fun h ↦ absurd rfl h)
        (Fin.cases (fun _ ↦ (h₁ w hwi).2) fun j _ ↦ htail w j)) j
    · exact Fin.cases (fun _ ↦ (h₂ w hwi).1) (Fin.cases (fun _ ↦ (h₂ w hwi).2)
        (Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ htail w j)) j

private lemma T_one_mem_adjoin {q a : k} (hq : q ≠ 0) :
    (T 1 : k[T;T⁻¹]) ∈ Algebra.adjoin k {C q * (T 1 - C a)} := by
  have h : (T 1 : k[T;T⁻¹]) = C q⁻¹ * (C q * (T 1 - C a)) + C a := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul, sub_add_cancel]
  have h' := add_mem (mul_mem (Subalgebra.algebraMap_mem _ q⁻¹)
    (Algebra.subset_adjoin (Set.mem_singleton (C q * (T 1 - C a)))))
    (Subalgebra.algebraMap_mem (Algebra.adjoin k {C q * (T 1 - C a)}) a)
  rwa [← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, ← h] at h'

/-- The relation from the first curve for the Steinberg relation,
`q (x - a, -x, (x - 1) / x, y / x)`. -/
private lemma IsReciprocal.steinberg_add_eq_zero {q : k} {a : kˣ} {φ : (Fin (m + 3) → k) → M}
    (h : IsReciprocal (q * (1 - a)) φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) :
    φ (Fin.cons (-(q * a)) (Fin.cons (-(q * (a : k)⁻¹ * (1 - a))) fun j ↦ q * (a : k)⁻¹ * y j)) +
      φ (Fin.cons (q * (1 - a)) (Fin.cons (-q) fun j ↦ q * y j)) = 0 := by
  obtain rfl | hq := eq_or_ne q 0
  · rw [h.eq_zero (i := 0) (by simp), h.eq_zero (i := 0) (by simp), add_zero]
  obtain ha | ha := eq_or_ne (a : k) 1
  · rw [h.eq_zero (i := Fin.succ 0) (by simp [ha]), h.eq_zero (i := 0) (by simp [ha]), add_zero]
  have hYX := T_neg_one_mul_T_one (k := k)
  have key := h.sum_sub_sum_add_sum_eq_zero hy (t₀ := C q * (T 1 - C (a : k)))
    (t₁ := -(C q * T 1)) (t₂ := C q * T (-1) * (T 1 - C 1)) (s₀ := {a}) (s₁ := 0) (s₂ := {1})
    (by simp only [map_mul, map_sub, map_one]; linear_combination (C q) * hYX)
    (T_one_mem_adjoin hq)
    ((associated_unit_mul_right _ _ (hq.isUnit.map C)).trans (.of_eq (by simp)))
    ((associated_unit_mul_right _ _
      ((hq.isUnit.map C).mul (LaurentPolynomial.isUnit_T 1)).neg).trans (.of_eq (by simp)))
    ((associated_unit_mul_right _ _
      ((hq.isUnit.map C).mul (LaurentPolynomial.isUnit_T (-1)))).trans (.of_eq (by simp)))
    (by simpa [laurentEval_C_apply, hq, sub_eq_zero] using ha) (by simp)
    (by simpa [laurentEval_C_apply, hq, sub_eq_zero] using ha.symm)
  have h1 : q * (a : k)⁻¹ * (a - 1) = -(q * (a : k)⁻¹ * (1 - a)) := by ring
  simpa [h1] using key

/-- The relation from the second curve for the Steinberg relation,
`q (x - a, -(x - 1) ^ 2 / x, -1, y / x)`. -/
private lemma IsReciprocal.steinberg_sub_eq_zero {q : k} {a : kˣ} {φ : (Fin (m + 3) → k) → M}
    (h : IsReciprocal (q * (1 - a)) φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) :
    φ (Fin.cons (-(q * (a : k)⁻¹ * (1 - a) ^ 2)) (Fin.cons (-q) fun j ↦ q * (a : k)⁻¹ * y j)) -
      2 • φ (Fin.cons (q * (1 - a)) (Fin.cons (-q) fun j ↦ q * y j)) = 0 := by
  obtain rfl | hq := eq_or_ne q 0
  · rw [h.eq_zero (i := 0) (by simp), h.eq_zero (i := 0) (by simp), smul_zero, sub_zero]
  obtain ha | ha := eq_or_ne (a : k) 1
  · rw [h.eq_zero (i := 0) (by simp [ha]), h.eq_zero (i := 0) (by simp [ha]), smul_zero, sub_zero]
  have hYX := T_neg_one_mul_T_one (k := k)
  have key := h.sum_sub_sum_add_sum_eq_zero hy
    (t₀ := C q * (T 1 - C (a : k)))
    (t₁ := -(C q * T (-1) * (T 1 - C 1) ^ 2)) (t₂ := -C q) (s₀ := {a}) (s₁ := {1, 1}) (s₂ := 0)
    (by simp only [map_mul, map_sub, map_one]; linear_combination (-C q * (T 1 - 2)) * hYX)
    (T_one_mem_adjoin hq)
    ((associated_unit_mul_right _ _ (hq.isUnit.map C)).trans (.of_eq (by simp)))
    ((associated_unit_mul_right _ _
      ((hq.isUnit.map C).mul (LaurentPolynomial.isUnit_T (-1))).neg).trans
        (.of_eq (by simp [pow_two])))
    ((associated_unit_mul_right _ _ (hq.isUnit.map C).neg).trans (.of_eq (by simp)))
    (by simpa [laurentEval_C_apply, hq, sub_eq_zero] using ha)
    (by simpa [laurentEval_C_apply, hq, sub_eq_zero] using ha.symm) (by simp)
  have h1 : ((a : k) - 1) ^ 2 = (1 - a) ^ 2 := by ring
  simpa [h1, two_nsmul] using key

/-- An additive function `z` and a function `σ` on a field related by `σ(a) = -z(1 - a)` and
`σ(1 - a) = 2 z(1 - a)`: the function `σ` is constant with value of order dividing three, so it is
zero if `2 σ(-1) = 0`. -/
private lemma eq_zero_of_eq_neg_of_eq_two_nsmul {σ : k → M} (z : k →+ M)
    (h₁ : ∀ a, a ≠ 0 → a ≠ 1 → σ a = -z (1 - a))
    (h₂ : ∀ a, a ≠ 0 → a ≠ 1 → σ (1 - a) = 2 • z (1 - a))
    (h₃ : 2 • σ (-1) = 0) {a : k} (ha : a ≠ 0) (ha' : a ≠ 1) : σ a = 0 := by
  -- The function `z` is constant away from `0` and `1`.
  have hz (b : k) (hb : b ≠ 0) (hb' : b ≠ 1) : z b = 2 • z 1 := by
    have h := h₁ (1 - b) (sub_ne_zero.mpr hb'.symm) (by simpa using hb)
    rw [h₂ b hb hb', sub_sub_cancel, map_sub] at h
    linear_combination (norm := module) -h
  have hz3 : 3 • z 1 = 0 := by
    have h : z a + z (1 - a) = z 1 := by rw [← map_add, add_sub_cancel]
    rw [hz a ha ha', hz (1 - a) (sub_ne_zero.mpr ha'.symm) (by simpa using ha)] at h
    linear_combination (norm := module) h
  have hσ (b : k) (hb : b ≠ 0) (hb' : b ≠ 1) : σ b = z 1 := by
    rw [h₁ b hb hb', hz (1 - b) (sub_ne_zero.mpr hb'.symm) (by simpa using hb)]
    linear_combination (norm := module) -hz3
  have hz2 : 2 • z 1 = 0 := by
    by_cases h2 : (2 : k) = 0
    · rw [← map_nsmul, two_nsmul, one_add_one_eq_two, h2, map_zero]
    · rw [← hσ (-1) (by simp) fun h ↦ h2 (by linear_combination -h), h₃]
  rw [hσ a ha ha']
  linear_combination (norm := module) hz3 - hz2

/-- The first curve, in the coordinates of the point of a symbol `{a, 1 - a, …}`. -/
private lemma IsReciprocal.steinberg_eq_neg {e : k} {φ : (Fin (m + 3) → k) → M}
    (h : IsReciprocal e φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) (a : kˣ) :
    φ (Fin.cons (e - e * (1 - (a : k))⁻¹) (Fin.cons (e * (1 - (a : k))⁻¹ * (1 - (a : k)⁻¹))
      fun j ↦ e * (1 - (a : k))⁻¹ * (a : k)⁻¹ * y j)) =
      -φ (Fin.cons e (Fin.cons (0 - ((1 - a) / e)⁻¹) fun j ↦ ((1 - a) / e)⁻¹ * y j)) := by
  obtain ha | ha := eq_or_ne (1 - (a : k)) 0
  · rw [h.eq_zero (i := Fin.succ 0) (by simp [ha]), h.eq_zero (i := Fin.succ 0) (by simp [ha]),
      neg_zero]
  have hq : e / (1 - a) * (1 - a) = e := div_mul_cancel₀ _ ha
  have key := IsReciprocal.steinberg_add_eq_zero (q := e / (1 - a)) (a := a) (φ := φ)
    (by rwa [hq]) hy
  rw [hq] at key
  rw [inv_div, zero_sub, ← eq_neg_of_add_eq_zero_left key]
  congr 2
  · field_simp; ring
  · congr 1
    · field_simp; ring
    · simp only [div_eq_mul_inv]

/-- The second curve, in the coordinates of the point of a symbol `{1 - a, a, …}`. -/
private lemma IsReciprocal.steinberg_eq_two_nsmul {e : k} {φ : (Fin (m + 3) → k) → M}
    (h : IsReciprocal e φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) (a : kˣ) :
    φ (Fin.cons (e - e * (a : k)⁻¹) (Fin.cons (e * (a : k)⁻¹ * (1 - (1 - (a : k))⁻¹))
      fun j ↦ e * (a : k)⁻¹ * (1 - (a : k))⁻¹ * y j)) =
      2 • φ (Fin.cons e (Fin.cons (0 - ((1 - a) / e)⁻¹) fun j ↦ ((1 - a) / e)⁻¹ * y j)) := by
  obtain ha | ha := eq_or_ne (1 - (a : k)) 0
  · rw [h.eq_zero (i := Fin.succ (Fin.succ 0)) (by rw [Fin.cons_succ, Fin.cons_succ]; simp [ha]),
      h.eq_zero (i := Fin.succ 0) (by simp [ha]), smul_zero]
  have hq : e / (1 - a) * (1 - a) = e := div_mul_cancel₀ _ ha
  have key := IsReciprocal.steinberg_sub_eq_zero (q := e / (1 - a)) (a := a) (φ := φ)
    (by rwa [hq]) hy
  rw [hq] at key
  rw [inv_div, zero_sub, ← sub_eq_zero.mp key]
  congr 2
  · field_simp; ring
  · congr 1
    · field_simp; ring
    · funext j; field_simp

/-- Twice the value at the point of a symbol `{-1, 2, …}` is zero. -/
private lemma IsReciprocal.two_nsmul_eq_zero {e : k} {φ : (Fin (m + 2) → k) → M}
    (h : IsReciprocal e φ) {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) :
    2 • φ (Fin.cons (e - e * (1 - (-1))⁻¹) fun j ↦ e * (1 - (-1))⁻¹ * y j) = 0 := by
  obtain rfl | he := eq_or_ne e 0
  · rw [h.eq_zero (i := 0) (by simp), smul_zero]
  have h2' : (1 - (-1) : k) = 2 := by ring
  have hne : e * (2 / e) ≠ 1 := by
    rw [mul_div_cancel₀ _ he]
    exact fun h ↦ one_ne_zero (α := k) (by linear_combination h)
  have key := h.map_add hy hne hne
  have h0 : 2 / e + 2 / e - e * (2 / e) * (2 / e) = 0 := by field_simp; ring
  rw [h0, h.eq_zero (i := Fin.succ 0) (by simp), ← two_nsmul, inv_div] at key
  rw [h2', ← div_eq_mul_inv, ← key]

/-- **The Steinberg relation.** A reciprocal function vanishes at the point of a symbol
`{a, 1 - a, …}`. -/
private lemma IsReciprocal.steinberg {e : k} {φ : (Fin (m + 3) → k) → M} (h : IsReciprocal e φ)
    {y : Fin (m + 1) → k} (hy : ∑ i, y i = 1) (a : k) :
    φ (Fin.cons (e - e * (1 - a)⁻¹) (Fin.cons (e * (1 - a)⁻¹ * (1 - a⁻¹))
      fun j ↦ e * (1 - a)⁻¹ * a⁻¹ * y j)) = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · exact h.eq_zero (i := Fin.succ (Fin.succ 0)) (by rw [Fin.cons_succ, Fin.cons_succ]; simp)
  obtain rfl | ha' := eq_or_ne a 1
  · exact h.eq_zero (i := Fin.succ 0) (by simp)
  have hψ : IsReciprocal 0 fun t : Fin (m + 2) → k ↦ φ (Fin.cons e t) := by
    simpa using h.cons e
  let z : k →+ M := AddMonoidHom.mk'
    (fun c ↦ φ (Fin.cons e (Fin.cons (0 - (c / e)⁻¹) fun j ↦ (c / e)⁻¹ * y j))) fun c d ↦ by
      simpa [add_div] using hψ.map_add hy (c := c / e) (d := d / e) (by simp) (by simp)
  refine eq_zero_of_eq_neg_of_eq_two_nsmul (σ := fun a ↦ φ (Fin.cons (e - e * (1 - a)⁻¹)
    (Fin.cons (e * (1 - a)⁻¹ * (1 - a⁻¹)) fun j ↦ e * (1 - a)⁻¹ * a⁻¹ * y j))) z
    (fun a ha _ ↦ h.steinberg_eq_neg hy (Units.mk0 a ha)) (fun a ha _ ↦ ?_) ?_ ha ha'
  · simp only [sub_sub_cancel]
    exact h.steinberg_eq_two_nsmul hy (Units.mk0 a ha)
  · have hy' : ∑ i, (Fin.cons (1 - (-1)⁻¹) fun j ↦ (-1)⁻¹ * y j : Fin (m + 2) → k) i = 1 := by
      rw [Fin.sum_univ_succ]; simp [hy]
    refine Eq.trans ?_ (h.two_nsmul_eq_zero hy')
    congr 3
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [mul_assoc]

end Reciprocity

/-! ### The point of a symbol -/

/-- The barycentric coordinates `t_0, …, t_n` of the point of the `n`-simplex attached to the symbol
`{g_0, …, g_{n-1}}`, with sum `1` and `g_i = -t_i / (t_{i+1} + ⋯ + t_n)`. Explicitly
`t_i = -g_i / ((1 - g_0) ⋯ (1 - g_i))` for `i < n` and `t_n = 1 / ((1 - g_0) ⋯ (1 - g_{n-1}))`. If
some `g_i` is `1`, there is no such point; the value of the definition then has a zero coordinate
(`Chow.symbolPoint_ne_zero_iff`). -/
def symbolPoint : {n : ℕ} → (Fin n → kˣ) → Fin (n + 1) → k
  | 0, _ => 1
  | _ + 1, g => Fin.cons (1 - (1 - (g 0 : k))⁻¹) ((1 - (g 0 : k))⁻¹ • symbolPoint (Fin.tail g))

@[simp]
lemma symbolPoint_zero (g : Fin 0 → kˣ) : symbolPoint g = 1 := by
  rw [symbolPoint]

lemma symbolPoint_succ (g : Fin (n + 1) → kˣ) :
    symbolPoint g =
      Fin.cons (1 - (1 - (g 0 : k))⁻¹) ((1 - (g 0 : k))⁻¹ • symbolPoint (Fin.tail g)) := by
  rw [symbolPoint]

/-- The barycentric coordinates have sum `1`. -/
@[simp]
lemma sum_symbolPoint (g : Fin n → kˣ) : ∑ i, symbolPoint g i = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [symbolPoint_succ, Fin.sum_univ_succ (n := n + 1), ← Finset.mul_sum, ih]

/-- The point of a symbol lies off the faces of the simplex exactly when no entry is `1`. -/
lemma symbolPoint_ne_zero_iff {g : Fin n → kˣ} :
    (∀ i, symbolPoint g i ≠ 0) ↔ ∀ i, g i ≠ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [symbolPoint_succ, Fin.forall_fin_succ, Fin.forall_fin_succ (P := fun i ↦ g i ≠ 1)]
    have ih : _ ↔ ∀ i : Fin n, g i.succ ≠ 1 := ih (g := Fin.tail g)
    rw [← ih]
    obtain h | h := eq_or_ne (g 0) 1
    · simp [h]
    · have h' : 1 - (g 0 : k) ≠ 0 := sub_ne_zero.mpr fun h' ↦ h (Units.ext h'.symm)
      have h0 : 1 - (1 - (g 0 : k))⁻¹ ≠ 0 := by
        rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
        simp
      simp [h, h', h0]

/-- Every point off the faces of the simplex and off the hyperplanes `t_i + ⋯ + t_n = 0` is the
point of a symbol. -/
lemma exists_symbolPoint_eq {t : Fin (n + 1) → k} (ht : ∑ i, t i = 1) (h0 : ∀ i, t i ≠ 0)
    (h : ∀ i, ∑ l ∈ Finset.Ici i, t l ≠ 0) : ∃ g : Fin n → kˣ, symbolPoint g = t := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, funext fun i ↦ ?_⟩
    rw [symbolPoint_zero, Pi.one_apply, ← ht, Fin.sum_univ_one, Fin.fin_one_eq_zero i]
  | succ n ih =>
    have hIci (i : Fin (n + 1)) : ∑ l ∈ Finset.Ici i, t l.succ ≠ 0 := by
      simpa only [Fin.sum_Ici_succ] using h i.succ
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ l : Fin (n + 1), t l.succ := ⟨_, rfl⟩
    have hs0 : s ≠ 0 := by simpa only [hs, Finset.Ici_zero_eq_univ] using hIci 0
    have hs1 : t 0 + s = 1 := by rw [hs, ← Fin.sum_univ_succ, ht]
    obtain ⟨g, hg⟩ := ih (t := fun l ↦ s⁻¹ * t l.succ)
      (by rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hs0])
      (fun i ↦ mul_ne_zero (inv_ne_zero hs0) (h0 _))
      (fun i ↦ by rw [← Finset.mul_sum]; exact mul_ne_zero (inv_ne_zero hs0) (hIci i))
    refine ⟨Fin.cons (Units.mk0 (-t 0 / s) (div_ne_zero (neg_ne_zero.mpr (h0 0)) hs0)) g, ?_⟩
    have hr : (1 - -t 0 / s)⁻¹ = s := by
      rw [inv_eq_iff_eq_inv]
      field_simp
      linear_combination hs1
    rw [symbolPoint_succ, Fin.cons_zero, Fin.tail_cons, hg, Units.val_mk0, hr]
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · rw [Fin.cons_zero]
      linear_combination -hs1
    · simp [hs0]

private lemma smul_symbolPoint_succ (e : k) (g : Fin (n + 1) → kˣ) :
    e • symbolPoint g = Fin.cons (e - e * (1 - (g 0 : k))⁻¹)
      ((e * (1 - (g 0 : k))⁻¹) • symbolPoint (Fin.tail g)) := by
  rw [symbolPoint_succ]
  funext j
  cases j using Fin.cases <;> simp [mul_sub, mul_assoc]

section Relations

variable {M : Type*} [AddCommGroup M]

/-- For a fixed first entry `r`, the value of a reciprocal function at the point of a symbol is the
value of a reciprocal function at the point of the remaining symbol. -/
private lemma IsReciprocal.tail {e : k} {φ : (Fin (n + 2) → k) → M} (h : IsReciprocal e φ) (r : k) :
    IsReciprocal (e * (1 - r)⁻¹) fun t : Fin (n + 1) → k ↦ φ (Fin.cons (e - e * (1 - r)⁻¹) t) := by
  simpa only [sub_sub_cancel] using h.cons (e - e * (1 - r)⁻¹)

/-- The value of a reciprocal function at the point of a symbol is additive in each entry. -/
private lemma IsReciprocal.update_mul {e : k} {φ : (Fin (n + 1) → k) → M} (h : IsReciprocal e φ)
    (g : Fin n → kˣ) (i : Fin n) (a b : kˣ) :
    φ (e • symbolPoint (Function.update g i (a * b))) =
      φ (e • symbolPoint (Function.update g i a)) +
        φ (e • symbolPoint (Function.update g i b)) := by
  induction n generalizing e with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      obtain rfl | he := eq_or_ne e 0
      · simp only [zero_smul, h.eq_zero (i := 0) (Pi.zero_apply 0), add_zero]
      have hp (c : kˣ) : e • symbolPoint (Function.update g 0 c) =
          Fin.cons (e - ((1 - (c : k)) / e)⁻¹)
            fun j ↦ ((1 - (c : k)) / e)⁻¹ * symbolPoint (Fin.tail g) j := by
        rw [smul_symbolPoint_succ, Function.update_self, Fin.tail_update_zero, inv_div,
          div_eq_mul_inv]
        rfl
      have hc (c : kˣ) : e * ((1 - (c : k)) / e) ≠ 1 := by
        rw [mul_div_cancel₀ _ he]
        simp
      have key := h.map_add (sum_symbolPoint (Fin.tail g)) (hc a) (hc b)
      have hab : (1 - (a : k)) / e + (1 - (b : k)) / e -
          e * ((1 - (a : k)) / e) * ((1 - (b : k)) / e) = (1 - ((a * b : kˣ) : k)) / e := by
        rw [Units.val_mul]
        field_simp
        ring
      rwa [hab, ← hp, ← hp, ← hp] at key
    | succ i =>
      simp only [smul_symbolPoint_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ]
      exact ih (h.tail (g 0)) _ _

/-- The value of a reciprocal function at the point of a symbol is zero if two neighbouring entries
of the symbol have sum `1`. -/
private lemma IsReciprocal.eq_zero_of_add_eq_one {e : k} {φ : (Fin (n + 1) → k) → M}
    (h : IsReciprocal e φ) (g : Fin n → kˣ) (i : ℕ) (hi : i + 1 < n)
    (hg : (g ⟨i, Nat.lt_of_succ_lt hi⟩ : k) + g ⟨i + 1, hi⟩ = 1) : φ (e • symbolPoint g) = 0 := by
  induction n generalizing e i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rw [smul_symbolPoint_succ]
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 : 1 - (Fin.tail g 0 : k) = g 0 := sub_eq_of_eq_add hg.symm
      rw [smul_symbolPoint_succ, h1, ← mul_one_sub (_ * _)]
      exact h.steinberg (sum_symbolPoint (Fin.tail (Fin.tail g))) (g 0)
    | succ i => exact ih (h.tail (g 0)) (Fin.tail g) i (by omega) hg

end Relations

/-! ### The diagonal of Bloch's cycle complex -/

variable (k n) in
/-- The differential out of the diagonal of Bloch's cycle complex of a field vanishes, since its
target consists of cycles of dimension `-1`. -/
lemma simplicialCycleComplex_d_diagonal_eq_zero (m : ℕ) :
    (simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))).d n m = 0 := by
  by_cases hm : m + 1 = n
  · subst hm
    ext α
    have h := simplicialCycles_le_cyclesOfDimension (X := Spec (.of k)) (j := -((m + 1 : ℕ) : ℤ))
      (n := m)
    rw [cyclesOfDimension_eq_bot_of_neg _ (by push_cast; omega), le_bot_iff] at h
    have : Subsingleton (simplicialCycles (Spec (.of k)) (-((m + 1 : ℕ) : ℤ)) m) := by
      rw [h]; infer_instance
    exact this.elim _ _
  · exact HomologicalComplex.shape _ _ _ hm

variable (k n) in
/-- The class in `H_n(z^n(k, •))` of a face-admissible zero-cycle on the algebraic `n`-simplex over
the field `k`. Every zero-cycle is a cycle of Bloch's complex
(`Chow.simplicialCycleComplex_d_diagonal_eq_zero`). -/
def diagonalClass : simplicialCycles (Spec (.of k)) (-(n : ℤ)) n →+
    (simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))).homology n :=
  let K := simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))
  AddMonoidHom.mk' (K.moduleCatHomologyClass rfl (LinearMap.id : K.X n →ₗ[ℤ] K.X n)
    fun z ↦ congr(ModuleCat.Hom.hom $(simplicialCycleComplex_d_diagonal_eq_zero k n _) z))
    fun a b ↦ map_add _ a b

/-- Every class in `H_n(z^n(k, •))` is the class of a zero-cycle. -/
theorem diagonalClass_surjective : Function.Surjective (diagonalClass k n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x _ ↦ ⟨x, rfl⟩

/-- The class of a zero-cycle is zero exactly when it is the boundary of a cycle of dimension
one. -/
theorem diagonalClass_eq_zero_iff {α : simplicialCycles (Spec (.of k)) (-(n : ℤ)) n} :
    diagonalClass k n α = 0 ↔ ∃ C : simplicialCycles (Spec (.of k)) (-(n : ℤ)) (n + 1),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplicialFace k _ i C = α :=
  (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _ (ChainComplex.prev ℕ n) α).trans
    (exists_congr fun C ↦ Eq.congr_left (simplicialCycleComplex_d_apply k C))

/-! ### The symbol map -/

private lemma ringKrullDim_laurentPolynomial : ringKrullDim k[T;T⁻¹] = 1 := by
  refine IsPrincipalIdealRing.ringKrullDim_eq_one _ fun h ↦ ?_
  have hT : (T 1 - C (1 : k) : k[T;T⁻¹]) ≠ 0 := fun h ↦ by
    refine Polynomial.X_sub_C_ne_zero (1 : k) (Polynomial.toLaurent_injective ?_)
    rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, h, map_zero]
  obtain ⟨b, hb⟩ := h.mul_inv_cancel hT
  have h0 : laurentEval (R := k) (1 : kˣ) (T 1 - C (1 : k)) = 0 := by
    rw [map_sub, laurentEval_C_apply, laurentEval_T, one_zpow, Units.val_one, sub_self]
  have hb' := congrArg (laurentEval (R := k) (1 : kˣ)) hb
  rw [map_mul, h0, zero_mul, map_one] at hb'
  exact zero_ne_one hb'

/-- **Reciprocity on `𝔾ₘ`** for the classes of rational points. -/
private lemma isReciprocal_diagonalClass :
    IsReciprocal 1 fun t : Fin (n + 1) → k ↦ diagonalClass k n (simplexPointCycle k t) where
  eq_zero h := by rw [simplexPointCycle_eq_zero h, map_zero]
  sum_eq_zero {t} ht hT hT' {s} hs hne := by
    classical
    obtain ⟨C, -, hC⟩ := exists_simplicialFace_eq_sum_simplexPointCycle (e := laurentEval (R := k))
      ringKrullDim_laurentPolynomial ker_laurentEval (ht.trans (map_one _))
      (top_le_iff.mp (LaurentPolynomial.adjoin_T_one_T_neg_one k ▸
        Algebra.adjoin_le (Set.insert_subset hT (Set.singleton_subset_iff.mpr hT')))) hs hne
    have h := diagonalClass_eq_zero_iff.mpr ⟨C, rfl⟩
    simpa only [hC, map_sum, map_zsmul, map_multiset_sum, Multiset.map_map,
      Function.comp_def] using h

variable (k n) in
/-- **The symbol map** `K_nᴹ(k) → H_n(z^n(k, •))` from Milnor K-theory to the diagonal of the
higher Chow groups of a field. It sends the symbol `{g_0, …, g_{n-1}}` to the class of the rational
point `Chow.symbolPoint g` of the `n`-simplex, which is zero if some `g_i` is `1`
(`Chow.milnorSymbolMap_symbol`). -/
def milnorSymbolMap : MilnorK.degree k n →+
    (simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))).homology n :=
  (MilnorK.degreeLift (fun g ↦ diagonalClass k n (simplexPointCycle k (symbolPoint g)))
    (fun g i a b ↦ by
      simpa only [one_smul] using isReciprocal_diagonalClass.update_mul g i a b)
    (fun g i hi h ↦ by
      simpa only [one_smul] using
        isReciprocal_diagonalClass.eq_zero_of_add_eq_one g i hi h)).toAddMonoidHom

/-- The symbol map sends `{g_0, …, g_{n-1}}` to the class of the rational point with
`g_i = -t_i / (t_{i+1} + ⋯ + t_n)`. -/
@[simp]
theorem milnorSymbolMap_symbol (g : Fin n → kˣ) :
    milnorSymbolMap k n ⟨MilnorK.symbol (List.ofFn g), MilnorK.symbol_ofFn_mem_degree g⟩ =
      diagonalClass k n (simplexPointCycle k (symbolPoint g)) :=
  MilnorK.degreeLift_symbol _ _ _ g

end TauCeti.AlgebraicGeometry.Chow
