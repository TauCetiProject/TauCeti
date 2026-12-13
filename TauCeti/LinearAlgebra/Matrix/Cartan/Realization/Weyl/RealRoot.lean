/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.Coxeter

/-!
# Real roots and inversion sets of the Weyl group of a realization

Let `R` be a realization of a matrix with diagonal entries `2`, with simple roots `αᵢ ∈ H*` and
Weyl group `W`. The **real roots** of `R` are the images `w(αᵢ)` of the simple roots under `W`
(Kac, §5.1), and the **inversion set** of `w ∈ W` is the set `N(w)` of positive real roots `β`,
that is real roots in the positive root cone `Q₊`, with `w(β) ∈ -Q₊`. The real roots form a
`W`-stable set, stable under negation, of nonzero elements of the root lattice, and
`N(w⁻¹) = -w(N(w))`.

For a generalized Cartan matrix `A` and a field of characteristic zero, this file proves the
facts about real roots and inversions that come from Kac's Lemma 3.11
(`TauCeti.CartanRealization.weylLength_mul_weylSimple_lt_iff`):

* every real root lies in `Q₊` or in `-Q₊`;
* the only real multiples `cβ` of a real root `β` are `±β`;
* a simple reflection `sᵢ` permutes the positive real roots other than `αᵢ`, and so
  `N(w sᵢ) = {αᵢ} ∪ sᵢ(N(w))` whenever `w(αᵢ) ∈ Q₊`;
* the inversion set `N(w)` is finite with exactly `ℓ(w)` elements, so only the identity has no
  inversions;
* for a reduced word `w = s_{i₁} ⋯ s_{iₖ}`, `N(w⁻¹)` consists of the roots
  `s_{i₁} ⋯ s_{i_{j-1}}(α_{i_j})` for `1 ≤ j ≤ k`.

The real roots are defined in `H*` from the Weyl group alone, without the Kac–Moody algebra; no
symmetrizability or nonsingularity is assumed, and `W` may be infinite. For instance, in affine type
`A₁⁽¹⁾` the real roots are the `±α₁ + nδ` with `δ = α₀ + α₁`; the imaginary root `δ` of the
Kac–Moody algebra is not among them.

## Main definitions

* `TauCeti.CartanRealization.realRoots`: the real roots `W · {αᵢ}`.
* `TauCeti.CartanRealization.inversionSet`: the inversion set `N(w)`.

## Main results

* `TauCeti.CartanRealization.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots`: real roots
  are positive or negative.
* `TauCeti.CartanRealization.eq_one_or_eq_neg_one_of_smul_mem_realRoots`: the real multiples of a
  real root `β` are `±β` (Kac, Proposition 5.1 for real roots).
* `TauCeti.CartanRealization.weylSimple_smul_mem_posRootCone`: `sᵢ` permutes the positive real
  roots other than `αᵢ` (Kac, Lemma 3.7).
* `TauCeti.CartanRealization.inversionSet_mul_weylSimple`: `N(w sᵢ) = {αᵢ} ∪ sᵢ(N(w))` when
  `w(αᵢ) ∈ Q₊`.
* `TauCeti.CartanRealization.encard_inversionSet`, `TauCeti.CartanRealization.ncard_inversionSet`,
  `TauCeti.CartanRealization.finite_inversionSet`: `N(w)` is finite with `ℓ(w)` elements.
* `TauCeti.CartanRealization.inversionSet_inv_eq_range`: the inversion set of a reduced word.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Lemma 3.7, Lemma 3.11, §5.1 and
  Proposition 5.1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 5.6 (the number of
  inversions is the length, for the geometric representation).
-/

public section

open Module

namespace TauCeti.CartanRealization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-! ### Real roots and inversion sets -/

section Defs

variable {B : Matrix I I K} (R : CartanRealization B H) (hA : ∀ i, B i i = 2)

/-- The **real roots** of a realization: the images `w(αᵢ)` of the simple roots under the Weyl
group (Kac, §5.1). -/
def realRoots : Set (Dual K H) :=
  {β | ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β}

theorem mem_realRoots_iff {β : Dual K H} :
    β ∈ R.realRoots hA ↔ ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β := Iff.rfl

theorem root_mem_realRoots (i : I) : R.root i ∈ R.realRoots hA :=
  ⟨1, i, one_smul _ _⟩

/-- The real roots are stable under the Weyl group. -/
@[simp]
theorem smul_mem_realRoots_iff (w : R.weylGroup hA) {β : Dual K H} :
    w • β ∈ R.realRoots hA ↔ β ∈ R.realRoots hA := by
  constructor
  · rintro ⟨v, i, hv⟩
    exact ⟨w⁻¹ * v, i, by rw [mul_smul, hv, inv_smul_smul]⟩
  · rintro ⟨v, i, rfl⟩
    exact ⟨w * v, i, mul_smul _ _ _⟩

/-- `sᵢ αᵢ = -αᵢ`, for the simple reflection as an element of the Weyl group. -/
@[simp]
theorem weylSimple_smul_root_self (i : I) : R.weylSimple hA i • R.root i = -R.root i := by
  rw [Subgroup.smul_def, coe_weylSimple, LinearEquiv.smul_def, simpleReflection_root_self]

/-- The real roots are stable under negation. -/
@[simp]
theorem neg_mem_realRoots_iff {β : Dual K H} : -β ∈ R.realRoots hA ↔ β ∈ R.realRoots hA := by
  suffices h : ∀ β, β ∈ R.realRoots hA → -β ∈ R.realRoots hA from
    ⟨fun hβ ↦ neg_neg β ▸ h _ hβ, h β⟩
  rintro _ ⟨w, i, rfl⟩
  exact ⟨w * R.weylSimple hA i, i, by rw [mul_smul, weylSimple_smul_root_self, smul_neg]⟩

/-- Real roots are nonzero. -/
theorem ne_zero_of_mem_realRoots {β : Dual K H} (hβ : β ∈ R.realRoots hA) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact (smul_ne_zero_iff_ne w).mpr (R.root_linearIndependent.ne_zero i)

/-- The **inversion set** `N(w)` of an element `w` of the Weyl group: the positive real roots `β`
with `w(β)` negative. -/
def inversionSet (w : R.weylGroup hA) : Set (Dual K H) :=
  {β | β ∈ R.realRoots hA ∧ β ∈ R.posRootCone ∧ -(w • β) ∈ R.posRootCone}

theorem mem_inversionSet_iff {w : R.weylGroup hA} {β : Dual K H} :
    β ∈ R.inversionSet hA w ↔
      β ∈ R.realRoots hA ∧ β ∈ R.posRootCone ∧ -(w • β) ∈ R.posRootCone := Iff.rfl

/-- `N(w⁻¹) = -w(N(w))`. -/
theorem inversionSet_inv (w : R.weylGroup hA) :
    R.inversionSet hA w⁻¹ = (fun β ↦ -(w • β)) '' R.inversionSet hA w := by
  ext γ
  constructor
  · rintro ⟨hγ, hpos, hneg⟩
    exact ⟨-(w⁻¹ • γ), ⟨by simpa using hγ, hneg, by simpa using hpos⟩, by simp⟩
  · rintro ⟨β, ⟨hβ, hpos, hneg⟩, rfl⟩
    exact ⟨by simpa using hβ, hneg, by simpa using hpos⟩

/-- The identity has no inversions. -/
@[simp]
theorem inversionSet_one [CharZero K] : R.inversionSet hA 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun β ⟨hβ, hpos, hneg⟩ ↦
    R.ne_zero_of_mem_realRoots hA hβ (R.isPointed_posRootCone β hpos (by simpa using hneg))

end Defs

/-! ### Generalized Cartan matrices -/

section GeneralizedCartan

variable [CharZero K] {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)

omit [CharZero K] in
/-- For an integral matrix, the real roots lie in the root lattice. -/
theorem realRoots_subset_rootLattice :
    R.realRoots (diag_map_intCast hdiag) ⊆ R.rootLattice := by
  rintro _ ⟨w, i, rfl⟩
  exact (R.apply_mem_rootLattice_iff_of_mem_weylGroup _ w.property).mpr (R.root_mem_rootLattice i)

include hoff hzero in
/-- **Real roots are positive or negative**: every real root lies in `Q₊` or in `-Q₊`. -/
theorem mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots {β : Dual K H}
    (hβ : β ∈ R.realRoots (diag_map_intCast hdiag)) :
    β ∈ R.posRootCone ∨ -β ∈ R.posRootCone := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact R.apply_root_mem_posRootCone_or_neg_mem_posRootCone hdiag hoff hzero w i

/-- If two elements of `Q₊` add up to a multiple of `αᵢ`, the first is a natural multiple of
`αᵢ`. -/
private theorem exists_eq_nsmul_root_of_add_eq_smul_root {x y : Dual K H}
    (hx : x ∈ R.posRootCone) (hy : y ∈ R.posRootCone) {c : K} {i : I}
    (h : x + y = c • R.root i) : ∃ n : ℕ, x = n • R.root i := by
  classical
  rw [posRootCone_def] at hx hy
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  -- Read both natural combinations as `K`-combinations and compare coefficients.
  have hcast (d : I →₀ ℕ) : (d.sum fun k n ↦ n • R.root k) =
      Finsupp.linearCombination K R.root (d.mapRange (Nat.cast : ℕ → K) Nat.cast_zero) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, Nat.cast_smul_eq_nsmul]
  rw [hcast, hcast, ← map_add, ← Finsupp.linearCombination_single K] at h
  have hab := R.root_linearIndependent h
  have ha : a = Finsupp.single i (a i) := by
    ext k
    by_cases hk : k = i
    · simp [hk]
    · have hk' : ((a k + b k : ℕ) : K) = 0 := by
        simpa [Finsupp.single_apply, Ne.symm hk] using DFunLike.congr_fun hab k
      simp [Ne.symm hk, (Nat.add_eq_zero_iff.mp
        (Nat.cast_eq_zero.mp hk')).1]
  refine ⟨a i, ?_⟩
  conv_lhs => rw [ha]
  exact Finsupp.sum_single_index (zero_smul _ _)

include hoff hzero in
/-- A real multiple `c • αᵢ` of a simple root has `c = n` or `c = -n` for a natural number `n`. -/
private theorem exists_natCast_of_smul_root_mem_realRoots {c : K} {i : I}
    (h : c • R.root i ∈ R.realRoots (diag_map_intCast hdiag)) :
    ∃ n : ℕ, c = n ∨ c = -n := by
  have hinj := smul_left_injective K (R.root_linearIndependent.ne_zero i)
  rcases R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero h with
    hpos | hneg
  · obtain ⟨n, hn⟩ := R.exists_eq_nsmul_root_of_add_eq_smul_root hpos (zero_mem _) (add_zero _)
    rw [← Nat.cast_smul_eq_nsmul K] at hn
    exact ⟨n, Or.inl (hinj hn)⟩
  · obtain ⟨n, hn⟩ := R.exists_eq_nsmul_root_of_add_eq_smul_root hneg (zero_mem _)
      (c := -c) (i := i) (by rw [add_zero]; exact (neg_smul c _).symm)
    rw [← Nat.cast_smul_eq_nsmul K] at hn
    exact ⟨n, Or.inr (neg_eq_iff_eq_neg.mp (hinj ((neg_smul c _).trans hn)))⟩

include hoff hzero in
/-- **The real multiples of a real root `β` are `±β`** (Kac, Proposition 5.1 for real roots). -/
theorem eq_one_or_eq_neg_one_of_smul_mem_realRoots {β : Dual K H} {c : K}
    (hβ : β ∈ R.realRoots (diag_map_intCast hdiag))
    (hc : c • β ∈ R.realRoots (diag_map_intCast hdiag)) : c = 1 ∨ c = -1 := by
  obtain ⟨w, i, rfl⟩ := hβ
  obtain ⟨v, j, hv⟩ := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact R.ne_zero_of_mem_realRoots _ ⟨v, j, hv⟩ (zero_smul _ _)
  -- Both `c • αᵢ = w⁻¹ v αⱼ` and `c⁻¹ • αⱼ = v⁻¹ w αᵢ` are real roots.
  have hcomm (u : W) (a : K) (x : Dual K H) : u • a • x = a • u • x := by
    simp [Subgroup.smul_def]
  obtain ⟨n, hn⟩ := R.exists_natCast_of_smul_root_mem_realRoots hdiag hoff hzero (c := c) (i := i)
    ⟨w⁻¹ * v, j, by rw [mul_smul, hv, hcomm, inv_smul_smul]⟩
  have hw : w • R.root i = c⁻¹ • v • R.root j := by rw [hv, inv_smul_smul₀ hc0]
  obtain ⟨m, hm⟩ := R.exists_natCast_of_smul_root_mem_realRoots hdiag hoff hzero (c := c⁻¹)
    (i := j) ⟨v⁻¹ * w, i, by rw [mul_smul, hw, hcomm, inv_smul_smul]⟩
  have hmul := mul_inv_cancel₀ hc0
  -- A product of two naturals, or of their negatives, can only be `1` when both are `1`.
  have hone {p q : ℕ} (h : (p : K) * q = 1) : p = 1 := Nat.eq_one_of_mul_eq_one_right
    (by exact_mod_cast h)
  have hnone {p q : ℕ} (h : (p : K) * q = -1) : False := by
    have h' : ((p * q + 1 : ℕ) : K) = 0 := by push_cast; linear_combination h
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h')
  rcases hn with hn | hn <;> rcases hm with hm | hm <;> rw [hm, hn] at hmul
  · exact Or.inl (by rw [hn, hone (p := n) (q := m) hmul, Nat.cast_one])
  · exact (hnone (p := n) (q := m) (by linear_combination -hmul)).elim
  · exact (hnone (p := n) (q := m) (by linear_combination -hmul)).elim
  · exact Or.inr (by rw [hn, hone (p := n) (q := m) (by linear_combination hmul), Nat.cast_one])

include hoff hzero in
/-- **A simple reflection permutes the positive real roots other than its own simple root**: if
`β ≠ αᵢ` is a real root in `Q₊`, so is `sᵢ β` (Kac, Lemma 3.7). -/
theorem weylSimple_smul_mem_posRootCone {β : Dual K H} {i : I}
    (hβ : β ∈ R.realRoots (diag_map_intCast hdiag)) (hpos : β ∈ R.posRootCone)
    (hne : β ≠ R.root i) : R.weylSimple (diag_map_intCast hdiag) i • β ∈ R.posRootCone := by
  refine (R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero
    ((R.smul_mem_realRoots_iff _ _).mpr hβ)).resolve_right fun hneg ↦ hne ?_
  -- Otherwise `β` and `-sᵢ β` are elements of `Q₊` adding up to `β(hᵢ) αᵢ`.
  have hsum : β + -(R.weylSimple (diag_map_intCast hdiag) i • β) = β (R.coroot i) • R.root i := by
    rw [Subgroup.smul_def, coe_weylSimple, LinearEquiv.smul_def, simpleReflection_apply]
    abel
  obtain ⟨n, rfl⟩ := R.exists_eq_nsmul_root_of_add_eq_smul_root hpos hneg hsum
  rw [← Nat.cast_smul_eq_nsmul K] at hβ ⊢
  rcases R.eq_one_or_eq_neg_one_of_smul_mem_realRoots hdiag hoff hzero
    (R.root_mem_realRoots _ i) hβ with h | h
  · rw [h, one_smul]
  · exact (Nat.succ_ne_zero n (Nat.cast_eq_zero.mp (by push_cast; rw [h]; ring))).elim

include hoff hzero in
/-- `N(w sᵢ) = {αᵢ} ∪ sᵢ(N(w))` when `w(αᵢ) ∈ Q₊`, that is when `ℓ(w sᵢ) = ℓ(w) + 1`. -/
theorem inversionSet_mul_weylSimple {w : W} {i : I} (h : w • R.root i ∈ R.posRootCone) :
    R.inversionSet _ (w * R.weylSimple (diag_map_intCast hdiag) i) =
      insert (R.root i) ((R.weylSimple (diag_map_intCast hdiag) i • ·) '' R.inversionSet _ w) := by
  set s := R.weylSimple (diag_map_intCast hdiag) i
  have hs (β : Dual K H) : s • s • β = β := by rw [← mul_smul, weylSimple_mul_self, one_smul]
  ext β
  simp only [Set.mem_insert_iff, Set.mem_image, mem_inversionSet_iff, mul_smul]
  constructor
  · rintro ⟨hβ, hpos, hneg⟩
    by_cases hβi : β = R.root i
    · exact Or.inl hβi
    · exact Or.inr ⟨s • β, ⟨by simpa using hβ,
        R.weylSimple_smul_mem_posRootCone hdiag hoff hzero hβ hpos hβi, hneg⟩, hs β⟩
  · rintro (rfl | ⟨γ, ⟨hγ, hpos, hneg⟩, rfl⟩)
    · exact ⟨R.root_mem_realRoots _ i, R.root_mem_posRootCone i,
        by rwa [weylSimple_smul_root_self, smul_neg, neg_neg]⟩
    · have hγi : γ ≠ R.root i := by
        rintro rfl
        exact R.ne_zero_of_mem_realRoots _ ((R.smul_mem_realRoots_iff _ w).mpr hγ)
          (R.isPointed_posRootCone _ h hneg)
      exact ⟨by simpa using hγ, R.weylSimple_smul_mem_posRootCone hdiag hoff hzero hγ hpos hγi,
        by rwa [hs]⟩

include hoff hzero in
/-- The inversion set of a simple reflection is its simple root: `N(sᵢ) = {αᵢ}`. -/
theorem inversionSet_weylSimple (i : I) :
    R.inversionSet _ (R.weylSimple (diag_map_intCast hdiag) i) = {R.root i} := by
  simpa using R.inversionSet_mul_weylSimple hdiag hoff hzero (w := 1) (i := i)
    (by simpa using R.root_mem_posRootCone i)

include hoff hzero in
/-- **The number of inversions is the length**: `N(w)` has `ℓ(w)` elements, counted in `ℕ∞`. -/
theorem encard_inversionSet (w : W) :
    (R.inversionSet _ w).encard = R.weylLength _ w := by
  classical
  let cs := R.weylCoxeterSystem hdiag hoff hzero
  induction hn : R.weylLength _ w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = 1
    · subst hw
      simp [← hn]
    -- Write `w = v sᵢ` with `ℓ(w) = ℓ(v) + 1`.
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
    set v := w * R.weylSimple _ i with hv
    have hvw : v * R.weylSimple _ i = w := by
      rw [hv, mul_assoc, weylSimple_mul_self, mul_one]
    have hpos : v • R.root i ∈ R.posRootCone :=
      (R.not_isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero v i).mp
        (by simpa [cs, hv] using cs.isRightDescent_iff_not_isRightDescent_mul.mp hi)
    have hlen : R.weylLength _ w = R.weylLength _ v + 1 :=
      hvw ▸ (R.weylLength_mul_weylSimple_eq_add_one_iff hdiag hoff hzero v i).mpr hpos
    -- `αᵢ` is not `sᵢ γ` for a positive root `γ`, since then `γ = -αᵢ`.
    have hnot : R.root i ∉ (R.weylSimple (diag_map_intCast hdiag) i • ·) '' R.inversionSet _ v := by
      rintro ⟨γ, ⟨_, hγ, _⟩, hγi⟩
      beta_reduce at hγi
      have hγ' : γ = -R.root i := by
        rw [← R.weylSimple_smul_root_self (diag_map_intCast hdiag) i, ← hγi, ← mul_smul,
          weylSimple_mul_self, one_smul]
      subst hγ'
      exact R.root_linearIndependent.ne_zero i
        (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) hγ)
    rw [← hvw, R.inversionSet_mul_weylSimple hdiag hoff hzero hpos,
      Set.encard_insert_of_notMem hnot, (MulAction.injective _).encard_image,
      ih _ (by omega) v rfl, ← hn, hlen, Nat.cast_succ]

include hoff hzero in
/-- Inversion sets are finite. -/
theorem finite_inversionSet (w : W) : (R.inversionSet _ w).Finite :=
  Set.finite_of_encard_eq_coe (R.encard_inversionSet hdiag hoff hzero w)

include hoff hzero in
/-- **The number of inversions is the length**: `|{β > 0 real : w(β) < 0}| = ℓ(w)`. -/
theorem ncard_inversionSet (w : W) : (R.inversionSet _ w).ncard = R.weylLength _ w := by
  rw [Set.ncard_def, R.encard_inversionSet hdiag hoff hzero w, ENat.toNat_natCast]

include hoff hzero in
/-- Only the identity has no inversions. -/
theorem inversionSet_eq_empty_iff {w : W} : R.inversionSet _ w = ∅ ↔ w = 1 := by
  rw [← Set.encard_eq_zero, R.encard_inversionSet hdiag hoff hzero w, Nat.cast_eq_zero,
    Group.Generators.wordLength_eq_zero_iff]

include hoff hzero in
/-- **The inversion set of a reduced word.** If `w = s_{i₁} ⋯ s_{iₖ}` is a word of minimal length,
then `N(w⁻¹) = {β > 0 real : w⁻¹(β) < 0}` consists of the real roots
`s_{i₁} ⋯ s_{i_{j-1}}(α_{i_j})`, `1 ≤ j ≤ k`. -/
theorem inversionSet_inv_eq_range {l : List I}
    (hl : R.weylLength _ (l.map (R.weylSimple (diag_map_intCast hdiag))).prod = l.length) :
    R.inversionSet _ (l.map (R.weylSimple (diag_map_intCast hdiag))).prod⁻¹ =
      Set.range fun k : Fin l.length ↦
        ((l.take k).map (R.weylSimple (diag_map_intCast hdiag))).prod • R.root l[k] := by
  induction l with
  | nil => simp
  | cons i l ih =>
    set s := R.weylSimple (diag_map_intCast hdiag)
    set w := (l.map s).prod
    -- The word `l` is reduced and `ℓ(w⁻¹ sᵢ) = ℓ(w⁻¹) + 1`.
    have hle : R.weylLength _ w ≤ l.length := R.weylLength_le_of_prod_eq _ rfl
    have hle' : R.weylLength _ (s i * w) ≤ R.weylLength _ w + 1 := by
      obtain ⟨l', hl', hw'⟩ := R.exists_length_eq_weylLength _ w
      rw [← hl']
      exact R.weylLength_le_of_prod_eq _ (l := i :: l') (by rw [List.map_cons, List.prod_cons, hw'])
    have hl' : R.weylLength _ (s i * w) = l.length + 1 := by
      rw [List.map_cons, List.prod_cons, List.length_cons] at hl
      exact hl
    have hred : R.weylLength _ w = l.length := by omega
    have hpos : w⁻¹ • R.root i ∈ R.posRootCone := by
      refine (R.weylLength_mul_weylSimple_eq_add_one_iff hdiag hoff hzero w⁻¹ i).mp ?_
      have e : w⁻¹ * s i = (s i * w)⁻¹ := by rw [mul_inv_rev, weylSimple_inv]
      have h₁ : R.weylLength _ (s i * w)⁻¹ = R.weylLength _ (s i * w) :=
        (R.weylGenerators _).wordLength_inv _
      have h₂ : R.weylLength _ w⁻¹ = R.weylLength _ w := (R.weylGenerators _).wordLength_inv _
      rw [e]
      omega
    rw [List.map_cons, List.prod_cons, mul_inv_rev, weylSimple_inv,
      R.inversionSet_mul_weylSimple hdiag hoff hzero hpos, ih hred, ← Set.range_comp,
      Fin.range_fin_succ]
    simp [s, Fin.tail_def, Function.comp_def, mul_smul]

end GeneralizedCartan

end TauCeti.CartanRealization
