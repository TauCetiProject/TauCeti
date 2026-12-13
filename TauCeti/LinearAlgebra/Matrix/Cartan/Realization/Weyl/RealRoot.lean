/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.Coxeter
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# Real roots and inversion sets of a Cartan realization

Let `R` be a realization of a matrix `A` with `2` on the diagonal, with simple roots `αᵢ` and
Weyl group `W`. The *real roots* are the `W`-translates `w(αᵢ)` of the simple roots. They form a
`W`-stable set closed under negation, and for an integral matrix they lie in the root lattice
`Q`.

For an integral matrix over a field of characteristic zero, the only multiples of a real root
`β` that are again real roots are `±β`. For a generalized Cartan matrix, every real root lies in
`Q₊` or in `-Q₊`, and the simple reflection `sᵢ` permutes the positive real roots other than `αᵢ`.

The *inversion set* of `w ∈ W` is the set of positive real roots `β` with `w(β)` negative.
Along a length-increasing step `w → w sᵢ` it grows by the single root `αᵢ` and is otherwise
transported by `sᵢ`. Consequently the inversion set of `w` is finite and has exactly `ℓ(w)`
elements, even when `W` is infinite, and it is read off from any reduced word for `w`.

Imaginary roots, which are roots of the Kac–Moody algebra that are not real, are not treated
here: this file depends only on the realization and its Weyl group.

## Main definitions

* `TauCeti.CartanRealization.realRoots`: the set of real roots `W · {αᵢ}`.
* `TauCeti.CartanRealization.inversionSet`: the positive real roots made negative by `w`.

## Main results

* `TauCeti.CartanRealization.eq_one_or_eq_neg_one_of_smul_mem_realRoots`: if `β` and `c • β` are
  real roots then `c = ±1`.
* `TauCeti.CartanRealization.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots`: every real
  root is positive or negative.
* `TauCeti.CartanRealization.weylSimple_smul_mem_posRootCone_of_mem_realRoots`: `sᵢ` permutes the
  positive real roots other than `αᵢ`.
* `TauCeti.CartanRealization.inversionSet_mul_weylSimple`: the inversion set of `w sᵢ` when
  `ℓ(w sᵢ) = ℓ(w) + 1`.
* `TauCeti.CartanRealization.ncard_inversionSet`: the inversion set of `w` has `ℓ(w)` elements.
* `TauCeti.CartanRealization.inversionSet_inv_prod`: for a reduced word `w = s_{i₁} ⋯ s_{iₖ}`, the
  inversion set of `w⁻¹` consists of the roots `s_{i₁} ⋯ s_{i_{j-1}}(α_{i_j})`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  §§3.6–3.11 (Lemma 3.7 and Lemma 3.11) and §5.1.
-/

public section

open Module Pointwise

namespace TauCeti.CartanRealization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-! ### Real roots and inversion sets of an arbitrary realization -/

section Basic

variable {A : Matrix I I K} (R : CartanRealization A H) (hA : ∀ i, A i i = 2)

/-- The real roots of a realization: the translates `w(αᵢ)` of the simple roots by the Weyl
group. -/
def realRoots : Set (Dual K H) := {β | ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β}

/-- The inversion set of `w ∈ W`: the positive real roots `β` such that `w(β)` is negative. -/
def inversionSet (w : R.weylGroup hA) : Set (Dual K H) :=
  {β | β ∈ R.realRoots hA ∧ β ∈ R.posRootCone ∧ -(w • β) ∈ R.posRootCone}

variable {R hA}

theorem mem_realRoots_iff {β : Dual K H} :
    β ∈ R.realRoots hA ↔ ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β := Iff.rfl

theorem mem_inversionSet_iff {w : R.weylGroup hA} {β : Dual K H} :
    β ∈ R.inversionSet hA w ↔
      β ∈ R.realRoots hA ∧ β ∈ R.posRootCone ∧ -(w • β) ∈ R.posRootCone := Iff.rfl

variable (R hA)

@[simp]
theorem root_mem_realRoots (i : I) : R.root i ∈ R.realRoots hA := ⟨1, i, one_smul _ _⟩

/-- The real roots are stable under the Weyl group. -/
@[simp]
theorem smul_mem_realRoots_iff (w : R.weylGroup hA) {β : Dual K H} :
    w • β ∈ R.realRoots hA ↔ β ∈ R.realRoots hA := by
  refine ⟨fun ⟨v, i, h⟩ ↦ ⟨w⁻¹ * v, i, ?_⟩, fun ⟨v, i, h⟩ ↦ ⟨w * v, i, by rw [mul_smul, h]⟩⟩
  rw [mul_smul, h, inv_smul_smul]

/-- The real roots are closed under negation. -/
@[simp]
theorem neg_mem_realRoots_iff {β : Dual K H} : -β ∈ R.realRoots hA ↔ β ∈ R.realRoots hA := by
  suffices h : ∀ β, β ∈ R.realRoots hA → -β ∈ R.realRoots hA from ⟨fun hβ ↦ by
    simpa using h _ hβ, h β⟩
  rintro _ ⟨w, i, rfl⟩
  exact ⟨w * R.weylSimple hA i, i, by rw [mul_smul, weylSimple_smul_root_self, smul_neg]⟩

/-- Real roots are nonzero. -/
theorem ne_zero_of_mem_realRoots {β : Dual K H} (hβ : β ∈ R.realRoots hA) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  rw [Ne, smul_eq_zero_iff_eq]
  exact R.root_linearIndependent.ne_zero i

variable [CharZero K]

/-- A real root is not both positive and negative. -/
theorem neg_notMem_posRootCone_of_mem_realRoots {β : Dual K H} (hβ : β ∈ R.realRoots hA)
    (hpos : β ∈ R.posRootCone) : -β ∉ R.posRootCone :=
  fun hneg ↦ R.ne_zero_of_mem_realRoots hA hβ (R.isPointed_posRootCone _ hpos hneg)

/-- The identity has no inversions. -/
@[simp]
theorem inversionSet_one : R.inversionSet hA 1 = ∅ := by
  ext β
  simp only [mem_inversionSet_iff, one_smul, Set.mem_empty_iff_false, iff_false, not_and]
  exact R.neg_notMem_posRootCone_of_mem_realRoots hA

end Basic

/-! ### Integral matrices: real roots are primitive lattice vectors -/

section Integral

variable {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hA : ∀ i, A.map (Int.cast : ℤ → K) i i = 2)

/-- For an integral matrix, the real roots lie in the root lattice. -/
theorem realRoots_subset_rootLattice : R.realRoots hA ⊆ R.rootLattice := by
  rintro _ ⟨w, i, rfl⟩
  exact (R.apply_mem_rootLattice_iff_of_mem_weylGroup hA w.property).mpr (R.root_mem_rootLattice i)

/-- An element of the root lattice is an integral combination of the simple roots, written with
coefficients in `K`. -/
private theorem exists_linearCombination_intCast_eq {φ : Dual K H} (hφ : φ ∈ R.rootLattice) :
    ∃ f : I →₀ ℤ,
      Finsupp.linearCombination K R.root (f.mapRange (Int.cast : ℤ → K) Int.cast_zero) = φ := by
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (R.rootLattice_def ▸ hφ)
  refine ⟨f, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  exact Finsupp.sum_congr fun k _ ↦ Int.cast_smul_eq_zsmul K _ _

/-- An element of the positive root cone is a nonnegative integral combination of the simple roots,
written with coefficients in `K`. -/
private theorem exists_linearCombination_natCast_eq {φ : Dual K H} (hφ : φ ∈ R.posRootCone) :
    ∃ f : I →₀ ℕ,
      Finsupp.linearCombination K R.root (f.mapRange (Nat.cast : ℕ → K) Nat.cast_zero) = φ := by
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (R.posRootCone_def ▸ hφ)
  refine ⟨f, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  exact Finsupp.sum_congr fun k _ ↦ Nat.cast_smul_eq_nsmul K _ _

variable [CharZero K]

/-- **Real roots are primitive.** For an integral matrix over a field of characteristic zero, if
`β` and `c • β` are both real roots then `c = 1` or `c = -1`. -/
theorem eq_one_or_eq_neg_one_of_smul_mem_realRoots {β : Dual K H} {c : K}
    (hβ : β ∈ R.realRoots hA) (hc : c • β ∈ R.realRoots hA) : c = 1 ∨ c = -1 := by
  obtain ⟨w, i, rfl⟩ := hβ
  rw [← smul_comm, smul_mem_realRoots_iff] at hc
  obtain ⟨v, j, hv⟩ := hc
  -- `c • αᵢ = v(αⱼ)` lies in `Q`, so `c` is the integral coefficient of `αᵢ` in it.
  obtain ⟨f, hf⟩ := R.exists_linearCombination_intCast_eq
    (R.realRoots_subset_rootLattice hA ⟨v, j, hv⟩)
  rw [← Finsupp.linearCombination_single] at hf
  have hm := congrArg (· i) (R.root_linearIndependent hf)
  -- `αⱼ = c • v⁻¹(αᵢ)` with `v⁻¹(αᵢ) ∈ Q`, so `c` times an integer is `1`.
  obtain ⟨g, hg⟩ := R.exists_linearCombination_intCast_eq
    (R.realRoots_subset_rootLattice hA ⟨v⁻¹, i, rfl⟩)
  have hj : Finsupp.linearCombination K R.root (c • g.mapRange (Int.cast : ℤ → K) Int.cast_zero) =
      Finsupp.linearCombination K R.root (Finsupp.single j 1) := by
    rw [map_smul, hg, Finsupp.linearCombination_single, one_smul, ← smul_comm, ← hv,
      inv_smul_smul]
  have hn := congrArg (· j) (R.root_linearIndependent hj)
  simp only [Finsupp.mapRange_apply, Finsupp.single_eq_same, Finsupp.smul_apply,
    smul_eq_mul] at hm hn
  rw [← hm] at hn ⊢
  have hint : f i * g j = 1 := by exact_mod_cast hn
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hint with h | h <;> simp [h]

end Integral

/-! ### Generalized Cartan matrices: signs of real roots and inversion sets -/

section GeneralizedCartan

variable [CharZero K] {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)
local notation "Φ" => R.realRoots (diag_map_intCast hdiag)
local notation "s" => R.weylSimple (diag_map_intCast hdiag)

include hoff hzero in
/-- **Sign dichotomy of real roots**: every real root lies in `Q₊` or in `-Q₊`. -/
theorem mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots {β : Dual K H} (hβ : β ∈ Φ) :
    β ∈ R.posRootCone ∨ -β ∈ R.posRootCone := by
  obtain ⟨w, i, rfl⟩ := hβ
  simpa only [Subgroup.smul_def, LinearEquiv.smul_def] using
    R.apply_root_mem_posRootCone_or_neg_mem_posRootCone hdiag hoff hzero w i

include hoff hzero in
/-- **The simple reflection `sᵢ` permutes the positive real roots other than `αᵢ`** (Kac,
Lemma 3.7, for real roots). -/
theorem weylSimple_smul_mem_posRootCone_of_mem_realRoots {β : Dual K H} (hβ : β ∈ Φ)
    (hpos : β ∈ R.posRootCone) {i : I} (hne : β ≠ R.root i) : s i • β ∈ R.posRootCone := by
  have hsβ : s i • β ∈ Φ := (R.smul_mem_realRoots_iff _ _).mpr hβ
  refine (R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero
    hsβ).resolve_right fun hneg ↦ hne ?_
  -- Write `β = ∑ cₖ αₖ` and `-sᵢβ = ∑ dₖ αₖ` with natural coefficients. Their sum is
  -- `β(hᵢ) αᵢ`, so `cₖ = 0` for `k ≠ i`, and `β = cᵢ αᵢ` with `cᵢ = 1` by primitivity.
  obtain ⟨c, hc⟩ := R.exists_linearCombination_natCast_eq hpos
  obtain ⟨d, hd⟩ := R.exists_linearCombination_natCast_eq hneg
  have hs : s i • β = β - β (R.coroot i) • R.root i := by
    rw [Subgroup.smul_def, coe_weylSimple, LinearEquiv.smul_def, simpleReflection_apply]
  have hsum := R.root_linearIndependent (a₁ := c.mapRange (Nat.cast : ℕ → K) Nat.cast_zero +
      d.mapRange (Nat.cast : ℕ → K) Nat.cast_zero) (a₂ := Finsupp.single i (β (R.coroot i))) (by
    rw [map_add, hc, hd, hs, Finsupp.linearCombination_single]
    abel)
  have hcoeff : c.mapRange (Nat.cast : ℕ → K) Nat.cast_zero = Finsupp.single i (c i : K) := by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · have h := congrArg (· k) hsum
      simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.single_eq_of_ne hk] at h
      have : c k + d k = 0 := by exact_mod_cast h
      simp [Finsupp.single_eq_of_ne hk, Nat.eq_zero_of_add_eq_zero_right this]
  rw [hcoeff, Finsupp.linearCombination_single] at hc
  rcases R.eq_one_or_eq_neg_one_of_smul_mem_realRoots (diag_map_intCast hdiag)
    (R.root_mem_realRoots _ i) (hc ▸ hβ) with h | h
  · rw [← hc, h, one_smul]
  · have h' : ((c i + 1 : ℕ) : K) = 0 := by push_cast; rw [h]; ring
    exact absurd (Nat.cast_eq_zero.mp h') (Nat.succ_ne_zero _)

include hoff hzero in
/-- A simple root `αᵢ` is an inversion of `w` exactly when `i` is a right descent of `w`, that is
`ℓ(w sᵢ) < ℓ(w)`. -/
theorem root_mem_inversionSet_iff {w : W} {i : I} :
    R.root i ∈ R.inversionSet _ w ↔
      R.weylLength (diag_map_intCast hdiag) (w * s i) <
        R.weylLength (diag_map_intCast hdiag) w := by
  rw [R.weylLength_mul_weylSimple_lt_iff hdiag hoff hzero, mem_inversionSet_iff,
    Subgroup.smul_def, LinearEquiv.smul_def]
  simp only [root_mem_realRoots, root_mem_posRootCone, true_and]

include hoff hzero in
/-- **Inversion sets along a length-increasing step.** If `w(αᵢ) ∈ Q₊`, that is
`ℓ(w sᵢ) = ℓ(w) + 1`, then the inversion set of `w sᵢ` is `{αᵢ} ∪ sᵢ(N(w))`. -/
theorem inversionSet_mul_weylSimple {w : W} {i : I} (hw : w • R.root i ∈ R.posRootCone) :
    R.inversionSet _ (w * s i) = insert (R.root i) (s i • R.inversionSet _ w) := by
  ext β
  rw [Set.mem_insert_iff, Set.mem_smul_set_iff_inv_smul_mem, weylSimple_inv]
  simp only [mem_inversionSet_iff, smul_mem_realRoots_iff, mul_smul]
  constructor
  · rintro ⟨hβ, hpos, hneg⟩
    by_cases he : β = R.root i
    · exact Or.inl he
    · exact Or.inr ⟨hβ, R.weylSimple_smul_mem_posRootCone_of_mem_realRoots hdiag hoff hzero hβ
        hpos he, hneg⟩
  · rintro (rfl | ⟨hβ, hpos, hneg⟩)
    · refine ⟨R.root_mem_realRoots _ i, R.root_mem_posRootCone i, ?_⟩
      rwa [weylSimple_smul_root_self, smul_neg, neg_neg]
    · refine ⟨hβ, ?_, hneg⟩
      -- `sᵢβ ≠ αᵢ`, since `w(αᵢ)` is positive while `w(sᵢβ)` is negative.
      have hne : s i • β ≠ R.root i := by
        rintro he
        rw [he] at hneg
        exact R.neg_notMem_posRootCone_of_mem_realRoots _
          ((R.smul_mem_realRoots_iff _ w).mpr (R.root_mem_realRoots _ i)) hw hneg
      simpa [smul_smul] using R.weylSimple_smul_mem_posRootCone_of_mem_realRoots hdiag hoff hzero
        ((R.smul_mem_realRoots_iff _ _).mpr hβ) hpos hne

/-- The simple root `αᵢ` is not the `sᵢ`-translate of an inversion of `w`. -/
private theorem root_notMem_weylSimple_smul_inversionSet (w : W) (i : I) :
    R.root i ∉ s i • R.inversionSet _ w := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, weylSimple_inv, weylSimple_smul_root_self]
  rintro ⟨-, hpos, -⟩
  exact R.neg_notMem_posRootCone_of_mem_realRoots (diag_map_intCast hdiag)
    (R.root_mem_realRoots _ i) (R.root_mem_posRootCone i) hpos

include hoff hzero in
private theorem finite_inversionSet_and_ncard_eq (w : W) :
    (R.inversionSet _ w).Finite ∧
      (R.inversionSet _ w).ncard = R.weylLength (diag_map_intCast hdiag) w := by
  classical
  induction hn : R.weylLength (diag_map_intCast hdiag) w using Nat.strong_induction_on
    generalizing w with
  | ind n ih =>
    by_cases hw : w = 1
    · subst hw
      simp [← hn]
    -- Peel off a right descent `w = v sᵢ` with `ℓ(v) < ℓ(w)` and `v(αᵢ) ∈ Q₊`.
    obtain ⟨i, hi⟩ := (R.weylCoxeterSystem hdiag hoff hzero).exists_rightDescent_of_ne_one hw
    rw [CoxeterSystem.IsRightDescent, weylCoxeterSystem_length, weylCoxeterSystem_length,
      weylCoxeterSystem_simple] at hi
    set v := w * s i with hv_def
    have hvw : v * s i = w := by simp [v, mul_assoc]
    have hv : v • R.root i ∈ R.posRootCone := by
      have := (R.weylLength_mul_weylSimple_lt_iff hdiag hoff hzero w i).mp hi
      rwa [hv_def, mul_smul, weylSimple_smul_root_self, smul_neg, Subgroup.smul_def,
        LinearEquiv.smul_def]
    have hlen : R.weylLength (diag_map_intCast hdiag) w =
        R.weylLength (diag_map_intCast hdiag) v + 1 := by
      rw [← hvw]
      exact (R.weylLength_mul_weylSimple_eq_add_one_iff hdiag hoff hzero v i).mpr hv
    obtain ⟨hfin, hcard⟩ := ih _ (hn ▸ hi) v rfl
    rw [← hvw, R.inversionSet_mul_weylSimple hdiag hoff hzero hv]
    refine ⟨hfin.smul_set.insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem (R.root_notMem_weylSimple_smul_inversionSet hdiag v i)
      hfin.smul_set, Set.ncard_smul_set, hcard, ← hn, hlen]

include hoff hzero in
/-- The inversion set of every element of the Weyl group is finite, even when `W` is infinite. -/
theorem finite_inversionSet (w : W) : (R.inversionSet _ w).Finite :=
  (R.finite_inversionSet_and_ncard_eq hdiag hoff hzero w).1

include hoff hzero in
/-- **The length of `w` is the number of its inversions** (Kac, Lemma 3.11): the positive real
roots `β` with `w(β)` negative are exactly `ℓ(w)` in number. -/
theorem ncard_inversionSet (w : W) :
    (R.inversionSet _ w).ncard = R.weylLength (diag_map_intCast hdiag) w :=
  (R.finite_inversionSet_and_ncard_eq hdiag hoff hzero w).2

include hoff hzero in
/-- Only the identity has an empty inversion set. -/
@[simp]
theorem inversionSet_eq_empty_iff {w : W} : R.inversionSet _ w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ R.inversionSet_one _⟩
  have h0 := R.ncard_inversionSet hdiag hoff hzero w
  rw [h, Set.ncard_empty, eq_comm] at h0
  exact (Group.Generators.wordLength_eq_zero_iff _).mp h0

include hoff hzero in
/-- The only inversion of a simple reflection `sᵢ` is `αᵢ`. -/
@[simp]
theorem inversionSet_weylSimple (i : I) : R.inversionSet _ (s i) = {R.root i} := by
  simpa using R.inversionSet_mul_weylSimple hdiag hoff hzero (w := 1)
    (by simpa using R.root_mem_posRootCone i)

include hoff hzero in
/-- **Inversion sets of a reduced word.** If `w = s_{i₁} ⋯ s_{iₖ}` is a reduced expression, the
inversion set of `w⁻¹` is `{s_{i₁} ⋯ s_{i_{j-1}}(α_{i_j}) : 1 ≤ j ≤ k}`. -/
theorem inversionSet_inv_prod {l : List I}
    (hl : R.weylLength (diag_map_intCast hdiag) (l.map s).prod = l.length) :
    R.inversionSet _ (l.map s).prod⁻¹ =
      {β | ∃ l₁ i l₂, l = l₁ ++ i :: l₂ ∧ (l₁.map s).prod • R.root i = β} := by
  classical
  induction l with
  | nil =>
    ext β
    simp
  | cons i l ih =>
    have hred : (R.weylCoxeterSystem hdiag hoff hzero).IsReduced (i :: l) := by
      rw [CoxeterSystem.IsReduced, weylCoxeterSystem_wordProd, weylCoxeterSystem_length, hl]
    have hl' : R.weylLength (diag_map_intCast hdiag) (l.map s).prod = l.length := by
      simpa [CoxeterSystem.IsReduced, weylCoxeterSystem_wordProd] using hred.drop 1
    have hprod : ((i :: l).map s).prod⁻¹ = (l.map s).prod⁻¹ * s i := by
      simp [weylSimple_inv]
    -- `ℓ(u⁻¹ sᵢ) = ℓ(u⁻¹) + 1` for `u = s_{i₂} ⋯ s_{iₖ}`, so `u⁻¹(αᵢ) ∈ Q₊`.
    have hu : (l.map s).prod⁻¹ • R.root i ∈ R.posRootCone := by
      rw [Subgroup.smul_def, LinearEquiv.smul_def]
      refine (R.weylLength_mul_weylSimple_eq_add_one_iff hdiag hoff hzero _ i).mp ?_
      simp only [← hprod, weylLength, Group.Generators.wordLength_inv] at hl hl' ⊢
      rw [hl, hl', List.length_cons]
    rw [hprod, R.inversionSet_mul_weylSimple hdiag hoff hzero hu, ih hl']
    ext β
    simp only [Set.mem_insert_iff, Set.mem_smul_set, Set.mem_ofPred_eq, List.cons_eq_append_iff]
    constructor
    · rintro (rfl | ⟨_, ⟨l₁, j, l₂, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], i, l, Or.inl ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨i :: l₁, j, l₂, Or.inr ⟨l₁, rfl, rfl⟩, by simp [mul_smul]⟩
    · rintro ⟨l₁, j, l₂, ⟨rfl, h⟩ | ⟨l₁, rfl, rfl⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h
        exact Or.inl (by simp)
      · exact Or.inr ⟨_, ⟨l₁, j, l₂, rfl, rfl⟩, by simp [mul_smul]⟩

end GeneralizedCartan

end TauCeti.CartanRealization
