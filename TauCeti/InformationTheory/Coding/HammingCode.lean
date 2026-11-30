/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming.SpherePacking
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness
import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Hamming codes

Over a finite field `F` with `q` elements and for any redundancy `r : ℕ`, a *Hamming point* of
dimension `r` is a vector in `F^r` whose first nonzero coordinate equals `1`. Taking one such
representative on each line through the origin gives `n = 1 + q + ⋯ + q^(r - 1)` points.

The `q`-ary *Hamming code* `TauCeti.hammingCode F r` is the linear code with coordinate type
`TauCeti.HammingPoint F r` checked by the `r × n` matrix whose columns are these points, so a
word `x` belongs to `hammingCode F r` if and only if `∑ p, x p • (p : Fin r → F) = 0`.
Because the points represent distinct lines through the origin, no nonzero codeword has weight `1`
or `2`, and for `r ≥ 2` the code has minimum distance `3` and dimension `n - r`. Together with the
sphere-packing bound (`Set.natCard_mul_hammingBallVolume_eq_iff`), this shows that every
Hamming code is perfect of radius `1`.

## Main definitions

* `TauCeti.HammingPoint F r`: vectors in `Fin r → F` whose first nonzero entry is `1`.
* `TauCeti.hammingParityCheckMatrix F r`: the `r × n` matrix whose columns are the Hamming points.
* `TauCeti.hammingCode F r`: the `q`-ary Hamming code of redundancy `r`.

## Main results

* `TauCeti.HammingPoint.natCard_hammingPoint`: there are `∑ i ∈ Finset.range r, Nat.card F ^ i`
  Hamming points.
* `TauCeti.rank_hammingParityCheckMatrix`: the parity-check matrix has rank `r`.
* `TauCeti.finrank_hammingCode_add`: `Module.finrank F (hammingCode F r) + r = n`.
* `TauCeti.three_le_hammingNorm_of_mem_hammingCode`: every nonzero word has weight at least `3`.
* `TauCeti.hammingMinDist_hammingCode`: for `2 ≤ r`, the minimum distance is `3`.
* `TauCeti.isPerfect_hammingCode`: every Hamming code is perfect of radius `1`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 2.4.1,
  Proposition 2.4.2, and Exercise 2.21.
-/

public section

namespace TauCeti

/-- A vector in `Fin r → F` whose first nonzero coordinate is `1`: one canonical representative
for each one-dimensional subspace of `F^r`. -/
structure HammingPoint (F : Type*) [Zero F] [One F] (r : ℕ) where
  /-- The underlying coordinate vector in `Fin r → F`. -/
  toFun : Fin r → F
  /-- Some coordinate equals `1` and every earlier coordinate vanishes. -/
  exists_first_one : ∃ i : Fin r, toFun i = 1 ∧ ∀ j : Fin r, j < i → toFun j = 0

namespace HammingPoint

section Basic

variable {F : Type*} [Zero F] [One F] {r : ℕ}

instance : FunLike (HammingPoint F r) (Fin r) F where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

/-- Coercing a Hamming point to `Fin r → F` is its `toFun` field. -/
@[simp]
theorem toFun_eq_coe (p : HammingPoint F r) : p.toFun = ⇑p := (rfl)

/-- Extensionality for Hamming points: equality holds iff all coordinates agree. -/
@[ext]
theorem ext {p q : HammingPoint F r} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

/-- Coercing a constructed Hamming point to `Fin r → F` recovers its underlying vector. -/
@[simp]
theorem coe_mk (v : Fin r → F) (hv : ∃ i : Fin r, v i = 1 ∧ ∀ j : Fin r, j < i → v j = 0) :
    ⇑(mk v hv) = v := (rfl)

/-- Coercion of a Hamming point to `Fin r → F` is injective. -/
theorem coe_injective : Function.Injective (fun p : HammingPoint F r ↦ (p : Fin r → F)) :=
  DFunLike.coe_injective

/-- Every Hamming point is a nonzero vector when `1 ≠ 0` in `F`. -/
theorem ne_zero [NeZero (1 : F)] (p : HammingPoint F r) : (p : Fin r → F) ≠ 0 := by
  intro h
  obtain ⟨i, hi, -⟩ := p.exists_first_one
  exact one_ne_zero (hi.symm.trans (congrFun h i))

/-- The first coordinate index where `p` equals `1`. -/
noncomputable def pivot (p : HammingPoint F r) : Fin r :=
  Classical.choose p.exists_first_one

/-- At `p.pivot`, `p` equals `1` and every earlier coordinate vanishes. -/
theorem pivot_spec (p : HammingPoint F r) :
    p p.pivot = 1 ∧ ∀ j : Fin r, j < p.pivot → p j = 0 :=
  Classical.choose_spec p.exists_first_one

/-- The coordinate `p.pivot` of `p` equals `1`. -/
@[simp]
theorem apply_pivot (p : HammingPoint F r) : p p.pivot = 1 :=
  p.pivot_spec.1

/-- Every coordinate strictly preceding `p.pivot` vanishes. -/
theorem apply_eq_zero_of_lt_pivot (p : HammingPoint F r) {j : Fin r} (hj : j < p.pivot) :
    p j = 0 :=
  p.pivot_spec.2 j hj

omit [One F] in
private lemma eq_of_ne_zero_of_forall_lt_eq_zero {v : Fin r → F} {i j : Fin r}
    (hi : v i ≠ 0) (hi0 : ∀ k < i, v k = 0) (hj : v j ≠ 0) (hj0 : ∀ k < j, v k = 0) :
    i = j :=
  le_antisymm (not_lt.mp fun hgt ↦ hj (hi0 j hgt)) (not_lt.mp fun hlt ↦ hi (hj0 i hlt))

/-- Any index at which `p` equals `1` and all earlier coordinates vanish must be `p.pivot`. -/
theorem eq_pivot_of_eq_one [NeZero (1 : F)] (p : HammingPoint F r) {i : Fin r}
    (hi1 : p i = 1) (hi0 : ∀ j < i, p j = 0) : i = p.pivot :=
  eq_of_ne_zero_of_forall_lt_eq_zero (v := p)
    (hi1 ▸ one_ne_zero) hi0 (p.apply_pivot ▸ one_ne_zero) fun _ hj ↦
      p.apply_eq_zero_of_lt_pivot hj

/-- The `i`-th standard basis vector as a Hamming point. -/
noncomputable def single (F : Type*) [Zero F] [One F] {r : ℕ}
    (i : Fin r) : HammingPoint F r where
  toFun := Pi.single i (1 : F)
  exists_first_one := ⟨i, by simp, fun j hj ↦ Pi.single_eq_of_ne (Fin.ne_of_lt hj) _⟩

/-- The `i`-th standard basis Hamming point coerces to `Pi.single i 1`. -/
@[simp]
theorem coe_single (i : Fin r) :
    (single F i : Fin r → F) = Pi.single i (1 : F) := (rfl)

/-- Distinct coordinate indices give distinct standard basis Hamming points when `1 ≠ 0` in
`F`. -/
theorem single_injective [NeZero (1 : F)] :
    Function.Injective (single F (r := r)) := fun i j h ↦ by
  by_contra hne
  have hc := DFunLike.congr_fun h i
  simp only [coe_single, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hc
  exact one_ne_zero hc

/-- No two distinct Hamming points are scalar multiples of each other when left multiplication by
nonzero scalars is cancellative. -/
theorem eq_of_smul_eq_smul {F : Type*} [MulZeroOneClass F] [IsLeftCancelMulZero F]
    {p q : HammingPoint F r} {a b : F} (ha : a ≠ 0)
    (h : a • (p : Fin r → F) = b • (q : Fin r → F)) : p = q := by
  have hb : b ≠ 0 := by
    intro hb0
    have hc := congrFun h p.pivot
    simp only [Pi.smul_apply, smul_eq_mul, apply_pivot, mul_one, hb0, zero_mul] at hc
    exact ha hc
  have hpiv : p.pivot = q.pivot := by
    refine eq_of_ne_zero_of_forall_lt_eq_zero (v := a • (p : Fin r → F)) ?_ ?_ ?_ ?_
    · simpa only [Pi.smul_apply, smul_eq_mul, apply_pivot, mul_one] using ha
    · intro k hk
      simp only [Pi.smul_apply, smul_eq_mul, p.apply_eq_zero_of_lt_pivot hk, mul_zero]
    · rw [h]
      simpa only [Pi.smul_apply, smul_eq_mul, apply_pivot, mul_one] using hb
    · intro k hk
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul, q.apply_eq_zero_of_lt_pivot hk, mul_zero]
  have hab : a = b := by
    have hc := congrFun h p.pivot
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, p.apply_pivot, hpiv,
      q.apply_pivot, mul_one, mul_one] at hc
    exact hc
  subst hab
  ext k
  have hc := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  exact mul_left_cancel₀ ha hc

/-- Every nonzero vector in `Fin r → F` over a group with zero (in particular, over a field)
is a nonzero scalar multiple of a unique Hamming point. -/
theorem existsUnique_eq_smul {F : Type*} [GroupWithZero F] {r : ℕ}
    {v : Fin r → F} (hv : v ≠ 0) :
    ∃! p : HammingPoint F r, ∃ a : F, a ≠ 0 ∧ v = a • (p : Fin r → F) := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv (funext fun i ↦ not_not.mp (h (Finset.mem_univ i)))
  let i₀ := s.min' hne
  have hi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  have hlt0 : ∀ j : Fin r, j < i₀ → v j = 0 := fun j hj ↦ by
    by_contra hj0
    exact absurd (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩))
      (not_le_of_gt hj)
  let p : HammingPoint F r :=
    { toFun := (v i₀)⁻¹ • v
      exists_first_one := ⟨i₀, by simp [inv_mul_cancel₀ hi₀], fun j hj ↦ by
        simp [hlt0 j hj]⟩ }
  have hp : v = v i₀ • (p : Fin r → F) := by
    ext j
    simp [p, mul_inv_cancel_left₀ hi₀]
  refine ⟨p, ⟨v i₀, hi₀, hp⟩, ?_⟩
  rintro q ⟨b, hb, hq⟩
  exact eq_of_smul_eq_smul hb (hq.symm.trans hp)

instance [Finite F] (r : ℕ) : Finite (HammingPoint F r) :=
  Finite.of_injective _ coe_injective

noncomputable instance [Finite F] (r : ℕ) : Fintype (HammingPoint F r) :=
  Fintype.ofFinite (HammingPoint F r)

end Basic

section Cardinality

private def sigmaToFun {F : Type*} [Zero F] [One F] {r : ℕ}
    (x : Σ i : Fin r, {j : Fin r // i < j} → F) : Fin r → F :=
  fun j ↦ if h : x.1 < j then x.2 ⟨j, h⟩ else if j = x.1 then 1 else 0

private lemma sigmaToFun_spec {F : Type*} [Zero F] [One F] {r : ℕ}
    (x : Σ i : Fin r, {j : Fin r // i < j} → F) :
    sigmaToFun x x.1 = 1 ∧ ∀ j : Fin r, j < x.1 → sigmaToFun x j = 0 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp [sigmaToFun]
  · simp [sigmaToFun, not_lt_of_gt hj, Fin.ne_of_lt hj]

private noncomputable def equivSigma (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (r : ℕ) :
    HammingPoint F r ≃ Σ i : Fin r, {j : Fin r // i < j} → F where
  toFun p := ⟨p.pivot, fun j ↦ p j.val⟩
  invFun x := ⟨sigmaToFun x, ⟨x.1, sigmaToFun_spec x⟩⟩
  left_inv p := by
    ext j
    rcases lt_trichotomy p.pivot j with hlt | rfl | hgt
    · simp [sigmaToFun, hlt]
    · simp only [coe_mk, sigmaToFun, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      exact p.apply_pivot.symm
    · simp only [coe_mk, sigmaToFun, not_lt_of_gt hgt, ↓reduceDIte, Fin.ne_of_lt hgt, ↓reduceIte]
      exact (p.apply_eq_zero_of_lt_pivot hgt).symm
  right_inv x := by
    rcases x with ⟨i, f⟩
    dsimp only
    let p : HammingPoint F r := ⟨sigmaToFun ⟨i, f⟩, ⟨i, sigmaToFun_spec ⟨i, f⟩⟩⟩
    change (⟨p.pivot, fun j ↦ p j.val⟩ : Σ i : Fin r, {j : Fin r // i < j} → F) = ⟨i, f⟩
    generalize hpiv : p.pivot = i'
    have hi : i' = i :=
      hpiv.symm.trans
        (p.eq_pivot_of_eq_one (sigmaToFun_spec ⟨i, f⟩).1 (sigmaToFun_spec ⟨i, f⟩).2).symm
    subst hi
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨j, hj⟩
    simp [p, sigmaToFun, hj]

/-- There are `1 + q + ⋯ + q^(r - 1)` Hamming points of dimension `r` over a finite field of
size `q` (more generally whenever `1 ≠ 0` in a finite type). -/
@[simp↓]
theorem natCard_hammingPoint (F : Type*) [Zero F] [One F] [NeZero (1 : F)] [Finite F] (r : ℕ) :
    Nat.card (HammingPoint F r) = ∑ i ∈ Finset.range r, Nat.card F ^ i := by
  classical
  have hcard := Nat.card_congr (equivSigma F r)
  rw [Nat.card_sigma] at hcard
  have hterm (i : Fin r) :
      Nat.card ({j : Fin r // i < j} → F) = Nat.card F ^ (r - 1 - i.val) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {j : Fin r // i < j}),
      Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Nat.sub_right_comm]
  simp_rw [hterm] at hcard
  rw [hcard, Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card F ^ (r - 1 - k)) r]
  exact Finset.sum_range_reflect (fun k ↦ Nat.card F ^ k) r

/-- The identity `(q - 1) · n + 1 = q^r` for the number `n` of Hamming points of dimension `r`. -/
theorem natCard_sub_one_mul_natCard_hammingPoint_add_one (F : Type*) [Zero F] [One F]
    [NeZero (1 : F)] [Finite F] (r : ℕ) :
    (Nat.card F - 1) * Nat.card (HammingPoint F r) + 1 = Nat.card F ^ r := by
  rw [natCard_hammingPoint, mul_comm, geom_sum_mul_of_one_le Nat.card_pos,
    Nat.sub_add_cancel (one_le_pow₀ Nat.card_pos)]

end Cardinality

end HammingPoint

section Code

/-- The parity-check matrix of the `q`-ary Hamming code of redundancy `r`: its columns are all
`HammingPoint F r` vectors. -/
def hammingParityCheckMatrix (F : Type*) [Zero F] [One F] (r : ℕ) :
    Matrix (Fin r) (HammingPoint F r) F :=
  Matrix.of fun i p ↦ p i

/-- The `(i, p)` entry of the Hamming parity-check matrix is the `i`-th coordinate of `p`. -/
@[simp]
theorem hammingParityCheckMatrix_apply {F : Type*} [Zero F] [One F] {r : ℕ}
    (i : Fin r) (p : HammingPoint F r) :
    hammingParityCheckMatrix F r i p = p i := (rfl)

variable (F : Type*) [Field F]

/-- The `q`-ary Hamming code of redundancy `r`, defined as the code checked by the matrix whose
columns are the Hamming points of dimension `r`. -/
noncomputable def hammingCode [Finite F] (r : ℕ) : LinearCode F (HammingPoint F r) :=
  (hammingParityCheckMatrix F r).checkedBy

variable {F}

/-- The Hamming code is the code checked by `hammingParityCheckMatrix F r`. -/
theorem hammingCode_def [Finite F] (r : ℕ) :
    hammingCode F r = (hammingParityCheckMatrix F r).checkedBy := (rfl)

/-- A word belongs to `hammingCode F r` if and only if the weighted sum of the Hamming points
vanishes: `∑ p, x p • p = 0`. -/
@[simp]
theorem mem_hammingCode_iff [Finite F] {r : ℕ} {x : HammingPoint F r → F} :
    x ∈ hammingCode F r ↔ ∑ p : HammingPoint F r, x p • (p : Fin r → F) = 0 := by
  rw [hammingCode_def, Matrix.mem_checkedBy_iff]
  simp only [funext_iff, Matrix.mulVec, dotProduct, hammingParityCheckMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm]

/-- The parity-check matrix of the Hamming code has full row rank `r`. -/
@[simp]
theorem rank_hammingParityCheckMatrix (r : ℕ) :
    (hammingParityCheckMatrix F r).rank = r := by
  classical
  apply le_antisymm
  · simpa using (hammingParityCheckMatrix F r).rank_le_card_height
  · rw [← Matrix.finrank_span_range_col]
    have htop : Submodule.span F (Set.range (hammingParityCheckMatrix F r).col) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hsmul : Pi.single i (v i) = v i • Pi.single i (1 : F) := by
        ext k; simp [Pi.single_apply]
      rw [hsmul]
      refine Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨HammingPoint.single F i, ?_⟩)
      ext j
      simp
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The dimension of the Hamming code plus `r` equals its length. -/
theorem finrank_hammingCode_add [Finite F] (r : ℕ) :
    Module.finrank F (hammingCode F r) + r = Nat.card (HammingPoint F r) := by
  rw [hammingCode_def, Matrix.finrank_checkedBy, rank_hammingParityCheckMatrix,
    Nat.card_eq_fintype_card]
  have hle : r ≤ Fintype.card (HammingPoint F r) := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (HammingPoint.single_injective (F := F) (r := r))
  omega

/-- Every nonzero word of a Hamming code has weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_hammingCode [Finite F] [DecidableEq F] {r : ℕ}
    {x : HammingPoint F r → F} (hx : x ∈ hammingCode F r) (hx0 : x ≠ 0) :
    3 ≤ hammingNorm x := by
  classical
  rw [mem_hammingCode_iff] at hx
  set s : Finset (HammingPoint F r) := Finset.univ.filter fun p ↦ x p ≠ 0
  have hsum : ∑ p ∈ s, x p • (p : Fin r → F) = 0 := by
    rw [← hx]
    refine Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ ?_
    have hxp : x p = 0 := by simpa [s] using hp
    simp [hxp]
  by_contra! hlt
  have hpos : 0 < s.card := by simpa only [s, hammingNorm] using hammingNorm_pos_iff.mpr hx0
  have hcards : s.card ≤ 2 := by simpa only [s, hammingNorm, Nat.lt_succ_iff] using hlt
  interval_cases hs : s.card
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
    rw [hp, Finset.sum_singleton] at hsum
    have hps : p ∈ s := by rw [hp]; exact Finset.mem_singleton_self p
    have hxp : x p ≠ 0 := (Finset.mem_filter.mp hps).2
    exact p.ne_zero ((smul_eq_zero_iff_right hxp).mp hsum)
  · obtain ⟨p, q, hpq, hpqset⟩ := Finset.card_eq_two.mp hs
    rw [hpqset, Finset.sum_pair hpq, add_eq_zero_iff_eq_neg, ← neg_smul] at hsum
    have hps : p ∈ s := by rw [hpqset]; exact Finset.mem_insert_self p {q}
    have hxp : x p ≠ 0 := (Finset.mem_filter.mp hps).2
    exact hpq (HammingPoint.eq_of_smul_eq_smul hxp hsum)

private lemma exists_mem_hammingCode_hammingNorm_eq_three [Finite F] [DecidableEq F] {r : ℕ}
    (hr : 2 ≤ r) : ∃ x ∈ hammingCode F r, hammingNorm x = 3 := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  let p₀ := HammingPoint.single F i₀
  let p₁ := HammingPoint.single F i₁
  let p₀₁ : HammingPoint F r :=
    { toFun := Pi.single i₀ (1 : F) + Pi.single i₁ (1 : F)
      exists_first_one := ⟨i₀, by
        simp [Pi.single_eq_of_ne hi01.ne], fun j hj ↦ by
        simp [Fin.ne_of_lt hj, Fin.ne_of_lt (lt_trans hj hi01)]⟩ }
  let x : HammingPoint F r → F := Pi.single p₀ 1 + Pi.single p₁ 1 - Pi.single p₀₁ 1
  have hp01 : p₀ ≠ p₁ := (HammingPoint.single_injective (F := F)).ne hi01.ne
  have hp001 : p₀ ≠ p₀₁ := fun h ↦ by
    have := DFunLike.congr_fun h i₁; simp [p₀, p₀₁, hi01.ne'] at this
  have hp101 : p₁ ≠ p₀₁ := fun h ↦ by
    have := DFunLike.congr_fun h i₀; simp [p₁, p₀₁, hi01.ne] at this
  have hxmem : x ∈ hammingCode F r := by
    rw [mem_hammingCode_iff]
    simp only [x, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext j; simp [p₀, p₁, p₀₁]
  have hxsupp : (Finset.univ.filter fun p ↦ x p ≠ 0) = {p₀, p₁, p₀₁} := by
    ext p
    simp only [x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    rcases eq_or_ne p p₀ with rfl | h0
    · simp [hp01, hp001]
    · rcases eq_or_ne p p₁ with rfl | h1
      · simp [h0, hp101]
      · rcases eq_or_ne p p₀₁ with rfl | h01
        · simp [h0, h1]
        · simp [h0, h1, h01]
  refine ⟨x, hxmem, ?_⟩
  rw [hammingNorm, hxsupp, Finset.card_insert_of_notMem (by simp [hp01, hp001]),
    Finset.card_insert_of_notMem (by simp [hp101]), Finset.card_singleton]

/-- For `2 ≤ r`, the Hamming code contains a word of weight `3`, so its minimum distance is `3`. -/
@[simp]
theorem hammingMinDist_hammingCode [Finite F] [DecidableEq F] {r : ℕ} (hr : 2 ≤ r) :
    Set.hammingMinDist (hammingCode F r : Set (HammingPoint F r → F)) = 3 := by
  obtain ⟨x, hxmem, hxnorm⟩ := exists_mem_hammingCode_hammingNorm_eq_three (F := F) hr
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxnorm
  have hbot : (hammingCode F r).toAddSubgroup ≠ ⊥ := fun h ↦
    hx0 (AddSubgroup.mem_bot.mp (h ▸ hxmem))
  refine le_antisymm ?_ ?_
  · exact (Set.hammingMinDist_le_hammingNorm (hammingCode F r).zero_mem hxmem hx0).trans_eq hxnorm
  · exact (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun y hy hy0 ↦
      three_le_hammingNorm_of_mem_hammingCode hy hy0

/-- Every `q`-ary Hamming code is perfect of radius `1`, for every `r : ℕ`. -/
@[simp]
theorem isPerfect_hammingCode (F : Type*) [Field F] [Finite F] [DecidableEq F] (r : ℕ) :
    Set.IsPerfect (hammingCode F r : Set (HammingPoint F r → F)) 1 := by
  have hvol : (Nat.card F).hammingBallVolume (Fintype.card (HammingPoint F r)) 1 =
      Nat.card F ^ r := by
    rw [Nat.hammingBallVolume_one, ← Nat.card_eq_fintype_card (α := HammingPoint F r),
      add_comm, mul_comm, HammingPoint.natCard_sub_one_mul_natCard_hammingPoint_add_one]
  have hdim := finrank_hammingCode_add (F := F) r
  have heq : Nat.card (hammingCode F r : Set (HammingPoint F r → F)) *
      (Nat.card F).hammingBallVolume (Fintype.card (HammingPoint F r)) 1 =
      Nat.card F ^ Fintype.card (HammingPoint F r) := by
    rw [SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F), hvol, ← pow_add, hdim,
      Nat.card_eq_fintype_card (α := HammingPoint F r)]
  refine (Set.natCard_mul_hammingBallVolume_eq_iff _ 1 fun x hx y hy hxy ↦ ?_).mp heq
  have hdiff : y - x ∈ hammingCode F r := (hammingCode F r).sub_mem hy hx
  have hwt := three_le_hammingNorm_of_mem_hammingCode hdiff (sub_ne_zero.mpr hxy.symm)
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  omega

end Code

/-! ### Checks -/

section Checks

/-- The binary Hamming code with `r = 3` has parameters `[7, 4, 3]` and `16 · 8 = 128`. -/
example :
    Nat.card (HammingPoint (ZMod 2) 3) = 7 ∧
      Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 ∧
      Set.hammingMinDist (hammingCode (ZMod 2) 3 : Set (HammingPoint (ZMod 2) 3 → ZMod 2)) = 3 ∧
      Nat.card (hammingCode (ZMod 2) 3) *
          (Nat.card (ZMod 2)).hammingBallVolume (Fintype.card (HammingPoint (ZMod 2) 3)) 1 = 128 ∧
      Set.IsPerfect (hammingCode (ZMod 2) 3 : Set (HammingPoint (ZMod 2) 3 → ZMod 2)) 1 := by
  have hcard : Nat.card (HammingPoint (ZMod 2) 3) = 7 := by
    rw [HammingPoint.natCard_hammingPoint, Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 := by
    have h := finrank_hammingCode_add (F := ZMod 2) 3
    omega
  have hvol : (Nat.card (ZMod 2)).hammingBallVolume (Fintype.card (HammingPoint (ZMod 2) 3)) 1 =
      8 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_def]
    decide
  have hcode : Nat.card (hammingCode (ZMod 2) 3) = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdim, Nat.card_zmod]
    decide
  exact ⟨hcard, hdim, hammingMinDist_hammingCode (F := ZMod 2) (by decide), by rw [hcode, hvol],
    isPerfect_hammingCode (ZMod 2) 3⟩

/-- The ternary Hamming code with `r = 2` has parameters `[4, 2, 3]` (matching `TauCeti.tetracode`)
and `9 · 9 = 81`. -/
example :
    Nat.card (HammingPoint (ZMod 3) 2) = 4 ∧
      Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 ∧
      Set.hammingMinDist (hammingCode (ZMod 3) 2 : Set (HammingPoint (ZMod 3) 2 → ZMod 3)) = 3 ∧
      Set.hammingMinDist (tetracode : Set (Fin 4 → ZMod 3)) = 3 ∧
      Nat.card (hammingCode (ZMod 3) 2) *
          (Nat.card (ZMod 3)).hammingBallVolume (Fintype.card (HammingPoint (ZMod 3) 2)) 1 = 81 ∧
      Set.IsPerfect (hammingCode (ZMod 3) 2 : Set (HammingPoint (ZMod 3) 2 → ZMod 3)) 1 := by
  have hcard : Nat.card (HammingPoint (ZMod 3) 2) = 4 := by
    rw [HammingPoint.natCard_hammingPoint, Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 := by
    have h := finrank_hammingCode_add (F := ZMod 3) 2
    omega
  have hvol : (Nat.card (ZMod 3)).hammingBallVolume (Fintype.card (HammingPoint (ZMod 3) 2)) 1 =
      9 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_def]
    decide
  have hcode : Nat.card (hammingCode (ZMod 3) 2) = 9 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), hdim, Nat.card_zmod]
    decide
  exact ⟨hcard, hdim, hammingMinDist_hammingCode (F := ZMod 3) (by decide),
    hammingMinDist_tetracode, by rw [hcode, hvol], isPerfect_hammingCode (ZMod 3) 2⟩

/-- Taking all nonzero vectors of `Fin 2 → ZMod 3` as columns drops the minimum distance to `2`:
the two proportional columns `v` and `2 v` support a word of weight `2`. -/
example :
    let cols : Fin 8 → (Fin 2 → ZMod 3) :=
      ![![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1], ![2, 2], ![1, 2], ![2, 1]]
    let H : Matrix (Fin 2) (Fin 8) (ZMod 3) := Matrix.of fun i j ↦ cols j i
    Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) = 2 := by
  intro cols H
  have hcol0 : ∀ j : Fin 8, cols j ≠ 0 := by decide
  let x : Fin 8 → ZMod 3 := Pi.single 0 1 + Pi.single 1 1
  have hxmem : x ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    decide
  have hxnorm : hammingNorm x = 2 := by decide
  have hx0 : x ≠ 0 := by decide
  have hle : Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm H.checkedBy.zero_mem hxmem hx0).trans_eq hxnorm
  have hbot : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦ hx0 (AddSubgroup.mem_bot.mp (h ▸ hxmem))
  have hge : 2 ≤ Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun y hy hy0 ↦ ?_
    rw [Submodule.mem_toAddSubgroup, Matrix.mem_checkedBy_iff] at hy
    set s := Finset.univ.filter fun v ↦ y v ≠ 0
    by_contra! hlt
    have hpos : 0 < s.card := by simpa only [s, hammingNorm] using hammingNorm_pos_iff.mpr hy0
    have hs1 : s.card ≤ 1 := by simpa only [s, hammingNorm, Nat.lt_succ_iff] using hlt
    have hs : s.card = 1 := by omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs
    have hvs : v ∈ s := by rw [hv]; exact Finset.mem_singleton_self v
    have hyv : y v ≠ 0 := (Finset.mem_filter.mp hvs).2
    apply hcol0 v
    ext i
    have hi := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun w _ hw ↦ by
      have hzw : y w = 0 := by simpa [s] using hw
      simp [hzw]), hv, Finset.sum_singleton, mul_eq_zero] at hi
    exact hi.resolve_right hyv
  omega

/-- For `r = 1`, there is one Hamming point, the code is zero (with minimum distance `0`),
and it is perfect of radius `1`. -/
example (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    Nat.card (HammingPoint F 1) = 1 ∧
      Module.finrank F (hammingCode F 1) = 0 ∧
      Set.hammingMinDist (hammingCode F 1 : Set (HammingPoint F 1 → F)) = 0 ∧
      Set.IsPerfect (hammingCode F 1 : Set (HammingPoint F 1 → F)) 1 := by
  have hcard : Nat.card (HammingPoint F 1) = 1 := by
    rw [HammingPoint.natCard_hammingPoint]
    simp
  have hdim : Module.finrank F (hammingCode F 1) = 0 := by
    have h := finrank_hammingCode_add (F := F) 1
    omega
  have hbot : hammingCode F 1 = ⊥ := Submodule.finrank_eq_zero.mp hdim
  exact ⟨hcard, hdim, by rw [hbot]; simp, isPerfect_hammingCode F 1⟩

/-- For `r = 0`, there are no Hamming points and the code is perfect of radius `1`. -/
example (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    IsEmpty (HammingPoint F 0) ∧
      Set.IsPerfect (hammingCode F 0 : Set (HammingPoint F 0 → F)) 1 :=
  ⟨⟨fun p ↦ Fin.elim0 p.pivot⟩, isPerfect_hammingCode F 0⟩

end Checks

end TauCeti
