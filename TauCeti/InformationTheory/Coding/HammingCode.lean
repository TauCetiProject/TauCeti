/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.SpherePacking
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Hamming codes

Over a finite field `F` with `q` elements and for any redundancy `r : ℕ`, a *normalized projective
point representative* (`TauCeti.ProjectivePointRep F r`) of dimension `r` is a vector in `F^r`
whose first nonzero coordinate equals `1`. These representatives are in canonical bijection with
the projective space `ℙ F (Fin r → F)` (`TauCeti.ProjectivePointRep.equivProjectivization`),
giving `n = 1 + q + ⋯ + q^(r - 1)` coordinates.

The `q`-ary *Hamming code* `TauCeti.hammingCode F r` is the linear code with coordinate type
`TauCeti.ProjectivePointRep F r` checked by the `r × n` matrix whose columns are these
representatives, so a word `x` belongs to `hammingCode F r` if and only if
`∑ p, x p • (p : Fin r → F) = 0`. Because these columns represent distinct lines through the
origin, no nonzero codeword has weight `1` or `2`, and for `r ≥ 2` the code has minimum
distance `3` and dimension `n - r`. Together with the sphere-packing bound
(`TauCeti.natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist`), this shows that every
Hamming code is perfect of radius `1`.

## Main definitions

* `TauCeti.ProjectivePointRep F r`: vectors in `Fin r → F` whose first nonzero entry is `1`.
* `TauCeti.ProjectivePointRep.equivProjectivization`: bijection between
  `ProjectivePointRep F r` and `ℙ F (Fin r → F)`.
* `TauCeti.hammingParityCheckMatrix F r`: the `r × n` matrix whose columns are the normalized
  projective point representatives.
* `TauCeti.hammingCode F r`: the `q`-ary Hamming code of redundancy `r`.

## Main results

* `TauCeti.ProjectivePointRep.natCard_projectivePointRep`: there are
  `∑ i ∈ Finset.range r, Nat.card F ^ i` normalized projective point representatives.
* `TauCeti.rank_hammingParityCheckMatrix`: the parity-check matrix has rank `r`.
* `TauCeti.finrank_hammingCode_add`: `Module.finrank F (hammingCode F r) + r = n`.
* `TauCeti.three_le_hammingNorm_of_mem_hammingCode`: every nonzero codeword of `hammingCode F r` has
  weight at least `3`.
* `TauCeti.hammingMinDist_hammingCode`: for `2 ≤ r`, the minimum distance is `3`.
* `TauCeti.isPerfect_hammingCode`: every Hamming code is perfect of radius `1`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 2.4.1,
  Proposition 2.4.2, and Exercise 2.21.
-/

public section

namespace TauCeti

/-- A vector in `Fin r → F` whose first nonzero coordinate is `1`; over a division ring
these are canonical representatives of the one-dimensional subspaces
(`ProjectivePointRep.equivProjectivization`). -/
structure ProjectivePointRep (F : Type*) [Zero F] [One F] (r : ℕ) where
  /-- The underlying coordinate vector in `Fin r → F`. -/
  toFun : Fin r → F
  /-- Some coordinate equals `1` and every earlier coordinate vanishes. -/
  exists_first_one : ∃ i : Fin r, toFun i = 1 ∧ ∀ j : Fin r, j < i → toFun j = 0

namespace ProjectivePointRep

section Basic

variable {F : Type*} [Zero F] [One F] {r : ℕ}

instance : FunLike (ProjectivePointRep F r) (Fin r) F where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

/-- The `toFun` field of a `ProjectivePointRep` agrees with its function coercion. -/
@[simp]
theorem toFun_eq_coe (p : ProjectivePointRep F r) : p.toFun = ⇑p := (rfl)

/-- Extensionality for `ProjectivePointRep`: equality holds iff all coordinates agree. -/
@[ext]
theorem ext {p q : ProjectivePointRep F r} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

/-- Coercing a constructed `ProjectivePointRep` to `Fin r → F` recovers its underlying vector. -/
@[simp]
theorem coe_mk (v : Fin r → F) (hv : ∃ i : Fin r, v i = 1 ∧ ∀ j : Fin r, j < i → v j = 0)
    (i : Fin r) : (mk v hv : Fin r → F) i = v i := (rfl)

/-- Coercion of a `ProjectivePointRep` to `Fin r → F` is injective. -/
theorem coe_injective :
    Function.Injective (fun p : ProjectivePointRep F r ↦ (p : Fin r → F)) :=
  DFunLike.coe_injective

/-- Every `ProjectivePointRep` is a nonzero vector when `1 ≠ 0` in `F`. -/
theorem ne_zero [NeZero (1 : F)] (p : ProjectivePointRep F r) : (p : Fin r → F) ≠ 0 := by
  intro h
  obtain ⟨i, hi, -⟩ := p.exists_first_one
  have hc := congrFun h i
  rw [toFun_eq_coe] at hi
  rw [Pi.zero_apply, hi] at hc
  exact one_ne_zero hc

/-- The `i`-th standard basis vector as a `ProjectivePointRep`. -/
noncomputable def single (F : Type*) [Zero F] [One F] {r : ℕ}
    (i : Fin r) : ProjectivePointRep F r where
  toFun := Pi.single i (1 : F)
  exists_first_one := ⟨i, by simp, fun j hj ↦ Pi.single_eq_of_ne (Fin.ne_of_lt hj) _⟩

/-- The `i`-th standard basis `ProjectivePointRep` coerces to `Pi.single i 1`. -/
@[simp]
theorem coe_single (i : Fin r) :
    (single F i : Fin r → F) = Pi.single i (1 : F) := (rfl)

instance [Finite F] (r : ℕ) : Finite (ProjectivePointRep F r) :=
  Finite.of_injective _ coe_injective

noncomputable instance [Finite F] (r : ℕ) : Fintype (ProjectivePointRep F r) :=
  Fintype.ofFinite (ProjectivePointRep F r)

end Basic

section Projectivization

open scoped LinearAlgebra.Projectivization

private noncomputable def firstNonzero {F : Type*} [Zero F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) : Fin r := by
  classical
  exact (Finset.univ.filter fun i ↦ v.val i ≠ 0).min' <| by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp v.property
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma apply_firstNonzero_ne_zero {F : Type*} [Zero F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) : v.val (firstNonzero v) ≠ 0 := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i ↦ v.val i ≠ 0) _)).2

private lemma apply_eq_zero_of_lt_firstNonzero {F : Type*} [Zero F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) {j : Fin r} (hj : j < firstNonzero v) : v.val j = 0 := by
  classical
  by_contra hne
  exact not_lt_of_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hj

private lemma firstNonzero_eq {F : Type*} [Zero F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) {i : Fin r} (hi : v.val i ≠ 0)
    (hfirst : ∀ j < i, v.val j = 0) : firstNonzero v = i := by
  classical
  refine le_antisymm
    (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) ?_
  by_contra! hlt
  exact apply_firstNonzero_ne_zero v (hfirst _ hlt)

private noncomputable def normalizeVec {F : Type*} [DivisionRing F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) : ProjectivePointRep F r where
  toFun := (v.val (firstNonzero v))⁻¹ • v.val
  exists_first_one := ⟨firstNonzero v,
    by simp [inv_mul_cancel₀ (apply_firstNonzero_ne_zero v)],
    fun j hj ↦ by simp [apply_eq_zero_of_lt_firstNonzero v hj]⟩

private lemma coe_normalizeVec {F : Type*} [DivisionRing F] {r : ℕ}
    (v : {w : Fin r → F // w ≠ 0}) {i : Fin r} (hi : v.val i ≠ 0)
    (hfirst : ∀ j < i, v.val j = 0) :
    (normalizeVec v : Fin r → F) = (v.val i)⁻¹ • v.val := by
  rw [← toFun_eq_coe]
  dsimp only [normalizeVec]
  rw [firstNonzero_eq v hi hfirst]

private lemma normalizeVec_smul {F : Type*} [DivisionRing F] {r : ℕ}
    (a b : {w : Fin r → F // w ≠ 0}) (t : F) (ht : a.val = t • b.val) :
    normalizeVec a = normalizeVec b := by
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact a.property ht
  have ha_ne : a.val (firstNonzero b) ≠ 0 := by
    rw [congrFun ht (firstNonzero b), Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht0 (apply_firstNonzero_ne_zero b)
  have ha_first : ∀ j < firstNonzero b, a.val j = 0 := fun j hj ↦ by
    rw [congrFun ht j, Pi.smul_apply, smul_eq_mul,
      apply_eq_zero_of_lt_firstNonzero b hj, mul_zero]
  ext j
  rw [coe_normalizeVec a ha_ne ha_first,
    coe_normalizeVec b (apply_firstNonzero_ne_zero b)
      (fun k hk ↦ apply_eq_zero_of_lt_firstNonzero b hk),
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have ha_eval : a.val (firstNonzero b) = t * b.val (firstNonzero b) :=
    congrFun ht (firstNonzero b)
  have haj : a.val j = t * b.val j := congrFun ht j
  rw [ha_eval, haj, mul_inv_rev, mul_assoc, ← mul_assoc t⁻¹ t, inv_mul_cancel₀ ht0, one_mul]

/-- The canonical bijection between `ProjectivePointRep F r` and the projective space
`ℙ F (Fin r → F)`. -/
noncomputable def equivProjectivization (F : Type*) [DivisionRing F] (r : ℕ) :
    ProjectivePointRep F r ≃ ℙ F (Fin r → F) where
  toFun p := Projectivization.mk F (p : Fin r → F) p.ne_zero
  invFun := Projectivization.lift normalizeVec normalizeVec_smul
  left_inv p := by
    dsimp only [Projectivization.lift_mk]
    obtain ⟨i, hi1, hi0⟩ := p.exists_first_one
    rw [toFun_eq_coe] at hi1 hi0
    ext j
    rw [coe_normalizeVec ⟨(p : Fin r → F), p.ne_zero⟩ (by simp [hi1]) hi0,
      Pi.smul_apply, smul_eq_mul]
    dsimp only
    rw [hi1, inv_one, one_mul]
  right_inv q := by
    induction q using Projectivization.ind with | h v hv =>
    dsimp only [Projectivization.lift_mk]
    refine (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨(v (firstNonzero ⟨v, hv⟩))⁻¹, ?_⟩
    exact (coe_normalizeVec ⟨v, hv⟩ (apply_firstNonzero_ne_zero ⟨v, hv⟩)
      (fun j hj ↦ apply_eq_zero_of_lt_firstNonzero ⟨v, hv⟩ hj)).symm

/-- `equivProjectivization` sends a normalized representative `p` to its line in
`ℙ F (Fin r → F)`. -/
@[simp]
theorem equivProjectivization_apply {F : Type*} [DivisionRing F] {r : ℕ}
    (p : ProjectivePointRep F r) :
    equivProjectivization F r p = Projectivization.mk F (p : Fin r → F) p.ne_zero := (rfl)

/-- Evaluating the inverse of `equivProjectivization` on the line spanned by `v`: if `i` is the
first nonzero coordinate of `v`, then `(equivProjectivization F r).symm (mk F v hv)` coerces to
`(v i)⁻¹ • v`. -/
theorem equivProjectivization_symm_mk {F : Type*} [DivisionRing F] {r : ℕ}
    (v : Fin r → F) (hv : v ≠ 0) {i : Fin r} (hi : v i ≠ 0) (hfirst : ∀ j < i, v j = 0) :
    ((equivProjectivization F r).symm (Projectivization.mk F v hv) : Fin r → F) =
      (v i)⁻¹ • v := by
  dsimp only [equivProjectivization, Projectivization.lift_mk]
  exact coe_normalizeVec ⟨v, hv⟩ hi hfirst

/-- There are `1 + q + ⋯ + q^(r - 1)` normalized projective point representatives of dimension `r`
over a finite field of size `q`. -/
theorem natCard_projectivePointRep (F : Type*) [Field F] [Finite F] (r : ℕ) :
    Nat.card (ProjectivePointRep F r) = ∑ i ∈ Finset.range r, Nat.card F ^ i := by
  rw [Nat.card_congr (equivProjectivization F r),
    Projectivization.card_of_finrank F (Fin r → F) (n := r)
      (by simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])]

/-- The identity `(q - 1) · n + 1 = q^r` for the number `n` of normalized projective point
representatives of dimension `r`. -/
theorem natCard_sub_one_mul_natCard_projectivePointRep_add_one (F : Type*) [DivisionRing F]
    [Finite F] (r : ℕ) :
    (Nat.card F - 1) * Nat.card (ProjectivePointRep F r) + 1 = Nat.card F ^ r := by
  rw [Nat.card_congr (equivProjectivization F r), mul_comm, ← Projectivization.card' F (Fin r → F),
    Nat.card_fun, Nat.card_fin]

end Projectivization

end ProjectivePointRep

section Code

/-- The parity-check matrix of the `q`-ary Hamming code of redundancy `r`: its columns are all
`ProjectivePointRep F r` vectors. -/
def hammingParityCheckMatrix (F : Type*) [Zero F] [One F] (r : ℕ) :
    Matrix (Fin r) (ProjectivePointRep F r) F :=
  Matrix.of fun i p ↦ p i

/-- The `(i, p)` entry of `hammingParityCheckMatrix F r` is the `i`-th coordinate of `p`. -/
@[simp]
theorem hammingParityCheckMatrix_apply (F : Type*) [Zero F] [One F] {r : ℕ}
    (i : Fin r) (p : ProjectivePointRep F r) :
    hammingParityCheckMatrix F r i p = p i := (rfl)

variable (F : Type*) [Field F]

/-- The `q`-ary Hamming code of redundancy `r`, defined as the code checked by the matrix whose
columns are the normalized projective point representatives of dimension `r`. -/
noncomputable def hammingCode [Finite F] (r : ℕ) : LinearCode F (ProjectivePointRep F r) :=
  (hammingParityCheckMatrix F r).checkedBy

variable {F}

/-- The Hamming code is the code checked by `hammingParityCheckMatrix F r`. -/
theorem hammingCode_def [Finite F] (r : ℕ) :
    hammingCode F r = (hammingParityCheckMatrix F r).checkedBy := (rfl)

/-- A word belongs to `hammingCode F r` if and only if the weighted sum of the normalized
projective point representatives vanishes: `∑ p, x p • p = 0`. -/
@[simp]
theorem mem_hammingCode_iff [Finite F] {r : ℕ} {x : ProjectivePointRep F r → F} :
    x ∈ hammingCode F r ↔ ∑ p : ProjectivePointRep F r, x p • (p : Fin r → F) = 0 := by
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
      refine Submodule.smul_mem _ (v i)
        (Submodule.subset_span ⟨ProjectivePointRep.single F i, ?_⟩)
      ext j
      simp
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The dimension of the Hamming code plus `r` equals its length. -/
theorem finrank_hammingCode_add [Finite F] (r : ℕ) :
    Module.finrank F (hammingCode F r) + r = Nat.card (ProjectivePointRep F r) := by
  rw [hammingCode_def, Matrix.finrank_checkedBy, rank_hammingParityCheckMatrix,
    Nat.card_eq_fintype_card]
  have hinj : Function.Injective (ProjectivePointRep.single F (r := r)) := fun i j h ↦ by
    have hc := congrFun (congrArg (fun p : ProjectivePointRep F r ↦ (p : Fin r → F)) h) i
    by_contra hne
    simp only [ProjectivePointRep.coe_single, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hc
    exact one_ne_zero hc
  have hle : r ≤ Fintype.card (ProjectivePointRep F r) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

/-- Every nonzero word of a Hamming code has weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_hammingCode [Finite F] [DecidableEq F] {r : ℕ}
    {x : ProjectivePointRep F r → F} (hx : x ∈ hammingCode F r) (hx0 : x ≠ 0) :
    3 ≤ hammingNorm x := by
  classical
  rw [mem_hammingCode_iff] at hx
  set s : Finset (ProjectivePointRep F r) := Finset.univ.filter fun p ↦ x p ≠ 0
  have hsum : ∑ p ∈ s, x p • (p : Fin r → F) = 0 := by
    rw [← hx]
    refine Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ ?_
    have hxp : x p = 0 := by simpa [s] using hp
    simp [hxp]
  by_contra! hlt
  have hpos : 1 ≤ s.card := by
    simpa only [s, hammingNorm, Nat.succ_le_iff] using hammingNorm_pos_iff.mpr hx0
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
    have hsmul : (-(x p)⁻¹ * x q) • (q : Fin r → F) = (p : Fin r → F) := by
      have h := congrArg ((x p)⁻¹ • ·) hsum
      simpa only [smul_smul, inv_mul_cancel₀ hxp, one_smul, mul_neg, neg_mul] using h.symm
    have hmk : Projectivization.mk F (p : Fin r → F) p.ne_zero =
        Projectivization.mk F (q : Fin r → F) q.ne_zero :=
      (Projectivization.mk_eq_mk_iff' F (p : Fin r → F) (q : Fin r → F) p.ne_zero q.ne_zero).mpr
        ⟨-(x p)⁻¹ * x q, hsmul⟩
    exact hpq ((ProjectivePointRep.equivProjectivization F r).injective hmk)

private lemma exists_mem_hammingCode_hammingNorm_eq_three [Finite F] [DecidableEq F] {r : ℕ}
    (hr : 2 ≤ r) : ∃ x ∈ hammingCode F r, hammingNorm x = 3 := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  let p₀ := ProjectivePointRep.single F i₀
  let p₁ := ProjectivePointRep.single F i₁
  let p₀₁ : ProjectivePointRep F r :=
    { toFun := Pi.single i₀ (1 : F) + Pi.single i₁ (1 : F)
      exists_first_one := ⟨i₀, by
        simp [Pi.single_eq_of_ne hi01.ne], fun j hj ↦ by
        simp [Fin.ne_of_lt hj, Fin.ne_of_lt (lt_trans hj hi01)]⟩ }
  let x : ProjectivePointRep F r → F := Pi.single p₀ 1 + Pi.single p₁ 1 - Pi.single p₀₁ 1
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := DFunLike.congr_fun h i₀; simp [p₀, p₁, hi01.ne] at this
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
    Set.hammingMinDist (hammingCode F r : Set (ProjectivePointRep F r → F)) = 3 := by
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
    Set.IsPerfect (hammingCode F r : Set (ProjectivePointRep F r → F)) 1 := by
  have hvol : (Nat.card F).hammingBallVolume (Fintype.card (ProjectivePointRep F r)) 1 =
      Nat.card F ^ r := by
    rw [Nat.hammingBallVolume_one, ← Nat.card_eq_fintype_card, add_comm, mul_comm,
      ProjectivePointRep.natCard_sub_one_mul_natCard_projectivePointRep_add_one]
  have hdim := finrank_hammingCode_add (F := F) r
  have hcard : Nat.card (hammingCode F r) *
      (Nat.card F).hammingBallVolume (Fintype.card (ProjectivePointRep F r)) 1 =
      Nat.card F ^ Fintype.card (ProjectivePointRep F r) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hvol, ← pow_add, hdim,
      Nat.card_eq_fintype_card (α := ProjectivePointRep F r)]
  by_cases hr : 2 ≤ r
  · rw [← natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist
      (by rw [hammingMinDist_hammingCode hr]; omega)]
    exact hcard
  · have hr2 : r = 0 ∨ r = 1 := by omega
    have hlen : Nat.card (ProjectivePointRep F r) = r := by
      rw [ProjectivePointRep.natCard_projectivePointRep]
      rcases hr2 with rfl | rfl <;> simp
    have hbot : hammingCode F r = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [← Set.natCard_mul_hammingBallVolume_eq_iff _ 1 (fun x hx y hy hxy ↦ by
      rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hx hy
      exact absurd (hx.trans hy.symm) hxy)]
    exact hcard

end Code

/-! ### Checks -/

section Checks

/-- The binary Hamming code with `r = 3` has parameters `[7, 4, 3]` and `16 · 8 = 128`. -/
example :
    Nat.card (ProjectivePointRep (ZMod 2) 3) = 7 ∧
      Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 ∧
      Set.hammingMinDist
        (hammingCode (ZMod 2) 3 : Set (ProjectivePointRep (ZMod 2) 3 → ZMod 2)) = 3 ∧
      Nat.card (hammingCode (ZMod 2) 3) *
          (Nat.card (ZMod 2)).hammingBallVolume
            (Fintype.card (ProjectivePointRep (ZMod 2) 3)) 1 = 128 ∧
      Set.IsPerfect
        (hammingCode (ZMod 2) 3 : Set (ProjectivePointRep (ZMod 2) 3 → ZMod 2)) 1 := by
  have hcard : Nat.card (ProjectivePointRep (ZMod 2) 3) = 7 := by
    rw [ProjectivePointRep.natCard_projectivePointRep, Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 := by
    have h := finrank_hammingCode_add (F := ZMod 2) 3
    omega
  have hvol : (Nat.card (ZMod 2)).hammingBallVolume
      (Fintype.card (ProjectivePointRep (ZMod 2) 3)) 1 = 8 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_one]
  have hcode : Nat.card (hammingCode (ZMod 2) 3) = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdim, Nat.card_zmod]
    decide
  exact ⟨hcard, hdim, hammingMinDist_hammingCode (F := ZMod 2) (by decide), by rw [hcode, hvol],
    isPerfect_hammingCode (ZMod 2) 3⟩

/-- The ternary Hamming code with `r = 2` has parameters `[4, 2, 3]` (matching `TauCeti.tetracode`)
and `9 · 9 = 81`. -/
example :
    Nat.card (ProjectivePointRep (ZMod 3) 2) = 4 ∧
      Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 ∧
      Set.hammingMinDist
        (hammingCode (ZMod 3) 2 : Set (ProjectivePointRep (ZMod 3) 2 → ZMod 3)) = 3 ∧
      Set.hammingMinDist (tetracode : Set (Fin 4 → ZMod 3)) = 3 ∧
      Nat.card (hammingCode (ZMod 3) 2) *
          (Nat.card (ZMod 3)).hammingBallVolume
            (Fintype.card (ProjectivePointRep (ZMod 3) 2)) 1 = 81 ∧
      Set.IsPerfect
        (hammingCode (ZMod 3) 2 : Set (ProjectivePointRep (ZMod 3) 2 → ZMod 3)) 1 := by
  have hcard : Nat.card (ProjectivePointRep (ZMod 3) 2) = 4 := by
    rw [ProjectivePointRep.natCard_projectivePointRep, Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 := by
    have h := finrank_hammingCode_add (F := ZMod 3) 2
    omega
  have hvol : (Nat.card (ZMod 3)).hammingBallVolume
      (Fintype.card (ProjectivePointRep (ZMod 3) 2)) 1 = 9 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_one]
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
    have hpos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
    have hs : s.card = 1 := by
      simp only [s, hammingNorm] at hpos hlt ⊢
      omega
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

/-- For `r = 1`, there is one normalized projective point representative, the code is zero (with
minimum distance `0`), and it is perfect of radius `1`. -/
example (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    Nat.card (ProjectivePointRep F 1) = 1 ∧
      Module.finrank F (hammingCode F 1) = 0 ∧
      Set.hammingMinDist (hammingCode F 1 : Set (ProjectivePointRep F 1 → F)) = 0 ∧
      Set.IsPerfect (hammingCode F 1 : Set (ProjectivePointRep F 1 → F)) 1 := by
  have hcard : Nat.card (ProjectivePointRep F 1) = 1 := by
    rw [ProjectivePointRep.natCard_projectivePointRep]
    simp
  have hdim : Module.finrank F (hammingCode F 1) = 0 := by
    have h := finrank_hammingCode_add (F := F) 1
    omega
  have hbot : hammingCode F 1 = ⊥ := Submodule.finrank_eq_zero.mp hdim
  exact ⟨hcard, hdim, by rw [hbot]; simp, isPerfect_hammingCode F 1⟩

/-- For `r = 0`, there are no normalized projective point representatives and the code is perfect
of radius `1`. -/
example (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    IsEmpty (ProjectivePointRep F 0) ∧
      Set.IsPerfect (hammingCode F 0 : Set (ProjectivePointRep F 0 → F)) 1 :=
  ⟨⟨fun p ↦ Fin.elim0 (Classical.choose p.exists_first_one)⟩, isPerfect_hammingCode F 0⟩

end Checks

end TauCeti
