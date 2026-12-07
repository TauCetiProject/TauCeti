/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Regular two-graphs and the Seidel matrix

The square of the Seidel matrix `S` of a graph `G` on `n` vertices counts odd triples. Its
diagonal entries are `n - 1`. For distinct vertices `u` and `v`, a third vertex `w` contributes
the product `S u w * S w v`, which is `S u v` or `-S u v` according as `{u, v, w}` spans an even or
an odd number of edges. Hence `(S * S) u v = (n - 2 - 2 a(u, v)) * S u v`, where `a(u, v)` is the
number of odd triples containing `u` and `v`.

Consequently the two-graph of odd triples of `G` is regular of degree `a`, every pair of distinct
vertices lying in exactly `a` odd triples, exactly when `S * S = (n - 1) I + (n - 2 - 2a) S`. The
two-graph is regular of some degree exactly when the real Seidel matrix is annihilated by a
quadratic `(S - ρ₁ I) (S - ρ₂ I)`, that is, when it has at most two distinct eigenvalues. For
`n ≥ 2` the two numbers `ρ₁` and `ρ₂` are then exactly the eigenvalues of `S`, with
`ρ₁ + ρ₂ = n - 2 - 2a` and `ρ₁ ρ₂ = 1 - n`.

## Main results

* `SimpleGraph.seidelMatrix_mul_self_apply_self`, `SimpleGraph.seidelMatrix_mul_self_apply_of_ne`:
  the entries of `S * S` in terms of `n` and the numbers of odd triples through pairs.
* `SimpleGraph.isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq`: the two-graph of `G`
  is regular of degree `a` exactly when `S * S = (n - 1) I + (n - 2 - 2a) S`.
* `SimpleGraph.add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`,
  `SimpleGraph.mul_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`: if
  `(S - ρ₁ I) (S - ρ₂ I) = 0`, then `ρ₁ + ρ₂ = n - 2 - 2 a(u, v)` for all distinct `u`, `v`, and
  `ρ₁ ρ₂ = 1 - n` when there is a vertex.
* `SimpleGraph.hasEigenvalue_toLin'_seidelMatrix_iff`: for `n ≥ 2`, the eigenvalues of a Seidel
  matrix annihilated by `(S - ρ₁ I) (S - ρ₂ I)` are exactly `ρ₁` and `ρ₂`.
* `SimpleGraph.exists_isRegularTwoGraph_oddTripleSet_iff`: the two-graph of `G` is regular of some
  degree exactly when `(S - ρ₁ I) (S - ρ₂ I) = 0` for some real numbers `ρ₁`, `ρ₂`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.2, Theorem 10.3.1 (i)
  and (ii), and the remark after Proposition 10.1.1.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Type*) (G : SimpleGraph V)
  [DecidableRel G.Adj]

section Ring

variable [Ring R]

/-- The diagonal entries of the square of the Seidel matrix of a graph on `n` vertices are
`n - 1`. -/
@[simp]
theorem seidelMatrix_mul_self_apply_self (v : V) :
    (G.seidelMatrix R * G.seidelMatrix R) v v = Fintype.card V - 1 := by
  have h (w : V) : G.seidelMatrix R v w * G.seidelMatrix R w v = if w ≠ v then 1 else 0 := by
    by_cases hwv : w = v
    · simp [hwv]
    · rw [← G.isSymm_seidelMatrix R |>.apply w v]
      simp [hwv, G.seidelMatrix_apply_mul_self_of_ne R (Ne.symm hwv)]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun w _ ↦ h w, Finset.sum_boole, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one]

omit [Fintype V] in
/-- For a third vertex `w`, the product `S u w * S w v` is `S u v` or `-S u v` according as
`{u, v, w}` spans an even or an odd number of edges, and it is `0` when `w` is `u` or `v`. -/
private theorem seidelMatrix_apply_mul_seidelMatrix_apply {u v : V} (huv : u ≠ v) (w : V) :
    G.seidelMatrix R u w * G.seidelMatrix R w v =
      ((if w ≠ u ∧ w ≠ v then 1 else 0) -
        2 * if Xor (G.Adj u v) (Xor (G.Adj u w) (G.Adj v w)) then 1 else 0) *
        G.seidelMatrix R u v := by
  by_cases hwu : w = u
  · subst hwu
    simp [xor_def, G.adj_comm]
  by_cases hwv : w = v
  · subst hwv
    simp [xor_def]
  have hwu' : u ≠ w := Ne.symm hwu
  by_cases h₁ : G.Adj u v <;> by_cases h₂ : G.Adj u w <;> by_cases h₃ : G.Adj v w <;>
    simp [huv, hwu, hwv, hwu', h₁, h₂, h₃, G.adj_comm w v, xor_def] <;>
    norm_num

/-- For distinct vertices `u` and `v` of a graph on `n` vertices, the entry of the square of the
Seidel matrix at `(u, v)` is `(n - 2 - 2 a) S u v`, where `a` is the number of odd triples
containing `u` and `v`. -/
theorem seidelMatrix_mul_self_apply_of_ne {u v : V} (huv : u ≠ v) :
    (G.seidelMatrix R * G.seidelMatrix R) u v =
      ((Fintype.card V : R) - 2 - 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard) *
        G.seidelMatrix R u v := by
  have hcard : (Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v).card = Fintype.card V - 2 := by
    rw [← Finset.card_pair huv, ← Finset.card_compl]
    congr 1
    ext w
    simp
  have hn : 2 ≤ Fintype.card V := by
    simpa [Finset.card_pair huv] using Finset.card_le_univ ({u, v} : Finset V)
  rw [Matrix.mul_apply,
    Finset.sum_congr rfl fun w _ ↦ seidelMatrix_apply_mul_seidelMatrix_apply R G huv w,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole,
    hcard, G.ncard_sep_oddTripleSet_mem_and_mem huv, Nat.cast_sub hn]
  norm_num

variable {R G}

/-- If the two-graph of a graph on `n` vertices is regular of degree `a`, then its Seidel matrix
satisfies `S * S = (n - 1) I + (n - 2 - 2a) S`. -/
theorem seidelMatrix_mul_self_eq_of_isRegularTwoGraph {a : ℕ}
    (ha : TauCeti.IsRegularTwoGraph G.oddTripleSet a) :
    G.seidelMatrix R * G.seidelMatrix R =
      ((Fintype.card V : R) - 1) • 1 + ((Fintype.card V : R) - 2 - 2 * a) • G.seidelMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [seidelMatrix_mul_self_apply_self]
  · rw [seidelMatrix_mul_self_apply_of_ne R G huv, TauCeti.isRegularTwoGraph_iff.mp ha u v huv]
    simp [Matrix.one_apply_ne huv]

/-- The two-graph of odd triples of a graph on `n` vertices is regular of degree `a` exactly when
its Seidel matrix satisfies `S * S = (n - 1) I + (n - 2 - 2a) S`, over any ring of
characteristic zero. -/
theorem isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq [CharZero R] {a : ℕ} :
    TauCeti.IsRegularTwoGraph G.oddTripleSet a ↔
      G.seidelMatrix R * G.seidelMatrix R =
        ((Fintype.card V : R) - 1) • 1 + ((Fintype.card V : R) - 2 - 2 * a) • G.seidelMatrix R := by
  refine ⟨seidelMatrix_mul_self_eq_of_isRegularTwoGraph,
    fun h ↦ TauCeti.isRegularTwoGraph_iff.mpr fun u v huv ↦ ?_⟩
  have huv' := congr($h u v)
  rw [seidelMatrix_mul_self_apply_of_ne R G huv] at huv'
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
    mul_zero, zero_add] at huv'
  have h2 := congr($huv' * G.seidelMatrix R u v)
  simp only [mul_assoc, G.seidelMatrix_apply_mul_self_of_ne R huv, mul_one, sub_right_inj] at h2
  have h2' : 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard = 2 * a := by exact_mod_cast h2
  omega

end Ring

section CommRing

variable {R G} [CommRing R] {ρ₁ ρ₂ : R}

/-- Expansion of `(S - ρ₁ I) (S - ρ₂ I)` for the Seidel matrix `S`. -/
private theorem seidelMatrix_sub_smul_one_mul_sub_smul_one (ρ₁ ρ₂ : R) :
    (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) =
      G.seidelMatrix R * G.seidelMatrix R - (ρ₁ + ρ₂) • G.seidelMatrix R + (ρ₁ * ρ₂) • 1 := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    add_smul, mul_comm ρ₂ ρ₁]
  abel

/-- A Seidel matrix annihilated by `(S - ρ₁ I) (S - ρ₂ I)` satisfies
`S * S = (ρ₁ + ρ₂) S - ρ₁ ρ₂ I`. -/
private theorem seidelMatrix_mul_self_eq_of_sub_smul_one_mul_eq_zero
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) :
    G.seidelMatrix R * G.seidelMatrix R = (ρ₁ + ρ₂) • G.seidelMatrix R - (ρ₁ * ρ₂) • 1 := by
  rw [seidelMatrix_sub_smul_one_mul_sub_smul_one] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- If the Seidel matrix of a graph on `n` vertices is annihilated by `(S - ρ₁ I) (S - ρ₂ I)`, then
`ρ₁ + ρ₂ = n - 2 - 2 a` for any two distinct vertices `u` and `v`, where `a` is the number of odd
triples containing them. In particular the two-graph of odd triples is then regular. -/
theorem add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) {u v : V} (huv : u ≠ v) :
    ρ₁ + ρ₂ = (Fintype.card V : R) - 2 - 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard := by
  have huv' := congr($(seidelMatrix_mul_self_eq_of_sub_smul_one_mul_eq_zero h) u v)
  rw [seidelMatrix_mul_self_apply_of_ne R G huv] at huv'
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
    mul_zero, sub_zero] at huv'
  have h2 := congr($huv' * G.seidelMatrix R u v)
  simpa only [mul_assoc, G.seidelMatrix_apply_mul_self_of_ne R huv, mul_one] using h2.symm

/-- If the Seidel matrix of a graph on `n ≥ 1` vertices is annihilated by
`(S - ρ₁ I) (S - ρ₂ I)`, then `ρ₁ ρ₂ = 1 - n`. -/
theorem mul_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero [Nonempty V]
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) :
    ρ₁ * ρ₂ = 1 - Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := congr($(seidelMatrix_mul_self_eq_of_sub_smul_one_mul_eq_zero h) v v)
  simp only [seidelMatrix_mul_self_apply_self, Matrix.sub_apply, Matrix.smul_apply,
    seidelMatrix_apply_self, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hv
  linear_combination hv

/-- On at least two vertices, the eigenvalues of a Seidel matrix annihilated by
`(S - ρ₁ I) (S - ρ₂ I)` are exactly `ρ₁` and `ρ₂`: a Seidel matrix on two or more vertices is not a
multiple of the identity. -/
theorem hasEigenvalue_toLin'_seidelMatrix_iff [IsDomain R] (hn : 1 < Fintype.card V)
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) {θ : R} :
    Module.End.HasEigenvalue (toLin' (G.seidelMatrix R)) θ ↔ θ = ρ₁ ∨ θ = ρ₂ := by
  have hcomm : (G.seidelMatrix R - ρ₂ • 1) * (G.seidelMatrix R - ρ₁ • 1) =
      (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) := by
    rw [seidelMatrix_sub_smul_one_mul_sub_smul_one, seidelMatrix_sub_smul_one_mul_sub_smul_one,
      add_comm ρ₂, mul_comm ρ₂]
  -- If `ρ` is not an eigenvalue, then `S - ρ I` is injective, so `(S - ρ I) (S - ρ' I) = 0`
  -- forces `S = ρ' I`, which fails at an entry off the diagonal.
  have key {ρ ρ' : R} (h : (G.seidelMatrix R - ρ • 1) * (G.seidelMatrix R - ρ' • 1) = 0) :
      Module.End.HasEigenvalue (toLin' (G.seidelMatrix R)) ρ := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn
    by_contra hρ
    have hker (y : V → R) (hy : (G.seidelMatrix R - ρ • 1) *ᵥ y = 0) : y = 0 := by
      have hy' : y ∈ Module.End.eigenspace (toLin' (G.seidelMatrix R)) ρ := by
        rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply]
        rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hy
      rwa [not_not.mp (Module.End.hasEigenvalue_iff.not.mp hρ), Submodule.mem_bot] at hy'
    have hcol := hker ((G.seidelMatrix R - ρ' • 1) *ᵥ Pi.single v 1) (by
      rw [mulVec_mulVec, h, zero_mulVec])
    have huv' := congr_fun hcol u
    simp only [mulVec_single_one, col_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne huv, smul_zero, sub_zero, Pi.zero_apply] at huv'
    exact (G.isUnit_seidelMatrix_apply_of_ne R huv).ne_zero huv'
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hθ.exists_hasEigenvector
    have hSy : G.seidelMatrix R *ᵥ y = θ • y := by
      rw [← mulVecLin_apply, ← toLin'_apply']
      exact hy.apply_eq_smul
    have hsub (ρ : R) : (G.seidelMatrix R - ρ • 1) *ᵥ y = (θ - ρ) • y := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hSy, sub_smul]
    have hzero := congr($h *ᵥ y)
    rw [← mulVec_mulVec, hsub, mulVec_smul, hsub, zero_mulVec, smul_smul,
      smul_eq_zero_iff_left hy.2, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hzero
    exact hzero.symm
  · rintro (rfl | rfl)
    · exact key h
    · exact key (hcomm.trans h)

end CommRing

/-- The two-graph of odd triples of a graph is regular of some degree exactly when its real Seidel
matrix `S` satisfies `(S - ρ₁ I) (S - ρ₂ I) = 0` for some real numbers `ρ₁` and `ρ₂`, that is,
when `S` has at most two distinct eigenvalues. -/
theorem exists_isRegularTwoGraph_oddTripleSet_iff :
    (∃ a, TauCeti.IsRegularTwoGraph G.oddTripleSet a) ↔
      ∃ ρ₁ ρ₂ : ℝ, (G.seidelMatrix ℝ - ρ₁ • 1) * (G.seidelMatrix ℝ - ρ₂ • 1) = 0 := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨ρ₁, ρ₂, h⟩ ↦ ?_⟩
  · -- The roots of `t ^ 2 - (n - 2 - 2a) t - (n - 1)` are real since `n ≥ 1`.
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, 0, Subsingleton.elim _ _⟩
    set b : ℝ := Fintype.card V - 2 - 2 * a
    have hD : 0 ≤ b ^ 2 + 4 * ((Fintype.card V : ℝ) - 1) := by
      have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
      positivity
    set r := √(b ^ 2 + 4 * ((Fintype.card V : ℝ) - 1))
    have hr := Real.sq_sqrt hD
    refine ⟨(b + r) / 2, (b - r) / 2, ?_⟩
    rw [seidelMatrix_sub_smul_one_mul_sub_smul_one,
      seidelMatrix_mul_self_eq_of_isRegularTwoGraph ha,
      show (b + r) / 2 + (b - r) / 2 = b by ring,
      show (b + r) / 2 * ((b - r) / 2) = 1 - Fintype.card V by linear_combination -hr / 4]
    module
  · rcases le_or_gt (Fintype.card V) 1 with hn | hn
    · refine ⟨0, TauCeti.isRegularTwoGraph_iff.mpr fun u v huv ↦ ?_⟩
      exact absurd (Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩) hn.not_gt
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    refine ⟨{t ∈ G.oddTripleSet | x ∈ t ∧ y ∈ t}.ncard,
      TauCeti.isRegularTwoGraph_iff.mpr fun u v huv ↦ ?_⟩
    have h2 := (add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero h huv).symm.trans
      (add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero h hxy)
    rw [sub_right_inj] at h2
    exact_mod_cast mul_left_cancel₀ two_ne_zero h2

end SimpleGraph
