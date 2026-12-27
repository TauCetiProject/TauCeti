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
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Matrix.ToLin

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
quadratic `(S - ρ₁ I) (S - ρ₂ I)`. For `n ≥ 2` the two numbers `ρ₁` and `ρ₂` are then exactly
the eigenvalues of `S`, with `ρ₁ + ρ₂ = n - 2 - 2a` and `ρ₁ ρ₂ = 1 - n`. Since `1 - n < 0`, over
`ℝ` (or any ordered ring) they are distinct, so `S` has exactly two eigenvalues.

## Main results

* `SimpleGraph.seidelMatrix_mul_self_apply_self`, `SimpleGraph.seidelMatrix_mul_self_apply_of_ne`:
  the entries of `S * S` in terms of `n` and the numbers of odd triples through pairs.
* `SimpleGraph.seidelMatrix_mul_self_apply_eq_mul_iff`: for distinct `u` and `v`,
  `(S * S) u v = c * S u v` exactly when `c = n - 2 - 2 a(u, v)`.
* `SimpleGraph.isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq`: the two-graph of `G`
  is regular of degree `a` exactly when `S * S = (n - 1) I + (n - 2 - 2a) S`.
* `SimpleGraph.add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`,
  `SimpleGraph.mul_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero`: if
  `(S - ρ₁ I) (S - ρ₂ I) = 0`, then `ρ₁ + ρ₂ = n - 2 - 2 a(u, v)` for all distinct `u`, `v`, and
  `ρ₁ ρ₂ = 1 - n` when there is a vertex.
* `SimpleGraph.seidelMatrix_ne_smul_one`: for `n ≥ 2`, `S` is not a multiple of the identity.
* `SimpleGraph.hasEigenvalue_mulVecLin_seidelMatrix_iff`: for `n ≥ 2`, the eigenvalues of a Seidel
  matrix annihilated by `(S - ρ₁ I) (S - ρ₂ I)` are exactly `ρ₁` and `ρ₂`.
* `SimpleGraph.ne_of_seidelMatrix_sub_smul_one_mul_eq_zero`: over an ordered ring, for `n ≥ 2`,
  `ρ₁ ≠ ρ₂`, so these are two distinct eigenvalues.
* `SimpleGraph.finrank_eigenspace_seidelMatrix_add_finrank_eigenspace`,
  `SimpleGraph.finrank_eigenspace_seidelMatrix_mul_add_eq_zero`: over a field, when `ρ₁ ≠ ρ₂`,
  the eigenspace dimensions add up to `n` and their `ρ₁, ρ₂`-weighted sum is `0`.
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
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun w _ ↦ h w, Finset.sum_boole]
  simp [Finset.filter_ne', Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩)]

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
  simp only [Matrix.mul_apply, seidelMatrix_apply_mul_seidelMatrix_apply R G huv,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, hcard,
    G.ncard_sep_oddTripleSet_mem_and_mem huv, Nat.cast_sub hn, Nat.cast_ofNat]

/-- For distinct vertices `u` and `v` of a graph on `n` vertices, the entry of the square of the
Seidel matrix at `(u, v)` is `c * S u v` exactly when `c = n - 2 - 2 a`, where `a` is the number of
odd triples containing `u` and `v`. -/
theorem seidelMatrix_mul_self_apply_eq_mul_iff {u v : V} (huv : u ≠ v) {c : R} :
    (G.seidelMatrix R * G.seidelMatrix R) u v = c * G.seidelMatrix R u v ↔
      c = (Fintype.card V : R) - 2 - 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard := by
  rw [seidelMatrix_mul_self_apply_of_ne R G huv,
    (G.isUnit_seidelMatrix_apply_of_ne R huv).mul_left_inj, eq_comm]

variable {R G}

/-- On at least two vertices, a Seidel matrix is not a multiple of the identity: its entries off
the diagonal are units. -/
theorem seidelMatrix_ne_smul_one [Nontrivial R] (hn : 1 < Fintype.card V) (ρ : R) :
    G.seidelMatrix R ≠ ρ • 1 := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn
  intro h
  have huv' := congr($h u v)
  rw [Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero] at huv'
  exact (G.isUnit_seidelMatrix_apply_of_ne R huv).ne_zero huv'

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
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
    mul_zero, zero_add, seidelMatrix_mul_self_apply_eq_mul_iff R G huv, sub_right_inj] at huv'
  have h2 : 2 * a = 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard := by exact_mod_cast huv'
  omega

end Ring

section CommRing

variable {R G} [CommRing R] {ρ₁ ρ₂ : R}

/-- If the Seidel matrix of a graph on `n` vertices is annihilated by `(S - ρ₁ I) (S - ρ₂ I)`, then
`ρ₁ + ρ₂ = n - 2 - 2 a` for any two distinct vertices `u` and `v`, where `a` is the number of odd
triples containing them. When `R` has characteristic zero, as `ℝ` does, it follows that the
two-graph of odd triples is regular; see `exists_isRegularTwoGraph_oddTripleSet_iff`. -/
theorem add_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) {u v : V} (huv : u ≠ v) :
    ρ₁ + ρ₂ = (Fintype.card V : R) - 2 - 2 * {t ∈ G.oddTripleSet | u ∈ t ∧ v ∈ t}.ncard := by
  have huv' := congr($(TauCeti.sub_smul_one_mul_sub_smul_one_eq_zero_iff.mp h) u v)
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
    mul_zero, sub_zero, seidelMatrix_mul_self_apply_eq_mul_iff R G huv] using huv'

/-- If the Seidel matrix of a graph on `n ≥ 1` vertices is annihilated by
`(S - ρ₁ I) (S - ρ₂ I)`, then `ρ₁ ρ₂ = 1 - n`. -/
theorem mul_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero [Nonempty V]
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) :
    ρ₁ * ρ₂ = 1 - Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := congr($(TauCeti.sub_smul_one_mul_sub_smul_one_eq_zero_iff.mp h) v v)
  simp only [seidelMatrix_mul_self_apply_self, Matrix.sub_apply, Matrix.smul_apply,
    seidelMatrix_apply_self, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hv
  linear_combination hv

/-- On at least two vertices, the eigenvalues of a Seidel matrix annihilated by
`(S - ρ₁ I) (S - ρ₂ I)` are exactly `ρ₁` and `ρ₂`: a Seidel matrix on two or more vertices is not a
multiple of the identity. -/
theorem hasEigenvalue_mulVecLin_seidelMatrix_iff [IsDomain R] (hn : 1 < Fintype.card V)
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) {θ : R} :
    Module.End.HasEigenvalue (G.seidelMatrix R).mulVecLin θ ↔ θ = ρ₁ ∨ θ = ρ₂ := by
  have hne (ρ : R) : (G.seidelMatrix R).mulVecLin ≠ ρ • 1 := fun h' ↦
    G.seidelMatrix_ne_smul_one hn ρ <| mulVecLin_injective <| by
      simpa [Module.End.one_eq_id] using h'
  exact Module.End.hasEigenvalue_iff_of_sub_smul_one_mul_eq_zero
    (mulVecLin_sub_smul_one_mul_eq_zero h) (hne ρ₁) (hne ρ₂)

/-- Over an ordered ring, a Seidel matrix on at least two vertices annihilated by
`(S - ρ₁ I) (S - ρ₂ I)` has `ρ₁ ≠ ρ₂`, since `ρ₁ ρ₂ = 1 - n < 0`. Together with
`hasEigenvalue_mulVecLin_seidelMatrix_iff`, it then has exactly two distinct eigenvalues. -/
theorem ne_of_seidelMatrix_sub_smul_one_mul_eq_zero [LinearOrder R] [IsStrictOrderedRing R]
    (hn : 1 < Fintype.card V)
    (h : (G.seidelMatrix R - ρ₁ • 1) * (G.seidelMatrix R - ρ₂ • 1) = 0) : ρ₁ ≠ ρ₂ := by
  rintro rfl
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := mul_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero h
  have hn' : (1 : R) < Fintype.card V := by exact_mod_cast hn
  nlinarith [mul_self_nonneg ρ₁]

end CommRing

section Field

variable {G} {K : Type*} [Field K] {ρ₁ ρ₂ : K}

/-- If the Seidel matrix `S` of a graph on `n` vertices over a field `K` satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then the dimensions of the `ρ₁`- and
`ρ₂`-eigenspaces add up to `n`. -/
theorem finrank_eigenspace_seidelMatrix_add_finrank_eigenspace
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    Module.finrank K (Module.End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) +
      Module.finrank K (Module.End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂) =
      Fintype.card V := by
  rw [Module.End.finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
      (mulVecLin_sub_smul_one_mul_eq_zero h) hρ,
    Module.finrank_fintype_fun_eq_card]

/-- If the Seidel matrix `S` of a graph over a field `K` satisfies
`(S - ρ₁ • 1) * (S - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then the eigenspace dimensions weighted by
`ρ₁` and `ρ₂` sum to `0`, since `S` has trace `0`. -/
theorem finrank_eigenspace_seidelMatrix_mul_add_eq_zero
    (h : (G.seidelMatrix K - ρ₁ • 1) * (G.seidelMatrix K - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    (Module.finrank K (Module.End.eigenspace (G.seidelMatrix K).mulVecLin ρ₁) : K) * ρ₁ +
      (Module.finrank K (Module.End.eigenspace (G.seidelMatrix K).mulVecLin ρ₂) : K) * ρ₂ = 0 := by
  have htr := Module.End.trace_eq_of_sub_smul_one_mul_eq_zero
    (mulVecLin_sub_smul_one_mul_eq_zero h) hρ
  rw [trace_mulVecLin_eq, G.trace_seidelMatrix K] at htr
  exact htr.symm

end Field

/-- The two-graph of odd triples of a graph is regular of some degree exactly when its real Seidel
matrix `S` satisfies `(S - ρ₁ I) (S - ρ₂ I) = 0` for some real numbers `ρ₁` and `ρ₂`. For at
least two vertices, `ρ₁` and `ρ₂` are then the two distinct eigenvalues of `S`; see
`hasEigenvalue_mulVecLin_seidelMatrix_iff` and `ne_of_seidelMatrix_sub_smul_one_mul_eq_zero`. -/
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
    rw [TauCeti.sub_smul_one_mul_sub_smul_one,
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
