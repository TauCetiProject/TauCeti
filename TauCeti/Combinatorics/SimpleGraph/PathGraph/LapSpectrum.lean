/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.NodalDomain
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The Laplacian spectrum of the path

The Laplacian of the path `Pₙ = pathGraph n` has the `n` simple eigenvalues `2 - 2 cos (π j / n)`,
`j = 0, …, n - 1` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.4, p. 9).

For `j < n` the vector `x ↦ cos (π j (2x + 1) / (2n))` is an eigenvector of
`(pathGraph n).lapMatrix ℝ` with eigenvalue `2 - 2 cos (π j / n)`. At an interior vertex this is
the product formula `cos (a - b) + cos (a + b) = 2 cos a cos b`. At the two ends the same
identity applies to the vector extended by reflection, since its values at `-1` and `0` agree, and
so do its values at `n - 1` and `n`. These `n` eigenvalues are distinct, because `cos` is injective
on `[0, π]`. A multiset without repetitions whose elements are all roots of the characteristic
polynomial, and which has as many elements as the vertex count, is the whole Laplacian spectrum.

## Main results

- `TauCeti.pathCosVec` : the `j`-th cosine vector of `pathGraph n`.
- `SimpleGraph.lapMatrix_pathGraph_mulVec_pathCosVec` : the cosine vectors are eigenvectors.
- `SimpleGraph.dotProduct_mulVec_lapMatrix_pathGraph` : the quadratic form of `L(Pₘ₊₁)` is the
  sum of the squares of the `m` consecutive differences.
- `SimpleGraph.strictMonoOn_two_sub_two_mul_cos` : the values `2 - 2 cos (π j / n)` increase
  strictly with `j ≤ n`.
- `SimpleGraph.lapSpectrum_pathGraph` : `L(Pₙ)` has spectrum `{2 - 2 cos (π j / n) | j < n}`.
- `SimpleGraph.algebraicConnectivity_pathGraph` : `a(Pₙ) = 2 - 2 cos (π / n)` for `n ≥ 2`.
- `SimpleGraph.card_filter_lapEigenvalues_pathGraph_lt` : exactly `j` Laplacian eigenvalues of
  `Pₙ` lie below `2 - 2 cos (π j / n)`, for `j < n`.
- `SimpleGraph.ncard_isWeakNodalDomain_pathCosVec_one` : for `n ≥ 2`, the Fiedler vector
  `pathCosVec n 1` has exactly two weak nodal domains, attaining the Davies–Leydold–Stadler weak
  nodal domain bound `#{i | νᵢ < a(Pₙ)} + 1 = 2`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
* E. B. Davies, J. Leydold and P. F. Stadler, *Discrete nodal domain theorems*, Linear Algebra
  Appl. 336 (2001), 51–60, Definition 1, Theorem 2 (the weak part) and §4.
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application to
  graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
-/

public section

open Finset Matrix Real

namespace TauCeti

/-- The `j`-th cosine vector of the path on `n` vertices, `x ↦ cos (π j (2x + 1) / (2n))`. -/
noncomputable def pathCosVec (n j : ℕ) (x : Fin n) : ℝ :=
  cos (π * j / (2 * n) * (2 * x + 1))

/-- Evaluation of `pathCosVec n j` at vertex `x`. -/
@[simp]
theorem pathCosVec_apply (n j : ℕ) (x : Fin n) :
    pathCosVec n j x = cos (π * j / (2 * n) * (2 * x + 1)) := by
  rfl

/-- For `j < n`, the cosine vector `pathCosVec n j` is nonzero: its value at vertex `0` is
`cos (π j / (2n)) > 0`. -/
theorem pathCosVec_ne_zero {n j : ℕ} (hj : j < n) : pathCosVec n j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, Nat.zero_lt_of_lt hj⟩
  simp only [pathCosVec_apply, Nat.cast_zero, mul_zero, zero_add, mul_one,
    Pi.zero_apply] at h0
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hlt : π * j / (2 * n) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (j : ℝ) < n := by exact_mod_cast hj
    nlinarith [pi_pos]
  have hpos : 0 < cos (π * j / (2 * n)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [show 0 ≤ π * j / (2 * n) by positivity, pi_pos], hlt⟩
  linarith

end TauCeti

namespace SimpleGraph

open TauCeti

private lemma cos_three_term_recurrence (α t : ℝ) :
    2 * cos (α * (2 * t + 1)) - cos (α * (2 * (t - 1) + 1)) - cos (α * (2 * (t + 1) + 1)) =
      (2 - 2 * cos (2 * α)) * cos (α * (2 * t + 1)) := by
  have h := Real.two_mul_cos_mul_cos (α * (2 * t + 1)) (2 * α)
  rw [show α * (2 * t + 1) - 2 * α = α * (2 * (t - 1) + 1) by ring,
    show α * (2 * t + 1) + 2 * α = α * (2 * (t + 1) + 1) by ring] at h
  linarith

private lemma cos_reflect_left (α : ℝ) :
    cos (α * (2 * (-1 : ℝ) + 1)) = cos (α * (2 * (0 : ℝ) + 1)) := by
  rw [show α * (2 * (-1 : ℝ) + 1) = -(α * (2 * (0 : ℝ) + 1)) by ring, cos_neg]

private lemma cos_reflect_right {n : ℕ} (hn : (n : ℝ) ≠ 0) (j : ℕ) :
    cos (π * j / (2 * n) * (2 * (n : ℝ) + 1)) =
      cos (π * j / (2 * n) * (2 * ((n : ℝ) - 1) + 1)) := by
  set α := π * j / (2 * n) with hα
  have hπ : α * (2 * n) = j * π := by rw [hα]; field_simp
  have e1 : α * (2 * (n : ℝ) + 1) = j * π + α := by linarith
  have e2 : α * (2 * ((n : ℝ) - 1) + 1) = j * π - α := by linarith
  simp only [e1, e2, cos_add, cos_sub, sin_nat_mul_pi]
  ring

/-- **The cosine vectors are eigenvectors of the Laplacian of the path**: for every `j`, the
vector `pathCosVec n j` satisfies `L(Pₙ) v = (2 - 2 cos (π j / n)) v`; it is nonzero for `j < n`
(`TauCeti.pathCosVec_ne_zero`). -/
theorem lapMatrix_pathGraph_mulVec_pathCosVec (n j : ℕ) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosVec n j =
      (2 - 2 * cos (π * j / n)) • pathCosVec n j := by
  ext x
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt).ne'
  set α := π * j / (2 * n) with hα
  have h2α : π * j / n = 2 * α := by rw [hα]; field_simp
  have hrec := cos_three_term_recurrence α
  have hleft := cos_reflect_left α
  have hright : cos (α * (2 * (n : ℝ) + 1)) = cos (α * (2 * ((n : ℝ) - 1) + 1)) :=
    cos_reflect_right hn j
  rw [lapMatrix_mulVec_apply, degree_pathGraph, sum_neighborFinset_pathGraph, Pi.smul_apply,
    smul_eq_mul, pathCosVec_apply, h2α, ← hα]
  have hx := x.isLt
  split_ifs with h0 h1 <;> (try simp only [pathCosVec_apply, ← hα]) <;> push_cast
  · -- Interior vertex: `0 < x` and `x + 1 < n`.
    rw [Nat.cast_sub (by omega)]; push_cast
    linarith [hrec x]
  · -- Right endpoint: `0 < x` and `x = n - 1`.
    have hxn : (x : ℝ) = n - 1 := by
      rw [show (n : ℝ) = ((x : ℕ) + 1 : ℕ) by norm_cast; omega]; push_cast; ring
    rw [Nat.cast_sub (by omega)]; push_cast
    have := hrec x
    rw [show (x : ℝ) + 1 = n by linarith, hright, ← hxn] at this
    linarith
  · -- Left endpoint: `x = 0` and `1 < n`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have := hrec x
    rw [hx0, zero_sub, hleft] at this
    rw [hx0]
    linarith
  · -- Isolated vertex: `x = 0` and `n = 1`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have hn1 : (n : ℝ) = 1 := by norm_cast; omega
    have := hrec x
    have hf1 : cos (α * (2 * (1 : ℝ) + 1)) = cos (α * (2 * (0 : ℝ) + 1)) := by
      simpa [hn1] using hright
    rw [hx0, zero_sub, zero_add, hleft, hf1] at this
    rw [hx0]
    linarith

/-- The quadratic form of the Laplacian of the path on `m + 1` vertices is the sum of the squares
of the `m` consecutive differences. -/
theorem dotProduct_mulVec_lapMatrix_pathGraph {R : Type*} [Ring R] {m : ℕ} (x : Fin (m + 1) → R) :
    x ⬝ᵥ ((pathGraph (m + 1)).lapMatrix R *ᵥ x) = ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  rw [dotProduct_mulVec_lapMatrix_self, sum_edgeFinset_pathGraph_add_one]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Sym2.lift_mk, ← neg_sub, neg_sq]

/-- The path Laplacian values `2 - 2 cos (π j / n)` are strictly increasing in `j ≤ n`, since
`cos` is strictly antitone on `[0, π]`. -/
theorem strictMonoOn_two_sub_two_mul_cos (n : ℕ) :
    StrictMonoOn (fun j : ℕ => 2 - 2 * cos (π * j / n)) (Set.Iic n) := by
  intro a ha b hb hab
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hab).trans_le hb
  have hI : ∀ k : ℕ, k ≤ n → π * k / n ∈ Set.Icc 0 π := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    exact (mul_le_mul_iff_right₀ pi_pos).2 hk'
  have hangle : π * a / n < π * b / n := by
    rw [div_lt_div_iff_of_pos_right hn0]
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact (mul_lt_mul_iff_right₀ pi_pos).2 hab'
  have hcos := Real.strictAntiOn_cos (hI a ha) (hI b hb) hangle
  linarith

/-- **The Laplacian spectrum of the path** (Brouwer–Haemers, §1.4.4): `L(Pₙ)` has the `n`
simple eigenvalues `2 - 2 cos (π j / n)` for `j = 0, …, n - 1`. -/
theorem lapSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).lapSpectrum =
      (Multiset.range n).map fun j : ℕ ↦ 2 - 2 * cos (π * j / n) := by
  set g : ℕ → ℝ := fun j ↦ 2 - 2 * cos (π * j / n) with _hg
  have hmem {j : ℕ} (hj : j < n) : g j ∈ (pathGraph n).lapSpectrum := by
    rw [mem_lapSpectrum_iff]
    exact mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨pathCosVec n j, pathCosVec_ne_zero hj, lapMatrix_pathGraph_mulVec_pathCosVec n j⟩
  have hinj : ∀ a ∈ Multiset.range n, ∀ b ∈ Multiset.range n, g a = g b → a = b := by
    intro a ha b hb hab
    exact (strictMonoOn_two_sub_two_mul_cos n).injOn (Multiset.mem_range.1 ha).le
      (Multiset.mem_range.1 hb).le hab
  have hnodup : ((Multiset.range n).map g).Nodup := (Multiset.nodup_range n).map_on hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro μ hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  exact hmem (Multiset.mem_range.1 hj)

private lemma pathCosVec_one_eq {n : ℕ} (x : Fin n) :
    pathCosVec n 1 x = cos (π * (2 * (x : ℕ) + 1) / (2 * n)) := by
  rw [pathCosVec_apply]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, mul_one]

private lemma pathCosVec_one_angle_pos {n : ℕ} (x : Fin n) :
    0 < π * (2 * (x : ℕ) + 1) / (2 * n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  apply div_pos _ (by linarith [hn])
  apply mul_pos pi_pos
  exact_mod_cast Nat.succ_pos _

private lemma pathCosVec_one_angle_lt_pi {n : ℕ} (x : Fin n) :
    π * (2 * (x : ℕ) + 1) / (2 * n) < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [div_lt_iff₀ (by linarith [hn] : (0 : ℝ) < 2 * n)]
  have hlt : ((2 * (x : ℕ) + 1 : ℕ) : ℝ) < 2 * n := by
    have := x.isLt
    exact_mod_cast (by omega)
  have h := (mul_lt_mul_iff_right₀ pi_pos).2 hlt
  push_cast at h
  linarith [h]

/-- Comparing the Fiedler angle `π (2x+1) / (2n)` with `π / 2` is comparing
`2x + 1` with `n`: the one comparison behind the four sign lemmas below. -/
private lemma pathCosVec_one_angle_le_pi_div_two_iff {n : ℕ} (x : Fin n) :
    π * (2 * (x : ℕ) + 1) / (2 * n) ≤ π / 2 ↔ 2 * (x : ℕ) + 1 ≤ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [div_le_iff₀ (by linarith [hn] : (0 : ℝ) < 2 * n)]
  have h2 : π / 2 * (2 * (n : ℝ)) = π * n := by ring
  rw [h2]
  exact (mul_le_mul_iff_right₀ pi_pos).trans (by norm_cast)

private lemma pathCosVec_one_angle_lt_pi_div_two_iff {n : ℕ} (x : Fin n) :
    π * (2 * (x : ℕ) + 1) / (2 * n) < π / 2 ↔ 2 * (x : ℕ) + 1 < n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [div_lt_iff₀ (by linarith [hn] : (0 : ℝ) < 2 * n)]
  have h2 : π / 2 * (2 * (n : ℝ)) = π * n := by ring
  rw [h2]
  exact (mul_lt_mul_iff_right₀ pi_pos).trans (by norm_cast)

private lemma pathCosVec_one_pos {n : ℕ} {x : Fin n} (hx : 2 * (x : ℕ) + 1 < n) :
    0 < pathCosVec n 1 x := by
  rw [pathCosVec_one_eq]
  exact cos_pos_of_mem_Ioo ⟨by linarith [pathCosVec_one_angle_pos x, pi_pos],
    (pathCosVec_one_angle_lt_pi_div_two_iff x).2 hx⟩

private lemma pathCosVec_one_neg {n : ℕ} {x : Fin n} (hx : n < 2 * (x : ℕ) + 1) :
    pathCosVec n 1 x < 0 := by
  rw [pathCosVec_one_eq]
  have h1 : π / 2 < π * (2 * (x : ℕ) + 1) / (2 * n) :=
    lt_of_not_ge fun h => absurd ((pathCosVec_one_angle_le_pi_div_two_iff x).1 h) (by omega)
  exact Real.cos_neg_of_pi_div_two_lt_of_lt h1
    (by linarith [pathCosVec_one_angle_lt_pi x, pi_pos])

private lemma pathCosVec_one_nonneg {n : ℕ} {x : Fin n} (hx : 2 * (x : ℕ) + 1 ≤ n) :
    0 ≤ pathCosVec n 1 x := by
  rw [pathCosVec_one_eq]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pathCosVec_one_angle_pos x, pi_pos])
    ((pathCosVec_one_angle_le_pi_div_two_iff x).2 hx)

private lemma pathCosVec_one_nonpos {n : ℕ} {x : Fin n} (hx : n ≤ 2 * (x : ℕ) + 1) :
    pathCosVec n 1 x ≤ 0 := by
  rw [pathCosVec_one_eq]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le
    (le_of_not_gt fun h => absurd ((pathCosVec_one_angle_lt_pi_div_two_iff x).1 h) (by omega))
    ((pathCosVec_one_angle_lt_pi x).le.trans (by linarith [pi_pos]))

/-- A segment of the path cut out by a betweenness-closed predicate induces a connected
subgraph. -/
private lemma connected_induce_pathGraph_setOf {n : ℕ} {p : Fin n → Prop}
    (hp : ∀ x y z : Fin n, x ≤ z → z ≤ y → p x → p y → p z)
    (hne : ∃ x : Fin n, p x) :
    ((pathGraph n).induce {x : Fin n | p x}).Connected :=
  connected_induce_pathGraph_of_ordConnected
    ⟨fun x hx y hy z hz => hp x y z hz.1 hz.2 hx hy⟩ hne

private lemma isWeakNodalDomain_pathCosVec_one_nonneg {n : ℕ} (hn : 0 < n) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
  rw [isWeakNodalDomain_iff]
  refine ⟨connected_induce_pathGraph_setOf ?_ ?_, ?_, ?_⟩
  · intro x y z hxz _hzy hx _hy
    have : (x : ℕ) ≤ z := hxz
    have : 2 * (x : ℕ) + 1 ≤ n := hx
    omega
  · exact ⟨⟨0, hn⟩, by dsimp only; omega⟩
  · intro x hx y hy
    exact mul_nonneg (pathCosVec_one_nonneg hx) (pathCosVec_one_nonneg hy)
  · intro E _hEconn hEsign hDE y hy
    simp only [Set.mem_ofPred_eq]
    by_cases hn2 : 2 ≤ n
    · by_contra hc
      push Not at hc
      have h0E : (⟨0, by omega⟩ : Fin n) ∈ E :=
        hDE (by simp only [Set.mem_ofPred_eq]; omega)
      have h := hEsign _ h0E _ hy
      have h0pos : 0 < pathCosVec n 1 ⟨0, by omega⟩ :=
        pathCosVec_one_pos (by dsimp; omega)
      have hyneg : pathCosVec n 1 y < 0 := pathCosVec_one_neg hc
      have := mul_neg_of_pos_of_neg h0pos hyneg
      linarith
    · -- At `n = 1` the segment is the whole vertex set.
      have := y.isLt
      omega

private lemma isWeakNodalDomain_pathCosVec_one_nonpos {n : ℕ} (hn : 0 < n) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
  rw [isWeakNodalDomain_iff]
  refine ⟨connected_induce_pathGraph_setOf ?_ ?_, ?_, ?_⟩
  · intro x y z _hxz hzy _hx hy
    have : (z : ℕ) ≤ y := hzy
    have : n ≤ 2 * (y : ℕ) + 1 := hy
    omega
  · exact ⟨⟨n - 1, by omega⟩, by dsimp only; omega⟩
  · intro x hx y hy
    exact mul_nonneg_of_nonpos_of_nonpos (pathCosVec_one_nonpos hx)
      (pathCosVec_one_nonpos hy)
  · intro E _hEconn hEsign hDE y hy
    simp only [Set.mem_ofPred_eq]
    by_cases hn2 : 2 ≤ n
    · by_contra hc
      push Not at hc
      have htE : (⟨n - 1, by omega⟩ : Fin n) ∈ E :=
        hDE (by simp only [Set.mem_ofPred_eq]; omega)
      have h := hEsign _ htE _ hy
      have htneg : pathCosVec n 1 ⟨n - 1, by omega⟩ < 0 :=
        pathCosVec_one_neg (by dsimp; omega)
      have hypos : 0 < pathCosVec n 1 y := pathCosVec_one_pos hc
      have := mul_neg_of_neg_of_pos htneg hypos
      linarith
    · -- At `n = 1` the segment is the whole vertex set.
      omega

/-- **The weak nodal domains of the Fiedler vector of the path**: for `n ≥ 1`, the weak nodal
domains of `pathCosVec n 1` are exactly the initial segment `{x | 2x + 1 ≤ n}`, where the
vector is nonnegative, and the final segment `{x | n ≤ 2x + 1}`, where it is nonpositive. At
odd `n` the middle vertex, where the vector vanishes, lies in both; at `n = 1` the two segments
coincide with the whole vertex set, the unique weak nodal domain. -/
theorem isWeakNodalDomain_pathCosVec_one {n : ℕ} (hn : 0 < n) (D : Set (Fin n)) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D ↔
      D = {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} ∨ D = {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
  constructor
  · intro hD
    by_cases hpos : ∃ x ∈ D, 0 < pathCosVec n 1 x
    · left
      obtain ⟨x, hxD, hxpos⟩ := hpos
      have hsub : D ⊆ {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
        intro y hy
        simp only [Set.mem_ofPred_eq]
        have h := hD.mul_nonneg_of_mem hxD hy
        have hy0 : 0 ≤ pathCosVec n 1 y := by
          by_contra hc
          push Not at hc
          have := mul_neg_of_pos_of_neg hxpos hc
          linarith
        by_contra hc
        push Not at hc
        exact absurd (pathCosVec_one_neg hc) (not_lt.2 hy0)
      exact (hD.eq_of_subset (isWeakNodalDomain_pathCosVec_one_nonneg hn).connected
        (fun x hx y hy =>
          (isWeakNodalDomain_pathCosVec_one_nonneg hn).mul_nonneg_of_mem hx hy) hsub).symm
    · right
      push Not at hpos
      have hsub : D ⊆ {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
        intro y hy
        simp only [Set.mem_ofPred_eq]
        by_contra hc
        push Not at hc
        exact absurd (pathCosVec_one_pos hc) (not_lt.2 (hpos y hy))
      exact (hD.eq_of_subset (isWeakNodalDomain_pathCosVec_one_nonpos hn).connected
        (fun x hx y hy =>
          (isWeakNodalDomain_pathCosVec_one_nonpos hn).mul_nonneg_of_mem hx hy) hsub).symm
  · rintro (rfl | rfl)
    · exact isWeakNodalDomain_pathCosVec_one_nonneg hn
    · exact isWeakNodalDomain_pathCosVec_one_nonpos hn

/-- **The Fiedler vector of the path has exactly two weak nodal domains**: the path example of
Davies, Leydold and Stadler (§4) at `k = 2`, where the eigenvector of the second smallest
eigenvalue attains the weak nodal domain bound. -/
theorem ncard_isWeakNodalDomain_pathCosVec_one {n : ℕ} (hn : 2 ≤ n) :
    {D | IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D}.ncard = 2 := by
  have hset : {D | IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D}
      = {{x : Fin n | 2 * (x : ℕ) + 1 ≤ n}, {x : Fin n | n ≤ 2 * (x : ℕ) + 1}} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact isWeakNodalDomain_pathCosVec_one (by omega) D
  rw [hset]
  apply Set.ncard_pair
  intro hEq
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hEq] at h0
  simp only [Set.mem_ofPred_eq] at h0
  omega

/-- The indices whose path Laplacian value lies strictly below the value at index `j` are
exactly `0, …, j - 1`. -/
private lemma filter_range_lapPathValue_lt {n j : ℕ} (hj : j < n) :
    (Multiset.range n).filter
        ((· < 2 - 2 * cos (π * j / n)) ∘ fun k : ℕ ↦ 2 - 2 * cos (π * k / n)) =
      Multiset.range j := by
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset ((Multiset.nodup_range n).filter _)]
    intro k hk
    simp only [Multiset.mem_filter, Multiset.mem_range, Function.comp_apply] at hk
    rw [Multiset.mem_range]
    exact ((strictMonoOn_two_sub_two_mul_cos n).lt_iff_lt hk.1.le hj.le).1 hk.2
  · refine Multiset.card_le_card ?_
    rw [Multiset.le_iff_subset (Multiset.nodup_range j)]
    intro k hk
    rw [Multiset.mem_range] at hk
    simp only [Multiset.mem_filter, Multiset.mem_range, Function.comp_apply]
    exact ⟨hk.trans hj,
      ((strictMonoOn_two_sub_two_mul_cos n).lt_iff_lt (hk.trans hj).le hj.le).2 hk⟩

/-- Exactly `j` Laplacian eigenvalues of `Pₙ` lie strictly below `2 - 2 cos (π j / n)`,
the `(j+1)`-th smallest eigenvalue `ν_{n-j}`, for every `j < n`. -/
theorem card_filter_lapEigenvalues_pathGraph_lt {n j : ℕ} (hj : j < n) :
    #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π * j / n)} = j := by
  calc #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π * j / n)}
      = ((pathGraph n).lapSpectrum.filter (· < 2 - 2 * cos (π * j / n))).card :=
        (pathGraph n).card_filter_lapEigenvalues_lt_eq_card_filter_lapSpectrum _
    _ = (((Multiset.range n).map fun k : ℕ ↦ 2 - 2 * cos (π * k / n)).filter
          (· < 2 - 2 * cos (π * j / n))).card := by
        rw [lapSpectrum_pathGraph]
    _ = j := by
        rw [Multiset.filter_map, filter_range_lapPathValue_lt hj, Multiset.card_map,
          Multiset.card_range]

/-- **The sorted Laplacian eigenvalues of the path**: at index `n - 1 - j` sits
`2 - 2 cos (π j / n)`, the `(j+1)`-th smallest eigenvalue. -/
theorem lapEigenvalues_pathGraph {n j : ℕ} (hj : j < n) :
    (pathGraph n).lapEigenvalues ⟨n - 1 - j, by rw [Fintype.card_fin]; omega⟩ =
      2 - 2 * cos (π * j / n) := by
  have hmem : 2 - 2 * cos (π * j / n) ∈ (pathGraph n).lapSpectrum := by
    rw [lapSpectrum_pathGraph]
    exact Multiset.mem_map.2 ⟨j, Multiset.mem_range.2 hj, rfl⟩
  have h := (pathGraph n).lapEigenvalues_eq_of_mem_lapSpectrum_of_card_filter_lt hmem
    (card_filter_lapEigenvalues_pathGraph_lt hj) (by rwa [Fintype.card_fin])
  simpa [Fintype.card_fin] using h

/-- **The algebraic connectivity of the path** (Fiedler): for `n ≥ 2`,
`a(Pₙ) = 2 - 2 cos (π / n)`, the second smallest Laplacian eigenvalue. The case `n = 3` gives
`a(P₃) = 1`. -/
theorem algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).algebraicConnectivity = 2 - 2 * cos (π / n) := by
  refine (pathGraph n).algebraicConnectivity_eq_of_mem_lapSpectrum_of_card_filter_lt_eq_one
    ?_ ?_
  · rw [lapSpectrum_pathGraph]
    exact Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 (by omega), by simp⟩
  · simpa using card_filter_lapEigenvalues_pathGraph_lt (j := 1) (by omega)

/-- Exactly one Laplacian eigenvalue of `Pₙ` lies strictly below its algebraic connectivity,
so the two weak nodal domains of `pathCosVec n 1` attain the Davies–Leydold–Stadler bound
`#{i | νᵢ < a(Pₙ)} + 1 = 2` (Theorem 2, the weak part). -/
theorem card_filter_lapEigenvalues_lt_algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    #{i | (pathGraph n).lapEigenvalues i < (pathGraph n).algebraicConnectivity} = 1 := by
  rw [algebraicConnectivity_pathGraph hn]
  simpa using card_filter_lapEigenvalues_pathGraph_lt (j := 1) (by omega)

/-- **The Fiedler vector of the path**: `pathCosVec n 1` satisfies `L(Pₙ) ψ = a(Pₙ) ψ`;
for `n ≥ 2` it is nonzero, hence an eigenvector (the Fiedler vector). -/
theorem lapMatrix_pathGraph_mulVec_pathCosVec_one {n : ℕ} :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosVec n 1 =
      (pathGraph n).algebraicConnectivity • pathCosVec n 1 := by
  by_cases hn : 2 ≤ n
  · rw [lapMatrix_pathGraph_mulVec_pathCosVec, algebraicConnectivity_pathGraph hn]
    congr 1
    simp
  · push Not at hn
    interval_cases n
    · -- At `n = 0` both sides are vectors on the empty type.
      funext x
      exact Fin.elim0 x
    · -- At `n = 1` the vector vanishes and `a(P₁) = 0`.
      have hvec : pathCosVec 1 1 = 0 := by
        funext x
        fin_cases x
        rw [pathCosVec_apply]
        norm_num [Real.cos_pi_div_two]
      have hconn : (pathGraph 1).algebraicConnectivity = 0 :=
        (pathGraph 1).algebraicConnectivity_of_lt_two (by simp)
      simp [hvec, hconn]

end SimpleGraph
