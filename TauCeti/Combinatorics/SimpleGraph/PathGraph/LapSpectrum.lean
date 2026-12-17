/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Edges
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
- `SimpleGraph.lapSpectrum_pathGraph` : `L(Pₙ)` has spectrum `{2 - 2 cos (π j / n) | j < n}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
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
  simp only [pathCosVec, Nat.cast_zero, mul_zero, zero_add, mul_one,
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

/-- **The Laplacian spectrum of the path** (Brouwer–Haemers, §1.4.4): `L(Pₙ)` has the `n`
simple eigenvalues `2 - 2 cos (π j / n)` for `j = 0, …, n - 1`. -/
theorem lapSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).lapSpectrum =
      (Multiset.range n).map fun j : ℕ ↦ 2 - 2 * cos (π * j / n) := by
  set g : ℕ → ℝ := fun j ↦ 2 - 2 * cos (π * j / n) with hg
  have hmem {j : ℕ} (hj : j < n) : g j ∈ (pathGraph n).lapSpectrum := by
    rw [mem_lapSpectrum_iff]
    exact mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨pathCosVec n j, pathCosVec_ne_zero hj, lapMatrix_pathGraph_mulVec_pathCosVec n j⟩
  have hinj : ∀ a ∈ Multiset.range n, ∀ b ∈ Multiset.range n, g a = g b → a = b := by
    intro a ha b hb hab
    rw [Multiset.mem_range] at ha hb
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt ha
    have hI {k : ℕ} (hk : k < n) : π * k / n ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      nlinarith [pi_pos]
    have hc : cos (π * a / n) = cos (π * b / n) := by
      simp only [hg] at hab; linarith
    have := injOn_cos (hI ha) (hI hb) hc
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_pos.ne'] at this
    exact_mod_cast this
  have hnodup : ((Multiset.range n).map g).Nodup := (Multiset.nodup_range n).map_on hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro μ hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  exact hmem (Multiset.mem_range.1 hj)

end SimpleGraph
