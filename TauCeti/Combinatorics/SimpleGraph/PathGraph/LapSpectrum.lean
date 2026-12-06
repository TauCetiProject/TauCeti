/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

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

- `SimpleGraph.lapMatrix_pathGraph_mulVec_cos` : the cosine vectors are eigenvectors.
- `SimpleGraph.lapSpectrum_pathGraph` : `L(Pₙ)` has spectrum `{2 - 2 cos (π j / n) | j < n}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

/-- The `j`-th cosine vector of the path on `n` vertices, `x ↦ cos (π j (2x + 1) / (2n))`. -/
noncomputable def pathCosVec (n j : ℕ) (x : Fin n) : ℝ :=
  cos (π * j / (2 * n) * (2 * x + 1))

/-- **The cosine vectors are eigenvectors of the Laplacian of the path**: for every `j`, the vector
`pathCosVec n j` satisfies `L(Pₙ) v = (2 - 2 cos (π j / n)) v`; it is nonzero for `j < n`
(`pathCosVec_ne_zero`). -/
theorem lapMatrix_pathGraph_mulVec_cos (n j : ℕ) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosVec n j = (2 - 2 * cos (π * j / n)) • pathCosVec n j := by
  ext x
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt).ne'
  set α := π * j / (2 * n) with hα
  set f : ℝ → ℝ := fun t ↦ cos (α * (2 * t + 1)) with hf
  have h2α : π * j / n = 2 * α := by rw [hα]; field_simp
  -- The three-term recurrence, from `cos (a - b) + cos (a + b) = 2 cos a cos b`.
  have hrec (t : ℝ) : 2 * f t - f (t - 1) - f (t + 1) = (2 - 2 * cos (2 * α)) * f t := by
    have h1 : α * (2 * (t - 1) + 1) = α * (2 * t + 1) - 2 * α := by ring
    have h2 : α * (2 * (t + 1) + 1) = α * (2 * t + 1) + 2 * α := by ring
    simp only [hf, h1, h2, cos_sub, cos_add]
    ring
  -- Reflection at the two ends.
  have hleft : f (-1) = f 0 := by
    simp only [hf]
    rw [show α * (2 * (-1 : ℝ) + 1) = -(α * (2 * 0 + 1)) by ring, cos_neg]
  have hright : f n = f (n - 1) := by
    have hπ : α * (2 * n) = j * π := by rw [hα]; field_simp
    have e1 : α * (2 * (n : ℝ) + 1) = j * π + α := by linarith
    have e2 : α * (2 * ((n : ℝ) - 1) + 1) = j * π - α := by linarith
    simp only [hf, e1, e2, cos_add, cos_sub, sin_nat_mul_pi]
    ring
  have hv (y : Fin n) : pathCosVec n j y = f y := rfl
  rw [lapMatrix_mulVec_apply, degree_pathGraph, sum_neighborFinset_pathGraph, Pi.smul_apply,
    smul_eq_mul, hv, h2α]
  have hx := x.isLt
  split_ifs with h0 h1 <;> (try simp only [hv]) <;> push_cast
  · rw [Nat.cast_sub (by omega)]; push_cast
    linarith [hrec x]
  · have hxn : (x : ℝ) = n - 1 := by
      rw [show (n : ℝ) = ((x : ℕ) + 1 : ℕ) by norm_cast; omega]; push_cast; ring
    rw [Nat.cast_sub (by omega)]; push_cast
    have := hrec x
    rw [show (x : ℝ) + 1 = n by linarith, hright, ← hxn] at this
    linarith
  · have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have := hrec x
    rw [hx0, zero_sub, hleft] at this
    rw [hx0]
    linarith
  · have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have hn1 : (n : ℝ) = 1 := by norm_cast; omega
    have := hrec x
    have hf1 : f 1 = f 0 := by simpa [hn1] using hright
    rw [hx0, zero_sub, zero_add, hleft, hf1] at this
    rw [hx0]
    linarith

/-- The cosine vector is nonzero: its value at the first vertex is `cos (π j / (2n)) > 0`. -/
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

/-- **The Laplacian spectrum of the path** (Brouwer–Haemers, §1.4.4): `L(Pₙ)` has the `n`
simple eigenvalues `2 - 2 cos (π j / n)` for `j = 0, …, n - 1`. -/
theorem lapSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).lapSpectrum =
      univ.val.map fun j : Fin n ↦ 2 - 2 * cos (π * j / n) := by
  set g : Fin n → ℝ := fun j ↦ 2 - 2 * cos (π * j / n) with hg
  have hmem (j : Fin n) : g j ∈ (pathGraph n).lapSpectrum := by
    rw [mem_lapSpectrum_iff, ← spectrum_mulVecLin]
    refine Module.End.HasEigenvalue.mem_spectrum
      (Module.End.hasEigenvalue_of_hasEigenvector (x := pathCosVec n j) ⟨?_, ?_⟩)
    · rw [Module.End.mem_genEigenspace_one, mulVecLin_apply]
      exact lapMatrix_pathGraph_mulVec_cos n j
    · exact pathCosVec_ne_zero j.isLt
  have hinj : Function.Injective g := by
    intro a b hab
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
    have hI (k : Fin n) : π * k / n ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have : (k : ℝ) ≤ n := by exact_mod_cast k.isLt.le
      nlinarith [pi_pos]
    have hc : cos (π * a / n) = cos (π * b / n) := by
      simp only [hg] at hab; linarith
    have := injOn_cos (hI a) (hI b) hc
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_pos.ne'] at this
    exact Fin.ext (by exact_mod_cast this)
  have hnodup : (univ.val.map g).Nodup := (univ.nodup).map hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro μ hμ
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hμ
  exact hmem j

end SimpleGraph
