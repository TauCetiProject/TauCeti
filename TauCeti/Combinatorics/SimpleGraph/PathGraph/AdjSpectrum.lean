/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# The adjacency spectrum of the path

The adjacency matrix of the path `Pₙ = pathGraph n` has the `n` simple eigenvalues
`2 cos (π j / (n + 1))`, `j = 1, …, n` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.4, p. 9).

For every `j` the vector `x ↦ sin (π j (x + 1) / (n + 1))` satisfies
`A(Pₙ) v = 2 cos (π j / (n + 1)) v`: at an interior vertex this is the product formula
`sin (a - b) + sin (a + b) = 2 sin a cos b`, and at the two ends the missing neighbours would
carry the values at `-1` and at `n`, where the sine vanishes. For `1 ≤ j ≤ n` the vector is
nonzero and the `n` eigenvalues are distinct, because `cos` is injective on `[0, π]`; so they
exhaust the spectrum.

## Main results

- `SimpleGraph.adjMatrix_pathGraph_mulVec_sin` : the sine vectors are eigenvectors.
- `SimpleGraph.adjSpectrum_pathGraph` : `A(Pₙ)` has spectrum `{2 cos (π j / (n + 1)) | 1 ≤ j ≤ n}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

/-- The `j`-th sine vector of the path on `n` vertices, `x ↦ sin (π j (x + 1) / (n + 1))`. -/
noncomputable def pathSinVec (n j : ℕ) (x : Fin n) : ℝ :=
  sin (π * j / (n + 1) * (x + 1))

/-- **The sine vectors are eigenvectors of the adjacency matrix of the path**: for every `j`, the
vector `pathSinVec n j` satisfies `A(Pₙ) v = 2 cos (π j / (n + 1)) v`; it is nonzero for
`1 ≤ j ≤ n` (`pathSinVec_ne_zero`). -/
theorem adjMatrix_pathGraph_mulVec_sin (n j : ℕ) :
    (pathGraph n).adjMatrix ℝ *ᵥ pathSinVec n j =
      (2 * cos (π * j / (n + 1))) • pathSinVec n j := by
  ext x
  set β := π * j / (n + 1) with hβ
  set f : ℝ → ℝ := fun t ↦ sin (β * (t + 1)) with hf
  -- The three-term recurrence, from `sin (a - b) + sin (a + b) = 2 sin a cos b`.
  have hrec (t : ℝ) : f (t - 1) + f (t + 1) = 2 * cos β * f t := by
    have h1 : β * (t - 1 + 1) = β * (t + 1) - β := by ring
    have h2 : β * (t + 1 + 1) = β * (t + 1) + β := by ring
    simp only [hf, h1, h2, sin_sub, sin_add]
    ring
  -- The sine vanishes at `-1` and at `n`.
  have hleft : f (-1) = 0 := by simp [hf]
  have hright : f n = 0 := by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have : β * ((n : ℝ) + 1) = j * π := by rw [hβ]; field_simp
    simp only [hf, this, sin_nat_mul_pi]
  have hv (y : Fin n) : pathSinVec n j y = f y := rfl
  rw [adjMatrix_mulVec_apply, sum_neighborFinset_pathGraph, Pi.smul_apply, smul_eq_mul, hv]
  have hx := x.isLt
  split_ifs with h0 h1 <;> (try simp only [hv]) <;> push_cast
  · rw [Nat.cast_sub (by omega)]; push_cast
    linarith [hrec x]
  · have hxn : (x : ℝ) + 1 = n := by norm_cast; omega
    rw [Nat.cast_sub (by omega)]; push_cast
    have := hrec x
    rw [hxn, hright] at this
    linarith
  · have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have := hrec x
    rw [hx0, zero_sub, hleft] at this
    rw [hx0]
    linarith
  · have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have hn1 : (n : ℝ) = 1 := by norm_cast; omega
    have := hrec x
    rw [hx0, zero_sub, hleft, zero_add, zero_add, show f 1 = f n by rw [hn1], hright] at this
    rw [hx0]
    linarith

/-- The sine vector is nonzero for `1 ≤ j ≤ n`: its value at the first vertex is
`sin (π j / (n + 1)) > 0`. -/
theorem pathSinVec_ne_zero {n j : ℕ} (hj0 : 1 ≤ j) (hjn : j ≤ n) : pathSinVec n j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [pathSinVec, Nat.cast_zero, zero_add, mul_one, Pi.zero_apply] at h0
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpos : 0 < π * j / (n + 1) := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    positivity
  have hlt : π * j / (n + 1) < π := by
    rw [div_lt_iff₀ hn]
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    nlinarith [pi_pos]
  linarith [sin_pos_of_pos_of_lt_pi hpos hlt]

/-- **The adjacency spectrum of the path** (Brouwer–Haemers, §1.4.4): `A(Pₙ)` has the `n` simple
eigenvalues `2 cos (π j / (n + 1))` for `j = 1, …, n`. -/
theorem adjSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).adjSpectrum =
      univ.val.map fun j : Fin n ↦ 2 * cos (π * ((j : ℕ) + 1 : ℕ) / (n + 1)) := by
  set g : Fin n → ℝ := fun j ↦ 2 * cos (π * ((j : ℕ) + 1 : ℕ) / (n + 1)) with hg
  have hmem (j : Fin n) : g j ∈ (pathGraph n).adjSpectrum := by
    rw [mem_adjSpectrum_iff, ← spectrum_mulVecLin]
    refine Module.End.HasEigenvalue.mem_spectrum
      (Module.End.hasEigenvalue_of_hasEigenvector (x := pathSinVec n ((j : ℕ) + 1)) ⟨?_, ?_⟩)
    · rw [Module.End.mem_genEigenspace_one, mulVecLin_apply]
      exact adjMatrix_pathGraph_mulVec_sin n ((j : ℕ) + 1)
    · exact pathSinVec_ne_zero (by omega) j.isLt
  have hinj : Function.Injective g := by
    intro a b hab
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hI (k : Fin n) : π * ((k : ℕ) + 1 : ℕ) / (n + 1) ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ k.isLt.le
      nlinarith [pi_pos]
    have hc : cos (π * ((a : ℕ) + 1 : ℕ) / (n + 1)) =
        cos (π * ((b : ℕ) + 1 : ℕ) / (n + 1)) := by
      simp only [hg] at hab; linarith
    have := injOn_cos (hI a) (hI b) hc
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_pos.ne'] at this
    exact Fin.ext (Nat.succ_injective (by exact_mod_cast this))
  have hnodup : (univ.val.map g).Nodup := (univ.nodup).map hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro θ hθ
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hθ
  exact hmem j

end SimpleGraph
