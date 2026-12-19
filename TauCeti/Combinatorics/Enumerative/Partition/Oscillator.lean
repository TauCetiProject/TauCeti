/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Data.Finsupp.Multiset

/-! Oscillator multiplicities are native positive partitions, in every degree.
This is a prerequisite for VertexOperatorAlgebras 0.3d and AffineLieAlgebras A7.1.
Contribution by jcguu95@gmail.com, aided by Muse Spark and Codex. -/
public section
noncomputable section
namespace Nat.Partition

/-- Oscillator multiplicities give an existing positive partition of their creation weight. -/
def ofOscillatorMultiplicity (d : ℕ →₀ ℕ) :
    Nat.Partition (Finsupp.weight (fun j : ℕ => j + 1) d) where
  parts := d.toMultiset.map Nat.succ
  parts_pos := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hj
    exact Nat.succ_pos i
  parts_sum := by
    rw [Finsupp.sum_map_toMultiset]
    rfl

/-- The oscillator multiplicity of a native partition shifts its positive parts down by one. -/
def oscillatorMultiplicity {n : ℕ} (p : Nat.Partition n) : ℕ →₀ ℕ :=
  (p.parts.map Nat.pred).toFinsupp

/-- Recovering oscillator multiplicities from their native partition is an actual inverse. -/
theorem oscillatorMultiplicity_ofOscillatorMultiplicity (d : ℕ →₀ ℕ) :
    oscillatorMultiplicity (ofOscillatorMultiplicity d) = d := by
  rw [oscillatorMultiplicity, ofOscillatorMultiplicity]
  simp only [Multiset.map_map, Function.comp_def, Nat.pred_succ, Multiset.map_id',
    Finsupp.toMultiset_toFinsupp]

/-- Recovering a native partition restores its actual multiset of positive parts. -/
theorem ofOscillatorMultiplicity_oscillatorMultiplicity_parts {n : ℕ} (p : Nat.Partition n) :
    (ofOscillatorMultiplicity (oscillatorMultiplicity p)).parts = p.parts := by
  rw [ofOscillatorMultiplicity, oscillatorMultiplicity]
  change (Finsupp.toMultiset (Multiset.toFinsupp (p.parts.map Nat.pred))).map Nat.succ = _
  rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p.parts]
  apply Multiset.map_congr rfl
  intro i hi
  exact Nat.succ_pred_eq_of_pos (p.parts_pos hi)

/-- The inverse multiplicities retain the exact native partition size. -/
theorem weight_oscillatorMultiplicity {n : ℕ} (p : Nat.Partition n) :
    Finsupp.weight (fun j : ℕ => j + 1) (oscillatorMultiplicity p) = n := by
  calc
    _ = (ofOscillatorMultiplicity (oscillatorMultiplicity p)).parts.sum :=
      (ofOscillatorMultiplicity _).parts_sum.symm
    _ = p.parts.sum :=
      congrArg Multiset.sum (ofOscillatorMultiplicity_oscillatorMultiplicity_parts p)
    _ = n := p.parts_sum

/-- All oscillator multiplicities are genuinely equivalent to native size-indexed partitions. -/
def oscillatorEquiv : (ℕ →₀ ℕ) ≃ Σ n : ℕ, Nat.Partition n where
  toFun d := ⟨Finsupp.weight (fun j : ℕ => j + 1) d, ofOscillatorMultiplicity d⟩
  invFun p := oscillatorMultiplicity p.2
  left_inv := oscillatorMultiplicity_ofOscillatorMultiplicity
  right_inv p := by
    have hinj : Function.Injective (fun q : Σ n : ℕ, Nat.Partition n => q.2.parts) := by
      rintro ⟨n, p⟩ ⟨m, q⟩ h
      change p.parts = q.parts at h
      have hn : n = m := by rw [← p.parts_sum, ← q.parts_sum, h]
      cases hn
      congr 1
      exact Nat.Partition.ext h
    exact hinj (ofOscillatorMultiplicity_oscillatorMultiplicity_parts p.2)

/-- The size coordinate of the multiplicity equivalence is its positive creation weight. -/
theorem oscillatorEquiv_size (d : ℕ →₀ ℕ) :
    (oscillatorEquiv d).1 = Finsupp.weight (fun j : ℕ => j + 1) d := by
  simp only [oscillatorEquiv, Equiv.coe_fn_mk]

end Nat.Partition
