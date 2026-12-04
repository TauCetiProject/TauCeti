/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.LatticePath.Basic
import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Crossing of north-east lattice paths

A crossing from south-east to north-west forces two north-east lattice paths to share a vertex
(`TauCeti.LatticePath.exists_common_vertex_of_crossing`). This is the crossing step in the
Lindström–Gessel–Viennot argument for nonintersecting path families.
-/

public section

namespace TauCeti

namespace LatticePath

variable {a b c d : ℤ}

/-- If `p` starts weakly south-east of `q.start` and finishes weakly north-west of
`q.finish`, their level ranges overlap. -/
theorem max_le_min_of_crossing (p : LatticePath a b) (q : LatticePath c d)
    (hstartX : q.start.1 ≤ p.start.1) (hstartY : p.start.2 ≤ q.start.2)
    (hfinishX : p.finish.1 ≤ q.finish.1) (hfinishY : q.finish.2 ≤ p.finish.2) :
    max a c ≤ min b d := by
  have hps := p.start_level
  have hqs := q.start_level
  have hpf := p.finish_level
  have hqf := q.finish_level
  have ⟨hpX, hpY⟩ := Prod.le_def.mp p.start_le_finish
  have ⟨hqX, hqY⟩ := Prod.le_def.mp q.start_le_finish
  omega

/-- North-east lattice paths `p` and `q` share a vertex if `p` starts weakly south-east of
`q.start` and finishes weakly north-west of `q.finish`. -/
theorem exists_common_vertex_of_crossing (p : LatticePath a b) (q : LatticePath c d)
    (hstartX : q.start.1 ≤ p.start.1) (hstartY : p.start.2 ≤ q.start.2)
    (hfinishX : p.finish.1 ≤ q.finish.1) (hfinishY : q.finish.2 ≤ p.finish.2) :
    ∃ i j, p.vertex i = q.vertex j := by
  have hoverlap := p.max_le_min_of_crossing q hstartX hstartY hfinishX hfinishY
  let s : Set.Icc (max a c) (min b d) := ⟨_, le_rfl, hoverlap⟩
  let t : Set.Icc (max a c) (min b d) := ⟨_, hoverlap, le_rfl⟩
  let ip := Set.inclusion (Set.Icc_subset_Icc (le_max_left a c) (min_le_left b d))
  let iq := Set.inclusion (Set.Icc_subset_Icc (le_max_right a c) (min_le_right b d))
  let f (i) : ℤ := (p.vertex (ip i)).1 - (q.vertex (iq i)).1
  have hs : 0 ≤ f s := by
    have he := (p.level (ip s)).trans (q.level (iq s)).symm
    dsimp only [f]
    rcases le_total a c with h | h
    · -- At `q.start`, use the start x-bound and monotonicity of the x-coordinate of `p`.
      have hqs : iq s = ⟨c, le_rfl, q.le⟩ := Subtype.ext (max_eq_right h)
      rw [hqs, vertex_left]
      exact Int.sub_nonneg_of_le (hstartX.trans (Prod.le_def.mp (p.start_le_vertex (ip s))).1)
    · -- At `p.start`, use the start y-bound and monotonicity of the y-coordinate of `q`.
      have hps : ip s = ⟨a, le_rfl, p.le⟩ := Subtype.ext (max_eq_left h)
      have hqy := (Prod.le_def.mp (q.start_le_vertex (iq s))).2
      rw [hps, vertex_left] at he ⊢
      omega
  have ht : f t ≤ 0 := by
    have he := (p.level (ip t)).trans (q.level (iq t)).symm
    dsimp only [f]
    rcases le_total b d with h | h
    · -- At `p.finish`, use the finish y-bound and the upper y-bound along `q`.
      have hpf : ip t = ⟨b, p.le, le_rfl⟩ := Subtype.ext (min_eq_left h)
      have hqy := (Prod.le_def.mp (q.vertex_le_finish (iq t))).2
      rw [hpf, vertex_right] at he ⊢
      omega
    · -- At `q.finish`, use the finish x-bound and the upper x-bound along `p`.
      have hqf : iq t = ⟨d, q.le, le_rfl⟩ := Subtype.ext (min_eq_right h)
      rw [hqf, vertex_right]
      exact Int.sub_nonpos_of_le ((Prod.le_def.mp (p.vertex_le_finish (ip t))).1.trans hfinishX)
  have hstep (i j : Set.Icc (max a c) (min b d)) (h : (j : ℤ) = i + 1) : f i ≤ f j + 1 := by
    have hp := (p.step (ip i) (ip j) h).1
    have hq := (q.step (iq i) (iq j) h).2
    dsimp only [f]
    omega
  obtain ⟨i, hi⟩ := exists_eq_of_le_add_one hoverlap f hs ht hstep
  have he := (p.level (ip i)).trans (q.level (iq i)).symm
  dsimp only [f] at hi
  exact ⟨ip i, iq i, Prod.ext (by omega) (by omega)⟩

end LatticePath
end TauCeti
