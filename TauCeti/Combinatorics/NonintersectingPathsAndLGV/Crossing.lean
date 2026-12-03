/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Set.Basic
import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Crossing of north-east lattice paths

A `TauCeti.LatticePath` is a vertex sequence indexed by the integer levels from its start to
its finish. In `TauCeti.LatticePath.exists_common_vertex_of_crossing`, the difference of the
horizontal coordinates on the common levels cannot change sign without vanishing, by
`Set.Icc.exists_eq_of_step`.
-/

public section

namespace TauCeti

/-- A north-east lattice path with first level `a` and last level `b`. The level of a vertex
is the sum of its coordinates. At consecutive levels the horizontal coordinate increases by zero
or one, so the step is a north or east unit step, respectively. -/
structure LatticePath (a b : ℤ) where
  le : a ≤ b
  /-- The vertex of the path at the given level. -/
  vertex : Set.Icc a b → ℤ × ℤ
  level (i : Set.Icc a b) : (vertex i).1 + (vertex i).2 = i
  step (i j : Set.Icc a b) (h : (j : ℤ) = i + 1) :
    (vertex i).1 ≤ (vertex j).1 ∧ (vertex j).1 ≤ (vertex i).1 + 1

namespace LatticePath

variable {a b c d : ℤ}

/-- The vertex of `p` on its first level. -/
def start (p : LatticePath a b) : ℤ × ℤ :=
  p.vertex ⟨a, le_rfl, p.le⟩

/-- Evaluating a path at its first level gives its start. -/
@[simp] theorem start_def (p : LatticePath a b) : p.start = p.vertex ⟨a, le_rfl, p.le⟩ := by
  rfl

/-- The sum of the coordinates of `p.start` is the first level `a`. -/
theorem start_level (p : LatticePath a b) : p.start.1 + p.start.2 = a :=
  p.level _

/-- The vertex of `p` on its last level. -/
def finish (p : LatticePath a b) : ℤ × ℤ :=
  p.vertex ⟨b, p.le, le_rfl⟩

/-- Evaluating a path at its last level gives its finish. -/
@[simp] theorem finish_def (p : LatticePath a b) : p.finish = p.vertex ⟨b, p.le, le_rfl⟩ := by
  rfl

/-- The sum of the coordinates of `p.finish` is the last level `b`. -/
theorem finish_level (p : LatticePath a b) : p.finish.1 + p.finish.2 = b :=
  p.level _

/-- Both coordinates of a north-east lattice path are nondecreasing. -/
theorem monotone_vertex (p : LatticePath a b) : Monotone p.vertex := by
  intro i j hij
  refine Int.leInduction (motive := fun n hn ↦ ∀ hnb : n ≤ b,
    p.vertex i ≤ p.vertex ⟨n, i.property.1.trans hn, hnb⟩) ?_ ?_ j hij j.property.2
  · intro _
    exact le_rfl
  · intro n hn ih hnb
    let k : Set.Icc a b := ⟨n, i.property.1.trans hn, by omega⟩
    let k' : Set.Icc a b := ⟨n + 1, i.property.1.trans (by omega), hnb⟩
    have hk : (k' : ℤ) = k + 1 := rfl
    have hs := p.step k k' hk
    have h₁ := p.level k
    have h₂ := p.level k'
    have hkk' : p.vertex k ≤ p.vertex k' := Prod.le_def.mpr ⟨hs.1, by omega⟩
    exact (ih k.property.2).trans hkk'

/-- The start vertex is below every vertex of the path. -/
theorem start_le_vertex (p : LatticePath a b) (i : Set.Icc a b) : p.start ≤ p.vertex i := by
  rw [start_def]
  exact p.monotone_vertex (Subtype.mk_le_mk.mpr i.property.1)

/-- Every vertex of the path is below its finish vertex. -/
theorem vertex_le_finish (p : LatticePath a b) (i : Set.Icc a b) : p.vertex i ≤ p.finish := by
  rw [finish_def]
  exact p.monotone_vertex (Subtype.mk_le_mk.mpr i.property.2)

/-- If `p` starts weakly south-east of `q` and finishes weakly north-west of `q`, their
level ranges overlap. -/
theorem level_overlap_of_crossing (p : LatticePath a b) (q : LatticePath c d)
    (hstartX : q.start.1 ≤ p.start.1) (hstartY : p.start.2 ≤ q.start.2)
    (hfinishX : p.finish.1 ≤ q.finish.1) (hfinishY : q.finish.2 ≤ p.finish.2) :
    max a c ≤ min b d := by
  have hp : p.start ≤ p.finish := by
    simpa only [finish_def] using p.start_le_vertex ⟨b, p.le, le_rfl⟩
  have hq : q.start ≤ q.finish := by
    simpa only [finish_def] using q.start_le_vertex ⟨d, q.le, le_rfl⟩
  have hps := p.start_level
  have hqs := q.start_level
  have hpf := p.finish_level
  have hqf := q.finish_level
  have ⟨hpX, hpY⟩ := Prod.le_def.mp hp
  have ⟨hqX, hqY⟩ := Prod.le_def.mp hq
  omega

/-- North-east lattice paths `p` and `q` share a vertex if `p` starts weakly south-east of
`q` and finishes weakly north-west of `q`. -/
theorem exists_common_vertex_of_crossing (p : LatticePath a b) (q : LatticePath c d)
    (hstartX : q.start.1 ≤ p.start.1) (hstartY : p.start.2 ≤ q.start.2)
    (hfinishX : p.finish.1 ≤ q.finish.1) (hfinishY : q.finish.2 ≤ p.finish.2) :
    ∃ i j, p.vertex i = q.vertex j := by
  have hoverlap := p.level_overlap_of_crossing q hstartX hstartY hfinishX hfinishY
  let s : Set.Icc (max a c) (min b d) := ⟨_, le_rfl, hoverlap⟩
  let t : Set.Icc (max a c) (min b d) := ⟨_, hoverlap, le_rfl⟩
  let ip := Set.inclusion (Set.Icc_subset_Icc (le_max_left a c) (min_le_left b d))
  let iq := Set.inclusion (Set.Icc_subset_Icc (le_max_right a c) (min_le_right b d))
  let f (i) : ℤ := (p.vertex (ip i)).1 - (q.vertex (iq i)).1
  have hs : 0 ≤ f s := by
    have he := (p.level (ip s)).trans (q.level (iq s)).symm
    dsimp only [f]
    rcases le_total a c with h | h
    · have hqs : q.vertex (iq s) = q.start := congrArg q.vertex (Subtype.ext (max_eq_right h))
      have hpx : p.start.1 ≤ (p.vertex (ip s)).1 :=
        (Prod.le_def.mp (p.start_le_vertex (ip s))).1
      rw [hqs]
      omega
    · have hps : p.vertex (ip s) = p.start := congrArg p.vertex (Subtype.ext (max_eq_left h))
      have hqy : q.start.2 ≤ (q.vertex (iq s)).2 :=
        (Prod.le_def.mp (q.start_le_vertex (iq s))).2
      rw [hps] at he ⊢
      omega
  have ht : f t ≤ 0 := by
    have he := (p.level (ip t)).trans (q.level (iq t)).symm
    dsimp only [f]
    rcases le_total b d with h | h
    · have hpf : p.vertex (ip t) = p.finish := congrArg p.vertex (Subtype.ext (min_eq_left h))
      have hqy : (q.vertex (iq t)).2 ≤ q.finish.2 :=
        (Prod.le_def.mp (q.vertex_le_finish (iq t))).2
      rw [hpf] at he ⊢
      omega
    · have hqf : q.vertex (iq t) = q.finish := congrArg q.vertex (Subtype.ext (min_eq_right h))
      have hpx : (p.vertex (ip t)).1 ≤ p.finish.1 :=
        (Prod.le_def.mp (p.vertex_le_finish (ip t))).1
      rw [hqf]
      omega
  have hstep (i j : Set.Icc (max a c) (min b d)) (h : (j : ℤ) = i + 1) : f i ≤ f j + 1 := by
    have hp := (p.step (ip i) (ip j) h).1
    have hq := (q.step (iq i) (iq j) h).2
    dsimp only [f]
    omega
  obtain ⟨i, hi⟩ := Set.Icc.exists_eq_of_step f hoverlap hs ht hstep
  have he := (p.level (ip i)).trans (q.level (iq i)).symm
  dsimp only [f] at hi
  exact ⟨ip i, iq i, Prod.ext (by omega) (by omega)⟩

end LatticePath
end TauCeti
