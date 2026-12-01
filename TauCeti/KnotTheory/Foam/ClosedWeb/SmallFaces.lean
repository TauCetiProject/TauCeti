/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Faces
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Simple digon and square boundaries in closed webs

In a loopless trivalent rotation system, a face of length two or four visits each
of its vertices and edges exactly once. Thus the small faces found by the Euler
argument in a compatibly planar `{1,2}`-labelled web give actual digons and squares,
rather than merely short boundary walks. Parallel edges are allowed: a digon has
two distinct edges with the same two endpoints.

The proof uses edge-end occurrences throughout. At a repeated vertex of a square,
its two incoming and two outgoing ends would be four distinct ends, contradicting
trivalence. No assumption that the whole graph is simple or connected is needed.
These are combinatorial local configurations; no foam relation or orientation type
of square is inferred.

The rotation conventions follow Goertz–Marino–Wedrich, *Monoidal 2-categories from
foam evaluation*, arXiv:2602.11120v1, Definition 3.4. Digons and squares are the local
configurations used in the planar reduction of Carpentier, *From planar graphs to
embedded graphs*, arXiv:math/0005128v1, Lemma 2.
-/

public section

namespace TauCeti.ClosedWeb

open Function Equiv

variable (W : ClosedWeb)

/-- Enumerating a face through one full period turns face traversal into cyclic successor. -/
theorem facePerm_iterate_finRotate (d : W.End) {n : ℕ}
    (hp : minimalPeriod W.facePerm d = n) (i : Fin n) :
    W.facePerm (W.facePerm^[i.val] d) = W.facePerm^[(finRotate n i).val] d := by
  subst n
  have := i.neZero
  rw [← iterate_succ_apply' W.facePerm, finRotate_apply, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod, iterate_mod_minimalPeriod_eq]

private theorem incident_opposite_ne_of_four_cycle
    (d₀ d₁ d₂ d₃ : W.End)
    (h₀ : W.facePerm d₀ = d₁) (h₁ : W.facePerm d₁ = d₂)
    (h₂ : W.facePerm d₂ = d₃) (h₃ : W.facePerm d₃ = d₀)
    (hne : d₀ ≠ d₂) : W.incident d₀ ≠ W.incident d₂ := by
  intro hv
  have hrot (d : W.End) : W.rotation (W.endSwap d) ≠ W.endSwap d :=
    W.rotation_ne_self _
  have h₁₃ : d₁ ≠ d₃ := by
    intro h
    exact hne (W.facePerm.injective (h₀.trans (h.trans h₂.symm)))
  have hb₀ : d₁ ≠ W.endSwap d₀ := by rw [← h₀, facePerm_apply]; exact hrot _
  have hb₁ : d₂ ≠ W.endSwap d₁ := by rw [← h₁, facePerm_apply]; exact hrot _
  have hb₂ : d₃ ≠ W.endSwap d₂ := by rw [← h₂, facePerm_apply]; exact hrot _
  have hb₃ : d₀ ≠ W.endSwap d₃ := by rw [← h₃, facePerm_apply]; exact hrot _
  let ds : Fin 4 → W.End := ![d₀, d₂, W.endSwap d₁, W.endSwap d₃]
  have ht₁ := W.endSwap_involutive d₁
  have ht₃ := W.endSwap_involutive d₃
  have hds : Injective ds := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [ds, Matrix.cons_val_zero', Matrix.cons_val_succ'] at hij ⊢ <;>
      grind [W.endSwap.injective]
  have hi : ∀ i, W.incident (ds i) = W.incident d₀ := by
    intro i
    fin_cases i <;> simp only [ds] <;> dsimp
    · exact hv.symm
    · have h := congrArg W.incident h₁
      simpa only [facePerm_apply, incident_rotation] using h.trans hv.symm
    · have h := congrArg W.incident h₃
      simpa only [facePerm_apply, incident_rotation] using h
  have hinj : Injective (fun i : Fin 4 ↦ (⟨ds i, hi i⟩ :
      {d : W.End // W.incident d = W.incident d₀})) :=
    fun _ _ h ↦ hds (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective _ hinj
  rw [W.card_incident] at this
  norm_num at this

/-- A four-step face cycle with distinct ends and no loop along its boundary has four distinct
vertices. The graph may have parallel edges or loops elsewhere and need not be planar. -/
theorem incident_injective_of_four_cycle
    (ds : Fin 4 → W.End)
    (hloop : ∀ i, W.incident (W.endSwap (ds i)) ≠ W.incident (ds i))
    (hd : Injective ds)
    (hs : ∀ i, W.facePerm (ds i) = ds (finRotate 4 i)) :
    Injective (W.incident ∘ ds) := by
  have hadj (i : Fin 4) : W.incident (ds (finRotate 4 i)) ≠ W.incident (ds i) := by
    rw [← hs]
    exact W.incident_facePerm_ne _ (hloop i)
  have h02 := W.incident_opposite_ne_of_four_cycle (ds 0) (ds 1) (ds 2) (ds 3)
    (by simpa using hs 0) (by simpa using hs 1) (by simpa using hs 2)
    (by simpa using hs 3) (hd.ne (by decide))
  have h13 := W.incident_opposite_ne_of_four_cycle (ds 1) (ds 2) (ds 3) (ds 0)
    (by simpa using hs 1) (by simpa using hs 2) (by simpa using hs 3)
    (by simpa using hs 0) (hd.ne (by decide))
  have h01 := hadj 0
  have h12 := hadj 1
  have h23 := hadj 2
  have h30 := hadj 3
  simp only [finRotate_apply] at h01 h12 h23 h30
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [comp_apply]

/-- A face cycle of length two or four with no loop along its boundary visits distinct vertices.
Indices start at any chosen end and run through one full period; loops elsewhere are allowed. -/
theorem incident_iterate_facePerm_injective
    (d : W.End) {n : ℕ}
    (hloop : ∀ i : Fin n,
      W.incident (W.endSwap (W.facePerm^[i.val] d)) ≠ W.incident (W.facePerm^[i.val] d))
    (hn : n = 2 ∨ n = 4)
    (hp : minimalPeriod W.facePerm d = n) :
    Injective (fun i : Fin n ↦ W.incident (W.facePerm^[i.val] d)) := by
  have hd : Injective (fun i : Fin n ↦ W.facePerm^[i.val] d) := by
    intro i j h
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (hp ▸ i.isLt) (hp ▸ j.isLt) h)
  rcases hn with rfl | rfl
  · have hadj := W.incident_facePerm_ne d (hloop 0)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · apply W.incident_injective_of_four_cycle _ hloop hd
    exact W.facePerm_iterate_finRotate d hp

/-- A face boundary visiting distinct vertices uses distinct interval edges. This applies
at every length, including to multigraphs with parallel edges. -/
theorem edge_injective_of_face_cycle {n : ℕ} (ds : Fin n → W.End)
    (hs : ∀ i, W.facePerm (ds i) = ds (finRotate n i))
    (hv : Injective (W.incident ∘ ds)) : Injective (Prod.fst ∘ ds) := by
  intro i j hij
  by_cases he : ds i = ds j
  · exact hv (congrArg W.incident he)
  have hswap : ds j = W.endSwap (ds i) := by
    rw [endSwap_apply]
    refine Prod.ext (by exact hij.symm) ?_
    cases hbi : (ds i).2 <;> cases hbj : (ds j).2 <;>
      simp_all [Prod.ext_iff, comp_apply]
  have hj : finRotate n i = j := hv (by
    simp only [comp_apply, ← hs, facePerm_apply, incident_rotation, hswap])
  have hfix : W.rotation (ds j) = ds j := by
    simpa only [facePerm_apply, hj, ← hswap] using hs i
  exact (W.rotation_ne_self (ds j) hfix).elim

/-- A face of length two or four with no loop along its boundary uses distinct interval edges.
Loops elsewhere in the web are allowed. -/
theorem edge_iterate_facePerm_injective
    (d : W.End) {n : ℕ}
    (hloop : ∀ i : Fin n,
      W.incident (W.endSwap (W.facePerm^[i.val] d)) ≠ W.incident (W.facePerm^[i.val] d))
    (hn : n = 2 ∨ n = 4)
    (hp : minimalPeriod W.facePerm d = n) :
    Injective (fun i : Fin n ↦ (W.facePerm^[i.val] d).1) := by
  apply W.edge_injective_of_face_cycle (fun i : Fin n ↦ W.facePerm^[i.val] d) _
    (W.incident_iterate_facePerm_injective d hloop hn hp)
  exact W.facePerm_iterate_finRotate d hp

/-- Every compatibly planar bipartite closed web with vertices has a digon or square face
whose cyclic boundary visits distinct vertices and uses distinct interval edges. -/
theorem IsCompatiblyPlanar.exists_simple_face (h : W.IsCompatiblyPlanar)
    (c : W.Vertex → Bool)
    (hc : ∀ d : W.End, c (W.incident (W.endSwap d)) = !(c (W.incident d)))
    [Nonempty W.Vertex] :
    ∃ (n : ℕ) (d : W.End), (n = 2 ∨ n = 4) ∧ minimalPeriod W.facePerm d = n ∧
      Injective (fun i : Fin n ↦ W.incident (W.facePerm^[i.val] d)) ∧
      Injective (fun i : Fin n ↦ (W.facePerm^[i.val] d).1) := by
  obtain ⟨f, hf⟩ := h.exists_faceLength_two_or_four W c hc
  obtain ⟨d, rfl⟩ := W.faceOfEnd_surjective f
  rw [faceLength_faceOfEnd] at hf
  have hloop (d : W.End) : W.incident (W.endSwap d) ≠ W.incident d := by
    intro heq
    have hb := hc d
    rw [heq] at hb
    simp at hb
  exact ⟨_, d, hf, rfl,
    W.incident_iterate_facePerm_injective d (fun _ ↦ hloop _) hf rfl,
    W.edge_iterate_facePerm_injective d (fun _ ↦ hloop _) hf rfl⟩

end TauCeti.ClosedWeb

namespace TauCeti.LabeledClosedWeb

open Function

/-- Every compatibly planar `{1,2}`-labelled web with vertices has a genuine digon or
square face: its cyclic boundary has distinct vertices and distinct interval edges.
Neither connectedness nor simplicity of the whole web is assumed. -/
theorem exists_simple_face_of_one_or_two (W : LabeledClosedWeb ℕ)
    (hl : ∀ e, W.edgeLabel e = 1 ∨ W.edgeLabel e = 2)
    (hp : W.toClosedWeb.IsCompatiblyPlanar) [Nonempty W.Vertex] :
    ∃ (n : ℕ) (d : W.End), (n = 2 ∨ n = 4) ∧
      minimalPeriod W.toClosedWeb.facePerm d = n ∧
      Injective (fun i : Fin n ↦ W.incident (W.toClosedWeb.facePerm^[i.val] d)) ∧
      Injective (fun i : Fin n ↦ (W.toClosedWeb.facePerm^[i.val] d).1) :=
  ClosedWeb.IsCompatiblyPlanar.exists_simple_face W.toClosedWeb hp
    (fun v ↦ (W.ends (v, 0)).2)
    (fun d ↦ by
      simpa only [ClosedWeb.endSwap_apply] using
        W.orientation_zero_incident_opposite_eq_not_of_one_or_two d
          (fun _ ↦ hl _) (fun _ ↦ hl _))

end TauCeti.LabeledClosedWeb
