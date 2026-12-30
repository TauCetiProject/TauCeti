/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Balanced separators and separations

Give the vertices of a finite graph `G` nonnegative weights with total `W`. A set `X` of vertices
all of whose flaps have weight at most `2 * W / 3` is the same as the common part `A ∩ B` of two
sets `A` and `B` that cover the vertices, have no edge between `A \ B` and `B \ A`, and leave weight
at most `2 * W / 3` in each of these two differences.

Given `X`, a flap of weight at least `W / 3` can be taken as one side. If there is none, flaps are
collected on one side until their weight reaches `W / 3` or no flap is left.

## Main results

* `SimpleGraph.forall_isFlap_finsum_le_iff_exists_separation`: for nonnegative weights with total
  `W`, every `X`-flap has weight at most `2 * W / 3` if and only if `X = A ∩ B` for sets `A` and `B`
  that cover the vertices, have no edge between `A \ B` and `B \ A`, and leave weight at most
  `2 * W / 3` in each of these differences.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Section 1.
-/

public section

open Set TauCeti

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w : V → ℝ} {X : Set V}

/-- For nonnegative weights, if every `X`-flap has at most two thirds of the total weight, then the
`X`-flaps can be divided into two classes with at most two thirds of the total weight each. Here `T`
is the union of the first class. -/
private theorem exists_closed_finsum_le (hw : 0 ≤ w)
    (hX : ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ 2 * (∑ᶠ v, w v) / 3) :
    ∃ T, Disjoint X T ∧ (∀ u ∈ T, ∀ v ∉ X, G.Adj u v → v ∈ T) ∧
      ∑ᶠ v ∈ T, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ (X ∪ T)ᶜ, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  have hW : 0 ≤ ∑ᶠ v, w v := finsum_nonneg hw
  -- It suffices that the first class has at least one third of the total weight.
  have hcompl {T : Set V} (hT : (∑ᶠ v, w v) / 3 ≤ ∑ᶠ v ∈ T, w v) :
      ∑ᶠ v ∈ (X ∪ T)ᶜ, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
    linarith [finsum_mem_le_finsum_mem_of_subset (compl_subset_compl.mpr
        (subset_union_right (s := X) (t := T))) (toFinite _) fun v _ ↦ hw v,
      finsum_mem_add_finsum_mem_compl (f := w) (toFinite _) T]
  by_cases hC : ∃ C, G.IsFlap X C ∧ (∑ᶠ v, w v) / 3 ≤ ∑ᶠ v ∈ C, w v
  · obtain ⟨C, hC, hCw⟩ := hC
    exact ⟨C, hC.disjoint, fun u hu v hv huv ↦ hC.mem_of_adj hu huv hv, hX C hC, hcompl hCw⟩
  push Not at hC
  obtain ⟨T, -, hT⟩ := (toFinite {T : Set V | Disjoint X T ∧
    (∀ u ∈ T, ∀ v ∉ X, G.Adj u v → v ∈ T) ∧ ∑ᶠ v ∈ T, w v ≤ 2 * (∑ᶠ v, w v) / 3}).exists_le_maximal
      (a := ∅) ⟨disjoint_empty X, by simp, by simpa using by positivity⟩
  obtain ⟨hXT, hadj, hTw⟩ := hT.prop
  refine ⟨T, hXT, hadj, hTw, ?_⟩
  obtain hempty | ⟨v, hv⟩ := (X ∪ T)ᶜ.eq_empty_or_nonempty
  · rw [hempty, finsum_mem_empty]
    positivity
  simp only [mem_compl_iff, mem_union, not_or] at hv
  -- A flap outside `T` can be added to `T` unless `T` is heavy already.
  obtain ⟨C, hCX, hvC⟩ := exists_isFlap_superset (G := G) (S := {v}) .of_subsingleton
    (disjoint_singleton_right.mpr hv.1)
  refine hcompl (not_lt.mp fun hlt ↦ hv.2 (hT.le_of_ge (y := T ∪ C)
    ⟨disjoint_union_right.mpr ⟨hXT, hCX.disjoint⟩, ?_, ?_⟩ subset_union_left (.inr (hvC rfl))))
  · rintro u (hu | hu) x hx hux
    exacts [.inl (hadj u hu x hx hux), .inr (hCX.mem_of_adj hu hux hx)]
  · linarith [finsum_mem_union_le (s := T) (t := C) (toFinite _) (toFinite _) fun v _ ↦ hw v,
      hC C hCX]

/-- For nonnegative weights on a finite vertex set, every `X`-flap has at most two thirds of the
total weight if and only if `X = A ∩ B` for sets `A` and `B` that cover all vertices, have no edge
between `A \ B` and `B \ A`, and leave at most two thirds of the total weight in each of these
differences. -/
theorem forall_isFlap_finsum_le_iff_exists_separation (hw : 0 ≤ w) :
    (∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ 2 * (∑ᶠ v, w v) / 3) ↔
      ∃ A B : Set V, A ∪ B = univ ∧ A ∩ B = X ∧ (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
        ∑ᶠ v ∈ A \ B, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ B \ A, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  constructor
  · intro hX
    obtain ⟨T, hXT, hadj, h₁, h₂⟩ := exists_closed_finsum_le hw hX
    have hT : (X ∪ T) \ Tᶜ = T := by
      rw [sdiff_compl, inter_eq_right.mpr subset_union_right]
    have hT' : Tᶜ \ (X ∪ T) = (X ∪ T)ᶜ := by
      rw [sdiff_eq, inter_eq_right.mpr (compl_subset_compl.mpr subset_union_right)]
    refine ⟨X ∪ T, Tᶜ, by simp [union_assoc], ?_, ?_, hT.symm ▸ h₁, hT'.symm ▸ h₂⟩
    · rw [← sdiff_eq, union_sdiff_right, hXT.sdiff_eq_left]
    · rw [hT, hT']
      exact fun a ha b hb hab ↦ hb (.inr (hadj a ha b (fun h ↦ hb (.inl h)) hab))
  · rintro ⟨A, B, hAB, rfl, hadj, h₁, h₂⟩ C hC
    obtain ⟨u, hu⟩ := hC.nonempty
    -- A connected set avoiding `A ∩ B` that meets `A \ B` lies in `A \ B`, and similarly for `B`.
    have key {A B : Set V} (hAB : A ∪ B = univ) (hC : G.IsFlap (A ∩ B) C)
        (hadj : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) (huA : u ∈ A \ B) : C ⊆ A \ B := fun v hv ↦
      (hC.connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩).imp_of_adj (p := fun x : C ↦ x.val ∈ A \ B)
        (fun a b hab ha ↦ by
          have hb := hC.disjoint.notMem_of_mem_right b.property
          have hb' : b.val ∈ A ∪ B := hAB ▸ mem_univ _
          have := hadj a ha b
          have hab : G.Adj a b := induce_adj.mp hab
          grind) huA
    have hu' := hC.disjoint.notMem_of_mem_right hu
    have hmono {D : Set V} (h : C ⊆ D) : ∑ᶠ v ∈ C, w v ≤ ∑ᶠ v ∈ D, w v :=
      finsum_mem_le_finsum_mem_of_subset h (toFinite _) fun v _ ↦ hw v
    obtain huA | huB := hAB.symm.subset (mem_univ u)
    · exact (hmono (key hAB hC hadj ⟨huA, fun h ↦ hu' ⟨huA, h⟩⟩)).trans h₁
    · exact (hmono (key (union_comm A B ▸ hAB) (inter_comm A B ▸ hC)
        (fun a ha b hb hab ↦ hadj b hb a ha hab.symm) ⟨huB, fun h ↦ hu' ⟨h, huB⟩⟩)).trans h₂

end SimpleGraph
