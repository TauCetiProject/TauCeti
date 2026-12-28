/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Haven
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The separator theorem for graphs without a complete minor

Let `G` be a graph on `n` vertices without a complete minor on `h` vertices, that is, without a
covey of `h` members, and give its vertices nonnegative weights with total `W`. The theorem of Alon,
Seymour and Thomas states that at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices can be deleted so that
every component of the rest has weight at most `W / 2`.

If no such set exists, then every set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices has a flap
of weight more than `W / 2`. Two such flaps would meet, so it is unique, and these heavy flaps form
a haven. A haven of this order gives a covey with `h` members.

The theorem is also stated for separations: the vertices are covered by two sets `A` and `B` with
no edge between `A \ B` and `B \ A`, each of these two differences has weight at most `2 * W / 3`,
and `A ∩ B` has at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices.

## Main results

* `SimpleGraph.exists_forall_isFlap_finsum_le_half`: the separator theorem, for flaps.
* `SimpleGraph.forall_isFlap_finsum_le_iff_exists_separation`: every `X`-flap has weight at most
  `2 * W / 3` if and only if `X = A ∩ B` for a separation as above.
* `SimpleGraph.exists_separation_finsum_le`: the separator theorem, for separations.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Theorem 1.2 and Proposition 1.3.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w : V → ℝ} {X C D : Set V}

private theorem finsum_mem_mono (hw : 0 ≤ w) (h : C ⊆ D) : ∑ᶠ v ∈ C, w v ≤ ∑ᶠ v ∈ D, w v := by
  rw [finsum_mem_def, finsum_mem_def]
  exact finsum_le_finsum (toFinite _) (toFinite _) (indicator_le_indicator_of_subset h hw)

private theorem finsum_mem_add_finsum_mem_compl (w : V → ℝ) (C : Set V) :
    ∑ᶠ v ∈ C, w v + ∑ᶠ v ∈ Cᶜ, w v = ∑ᶠ v, w v := by
  rw [← finsum_mem_union disjoint_compl_right (toFinite _) (toFinite _), union_compl_self,
    finsum_mem_univ]

private theorem finsum_mem_union_le (hw : 0 ≤ w) (C D : Set V) :
    ∑ᶠ v ∈ C ∪ D, w v ≤ ∑ᶠ v ∈ C, w v + ∑ᶠ v ∈ D, w v := by
  rw [← finsum_mem_union_inter (toFinite C) (toFinite D)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ hw v)

/-- Two sets containing more than half of the total weight each have a common vertex. -/
private theorem inter_nonempty_of_half_lt (hw : 0 ≤ w) (hC : (∑ᶠ v, w v) / 2 < ∑ᶠ v ∈ C, w v)
    (hD : (∑ᶠ v, w v) / 2 < ∑ᶠ v ∈ D, w v) : (C ∩ D).Nonempty := by
  by_contra h
  have h₁ : D ⊆ Cᶜ := subset_compl_iff_disjoint_left.mpr
    (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
  linarith [finsum_mem_mono hw h₁, finsum_mem_add_finsum_mem_compl w C]

/-- **The separator theorem of Alon, Seymour and Thomas**. Let `G` be a graph on `n` vertices
without a covey of `h` members, that is, without a complete minor on `h` vertices. For every
nonnegative weight on the vertices, there is a set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)`
vertices such that every `X`-flap contains at most half of the total weight. -/
theorem exists_forall_isFlap_finsum_le_half {h : ℕ} (hG : ¬∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h)
    (hw : 0 ≤ w) : ∃ X : Set V, (X.ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  by_contra! hX
  choose! β hβ using hX
  refine hG (IsHaven.exists_isCovey_card_eq (β := β)
    ⟨fun X _ hX ↦ (hβ X hX).1, fun X Y hXY _ hY ↦ ?_⟩)
  have hX := (Nat.cast_le.mpr (ncard_le_ncard hXY)).trans hY
  -- The flap of `X` containing `β Y` is heavy, so it is `β X`.
  obtain ⟨D, hD, hYD⟩ := (hβ Y hY).1.exists_superset hXY
  exact (hβ X hX).1.eq_of_inter_nonempty hD (inter_nonempty_of_half_lt hw (hβ X hX).2
    ((hβ Y hY).2.trans_le (finsum_mem_mono hw hYD))) ▸ hYD

/-- If every `X`-flap has at most two thirds of the total weight, then the `X`-flaps can be divided
into two classes with at most two thirds of the total weight each. Here `T` is the union of the
first class. -/
private theorem exists_closed_finsum_le (hw : 0 ≤ w)
    (hX : ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ 2 * (∑ᶠ v, w v) / 3) :
    ∃ T, Disjoint X T ∧ (∀ u ∈ T, ∀ v ∉ X, G.Adj u v → v ∈ T) ∧
      ∑ᶠ v ∈ T, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ (X ∪ T)ᶜ, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  have hW : 0 ≤ ∑ᶠ v, w v := finsum_nonneg hw
  -- It suffices that the first class has at least one third of the total weight.
  have hcompl {T : Set V} (hT : (∑ᶠ v, w v) / 3 ≤ ∑ᶠ v ∈ T, w v) :
      ∑ᶠ v ∈ (X ∪ T)ᶜ, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
    linarith [finsum_mem_mono hw (compl_subset_compl.mpr (subset_union_right (s := X) (t := T))),
      finsum_mem_add_finsum_mem_compl w T]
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
  · linarith [finsum_mem_union_le hw T C, hC C hCX]

/-- Every `X`-flap has at most two thirds of the total weight if and only if `X = A ∩ B` for sets
`A` and `B` that cover all vertices, have no edge between `A \ B` and `B \ A`, and leave at most
two thirds of the total weight in each of these differences. -/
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
    obtain huA | huB := hAB.symm.subset (mem_univ u)
    · exact (finsum_mem_mono hw (key hAB hC hadj ⟨huA, fun h ↦ hu' ⟨huA, h⟩⟩)).trans h₁
    · exact (finsum_mem_mono hw (key (union_comm A B ▸ hAB) (inter_comm A B ▸ hC)
        (fun a ha b hb hab ↦ hadj b hb a ha hab.symm) ⟨huB, fun h ↦ hu' ⟨h, huB⟩⟩)).trans h₂

/-- **The separator theorem of Alon, Seymour and Thomas**, for separations. Let `G` be a graph on
`n` vertices without a covey of `h` members, that is, without a complete minor on `h` vertices. For
every nonnegative weight on the vertices, the vertices are covered by two sets `A` and `B` with at
most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B` and `B \ A`, and with
at most two thirds of the total weight in each of these differences. -/
theorem exists_separation_finsum_le {h : ℕ} (hG : ¬∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : 0 ≤ w) :
    ∃ A B : Set V, A ∪ B = univ ∧ ((A ∩ B).ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ B \ A, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  obtain ⟨X, hcard, hX⟩ := exists_forall_isFlap_finsum_le_half hG hw
  have hW : 0 ≤ ∑ᶠ v, w v := finsum_nonneg hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (forall_isFlap_finsum_le_iff_exists_separation hw).mp
    fun C hC ↦ (hX C hC).trans (by linarith)
  exact ⟨A, B, hAB, hcard, h⟩

end SimpleGraph
