/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Card
public import TauCeti.ModelTheory.RelationalConfiguration.EZero
public import TauCeti.ModelTheory.RelationalConfiguration.GraphClass
public import TauCeti.ModelTheory.RelationalConfiguration.RankBounded

/-!
# Examples: the two readings of the level hypothesis of the Friedman–Stanley obstruction

Hypothesis (a) of `TauCeti.RelationalConfiguration.not_borelComplete_of_rank_bounded` asks the
isomorphic pairs of a level `K_α × K_α` to be measurable for the product of the subtype
σ-algebras. Read in the ambient square of the coding space, it would be a stronger hypothesis.

A Borel reduction `g` of equality on Cantor space to isomorphism on `graphClass` (which is Borel
complete) is injective, so for a non-measurable subset `B` of Cantor space the set
`A = g '' B ⊆ graphClass` is not measurable and its codes are pairwise non-isomorphic. With
`K = graphClass` and the rank `0` on `A` and `1` elsewhere, the level `K_0` is `A`, and the
isomorphic pairs of `A × A` form the diagonal of `A`: measurable in `A × A` for the product of
the subtype σ-algebras, as the preimage of the diagonal of the coding space, and not measurable in
the ambient square, since its preimage under `c ↦ (c, c)` is `A`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory Set TauCeti RelationalConfiguration

namespace TauCeti.Examples.RankBoundedReadings

/-- The rank of the example: `0` on `A` and `1` elsewhere. -/
noncomputable def rankOf (A : Set (RelationalConfiguration Language.graph ℕ))
    (c : RelationalConfiguration Language.graph ℕ) : Ordinal.{0} :=
  open Classical in if c ∈ A then 0 else 1

/-- A non-measurable set of codes of graphs, any two of which are non-isomorphic: the image of a
non-measurable subset of Cantor space under a Borel reduction of equality to `graphClass`. -/
theorem exists_not_measurableSet_pairwise :
    ∃ A ⊆ (graphClass : Set (RelationalConfiguration Language.graph ℕ)), ¬ MeasurableSet A ∧
      ∀ c ∈ A, ∀ d ∈ A, isoSetoid Language.graph ℕ c d → c = d := by
  obtain ⟨g, hg, hiso⟩ := Setoid.borelReducible_iff.1
    (borelReducible_bot_of_borelComplete borelComplete_graphClass)
  have hinj : Function.Injective (fun x ↦ (g x : RelationalConfiguration Language.graph ℕ)) :=
    fun x y hxy ↦ (hiso x y).2 (by
      rw [classIso_apply, show (g x : RelationalConfiguration Language.graph ℕ) = g y from hxy])
  obtain ⟨B, hB⟩ := exists_not_measurableSet_of_continuum_le (X := ℕ → Bool) (by simp)
  refine ⟨(fun x ↦ (g x : RelationalConfiguration Language.graph ℕ)) '' B,
    by rintro _ ⟨x, -, rfl⟩; exact (g x).property, fun hA ↦ hB ?_, ?_⟩
  · have h := hA.preimage (measurable_subtypeVal.comp hg)
    rwa [show Subtype.val ∘ g = fun x ↦ (g x : RelationalConfiguration Language.graph ℕ) from rfl,
      preimage_image_eq _ hinj] at h
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
    have : x = y := (hiso x y).2 (classIso_apply.2 hxy)
    rw [this]

variable {A : Set (RelationalConfiguration Language.graph ℕ)}

-- The level `K_0` of `graphClass` for the rank `rankOf A` is `A`.
example (hA : A ⊆ graphClass) : graphClass ∩ {c | rankOf A c ≤ 0} = A := by
  ext c
  by_cases hc : c ∈ A
  · simp [rankOf, hc, hA hc]
  · simp [rankOf, hc]

-- For pairwise non-isomorphic `A`, isomorphism on `A` has measurable graph for the product of the
-- subtype σ-algebras.
example (hpair : ∀ c ∈ A, ∀ d ∈ A, isoSetoid Language.graph ℕ c d → c = d) :
    MeasurableSet {p : A × A | classIso A p.1 p.2} := by
  have : {p : A × A | classIso A p.1 p.2} =
      {p | (p.1 : RelationalConfiguration Language.graph ℕ) = p.2} := by
    ext p
    refine ⟨fun h ↦ hpair _ p.1.property _ p.2.property (classIso_apply.1 h), fun h ↦ ?_⟩
    rw [mem_ofPred_eq, classIso_apply, h]
  rw [this]
  exact measurableSet_eq_fun (measurable_subtypeVal.comp measurable_fst)
    (measurable_subtypeVal.comp measurable_snd)

-- For non-measurable `A`, its isomorphic pairs are not measurable in the ambient square.
example (hA : ¬ MeasurableSet A) :
    ¬ MeasurableSet {q : RelationalConfiguration Language.graph ℕ ×
      RelationalConfiguration Language.graph ℕ | q.1 ∈ A ∧ q.2 ∈ A ∧ isoSetoid _ ℕ q.1 q.2} := by
  intro h
  refine hA ?_
  have : (fun c ↦ (c, c)) ⁻¹' {q : RelationalConfiguration Language.graph ℕ ×
      RelationalConfiguration Language.graph ℕ |
        q.1 ∈ A ∧ q.2 ∈ A ∧ isoSetoid _ ℕ q.1 q.2} = A := by
    ext c
    simp only [mem_preimage, mem_ofPred_eq, and_self_left]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Setoid.refl' _ _⟩⟩
  rw [← this]
  exact h.preimage (measurable_id.prodMk measurable_id)

end TauCeti.Examples.RankBoundedReadings
