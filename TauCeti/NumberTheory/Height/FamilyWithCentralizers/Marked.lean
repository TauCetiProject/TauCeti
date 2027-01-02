/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Basic
public import TauCeti.Order.MarkedFlag

/-!
# Length bounds for marked flags

For a family with centralizers `A`, the flag bounds give a lower length bound for each
nonzero member of `A.vectors` that commutes with all sufficiently short members.

The integral family with full centralizers gives the bound for rational subspaces
as a special case. See D. Kleinbock and G. Margulis,
*Flows on homogeneous spaces and Diophantine approximation on manifolds* (1998),
Theorem 5.2.
-/

public section

open Set Module Submodule

namespace TauCeti.FamilyWithCentralizers

variable {ι : Type*} [Fintype ι] {A : FamilyWithCentralizers ι}
  {X : Type*} {δ ρ : ℝ} {t : X} {x : ι → ℝ}

/-- Fix a nonzero `x ∈ A.vectors`. Suppose `F` agrees at time `t` with heights of factor
`C` on the subspaces of the family in the centralizer of `x`. A marked flag on these
subspaces gives a lower bound for `‖T x‖`. -/
theorem le_norm_of_isMarked_centralizer [LinearOrder ι] {C : ℝ}
    (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → X → ℝ}
    {H : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}
    {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hH : ∀ W ∈ A.subspaces, W ≤ A.centralizer x → IsHeight C A.vectors W (H W))
    (he : ∀ W ∈ A.subspaces, W ≤ A.centralizer x → F W t = H W T)
    (hx : x ∈ A.vectors) (hne : x ≠ 0)
    (h : TauCeti.IsMarked {W ∈ A.subspaces | W ≤ A.centralizer x} F δ ρ t) :
    δ / (C * (Fintype.card ι + 1 : ℝ)) ≤ ‖T x‖ := by
  have hl := A.span_singleton_mem_subspaces hx hne
  have h1 : ℝ ∙ x ≤ A.centralizer x := (span_singleton_le_iff_mem _ _).mpr (A.refl x)
  have hC := zero_lt_one.trans_le (hH _ hl h1).one_le_factor
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have hs : F (ℝ ∙ x) t < δ := by
    rw [he _ hl h1]
    apply ((hH _ hl h1).span_singleton_le hx hne _).trans_lt
    apply lt_of_le_of_lt _ hm
    rw [← mul_assoc, mul_comm ‖T x‖]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  refine hs.not_ge (h.le_of_sup hδρ (j := ℝ ∙ x) ⟨hl, h1⟩ ?_)
  rintro W ⟨hW, hc⟩ hFW hn
  have hu := A.sup_span_singleton_mem_subspaces hW hx hc hn
  have huc := sup_le hc h1
  refine ⟨⟨hu, huc⟩, ?_⟩
  rw [he _ hu huc]
  apply ((hH _ hW hc).sup_span_singleton_le (hH _ hu huc) hx hn _).trans_lt
  apply lt_of_le_of_lt _ hm
  rw [← mul_assoc, mul_comm ‖T x‖ (C * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [← he _ hW hc]; exact hFW.2.trans hρ)

/-- For `C > 0` and `0 < δ ≤ ρ ≤ 1`, choose a cutoff `M > 0`. Suppose the heights with
factor `C` are `(δ, ρ)`-marked at time `t`. If a nonzero vector `x` of the family commutes
with each vector `y` of the family with `‖Q t y‖ ≤ M`, then
`δ / (C * (Fintype.card ι + 1)) ≤ ‖Q t x‖`. -/
theorem exists_bound_of_isMarked (ι : Type*) [Fintype ι] [LinearOrder ι] {C : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : FamilyWithCentralizers ι)
      (F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ)
      {X : Type*} (Q : X → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : X),
      (∀ W ∈ A.subspaces, IsHeight C A.vectors W (F W)) →
      TauCeti.IsMarked A.subspaces (fun W u ↦ F W (Q u)) δ ρ t →
      ∀ x ∈ A.vectors, x ≠ 0 → (∀ y ∈ A.vectors, ‖Q t y‖ ≤ M → y ∈ A.centralizer x) →
        δ / (C * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t x‖ := by
  obtain ⟨M, hM, hh⟩ := exists_bound_on_generators ι
    (show 0 < δ / (C * (Fintype.card ι + 1 : ℝ)) by positivity)
  refine ⟨M, hM, ?_⟩
  intro A F X Q t hF hmark x hx hne hx'
  obtain ⟨S, hs, hc, hS, hlarge⟩ := TauCeti.isMarked_iff.mp hmark
  have hbound (y : ι → ℝ) (hy : y ∈ A.vectors) (hne' : y ≠ 0)
      (hcent : ∀ W ∈ S, W ≤ A.centralizer y) :
      δ / (C * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t y‖ := by
    apply le_norm_of_isMarked_centralizer (A := A) (T := Q t) (t := t)
      (F := fun W u ↦ F W (Q u)) (H := F) (C := C) (x := y) hδρ hρ
      (fun W hW _ ↦ hF W hW) (fun _ _ _ ↦ rfl) hy hne'
    apply TauCeti.isMarked_iff.mpr
    exact ⟨S, fun W hW ↦ ⟨hs hW, hcent W hW⟩, hc, hS, fun U hu ↦ hlarge U hu.1⟩
  apply hbound x hx hne
  intro W hW
  obtain ⟨_, v, hv, he⟩ := (hF W (hs hW)).exists_frame
  have hdet : ‖plucker (Q t ∘ v)‖ ≤ 1 := by
    rw [← he]
    exact (hS W hW).2.trans hρ
  apply hh A W (A.mem_subspaces_iff.mp (hs hW)).1 v hv (Q t) hdet
  · intro y hy hyW hne'
    apply hbound y hy hne'
    intro U hU
    rcases hc.total hU hW with hle | hle
    · exact hle.trans ((A.mem_subspaces_iff.mp (hs hW)).1 y hyW)
    exact (A.mem_subspaces_iff.mp (hs hU)).1 y (hle hyW)
  exact fun y hy _ ↦ hx' y hy

end TauCeti.FamilyWithCentralizers
