/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.CommutingFamily.Basic
public import TauCeti.Order.MarkedFlag

/-!
# Length bounds for marked flags

For a commuting family, the flag bounds give a lower bound for each vector that
commutes with all sufficiently short vectors.

The integral family with full centralizers gives the bound for rational subspaces
as a special case. See D. Kleinbock and G. Margulis,
*Flows on homogeneous spaces and Diophantine approximation on manifolds* (1998),
Theorem 5.2.
-/

public section

open Set Module Submodule

namespace TauCeti.CommutingFamily

variable {ι : Type*} [Fintype ι] {A : CommutingFamily ι}
  {δ ρ t : ℝ} {x : ι → ℝ}

/-- If `F` agrees at time `t` with a family of heights with factor `C`, a marked flag
in the centralizer of `x` gives a lower bound for the length of `T x`. -/
theorem le_norm_of_isMarked_centralizer [LinearOrder ι] {C : ℝ} (hC : 0 < C)
    (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → ℝ → ℝ}
    {H : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}
    {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hH : ∀ W ∈ A.subspaces, IsHeight C A.vectors W (H W))
    (he : ∀ W ∈ A.subspaces, F W t = H W T)
    (hx : x ∈ A.vectors) (hne : x ≠ 0)
    (h : TauCeti.IsMarked {W ∈ A.subspaces | W ≤ A.centralizer x} F δ ρ t) :
    δ / (C * (Fintype.card ι + 1 : ℝ)) ≤ ‖T x‖ := by
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have h1 : ℝ ∙ x ≤ A.centralizer x := (span_singleton_le_iff_mem _ _).mpr (A.refl x)
  have hl := A.span_singleton_mem_subspaces hx hne
  have hs : F (ℝ ∙ x) t < δ := by
    rw [he _ hl]
    apply ((hH _ hl).span_singleton_le hC.le hx hne _).trans_lt
    apply lt_of_le_of_lt _ hm
    rw [← mul_assoc, mul_comm ‖T x‖]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  refine hs.not_ge (h.le_of_sup hδρ (j := ℝ ∙ x) ⟨hl, h1⟩ ?_)
  rintro W ⟨hW, hc⟩ hFW hn
  have hu := A.sup_span_singleton_mem_subspaces hW hx hc hn
  refine ⟨⟨hu, sup_le hc h1⟩, ?_⟩
  rw [he _ hu]
  apply ((hH _ hW).sup_span_singleton_le (hH _ hu) hC.le hx hn _).trans_lt
  apply lt_of_le_of_lt _ hm
  rw [← mul_assoc, mul_comm ‖T x‖ (C * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [← he _ hW]; exact hFW.2.trans hρ)

/-- For `δ ∈ (0, 1]`, choose a cutoff `M > 0`. Suppose `Q t` is injective and
the heights with factor two are `(δ, 1)`-marked at time `t`. If a nonzero vector
`x` of the family commutes with each vector `y` of the family with `‖Q t y‖ ≤ M`,
then `δ / (2 * (Fintype.card ι + 1)) ≤ ‖Q t x‖`. -/
theorem exists_bound_of_isMarked (ι : Type*) [Fintype ι] [LinearOrder ι] (hδ : δ ∈ Ioc 0 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : CommutingFamily ι)
      (F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ)
      (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ), Function.Injective (Q t) →
      (∀ W ∈ A.subspaces, IsHeight 2 A.vectors W (F W)) →
      TauCeti.IsMarked A.subspaces (fun W u ↦ F W (Q u)) δ 1 t →
      ∀ x ∈ A.vectors, x ≠ 0 → (∀ y ∈ A.vectors, ‖Q t y‖ ≤ M → y ∈ A.centralizer x) →
        δ / (2 * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t x‖ := by
  have hpos := hδ.1
  obtain ⟨M, hM, hh⟩ := exists_bound_on_generators ι
    (show 0 < δ / (2 * (Fintype.card ι + 1 : ℝ)) by positivity)
  refine ⟨M, hM, ?_⟩
  intro A F Q t hi hF hmark x hx hne hx'
  obtain ⟨C, hs, hc, hC, hlarge⟩ := TauCeti.isMarked_iff.mp hmark
  have hbound (y : ι → ℝ) (hy : y ∈ A.vectors) (hne' : y ≠ 0)
      (hcent : ∀ W ∈ C, W ≤ A.centralizer y) :
      δ / (2 * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t y‖ := by
    apply le_norm_of_isMarked_centralizer (A := A) (T := Q t) (t := t)
      (F := fun W u ↦ F W (Q u)) (H := F) (C := 2) (by norm_num) hδ.2 le_rfl hF
      (fun _ _ ↦ rfl) hy hne'
    apply TauCeti.isMarked_iff.mpr
    exact ⟨C, fun W hW ↦ ⟨hs hW, hcent W hW⟩, hc, hC, fun U hu ↦ hlarge U hu.1⟩
  apply hbound x hx hne
  intro W hW
  apply hh A W (hs hW) (F W) (hF W (hs hW)) (Q t) hi (hC W hW).2
  · intro y hy hyW hne'
    apply hbound y hy hne'
    intro U hU
    rcases hc.total hU hW with hle | hle
    · exact hle.trans ((A.mem_subspaces_iff.mp (hs hW)).1 y hyW)
    exact (A.mem_subspaces_iff.mp (hs hU)).1 y (hle hyW)
  exact fun y hy _ ↦ hx' y hy

end TauCeti.CommutingFamily
