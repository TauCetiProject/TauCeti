/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.Monotone
public import TauCeti.NumberTheory.Height.IsHeight.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.NumberTheory.GeometryOfNumbers.ShortSpanning

/-!
# Additive groups on commuting subspaces

The centralizer of a vector is a real subspace. A commuting subspace
lies in the centralizer of each of its elements. We only need the vectors
to form an additive group on each commuting subspace.

## References

The choice of heights controls the lengths of vectors that commute with all short vectors.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule

namespace TauCeti

/-- A set of vectors with an additive group on every commuting subspace. -/
structure FamilyWithCentralizers (ι : Type*) where
  /-- The vectors from which we form the frames. -/
  vectors : Set (ι → ℝ)
  /-- The subspace of vectors that commute with a given vector. -/
  centralizer : (ι → ℝ) → Submodule ℝ (ι → ℝ)
  /-- Every vector commutes with itself. -/
  refl : ∀ x, x ∈ centralizer x
  /-- Commutation is symmetric. -/
  symm : ∀ x y, x ∈ centralizer y → y ∈ centralizer x
  /-- In each commuting subspace, the prescribed vectors form an additive subgroup. -/
  group : ∀ W : Submodule ℝ (ι → ℝ), (∀ x ∈ W, W ≤ centralizer x) →
    ∃ L : Submodule ℤ (ι → ℝ), (L : Set (ι → ℝ)) = vectors ∩ W

attribute [simp] FamilyWithCentralizers.refl

namespace FamilyWithCentralizers

variable {ι : Type*} {k : ℕ} (A : FamilyWithCentralizers ι) {W : Submodule ℝ (ι → ℝ)}
  {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- Nonzero commuting subspaces spanned by finitely many vectors of the family. -/
def subspaces : Set (Submodule ℝ (ι → ℝ)) :=
  {W | (∀ x ∈ W, W ≤ A.centralizer x) ∧
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame A.vectors W v}

theorem mem_subspaces_iff :
    W ∈ A.subspaces ↔ (∀ x ∈ W, W ≤ A.centralizer x) ∧
      ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame A.vectors W v := Iff.rfl

/-- A subspace of the family has a frame of positive length. -/
@[simp] theorem bot_notMem_subspaces : (⊥ : Submodule ℝ (ι → ℝ)) ∉ A.subspaces := by
  intro h
  obtain ⟨_, _, hv⟩ := (A.mem_subspaces_iff.mp h).2
  exact hv.ne_bot rfl

theorem span_singleton_mem_subspaces (hx : x ∈ A.vectors) (hne : x ≠ 0) : ℝ ∙ x ∈ A.subspaces := by
  refine A.mem_subspaces_iff.mpr ⟨?_, _, _, .singleton hx hne⟩
  intro y hy
  exact (span_singleton_le_iff_mem _ _).mpr
    (A.symm _ _ ((span_singleton_le_iff_mem _ _).mpr (A.refl x) hy))

theorem sup_span_singleton_mem_subspaces (hW : W ∈ A.subspaces) (hx : x ∈ A.vectors)
    (hc : W ≤ A.centralizer x) (hne : ¬ℝ ∙ x ≤ W) :
    W ⊔ ℝ ∙ x ∈ A.subspaces := by
  obtain ⟨_, v, hv⟩ := (A.mem_subspaces_iff.mp hW).2
  refine A.mem_subspaces_iff.mpr ⟨?_, _, _, hv.cons hx hne⟩
  intro y hy
  apply sup_le
  · intro z hz
    exact A.symm _ _ ((sup_le ((A.mem_subspaces_iff.mp hW).1 z hz)
      ((span_singleton_le_iff_mem _ _).mpr (A.symm _ _ (hc hz)))) hy)
  exact (span_singleton_le_iff_mem _ _).mpr (A.symm _ _
    (sup_le hc ((span_singleton_le_iff_mem _ _).mpr (A.refl x)) hy))

/-- Integral linear combinations of vectors of the family in a commuting subspace
belong to the family and to that subspace. -/
theorem fintypeLinearCombination_mem {κ : Type*} [Fintype κ] {v : κ → ι → ℝ}
    (hW : ∀ x ∈ W, W ≤ A.centralizer x) (hv : ∀ i, v i ∈ A.vectors ∩ W)
    {w : κ → ℝ} (hw : IsIntegralVector w) :
    Fintype.linearCombination ℝ v w ∈ A.vectors ∩ W := by
  obtain ⟨L, he⟩ := A.group W hW
  simp only [← he, SetLike.mem_coe] at hv ⊢
  exact hw.fintypeLinearCombination_mem hv

variable [Fintype ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- A chain in `A.subspaces` has length at most the ambient dimension. -/
theorem chainHeight_subspaces_le : A.subspaces.chainHeight (· ≤ ·) ≤ Fintype.card ι := by
  rw [← finrank_pi ℝ]
  exact A.subspaces.chainHeight_le_finrank_of_bot_notMem A.bot_notMem_subspaces

private theorem le_norm_linearCombination {δ : ℝ} (hW : ∀ x ∈ W, W ≤ A.centralizer x)
    (hv : IsFrame A.vectors W v) (h : ∀ x ∈ A.vectors, x ∈ W → x ≠ 0 → δ ≤ ‖T x‖)
    (u : Fin k → ℝ) (hu : IsIntegralVector u) (hne : u ≠ 0) :
    δ ≤ ‖Fintype.linearCombination ℝ (T ∘ v) u‖ := by
  obtain ⟨hm, hw⟩ :=
    A.fintypeLinearCombination_mem hW hv.mem_inter hu
  rw [← T.map_fintypeLinearCombination]
  apply h _ hm hw
  simpa only [map_zero] using hv.independent.fintypeLinearCombination_injective.ne hne

/-- Suppose `T` maps every nonzero vector of `A.vectors` to a vector of
norm at least `Fintype.card ι + 1`. Then there are heights with factor two for all
`W ∈ A.subspaces`. Each height is at least one at `T`. -/
theorem exists_heights [LinearOrder ι]
    (h : ∀ x ∈ A.vectors, x ≠ 0 → (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖) :
    ∃ F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ,
      ∀ W ∈ A.subspaces, IsHeight 2 A.vectors W (F W) ∧ 1 ≤ F W T := by
  classical
  have hb (W) (hW : W ∈ A.subspaces) {n : ℕ} (w : Fin n → ι → ℝ)
      (hw : IsFrame A.vectors W w) : 1 ≤ ‖plucker (T ∘ w)‖ := by
    apply one_le_norm_plucker_of_lower_bound
    refine A.le_norm_linearCombination (T := T) (A.mem_subspaces_iff.mp hW).1 hw ?_
    intro x hx _ hne
    exact le_trans (by exact_mod_cast Nat.add_le_add_right hw.le_card 1) (h x hx hne)
  choose! F hF using fun W hW ↦ exists_height (A.mem_subspaces_iff.mp hW).2 (hb W hW)
  refine ⟨F, fun W hW ↦ ⟨hF W hW, ?_⟩⟩
  obtain ⟨_, v, hv, he⟩ := (hF W hW).exists_frame
  rw [he]
  exact hb W hW v hv

/-- Suppose each nonzero vector of the family in a commuting subspace `W` has image
of norm at least `δ > 0` under `T`. If one frame `v` of `W` in the family satisfies
`‖plucker (T ∘ v)‖ ≤ 1`, then the vectors of the family in `W` with short images span `W`. -/
theorem exists_bound_on_generators (ι : Type*) [Fintype ι] [LinearOrder ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : FamilyWithCentralizers ι) (W : Submodule ℝ (ι → ℝ)),
      (∀ x ∈ W, W ≤ A.centralizer x) →
      ∀ {k : ℕ} (v : Fin k → ι → ℝ), IsFrame A.vectors W v →
      ∀ (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), ‖plucker (T ∘ v)‖ ≤ 1 →
      (∀ x ∈ A.vectors, x ∈ W → x ≠ 0 → δ ≤ ‖T x‖) →
      ∀ U : Submodule ℝ (ι → ℝ), (∀ x ∈ A.vectors, x ∈ W → ‖T x‖ ≤ M → x ∈ U) → W ≤ U := by
  obtain ⟨M, hm, hh⟩ := exists_uniform_spanning_bound ι hδ
  refine ⟨M, hm, ?_⟩
  intro A W hW k v hv T hdet hs U hU
  have ht := hh _ hdet (A.le_norm_linearCombination hW hv hs)
  rw [← hv.span_eq, ← Fintype.range_linearCombination, ← Submodule.map_top,
    Submodule.map_le_iff_le_comap, ← ht]
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨hm, hw'⟩ := A.fintypeLinearCombination_mem hW hv.mem_inter hw.1
  apply hU _ hm hw'
  rw [T.map_fintypeLinearCombination]
  exact hw.2

end FamilyWithCentralizers

end TauCeti
