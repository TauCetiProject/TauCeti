/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LocalLattice.Basic
public import TauCeti.Order.Height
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

/-- A linear map commutes with a finite linear combination. -/
theorem LinearMap.map_fintypeLinearCombination {R M N κ : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype κ]
    (f : M →ₗ[R] N) (v : κ → M) (u : κ → R) :
    f (Fintype.linearCombination R v u) = Fintype.linearCombination R (f ∘ v) u := by
  simp [Fintype.linearCombination_apply]

namespace TauCeti.LocalLattice

open TauCeti (IsIntegralVector plucker)

/-- A set of vectors with an additive group on every commuting subspace. -/
structure Family (ι : Type*) where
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

namespace Family

variable {ι : Type*} {k : ℕ} (A : Family ι) {W : Submodule ℝ (ι → ℝ)}
  {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- The nonzero commuting subspaces spanned by vectors from the set. -/
def subspaces : Set (Submodule ℝ (ι → ℝ)) :=
  {W | (∀ x ∈ W, W ≤ A.centralizer x) ∧
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame A.vectors W v}

theorem mem_subspaces_iff :
    W ∈ A.subspaces ↔ (∀ x ∈ W, W ≤ A.centralizer x) ∧
      ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame A.vectors W v := Iff.rfl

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

theorem fintypeLinearCombination_mem (hW : W ∈ A.subspaces) (hv : IsFrame A.vectors W v)
    {w : Fin k → ℝ} (hw : IsIntegralVector w) :
    Fintype.linearCombination ℝ v w ∈ A.vectors ∩ W := by
  obtain ⟨L, he⟩ := A.group W (A.mem_subspaces_iff.mp hW).1
  rw [← he]
  refine hw.fintypeLinearCombination_mem (L := L) (fun i ↦ ?_)
  rw [← SetLike.mem_coe]
  rw [he]
  exact ⟨hv.mem i, by rw [← hv.span_eq]; exact subset_span (mem_range_self i)⟩

variable [Fintype ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- A commuting flag has length at most the ambient dimension. -/
theorem chainHeight_subspaces_le : A.subspaces.chainHeight (· ≤ ·) ≤ Fintype.card ι := by
  exact IsFrame.chainHeight_le (D := A.vectors) A.subspaces
    fun _ hW ↦ (A.mem_subspaces_iff.mp hW).2

/-- An initial length bound gives a simultaneous choice of heights. -/
theorem exists_heights [LinearOrder ι] (hi : Function.Injective T)
    (h : ∀ x ∈ A.vectors, x ≠ 0 → (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖) :
    ∃ F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ,
      ∀ W ∈ A.subspaces, IsHeight 2 A.vectors W (F W) ∧ 1 ≤ F W T := by
  classical
  have hb (W) (hW : W ∈ A.subspaces) {n : ℕ} (w : Fin n → ι → ℝ)
      (hw : IsFrame A.vectors W w) : 1 ≤ ‖plucker (T ∘ w)‖ := by
    apply one_le_norm_plucker_of_lower_bound (hw.independent.map' T (LinearMap.ker_eq_bot.mpr hi))
    intro u hu hne
    have hne' : Fintype.linearCombination ℝ w u ≠ 0 := by
      simpa only [map_zero] using hw.independent.fintypeLinearCombination_injective.ne hne
    have hm := h _ (A.fintypeLinearCombination_mem hW hw hu).1 hne'
    rw [T.map_fintypeLinearCombination] at hm
    exact le_trans (by exact_mod_cast Nat.add_le_add_right hw.le_card 1) hm
  choose! F hF using fun W hW ↦ exists_height (A.mem_subspaces_iff.mp hW).2 (hb W hW)
  refine ⟨F, fun W hW ↦ ⟨hF W hW, ?_⟩⟩
  obtain ⟨_, v, hv, he⟩ := (hF W hW).exists_frame
  rw [he]
  exact hb W hW v hv

/-- If vectors in a subspace have a lower length bound, and a frame has
bounded height, then the short vectors span that subspace. -/
theorem exists_bound_on_generators (ι : Type*) [Fintype ι] [LinearOrder ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : Family ι) (W : Submodule ℝ (ι → ℝ)), W ∈ A.subspaces →
      ∀ {C : ℝ} (F : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ), IsHeight C A.vectors W F →
      ∀ (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective T → F T ≤ 1 →
      (∀ x ∈ A.vectors, x ∈ W → x ≠ 0 → δ ≤ ‖T x‖) →
      ∀ U : Submodule ℝ (ι → ℝ), (∀ x ∈ A.vectors, x ∈ W → ‖T x‖ ≤ M → x ∈ U) → W ≤ U := by
  obtain ⟨M, hm, hh⟩ := exists_uniform_spanning_bound ι hδ
  refine ⟨M, hm, ?_⟩
  intro A W hW C F hF T hi hdet hs U hU
  obtain ⟨k, v, hv, he⟩ := hF.exists_frame
  rw [he] at hdet
  have ht := hh _ (hv.independent.map' T (LinearMap.ker_eq_bot.mpr hi)) hdet
  have ht' := ht fun w hw hne ↦ by
    obtain ⟨hm, hw'⟩ := A.fintypeLinearCombination_mem hW hv hw
    rw [← T.map_fintypeLinearCombination]
    apply hs _ hm hw'
    simpa only [map_zero] using hv.independent.fintypeLinearCombination_injective.ne hne
  rw [← hv.span_eq, ← Fintype.range_linearCombination, ← Submodule.map_top,
    Submodule.map_le_iff_le_comap, ← ht']
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨hm, hw'⟩ := A.fintypeLinearCombination_mem hW hv hw.1
  apply hU _ hm hw'
  rw [T.map_fintypeLinearCombination]
  exact hw.2

end Family

end TauCeti.LocalLattice
