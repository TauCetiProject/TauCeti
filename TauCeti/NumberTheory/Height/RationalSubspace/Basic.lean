/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Plucker
public import TauCeti.Order.Height
public import TauCeti.NumberTheory.Height.LocalLattice.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Heights of rational subspaces

Choose a real basis with integer coordinates for each nonzero rational
subspace. Minimize the largest absolute minor over such bases. The same
basis minimizes that quantity after any linear transformation.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {ι : Type*} {k : ℕ} {W : Submodule ℝ (ι → ℝ)}

/-- Real subspaces of positive dimension spanned by integer vectors. -/
def rationalSubspaces (ι : Type*) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame {x | IsIntegralVector x} W v}

/-- A subspace belongs to `rationalSubspaces` exactly when it has an integral frame. -/
theorem mem_rationalSubspaces_iff :
    W ∈ rationalSubspaces ι ↔ ∃ k : ℕ, ∃ v : Fin k → ι → ℝ,
        IsFrame {x | IsIntegralVector x} W v := Iff.rfl

namespace IsFrame

variable {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- An integral frame exhibits a nonzero rational subspace. -/
theorem mem_rationalSubspaces (h : IsFrame {x | IsIntegralVector x} W v) :
    W ∈ rationalSubspaces ι :=
  mem_rationalSubspaces_iff.mpr ⟨_, v, h⟩

end IsFrame

/-- The zero subspace has no frame of positive length. -/
@[simp] theorem bot_notMem_rationalSubspaces :
    (⊥ : Submodule ℝ (ι → ℝ)) ∉ rationalSubspaces ι := by
  rintro ⟨k, v, hv⟩
  have hp := hv.pos
  rw [← hv.finrank_eq, finrank_bot] at hp
  exact lt_irrefl _ hp

variable {x : ι → ℝ}

/-- Adjoining a new integral direction preserves rationality. -/
theorem sup_span_singleton_mem_rationalSubspaces (hW : W ∈ rationalSubspaces ι)
    (hx : IsIntegralVector x) (hne : ¬ℝ ∙ x ≤ W) : W ⊔ ℝ ∙ x ∈ rationalSubspaces ι := by
  obtain ⟨_, _, hv⟩ := mem_rationalSubspaces_iff.mp hW
  exact (hv.cons hx hne).mem_rationalSubspaces

variable [Fintype ι]

/-- Dimension bounds the length of every flag of rational subspaces. -/
theorem chainHeight_rationalSubspaces_le :
    (rationalSubspaces ι).chainHeight (· ≤ ·) ≤ Fintype.card ι := by
  exact IsFrame.chainHeight_le (D := {x | IsIntegralVector x}) (rationalSubspaces ι)
    fun _ hW ↦ mem_rationalSubspaces_iff.mp hW

variable [LinearOrder ι]

/-- Every nonzero rational subspace has one integral frame whose Plücker coordinates have
least norm among all integral frames of that subspace after every linear map. -/
theorem exists_minimal_frame (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame {x | IsIntegralVector x} W v ∧
      ∀ {m : ℕ} (w : Fin m → ι → ℝ), IsFrame {x | IsIntegralVector x} W w →
        ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ‖plucker (T ∘ v)‖ ≤ ‖plucker (T ∘ w)‖ := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → ℝ,
        IsFrame {x | IsIntegralVector x} W v ∧ ‖plucker v‖ = n
  have hex : ∃ n, P n := by
    obtain ⟨k, v, hv⟩ := mem_rationalSubspaces_iff.mp hW
    obtain ⟨n, hn⟩ := (isIntegralVector_plucker hv.mem).exists_nat_norm
    exact ⟨n, k, v, hv, hn⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨k, v, hv, ?_⟩
  intro m w hw T
  have hkm := hv.finrank_eq.symm.trans hw.finrank_eq
  subst m
  apply norm_plucker_comp_le_of_le
  · rw [hv.span_eq, ← hw.span_eq]
    exact Submodule.subset_span
  obtain ⟨n, hn⟩ := (isIntegralVector_plucker hw.mem).exists_nat_norm
  rw [he, hn]
  exact_mod_cast Nat.find_min' hex ⟨_, w, hw, hn⟩

/-- The height of a nonzero rational subspace under `T` is the least
norm of the Plücker coordinates of the images of its integral frames. -/
noncomputable def rationalSubspaceHeight (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (W : Submodule ℝ (ι → ℝ)) : ℝ :=
  sInf {y | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ,
        IsFrame {x | IsIntegralVector x} W v ∧ ‖plucker (T ∘ v)‖ = y}

theorem rationalSubspaceHeight_def (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (ι → ℝ)) :
    rationalSubspaceHeight T W =
      sInf {y | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ,
        IsFrame {x | IsIntegralVector x} W v ∧ ‖plucker (T ∘ v)‖ = y} :=
  (rfl)

/-- One integral frame computes the height for every linear map. -/
theorem exists_rationalSubspaceHeight_eq (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsFrame {x | IsIntegralVector x} W v ∧
      ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), rationalSubspaceHeight T W = ‖plucker (T ∘ v)‖ := by
  obtain ⟨k, v, hv, hmin⟩ := exists_minimal_frame hW
  refine ⟨k, v, hv, fun T ↦ IsLeast.csInf_eq ⟨⟨k, v, hv, rfl⟩, ?_⟩⟩
  rintro _ ⟨_, w, hw, rfl⟩
  exact hmin w hw T

/-- The identity takes each nonzero rational subspace to height at least one. -/
theorem one_le_rationalSubspaceHeight_id (hW : W ∈ rationalSubspaces ι) :
    1 ≤ rationalSubspaceHeight LinearMap.id W := by
  obtain ⟨_, v, hv, he⟩ := exists_rationalSubspaceHeight_eq hW
  rw [he]
  exact one_le_norm_plucker hv.mem hv.independent

variable (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

/-- The height is zero if there is no integral frame. -/
@[simp] theorem rationalSubspaceHeight_of_notMem (hW : W ∉ rationalSubspaces ι) :
    rationalSubspaceHeight T W = 0 := by
  have hn (k : ℕ) (v : Fin k → ι → ℝ) : ¬IsFrame {x | IsIntegralVector x} W v :=
    fun hv ↦ hW hv.mem_rationalSubspaces
  simp [rationalSubspaceHeight, hn]

/-- The height is nonnegative for every subspace. -/
theorem rationalSubspaceHeight_nonneg (W : Submodule ℝ (ι → ℝ)) :
    0 ≤ rationalSubspaceHeight T W := by
  by_cases hW : W ∈ rationalSubspaces ι
  · obtain ⟨_, _, _, he⟩ := exists_rationalSubspaceHeight_eq hW
    rw [he]
    exact norm_nonneg _
  exact (rationalSubspaceHeight_of_notMem T hW).symm.le

/-- Every integral frame gives an upper bound for the height. -/
theorem rationalSubspaceHeight_le_of_frame {v : Fin k → ι → ℝ}
    (hv : IsFrame {x | IsIntegralVector x} W v) :
    rationalSubspaceHeight T W ≤ ‖plucker (T ∘ v)‖ := by
  refine csInf_le ?_ ⟨_, v, hv, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

/-- A lower bound for the height of a rational subspace is equivalent to the
same lower bound for the image of every integral frame of that subspace. -/
theorem le_rationalSubspaceHeight_iff (hW : W ∈ rationalSubspaces ι) {c : ℝ} :
    c ≤ rationalSubspaceHeight T W ↔
      ∀ k : ℕ, ∀ v : Fin k → ι → ℝ, IsFrame {x | IsIntegralVector x} W v →
        c ≤ ‖plucker (T ∘ v)‖ := by
  refine ⟨fun hc _ _ hv ↦ hc.trans (rationalSubspaceHeight_le_of_frame T hv), ?_⟩
  intro h
  obtain ⟨k, v, hv, he⟩ := exists_rationalSubspaceHeight_eq hW
  rw [he T]
  exact h k v hv

/-- The integral frames give an exact height with comparison factor one. -/
theorem isHeight_rationalSubspaceHeight (hW : W ∈ rationalSubspaces ι) :
    LocalLattice.IsHeight 1 {x | IsIntegralVector x} W (fun S ↦ rationalSubspaceHeight S W) := by
  refine ⟨exists_rationalSubspaceHeight_eq hW, ?_⟩
  intro k v hv S
  rw [one_mul]
  exact rationalSubspaceHeight_le_of_frame S hv

/-- The image of an integer vector bounds the height of its span. -/
theorem rationalSubspaceHeight_span_singleton_le (hx : IsIntegralVector x) :
    rationalSubspaceHeight T (ℝ ∙ x) ≤ ‖T x‖ := by
  by_cases hne : x = 0
  · subst x
    rw [span_singleton_eq_bot.mpr rfl, rationalSubspaceHeight_of_notMem T
      bot_notMem_rationalSubspaces, map_zero, norm_zero]
  have hW := (IsFrame.singleton (D := {x | IsIntegralVector x}) hx hne).mem_rationalSubspaces
  simpa only [one_mul] using
    (isHeight_rationalSubspaceHeight hW).span_singleton_le zero_le_one hx hne T

/-- Expansion along the new column bounds the height after adjoining an integral direction. -/
theorem rationalSubspaceHeight_sup_span_singleton_le (hW : W ∈ rationalSubspaces ι)
    (hx : IsIntegralVector x)
    (hne : ¬ℝ ∙ x ≤ W) :
    rationalSubspaceHeight T (W ⊔ ℝ ∙ x) ≤
      (Fintype.card ι + 1 : ℝ) * (‖T x‖ * rationalSubspaceHeight T W) := by
  have hu := sup_span_singleton_mem_rationalSubspaces hW hx hne
  simpa only [one_mul] using (isHeight_rationalSubspaceHeight hW).sup_span_singleton_le
    (isHeight_rationalSubspaceHeight hu) zero_le_one hx hne T

end TauCeti
