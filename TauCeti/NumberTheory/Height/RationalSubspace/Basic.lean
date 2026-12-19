/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Plucker
public import TauCeti.Order.Height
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

/-- A nonempty real basis of the subspace with integer coordinates.
It need not generate the full lattice in the subspace. -/
structure IsIntegralFrame (W : Submodule ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) : Prop where
  /-- The frame has at least one column. -/
  pos : 0 < k
  /-- Each column has integer coordinates. -/
  integer : ∀ i, IsIntegralVector (v i)
  /-- The columns are independent over the reals. -/
  independent : LinearIndependent ℝ v
  /-- The columns span the given subspace. -/
  span_eq : span ℝ (range v) = W

/-- Real subspaces of positive dimension spanned by integer vectors. -/
def rationalSubspaces (ι : Type*) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v}

/-- A subspace belongs to `rationalSubspaces` exactly when it has an integral frame. -/
theorem mem_rationalSubspaces_iff :
    W ∈ rationalSubspaces ι ↔ ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v := Iff.rfl

namespace IsIntegralFrame

variable {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- An integral frame exhibits a nonzero rational subspace. -/
theorem mem_rationalSubspaces (h : IsIntegralFrame W v) : W ∈ rationalSubspaces ι :=
  mem_rationalSubspaces_iff.mpr ⟨_, v, h⟩

/-- The number of vectors in a frame is the dimension of its span. -/
theorem finrank_eq (h : IsIntegralFrame W v) : finrank ℝ W = k := by
  rw [← h.span_eq, finrank_span_eq_card h.independent, Fintype.card_fin]

/-- A nonzero integer vector gives a frame for its line. -/
theorem singleton (hx : IsIntegralVector x) (hne : x ≠ 0) :
    IsIntegralFrame (ℝ ∙ x) (fun _ : Fin 1 ↦ x) :=
  ⟨zero_lt_one, fun _ ↦ hx, linearIndependent_unique_iff.mpr hne, by simp⟩

/-- A new integral direction extends an integral frame. -/
theorem cons (h : IsIntegralFrame W v) (hx : IsIntegralVector x) (hne : ¬ℝ ∙ x ≤ W) :
    IsIntegralFrame (W ⊔ ℝ ∙ x) (Fin.cons x v) := by
  refine ⟨Nat.succ_pos _, ?_, h.independent.finCons ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact h.integer j
  · rwa [h.span_eq, ← span_singleton_le_iff_mem]
  rw [Fin.range_cons, span_insert, h.span_eq, sup_comm]

/-- A frame has at most as many vectors as there are coordinates. -/
theorem le_card [Fintype ι] (h : IsIntegralFrame W v) : k ≤ Fintype.card ι := by
  rw [← h.finrank_eq, ← finrank_pi ℝ]
  exact W.finrank_le

end IsIntegralFrame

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
  have hcard : (Finset.Icc 1 (Fintype.card ι)).card = Fintype.card ι := by
    rw [Nat.card_Icc]
    omega
  conv_rhs => rw [← hcard]
  apply (rationalSubspaces ι).chainHeight_le_card_of_strictMonoOn (fun W ↦ finrank ℝ W)
  · exact fun _ _ _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h
  intro W hW
  obtain ⟨k, v, hv⟩ := mem_rationalSubspaces_iff.mp hW
  simp only [hv.finrank_eq]
  exact Finset.mem_Icc.mpr ⟨hv.pos, hv.le_card⟩

variable [LinearOrder ι]

/-- Every nonzero rational subspace has one integral frame whose Plücker coordinates have
least norm among all integral frames of that subspace after every linear map. -/
theorem exists_minimal_frame (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧
      ∀ {m : ℕ} (w : Fin m → ι → ℝ), IsIntegralFrame W w →
        ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ‖plucker (T ∘ v)‖ ≤ ‖plucker (T ∘ w)‖ := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧ ‖plucker v‖ = n
  have hex : ∃ n, P n := by
    obtain ⟨k, v, hv⟩ := mem_rationalSubspaces_iff.mp hW
    obtain ⟨n, hn⟩ := (isIntegralVector_plucker hv.integer).exists_nat_norm
    exact ⟨n, k, v, hv, hn⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨k, v, hv, ?_⟩
  intro m w hw T
  have hkm := hv.finrank_eq.symm.trans hw.finrank_eq
  subst m
  apply norm_plucker_comp_le_of_le
  · rw [hv.span_eq, ← hw.span_eq]
    exact Submodule.subset_span
  obtain ⟨n, hn⟩ := (isIntegralVector_plucker hw.integer).exists_nat_norm
  rw [he, hn]
  exact_mod_cast Nat.find_min' hex ⟨_, w, hw, hn⟩

/-- The height of a nonzero rational subspace under `T` is the least
norm of the Plücker coordinates of the images of its integral frames. -/
noncomputable def rationalSubspaceHeight (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (W : Submodule ℝ (ι → ℝ)) : ℝ :=
  sInf {y | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧ ‖plucker (T ∘ v)‖ = y}

theorem rationalSubspaceHeight_def (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (ι → ℝ)) :
    rationalSubspaceHeight T W =
      sInf {y | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧ ‖plucker (T ∘ v)‖ = y} :=
  (rfl)

/-- One integral frame computes the height for every linear map. -/
theorem exists_rationalSubspaceHeight_eq (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧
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
  exact one_le_norm_plucker hv.integer hv.independent

variable (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

/-- The height is zero if there is no integral frame. -/
@[simp] theorem rationalSubspaceHeight_of_notMem (hW : W ∉ rationalSubspaces ι) :
    rationalSubspaceHeight T W = 0 := by
  have hn (k : ℕ) (v : Fin k → ι → ℝ) : ¬IsIntegralFrame W v :=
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
theorem rationalSubspaceHeight_le_of_frame {v : Fin k → ι → ℝ} (hv : IsIntegralFrame W v) :
    rationalSubspaceHeight T W ≤ ‖plucker (T ∘ v)‖ := by
  refine csInf_le ?_ ⟨_, v, hv, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

/-- A lower bound for the height of a rational subspace is equivalent to the
same lower bound for the image of every integral frame of that subspace. -/
theorem le_rationalSubspaceHeight_iff (hW : W ∈ rationalSubspaces ι) {c : ℝ} :
    c ≤ rationalSubspaceHeight T W ↔
      ∀ k : ℕ, ∀ v : Fin k → ι → ℝ, IsIntegralFrame W v → c ≤ ‖plucker (T ∘ v)‖ := by
  refine ⟨fun hc _ _ hv ↦ hc.trans (rationalSubspaceHeight_le_of_frame T hv), ?_⟩
  intro h
  obtain ⟨k, v, hv, he⟩ := exists_rationalSubspaceHeight_eq hW
  rw [he T]
  exact h k v hv

/-- The image of an integer vector bounds the height of its span. -/
theorem rationalSubspaceHeight_span_singleton_le (hx : IsIntegralVector x) :
    rationalSubspaceHeight T (ℝ ∙ x) ≤ ‖T x‖ := by
  by_cases hne : x = 0
  · subst x
    rw [span_singleton_eq_bot.mpr rfl, rationalSubspaceHeight_of_notMem T
      bot_notMem_rationalSubspaces, map_zero, norm_zero]
  exact (rationalSubspaceHeight_le_of_frame T (.singleton hx hne)).trans
    (norm_plucker_singleton_le _)

/-- Expansion along the new column bounds the height after adjoining an integral direction. -/
theorem rationalSubspaceHeight_sup_span_singleton_le (hW : W ∈ rationalSubspaces ι)
    (hx : IsIntegralVector x)
    (hne : ¬ℝ ∙ x ≤ W) :
    rationalSubspaceHeight T (W ⊔ ℝ ∙ x) ≤
      (Fintype.card ι + 1 : ℝ) * (‖T x‖ * rationalSubspaceHeight T W) := by
  obtain ⟨k, v, hv, he⟩ := exists_rationalSubspaceHeight_eq hW
  apply (rationalSubspaceHeight_le_of_frame T (hv.cons hx hne)).trans
  rw [Fin.comp_cons, he]
  apply (norm_plucker_cons_le _ _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hv.le_card 1)
    (by positivity)

end TauCeti
