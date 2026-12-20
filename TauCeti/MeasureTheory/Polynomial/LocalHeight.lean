/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.MinorCoordinates

/-!
# Heights for a family of additive groups

A set of vectors can fail to be closed under addition but still be
additive on each of a family of subspaces. Use only the frames contained
in the set. Each subspace has a frame whose Plücker coordinates are within a factor
of two of the least possible norm after any linear transformation.
-/

@[expose] public section

open Set Module Submodule

namespace Polynomial.LocalLattice

open TauCeti.Polynomial
open TauCeti (plucker exists_plucker_eq_smul norm_plucker_singleton_le norm_plucker_cons_le)

variable {ι : Type*} {k : ℕ} {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- A basis of a nonzero real subspace whose vectors belong to a given set. -/
structure Frame (D : Set (ι → ℝ)) (W : Submodule ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) : Prop where
  pos : 0 < k
  mem : ∀ i, v i ∈ D
  independent : LinearIndependent ℝ v
  span_eq : span ℝ (range v) = W

namespace Frame

theorem finrank_eq (h : Frame D W v) : finrank ℝ W = k := by
  rw [← h.span_eq, finrank_span_eq_card h.independent, Fintype.card_fin]

theorem le_card [Fintype ι] (h : Frame D W v) : k ≤ Fintype.card ι := by
  rw [← h.finrank_eq, ← finrank_pi ℝ]
  exact W.finrank_le

theorem singleton (hx : x ∈ D) (hne : x ≠ 0) : Frame D (ℝ ∙ x) (fun _ : Fin 1 ↦ x) :=
  ⟨zero_lt_one, fun _ ↦ hx, linearIndependent_unique_iff.mpr hne, by simp⟩

theorem cons (h : Frame D W v) (hx : x ∈ D) (hne : ¬ℝ ∙ x ≤ W) :
    Frame D (W ⊔ ℝ ∙ x) (Fin.cons x v) := by
  refine ⟨Nat.succ_pos _, ?_, h.independent.finCons ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact h.mem j
  · rwa [h.span_eq, ← span_singleton_le_iff_mem]
  rw [Fin.range_cons, span_insert, h.span_eq, sup_comm]

end Frame

variable [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- Compare two frames at a single injective linear map.
The same comparison then holds after every linear transformation. -/
theorem Frame.le_two_mul {n : ℕ} {w : Fin n → ι → ℝ}
    (hv : Frame D W v) (hw : Frame D W w)
    (hp : 0 < ‖plucker (T ∘ v)‖) (hle : ‖plucker (T ∘ v)‖ ≤ 2 * ‖plucker (T ∘ w)‖)
    (U : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ‖plucker (U ∘ v)‖ ≤ 2 * ‖plucker (U ∘ w)‖ := by
  have hkn := hv.finrank_eq.symm.trans hw.finrank_eq
  subst n
  have hs : range w ⊆ span ℝ (range v) := by
    rw [hv.span_eq, ← hw.span_eq]
    exact subset_span
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hs
  rw [hc, norm_smul, ← mul_assoc] at hle
  rw [hc, norm_smul, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_of_le_mul_right₀ hp hle)

/-- A height function for the subspace. Its values come from a single
frame. They are at most twice the values from any other frame. -/
def IsHeight (D : Set (ι → ℝ)) (W : Submodule ℝ (ι → ℝ))
    (F : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ) : Prop :=
  (∃ k : ℕ, ∃ v : Fin k → ι → ℝ, Frame D W v ∧ ∀ T, F T = ‖plucker (T ∘ v)‖) ∧
  ∀ {n : ℕ} (w : Fin n → ι → ℝ), Frame D W w → ∀ T, F T ≤ 2 * ‖plucker (T ∘ w)‖

/-- A lower bound on all determinants at one transformation gives a height. -/
theorem exists_height (hW : ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, Frame D W v)
    (h : ∀ {n : ℕ} (w : Fin n → ι → ℝ), Frame D W w → 1 ≤ ‖plucker (T ∘ w)‖) :
    ∃ F, IsHeight D W F := by
  classical
  let P (m : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, Frame D W v ∧ ‖plucker (T ∘ v)‖ ≤ m
  have hex : ∃ m, P m := by
    obtain ⟨k, v, hv⟩ := hW
    obtain ⟨m, hm⟩ := exists_nat_gt ‖plucker (T ∘ v)‖
    exact ⟨m, k, v, hv, hm.le⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨fun U ↦ ‖plucker (U ∘ v)‖, ⟨k, v, hv, fun _ ↦ rfl⟩, ?_⟩
  intro n w hw
  apply hv.le_two_mul hw (zero_lt_one.trans_le (h v hv))
  have hb : P ⌈‖plucker (T ∘ w)‖⌉₊ := ⟨n, w, hw, Nat.le_ceil _⟩
  have hmin := Nat.find_min' hex hb
  apply he.trans
  apply (Nat.cast_le.mpr hmin).trans
  linarith [Nat.ceil_lt_add_one (norm_nonneg (plucker (T ∘ w))), h w hw]

variable {F F' : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}

/-- A polynomial path of matrices gives a polynomial norm for the height. -/
theorem IsHeight.isPolynomialNorm {d : ℕ} {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hF : IsHeight D W F) (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ F (Q t)) := by
  obtain ⟨_, v, hv, he⟩ := hF.1
  simp only [he]
  exact (isPolynomialPath_plucker (v := fun t ↦ Q t ∘ v)
    (fun i ↦ hQ (v i))).isPolynomialNorm.mono (Nat.mul_le_mul_right _ hv.le_card)

/-- The height of a line is at most twice the norm of any nonzero generator. -/
theorem IsHeight.line_le (h : IsHeight D (ℝ ∙ x) F)
    (hx : x ∈ D) (hne : x ≠ 0) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    F T ≤ 2 * ‖T x‖ := by
  exact (h.2 _ (.singleton hx hne) T).trans
    (mul_le_mul_of_nonneg_left (norm_plucker_singleton_le _) (by positivity))

/-- Adjoining a new vector gives a height bound in the larger subspace. -/
theorem IsHeight.sup_line_le (hF : IsHeight D W F) (hF' : IsHeight D (W ⊔ ℝ ∙ x) F')
    (hx : x ∈ D) (hne : ¬ℝ ∙ x ≤ W) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    F' T ≤ 2 * ((Fintype.card ι + 1 : ℝ) * (‖T x‖ * F T)) := by
  obtain ⟨k, v, hv, he⟩ := hF.1
  apply (hF'.2 _ (hv.cons hx hne) T).trans
  have heq : T ∘ Fin.cons x v = Fin.cons (T x) (T ∘ v) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [heq, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_plucker_cons_le _ _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hv.le_card 1)
    (by positivity)

end Polynomial.LocalLattice
