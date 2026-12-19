/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.Minors
public import TauCeti.Order.Height

/-!
# Heights of rational subspaces

Choose a real basis with integer coordinates for each nonzero rational
subspace. Minimize the largest absolute minor over such bases. The same
basis minimizes that quantity after any linear transformation.
-/

@[expose] public section

open Set Module Submodule

namespace Set

/-- A strictly increasing map to a finite set bounds the size of every chain. -/
theorem chainHeight_le_card_of_strictMonoOn {A β : Type*} [PartialOrder A] [Preorder β] {P : Set A}
    (r : A → β) (h : StrictMonoOn r P) {s : Finset β} (hs : MapsTo r P s) :
    P.chainHeight (· ≤ ·) ≤ s.card := by
  apply chainHeight_le_natCast_iff.mpr
  intro C hC hc
  refine Finset.card_le_card_of_injOn r (fun _ hi ↦ hs (hC hi)) ?_
  intro i hi j hj he
  by_contra hne
  rcases hc.total hi hj with hle | hle
  · exact (h (hC hi) (hC hj) (lt_of_le_of_ne hle hne)).ne he
  · exact (h (hC hj) (hC hi) (lt_of_le_of_ne hle (Ne.symm hne))).ne he.symm

end Set

namespace TauCeti.Polynomial

variable {ι : Type*} {k d : ℕ} {W : Submodule ℝ (ι → ℝ)}

/-- A nonempty real basis of the subspace with integer coordinates.
It need not generate the full lattice in the subspace. -/
structure IsIntegralFrame (W : Submodule ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) : Prop where
  pos : 0 < k
  integer : ∀ i, IsIntegralVector (v i)
  independent : LinearIndependent ℝ v
  span_eq : span ℝ (range v) = W

/-- Real subspaces of positive dimension spanned by integer vectors. -/
def rationalSubspaces (ι : Type*) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v}

namespace IsIntegralFrame

variable {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- An integral frame exhibits a nonzero rational subspace. -/
theorem mem (h : IsIntegralFrame W v) : W ∈ rationalSubspaces ι := ⟨_, v, h⟩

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

variable [Fintype ι]

/-- Dimension bounds the length of every flag of rational subspaces. -/
theorem chainHeight_rationalSubspaces_le :
    (rationalSubspaces ι).chainHeight (· ≤ ·) ≤ Fintype.card ι := by
  have hcard : (Finset.Icc 1 (Fintype.card ι)).card = Fintype.card ι := by
    rw [Nat.card_Icc]
    omega
  conv_rhs => rw [← hcard]
  apply chainHeight_le_card_of_strictMonoOn (fun W : Submodule ℝ (ι → ℝ) ↦ finrank ℝ W)
  · exact fun _ _ _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h
  rintro W ⟨k, v, hv⟩
  simp only [hv.finrank_eq]
  exact Finset.mem_Icc.mpr ⟨hv.pos, hv.le_card⟩

/-- The norms of the minors at the identity are natural numbers.
A minimizing choice there also minimizes after every linear transformation. -/
theorem exists_minimal_frame (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧
      ∀ {m : ℕ} (w : Fin m → ι → ℝ), IsIntegralFrame W w →
        ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ‖minors (T ∘ v)‖ ≤ ‖minors (T ∘ w)‖ := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧ ‖minors v‖ = n
  have hex : ∃ n, P n := by
    obtain ⟨k, v, hv⟩ := hW
    obtain ⟨n, hn⟩ := (isIntegralVector_minors hv.integer).exists_nat_norm
    exact ⟨n, k, v, hv, hn⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨k, v, hv, ?_⟩
  intro m w hw T
  have hkm := hv.finrank_eq.symm.trans hw.finrank_eq
  subst m
  apply norm_minors_le_of_le
  · rw [hv.span_eq, ← hw.span_eq]
    exact Submodule.subset_span
  obtain ⟨n, hn⟩ := (isIntegralVector_minors hw.integer).exists_nat_norm
  rw [he, hn]
  exact_mod_cast Nat.find_min' hex ⟨_, w, hw, hn⟩

/-- The height of a nonzero rational subspace under `T` is the least
norm of the minors of the images of its integral frames. -/
noncomputable def height (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (ι → ℝ)) : ℝ :=
  sInf {y | ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧ ‖minors (T ∘ v)‖ = y}

/-- One integral frame computes the height for every linear map. -/
theorem exists_height_eq (hW : W ∈ rationalSubspaces ι) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, IsIntegralFrame W v ∧
      ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), height T W = ‖minors (T ∘ v)‖ := by
  obtain ⟨k, v, hv, hmin⟩ := exists_minimal_frame hW
  refine ⟨k, v, hv, fun T ↦ IsLeast.csInf_eq ⟨⟨k, v, hv, rfl⟩, ?_⟩⟩
  rintro _ ⟨_, w, hw, rfl⟩
  exact hmin w hw T

/-- A polynomial path of linear maps gives a polynomial norm for each
height, with a single degree bound for every possible subspace. -/
theorem isPolynomialNorm_height {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) (hW : W ∈ rationalSubspaces ι) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ height (Q t) W) := by
  obtain ⟨_, v, hv, he⟩ := exists_height_eq hW
  simp only [he]
  exact (isPolynomialPath_minors (v := fun t ↦ Q t ∘ v)
    (fun i ↦ hQ (v i))).isPolynomialNorm.mono (Nat.mul_le_mul_right _ hv.le_card)

/-- The identity takes each nonzero rational subspace to height at least one. -/
theorem one_le_height_id (hW : W ∈ rationalSubspaces ι) : 1 ≤ height LinearMap.id W := by
  obtain ⟨_, v, hv, he⟩ := exists_height_eq hW
  rw [he]
  exact one_le_norm_minors hv.integer hv.independent

variable (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {x : ι → ℝ}

/-- Every integral frame gives an upper bound for the height. -/
theorem height_le_of_frame {v : Fin k → ι → ℝ} (hv : IsIntegralFrame W v) :
    height T W ≤ ‖minors (T ∘ v)‖ := by
  refine csInf_le ?_ ⟨_, v, hv, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

/-- The image of an integer vector bounds the height of its span. -/
theorem height_line_le (hx : IsIntegralVector x) :
    height T (ℝ ∙ x) ≤ ‖T x‖ := by
  by_cases hne : x = 0
  · subst x
    rw [span_singleton_eq_bot.mpr rfl, map_zero, norm_zero]
    have hn (k : ℕ) (v : Fin k → ι → ℝ) : ¬IsIntegralFrame ⊥ v := by
      intro hv
      have hp := hv.pos
      rw [← hv.finrank_eq, finrank_bot] at hp
      exact lt_irrefl _ hp
    simp [height, hn]
  exact (height_le_of_frame T (.singleton hx hne)).trans (norm_minors_singleton_le _)

/-- Adjoining a new vector to an integral frame gives a frame for the
larger subspace. Expansion along its column controls the new height. -/
theorem height_sup_line_le (hW : W ∈ rationalSubspaces ι) (hx : IsIntegralVector x)
    (hne : ¬ℝ ∙ x ≤ W) :
    W ⊔ ℝ ∙ x ∈ rationalSubspaces ι ∧
    height T (W ⊔ ℝ ∙ x) ≤ (Fintype.card ι + 1 : ℝ) * (‖T x‖ * height T W) := by
  obtain ⟨k, v, hv, he⟩ := exists_height_eq hW
  have hcons := hv.cons hx hne
  refine ⟨hcons.mem, (height_le_of_frame T hcons).trans ?_⟩
  have heq : T ∘ Fin.cons x v = Fin.cons (T x) (T ∘ v) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [heq, he]
  apply (norm_minors_cons_le _ _).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hv.le_card 1)
    (by positivity)

end TauCeti.Polynomial
