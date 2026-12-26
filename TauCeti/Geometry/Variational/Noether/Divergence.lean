/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Noether.Filtration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Covariant divergence and matter terms

Use a density basis for the vector equations. The connection matrix acts on the full
component column and the matter term has its own coefficient matrix. Splitting off
the distinguished direction gives the solved principal form without imposing any
condition on the other matrices or choosing a nonzero matter field.
-/

public section

noncomputable section

open Finset

namespace TauCeti.Noether

variable {ι γ σ R A : Type*} (t : ι)

/-- The spatial components of the vector equations together with all matter equations. -/
abbrev Other (γ σ : Type*) := ({i : ι // i ≠ t} × γ) ⊕ σ

/-- Place the time components first. -/
def column (E : ι → γ → A) (M : σ → A) : γ ⊕ Other t γ σ → A :=
  Sum.elim (E t) (Sum.elim (fun j ↦ E j.1.val j.2) M)

section

variable (E : ι → γ → A) (M : σ → A)

@[simp] theorem column_time (a : γ) : column t E M (.inl a) = E t a := (rfl)

@[simp] theorem column_space (i : {i : ι // i ≠ t}) (a : γ) :
    column t E M (.inr (.inl (i, a))) = E i.val a := (rfl)

@[simp] theorem column_matter (s : σ) : column t E M (.inr (.inr s)) = M s := (rfl)

end

variable [CommRing A] [DecidableEq ι]

open scoped Classical in
/-- Coefficients of minus covariant divergence plus a zeroth-order matter operator. -/
def divergenceCoefficients (B : γ → ι → γ → A) (U : γ → σ → A) :
    Coefficients ι γ (Other t γ σ) A where
  first a i := Sum.elim
    (fun j ↦ if i = j.1.val then if j.2 = a then -1 else 0 else 0) (fun _ ↦ 0)
  lower a := Sum.elim (fun b ↦ -B a t b)
    (Sum.elim (fun j ↦ -B a j.1.val j.2) (U a))

section

variable (B : γ → ι → γ → A) (U : γ → σ → A) (a : γ)

open scoped Classical in
@[simp] theorem divergenceCoefficients_first_space (i : ι) (j : {i : ι // i ≠ t}) (b : γ) :
    (divergenceCoefficients t B U).first a i (.inl (j, b)) =
      if i = j.val then if b = a then -1 else 0 else 0 :=
  (rfl)

@[simp] theorem divergenceCoefficients_first_matter (i : ι) (s : σ) :
    (divergenceCoefficients t B U).first a i (.inr s) = 0 :=
  (rfl)

@[simp] theorem divergenceCoefficients_lower_time (b : γ) :
    (divergenceCoefficients t B U).lower a (.inl b) = -B a t b :=
  (rfl)

@[simp] theorem divergenceCoefficients_lower_space (i : {i : ι // i ≠ t}) (b : γ) :
    (divergenceCoefficients t B U).lower a (.inr (.inl (i, b))) = -B a i.val b :=
  (rfl)

@[simp] theorem divergenceCoefficients_lower_matter (s : σ) :
    (divergenceCoefficients t B U).lower a (.inr (.inr s)) = U a s :=
  (rfl)

end

section

variable [CommSemiring R] [Algebra R A] [Fintype ι] [Fintype γ] [Fintype σ]
  (d : ι → Derivation R A A) (B : γ → ι → γ → A) (U : γ → σ → A)
  (E : ι → γ → A) (M : σ → A)

private theorem spatial_sum (a : γ) :
    (∑ i, ∑ l, (divergenceCoefficients t B U).first a i l * d i (column t E M (.inr l))) =
      -∑ i : {i : ι // i ≠ t}, d i.val (E i.val a) := by
  classical
  rw [Finset.sum_comm]
  simp [divergenceCoefficients, column, Other, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ite_mul, Finset.sum_neg_distrib]

/-- The full transpose, including the time connection, the spatial connections and matter. -/
theorem transpose_divergenceCoefficients_column (a : γ) :
    transpose t d (divergenceCoefficients t B U) (column t E M) a =
      -(∑ i, (d i (E i a) + ∑ b, B a i b * E i b)) + ∑ s, U a s * M s := by
  rw [transpose_apply, column_time, spatial_sum, Fintype.sum_eq_add_sum_subtype_ne
    (fun i ↦ d i (E i a) + ∑ b, B a i b * E i b) t]
  simp only [divergenceCoefficients, column, Other, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_prod_type, neg_mul, sum_neg_distrib, sum_add_distrib]
  abel

end

variable [CommRing R] [Algebra R A] [Fintype ι] [Fintype γ] [Fintype σ]
  (d : ι → Derivation R A A) (B : γ → ι → γ → A) (U : γ → σ → A)
  (E : ι → γ → A) (M : σ → A)

/-- Finite-stage elimination of the density identity. For second-order equations the
coefficient bound allows up to third-order connection and matter coefficients. -/
theorem exists_isProlongation_divergenceCoefficients
    (hd : ∀ i j, Commute (d i : Module.End R A) (d j)) (F : ℕ → Subalgebra R A)
    (hD : ∀ (i : ι) {k : ℕ} {x : A}, x ∈ F k → d i x ∈ F (k + 1)) (hF : Monotone F)
    (k q : ℕ) (hB : ∀ a i b, B a i b ∈ F (k + 1)) (hU : ∀ a s, U a s ∈ F (k + 1))
    (hE : ∀ i a, E i a ∈ F k) (hM : ∀ s, M s ∈ F k)
    (h : ∀ a, -(∑ i, (d i (E i a) + ∑ b, B a i b * E i b)) + ∑ s, U a s * M s = 0) :
    ∃ (C : CoefficientIndex ι q → Coefficients ι γ (Other t γ σ) (F (k + q)))
      (v : Slot ι γ (Other t γ σ) q → F (k + q)),
      IsProlongation d hd (divergenceCoefficients t B U) (column t E M)
        (F (k + q)).val.toRingHom C v ∧
      ∀ s, ¬Independent t s → normalForm t q C v s = 0 := by
  classical
  have hv : ∀ l, column t E M l ∈ F k := by
    rintro (a | ⟨i, a⟩ | s)
    · exact hE t a
    · exact hE i.val a
    · exact hM s
  have hf : ∀ a i l, (divergenceCoefficients t B U).first a i l ∈ F (k + 1) := by
    rintro a i (⟨j, b⟩ | _)
    · rw [divergenceCoefficients_first_space]
      split_ifs <;> simp
    · exact zero_mem _
  have hl : ∀ a l, (divergenceCoefficients t B U).lower a l ∈ F (k + 1) := by
    rintro a (b | ⟨i, b⟩ | s)
    · exact neg_mem (hB a t b)
    · exact neg_mem (hB a i.val b)
    · exact hU a s
  obtain ⟨C, v, hc⟩ := exists_isProlongation d hd F hD hF k q _ _ hv hf hl
  refine ⟨C, v, hc, hc.normalForm_eq_zero Subtype.val_injective t ?_⟩
  exact fun a ↦ (transpose_divergenceCoefficients_column t d B U E M a).trans (h a)

/-- A divergence identity without a connection or a matter field gives a prolonged
column over the same filtration. -/
theorem exists_isProlongation_of_sum_eq_zero
    (hd : ∀ i j, Commute (d i : Module.End R A) (d j)) (F : ℕ → Subalgebra R A)
    (hD : ∀ (i : ι) {k : ℕ} {x : A}, x ∈ F k → d i x ∈ F (k + 1)) (hF : Monotone F)
    (k q : ℕ) (P : ι → A) (hP : ∀ i, P i ∈ F k) (h : ∑ i, d i (P i) = 0) :
    ∃ (C : CoefficientIndex ι q → Coefficients ι Unit (Other t Unit Empty) (F (k + q)))
      (v : Slot ι Unit (Other t Unit Empty) q → F (k + q)),
      IsProlongation d hd (divergenceCoefficients t 0 0)
        (column t (fun i (_ : Unit) ↦ P i) 0) (F (k + q)).val.toRingHom C v ∧
      ∀ s, ¬Independent t s → normalForm t q C v s = 0 := by
  refine exists_isProlongation_divergenceCoefficients (σ := Empty) t d 0 0
    (fun i (_ : Unit) ↦ P i) 0 hd F hD hF k q ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ ↦ zero_mem _
  · exact fun _ _ ↦ zero_mem _
  · exact fun i _ ↦ hP i
  · exact fun _ ↦ zero_mem _
  · simp [h]

end TauCeti.Noether
