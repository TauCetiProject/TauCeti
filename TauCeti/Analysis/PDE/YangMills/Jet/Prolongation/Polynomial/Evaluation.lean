/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Polynomial.Basic
public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Truncation

/-!
# Actual prolonged equations on finite data

At field order `m + 2`, supply the base point, the background through
order `m + 1` and the unknown fields through order `m + 2`. Evaluate the
iterated total derivatives on this data. The resulting equations have
the same principal coefficients as the original equations. The derived
remainder is lower order and compatible across stages.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

namespace PolynomialModel

open MvPolynomial PolynomialJet Finsupp

/-- Variables in the joint jet polynomial algebra. -/
abbrev Index (σ α β γ : Type*) :=
  Option σ ⊕ (((α ⊕ β) ⊕ γ) × (Option σ →₀ ℕ))

variable {σ α β γ R : Type*} {m n : ℕ}

section Evaluation

variable [CommSemiring R] (x : Option σ → R) (b : γ → Multi (Option σ) (m + 1) → R)
  (u : Slot σ α β (m + 2) → R)

/-- Assign values to all formal variables using zero outside the supplied stages. -/
@[expose] def values : Index σ α β γ → R
  | .inl k => x k
  | .inr (.inl j, I) => if h : I.degree ≤ m + 2 then u (j, ⟨I, h⟩) else 0
  | .inr (.inr c, I) => if h : I.degree ≤ m + 1 then b c ⟨I, h⟩ else 0

/-- Evaluate each coefficient at the point and the background values. -/
def symbolAt (K : Symbol σ α β (Coeff σ γ R)) : Symbol σ α β R :=
  fun i j k l ↦ aeval (Sum.elim x fun c ↦ b c ⟨0, by simp⟩) (K i j k l)

theorem symbolAt_apply (K : Symbol σ α β (Coeff σ γ R)) (i j : α ⊕ β) (k l : Option σ) :
    symbolAt x b K i j k l =
      aeval (Sum.elim x fun c ↦ b c ⟨0, by simp⟩) (K i j k l) := (rfl)

/-- Evaluating a coefficient only needs the base point and background values. -/
theorem aeval_includeCoeff (p : Coeff σ γ R) :
    aeval (values x b u) (includeCoeff α β p) =
      aeval (Sum.elim x fun c ↦ b c ⟨0, by simp⟩) p := by
  rw [includeCoeff_eq, aeval_rename]
  congr 2
  funext i
  cases i <;> simp [values]

variable [Fintype σ] [Fintype α] [Fintype β]

/-- The shifted polynomial top term evaluates to the ordered principal sum. -/
theorem aeval_topTerm (K : Symbol σ α β (Coeff σ γ R)) (i : Row σ α β m) :
    aeval (values x b u) (topTerm K (label i).1 (label i).2.val) =
      principal (symbolAt x b K) u i := by
  simp only [topTerm_eq, map_sum, map_mul, aeval_includeCoeff, aeval_X, principal_apply,
    symbolAt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hd : ((label i).2.val + single q.1 1 + single q.2 1).degree ≤ m + 2 :=
    (shift (label i).2 q.1 q.2).property
  rw [values, dite_eq_left hd]
  rfl

end Evaluation

section

variable [CommRing R] [Fintype σ] [Fintype α] [Fintype β]
  (x : Option σ → R) (b : γ → Multi (Option σ) (m + 1) → R)
  (u : Slot σ α β (m + 2) → R)

/-- Evaluation of the actual iterated total derivatives indexed by the independent rows. -/
def prolonged (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)
    (i : Row σ α β m) : R :=
  aeval (values x b u) (iteratedTotalDeriv (label i).2.val (system K L (label i).1))

theorem prolonged_apply (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)
    (i : Row σ α β m) :
    prolonged x b u K L i =
      aeval (values x b u) (iteratedTotalDeriv (label i).2.val (system K L (label i).1)) := (rfl)

end

variable [CommRing R] [Fintype σ] [Fintype α] [Fintype β]
  (x : Option σ → R) (b : γ → Multi (Option σ) (m + 1) → R)
  (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)

/-- Evaluate the formal remainder on a finite jet. Its lower order follows when `L`
belongs to stage one. -/
def lower (u : Slot σ α β (m + 2) → R) (i : Row σ α β m) : R :=
  aeval (values x b u) (remainder K L (label i).1 (label i).2.val)

theorem lower_apply (u : Slot σ α β (m + 2) → R) (i : Row σ α β m) :
    lower x b K L u i =
      aeval (values x b u) (remainder K L (label i).1 (label i).2.val) := (rfl)

/-- The evaluated total derivatives agree with the equations used in the block solver. -/
theorem prolonged_eq (u : Slot σ α β (m + 2) → R) :
    prolonged x b u K L = equations (symbolAt x b K) (lower x b K L) u := by
  funext i
  rw [equations_eq, Pi.add_apply, lower, remainder_eq, map_sub, aeval_topTerm, add_sub_cancel]
  rfl

variable (hL : ∀ i, L i ∈ stage R (Option σ) ((α ⊕ β) ⊕ γ) 1)
include hL

private theorem aeval_remainder_eq (i : α ⊕ β) (I : Option σ →₀ ℕ)
    {f g : Index σ α β γ → R} (hx : ∀ k, f (.inl k) = g (.inl k))
    (h : ∀ j J, J.degree ≤ I.degree + 1 → f (.inr (j, J)) = g (.inr (j, J))) :
    aeval f (remainder K L i I) = aeval g (remainder K L i I) := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl ?_ rfl
  rintro (k | ⟨j, J⟩) hv _
  · exact hx k
  exact h j J ((mem_stage_iff _ _).mp (remainder_mem_stage K L hL i I) j J hv)

/-- The polynomial hypothesis on the original first jets suffices at all orders. -/
theorem isLowerOrder_lower : IsLowerOrder (lower x b K L) := by
  intro i u v huv
  refine aeval_remainder_eq K L hL _ _ ?_ ?_
  · exact fun _ ↦ rfl
  rintro (j | c) J hJ
  · have hj : J.degree ≤ m + 2 := by have := (label i).2.property; omega
    rw [values, values, dite_eq_left hj, dite_eq_left hj]
    exact huv _ (Nat.lt_succ_of_le hJ)
  rfl

/-- A higher background jet restricts along with the unknown fields. -/
theorem compatible_lower (h : m ≤ n) (c : γ → Multi (Option σ) (n + 1) → R) :
    Compatible h (lower x (fun a I ↦ c a (raise (Nat.add_le_add_right h 1) I)) K L)
      (lower x c K L) := by
  intro u i
  rw [lower, lower, label_raiseRow]
  refine aeval_remainder_eq K L hL _ _ ?_ ?_
  · exact fun _ ↦ rfl
  rintro (j | a) J hj
  · have hm : J.degree ≤ m + 2 := by have := (label i).2.property; omega
    have hn : J.degree ≤ n + 2 := by omega
    rw [values, values, dite_eq_left hm, dite_eq_left hn]
    rfl
  have hm : J.degree ≤ m + 1 := hj.trans (Nat.succ_le_succ (label i).2.property)
  have hn : J.degree ≤ n + 1 := by omega
  rw [values, values, dite_eq_left hm, dite_eq_left hn]
  rfl

end PolynomialModel

end TauCeti.YangMillsJet.Prolongation
