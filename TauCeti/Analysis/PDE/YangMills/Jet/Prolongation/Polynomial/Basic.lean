/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Symbol
public import TauCeti.Geometry.Variational.PolynomialJet.LeadingTerm

/-!
# Prolongation of polynomial systems with background fields

Coefficients may be polynomials in coordinates and undifferentiated
backgrounds. The lower terms may use all first jets. At row order `d`, every
term besides the principal sum belongs to stage `d + 1` in the combined jet
algebra. This bounds both the background derivatives and the differential
order of the nonlinear field terms.
-/

@[expose] public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

namespace PolynomialModel

open MvPolynomial PolynomialJet Finsupp

/-- Polynomials in the base variables and background values. -/
abbrev Coeff (σ γ R : Type*) [CommSemiring R] := MvPolynomial (Option σ ⊕ γ) R

/-- Jet polynomials in the unknowns together with the background fields. -/
abbrev Jet (σ α β γ R : Type*) [CommSemiring R] :=
  PolynomialJet R (Option σ) ((α ⊕ β) ⊕ γ)

variable {σ α β γ R : Type*}

section Coefficients

variable [CommSemiring R]

/-- Include coefficients by putting background variables at order zero. -/
def includeCoeff (α β : Type*) (p : Coeff σ γ R) : Jet σ α β γ R :=
  rename (Sum.elim Sum.inl fun c ↦ Sum.inr (.inr c, 0)) p

theorem includeCoeff_mem_stage (α β : Type*) (p : Coeff σ γ R) :
    includeCoeff α β p ∈ stage R (Option σ) ((α ⊕ β) ⊕ γ) 0 := by
  unfold includeCoeff
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C]
    exact (stage R (Option σ) ((α ⊕ β) ⊕ γ) 0).algebraMap_mem c
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, rename_X]
    apply mul_mem hp
    cases i with
    | inl k => exact X_base_mem_stage _ k
    | inr c => exact X_field_mem_stage _ _ _ (by simp)

variable [Fintype σ] [Fintype α] [Fintype β]

/-- The principal sum with the derivative index added to each field slot.
The coefficient is left undifferentiated. -/
def topTerm (K : Symbol σ α β (Coeff σ γ R)) (i : α ⊕ β) (I : Option σ →₀ ℕ) :
    Jet σ α β γ R :=
  ∑ j, ∑ q : Option σ × Option σ,
    includeCoeff α β (K i j q.1 q.2) *
      X (Sum.inr (.inl j, I + single q.1 1 + single q.2 1))

/-- The unprolonged second-order equations. -/
def system (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)
    (i : α ⊕ β) : Jet σ α β γ R :=
  topTerm K i 0 + L i

end Coefficients

variable [CommRing R] [Fintype σ] [Fintype α] [Fintype β]
  (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)

/-- The actual difference between the iterated derivative and the shifted top term. -/
def remainder (i : α ⊕ β) (I : Option σ →₀ ℕ) : Jet σ α β γ R :=
  iteratedTotalDeriv I (system K L i) - topTerm K i I

/-- All terms differentiating a coefficient and all prolonged lower terms lie in
strictly lower order than the shifted second derivatives. -/
theorem remainder_mem_stage (hL : ∀ i, L i ∈ stage R (Option σ) ((α ⊕ β) ⊕ γ) 1)
    (i : α ⊕ β) (I : Option σ →₀ ℕ) :
    remainder K L i I ∈ stage R (Option σ) ((α ⊕ β) ⊕ γ) (I.degree + 1) := by
  rw [remainder, system, map_add, add_sub_right_comm, add_comm I.degree]
  refine add_mem ?_ (iteratedTotalDeriv_mem_stage I (hL i))
  simp only [topTerm, map_sum, ← Finset.sum_sub_distrib, zero_add]
  refine Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.sum_mem _ fun q _ ↦ ?_
  have hp := stage_mono (Nat.zero_le 1) (includeCoeff_mem_stage α β (K i j q.1 q.2))
  have h := iteratedTotalDeriv_mul_X_field_sub_mem_stage I hp (.inl j)
    (J := single q.1 1 + single q.2 1) (by simp)
  rw [add_comm (single q.1 1 + single q.2 1) I, ← add_assoc I] at h
  exact h

end PolynomialModel

end TauCeti.YangMillsJet.Prolongation
