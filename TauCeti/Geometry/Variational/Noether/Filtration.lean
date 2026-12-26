/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Geometry.Variational.Noether.Elimination

/-!
# Order control for Noether elimination

Total derivatives raise the filtration by at most one. Equations of order `k` and
operator coefficients of order at most `k+1` therefore suffice for a basis change over
stage `k+q`. In particular, for second-order equations the entire substitution at
cutoff `q` takes place in order `q+2`. The filtration need not stabilize.
-/

public section

noncomputable section

namespace TauCeti.Noether

variable {ι γ δ R A : Type*} [Fintype ι]
  [CommSemiring R] [CommSemiring A] [Algebra R A]
  (d : ι → Derivation R A A) (hd : ∀ i j, Commute (d i : Module.End R A) (d j))
  (F : ℕ → Subalgebra R A)
  (hD : ∀ (i : ι) {k : ℕ} {x : A}, x ∈ F k → d i x ∈ F (k + 1))

variable [DecidableEq ι]

include hD in
/-- Construct the prolonged equation column and all required operator coefficients
inside a single finite jet stage. Only indices of order below `q` occur in the coefficients. -/
theorem exists_isProlongation (hF : Monotone F) (k q : ℕ)
    (c : Coefficients ι γ δ A) (E : γ ⊕ δ → A)
    (hE : ∀ l, E l ∈ F k) (h₁ : ∀ a i b, c.first a i b ∈ F (k + 1))
    (h₀ : ∀ a l, c.lower a l ∈ F (k + 1)) :
    ∃ (C : CoefficientIndex ι q → Coefficients ι γ δ (F (k + q))) (v : Slot ι γ δ q → F (k + q)),
      IsProlongation d hd c E (F (k + q)).val.toRingHom C v := by
  have hm (I : ι → ℕ) (hi : ∑ i, I i < q) {x : A} (hx : x ∈ F (k + 1)) :
      multiIndexDeriv d hd I x ∈ F (k + q) :=
    hF (show k + 1 + ∑ i, I i ≤ k + q by omega) (multiIndexDeriv_mem d hd F hD I hx)
  let coeff (I : CoefficientIndex ι q) (x : A) (hx : x ∈ F (k + 1)) : F (k + q) :=
    ⟨_, hm I.val I.property hx⟩
  refine ⟨fun I ↦ ⟨fun a i b ↦ coeff I _ (h₁ a i b), fun a l ↦ coeff I _ (h₀ a l)⟩,
    fun s ↦ ⟨multiIndexDeriv d hd s.2.val (E s.1), ?_⟩, ?_⟩
  · exact hF (Nat.add_le_add_left (mem_multiIndicesLE.mp s.2.property) k)
      (multiIndexDeriv_mem d hd F hD _ (hE _))
  · constructor
    · exact fun _ _ ↦ rfl
    · exact fun _ _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl

end TauCeti.Noether
