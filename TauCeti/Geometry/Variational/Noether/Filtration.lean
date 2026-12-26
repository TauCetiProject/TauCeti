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

include hD in
/-- An iterated derivative costs at most the total order of its multi-index. -/
theorem multiIndexDeriv_mem (I : ι → ℕ) {k : ℕ} {x : A} (hx : x ∈ F k) :
    multiIndexDeriv d hd I x ∈ F (k + ∑ i, I i) := by
  classical
  induction I using WellFounded.induction (measure (fun a : ι → ℕ ↦ ∑ i, a i)).wf with
  | h I ih =>
    by_cases h : I = 0
    · simpa [h] using hx
    obtain ⟨J, i, rfl, hJ⟩ := exists_eq_add_single h
    have ht : ∑ j, J j < ∑ j, (J + Pi.single i 1 : ι → ℕ) j := by
      rw [hJ]
      exact Nat.lt_succ_self _
    rw [multiIndexDeriv_add_single', mul_apply_eq_comp, Derivation.coeFn_coe, hJ, ← add_assoc]
    exact hD i (ih J ht)

variable [DecidableEq ι]

include hD in
/-- Construct the prolonged equation column and all required operator coefficients
inside a single finite stage. Coefficient indices outside the budget are set to zero. -/
theorem exists_prolongation (hF : Monotone F) (k q : ℕ)
    (c : Coefficients ι γ δ A) (E : γ ⊕ δ → A)
    (hE : ∀ l, E l ∈ F k) (h₁ : ∀ a i b, c.first a i b ∈ F (k + 1))
    (h₀ : ∀ a l, c.lower a l ∈ F (k + 1)) :
    ∃ (C : (ι → ℕ) → Coefficients ι γ δ (F (k + q))) (v : Slot ι γ δ q → F (k + q)),
      IsProlongation d hd c E (F (k + q)).val.toRingHom C v := by
  have hm (I : ι → ℕ) (hi : ∑ i, I i < q) {x : A} (hx : x ∈ F (k + 1)) :
      multiIndexDeriv d hd I x ∈ F (k + q) :=
    hF (show k + 1 + ∑ i, I i ≤ k + q by omega) (multiIndexDeriv_mem d hd F hD I hx)
  let coeff (I : ι → ℕ) (x : A) (hx : x ∈ F (k + 1)) : F (k + q) :=
    if h : ∑ i, I i < q then ⟨_, hm I h hx⟩ else 0
  refine ⟨fun I ↦ ⟨fun a i b ↦ coeff I _ (h₁ a i b), fun a l ↦ coeff I _ (h₀ a l)⟩,
    fun s ↦ ⟨multiIndexDeriv d hd s.2.val (E s.1), ?_⟩, ?_⟩
  · exact hF (Nat.add_le_add_left (mem_multiIndicesLE.mp s.2.property) k)
      (multiIndexDeriv_mem d hd F hD _ (hE _))
  · constructor
    · exact fun _ _ ↦ rfl
    · intro I hI a i b
      simp [coeff, hI]
    · intro I hI a l
      simp [coeff, hI]

end TauCeti.Noether
