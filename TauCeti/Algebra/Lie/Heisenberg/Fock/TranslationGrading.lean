/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Polynomial
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-! # Translation and creation-weight grading of Fock space

The actual Fock translation derivation raises every natural and signed creation-weight
piece by one. It intertwines the homogeneous projections on all states. These laws use
only the chosen basis and the commutative coefficient ring; no bilinear form, finite
basis or divisibility assumption is required.

## References

* F. K. Popov's HeisenbergN development in the maintained
  [Lean_VOA revision 72b113f](https://github.com/jcguu95/Lean_VOA/tree/72b113f),
  for the creation-weight and translation conventions, with Leonardo Rastelli
  credited for the original Lean VOA work.
* E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4,
  Bourbaki seminar 875, printed page 875-06, for the complex rank-one Fock
  model with `T1 = 0` and `[T, bᵢ] = −i bᵢ₋₁`.

These sources fix the conventions. The arbitrary-ring whole-piece and component
laws below are conditional project proofs using the existing native polynomial
translation and weighted-homogeneity APIs; they are not asserted to follow from
the complex rank-one example alone.
-/

public section
noncomputable section

namespace Module.Basis

open TauCeti TauCeti.HeisenbergFockSpace

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private theorem polynomialTranslation_X_isWeightedHomogeneous {M : Type*}
    [AddCommMonoid M] (w : (Σ _ : ℕ, ι) → M) (i : Σ _ : ℕ, ι) :
    (polynomialTranslation R ι (MvPolynomial.X i)).IsWeightedHomogeneous w
      (w ⟨i.1 + 1, i.2⟩) := by
  rw [polynomialTranslation_X, ← MvPolynomial.C_mul']
  exact (MvPolynomial.isWeightedHomogeneous_X R w ⟨i.1 + 1, i.2⟩).C_mul _

private theorem hX (i : Σ _ : ℕ, ι) :
    (polynomialTranslation R ι (MvPolynomial.X i)).IsWeightedHomogeneous
      (fun j : Σ _ : ℕ, ι => j.1 + 1) (i.1 + 1 + 1) :=
  polynomialTranslation_X_isWeightedHomogeneous _ i

/-- Actual Fock translation sends the entire natural creation-weight piece to the next one. -/
theorem translation_mem_weightPiece (b : Module.Basis ι R H)
    {w : ℕ} {p : HeisenbergFockSpace R H} (hp : p ∈ weightPiece b w) :
    translation p ∈ weightPiece b (w + 1) := by
  rw [mem_weightPiece] at hp ⊢
  rw [equivMvPolynomial_translation]
  apply hp.derivation 1 (polynomialTranslation R ι)
  exact hX

/-- Actual Fock translation raises signed weight by one, including the zero negative pieces. -/
theorem translation_mem_signedWeightPiece (b : Module.Basis ι R H)
    {q : ℤ} {p : HeisenbergFockSpace R H} (hp : p ∈ signedWeightPiece b q) :
    translation p ∈ signedWeightPiece b (q + 1) := by
  by_cases hq : 0 ≤ q
  · lift q to ℕ using hq
    rw [signedWeightPiece_natCast] at hp
    rw [← Int.natCast_one, ← Int.natCast_add, signedWeightPiece_natCast]
    exact b.translation_mem_weightPiece hp
  · rw [signedWeightPiece_eq_bot_of_neg b (lt_of_not_ge hq), Submodule.mem_bot] at hp
    rw [hp, map_zero]
    exact (signedWeightPiece b (q + 1)).zero_mem

/-- Translation of each actual Fock homogeneous component is the next component of translation. -/
theorem translation_decompose_weightPiece (b : Module.Basis ι R H)
    (p : HeisenbergFockSpace R H) (w : ℕ) :
    translation (DirectSum.decompose (weightPiece b) p w : HeisenbergFockSpace R H) =
      (DirectSum.decompose (weightPiece b) (translation p) (w + 1) :
        HeisenbergFockSpace R H) := by
  exact DirectSum.map_decompose_shift (weightPiece b) (weightPiece b)
    (translation (R := R) (H := H)).toLinearMap.toAddMonoidHom
    (fun w => w + 1) (fun _ _ h => Nat.add_right_cancel h)
    (fun _ _ hp => b.translation_mem_weightPiece hp) w p

/-- Signed polynomial-coordinate components also intertwine actual translation on every state. -/
theorem translation_signedWeightComponent (b : Module.Basis ι R H)
    (p : HeisenbergFockSpace R H) (q : ℤ) :
    translation ((SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basis fun _ : ℕ => b)).symm
        (MvPolynomial.weightedHomogeneousComponent
          (fun i : Σ _ : ℕ, ι => (i.1 : ℤ) + 1) q
          (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) p))) =
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm
        (MvPolynomial.weightedHomogeneousComponent
          (fun i : Σ _ : ℕ, ι => (i.1 : ℤ) + 1) (q + 1)
          (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
            (translation p))) := by
  apply (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).injective
  rw [equivMvPolynomial_translation, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, equivMvPolynomial_translation]
  symm
  apply MvPolynomial.weightedHomogeneousComponent_derivation 1 (polynomialTranslation R ι)
  intro i
  simpa [Function.comp_def] using (hX (R := R) i).comp_weight (Nat.castAddMonoidHom ℤ)

end Module.Basis
