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
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Actual Fock translation sends the entire natural creation-weight piece to the next one. -/
theorem translation_mem_weightPiece (b : Module.Basis ι R H)
    {w : ℕ} {p : HeisenbergFockSpace R H} (hp : p ∈ weightPiece b w) :
    translation p ∈ weightPiece b (w + 1) := by
  rw [mem_weightPiece] at hp ⊢
  rw [equivMvPolynomial_translation]
  apply hp.derivation 1 (polynomialTranslation R ι)
  intro i
  rw [polynomialTranslation_X]
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule ..).1 <|
    Submodule.smul_mem (MvPolynomial.weightedHomogeneousSubmodule R
    (fun i : Σ _ : ℕ, ι => i.1 + 1) (i.1 + 1 + 1)) ((i.1 : R) + 1)
    (MvPolynomial.isWeightedHomogeneous_X R
      (fun j : Σ _ : ℕ, ι => j.1 + 1) ⟨i.1 + 1, i.2⟩)

/-- Actual Fock translation raises signed weight by one, including the zero negative pieces. -/
theorem translation_mem_signedWeightPiece (b : Module.Basis ι R H)
    {q : ℤ} {p : HeisenbergFockSpace R H} (hp : p ∈ signedWeightPiece b q) :
    translation p ∈ signedWeightPiece b (q + 1) := by
  by_cases hq : 0 ≤ q
  · lift q to ℕ using hq
    rw [signedWeightPiece_natCast] at hp
    rw [← Int.natCast_one, ← Int.natCast_add, signedWeightPiece_natCast]
    exact translation_mem_weightPiece b hp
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
    (fun _ _ hp => translation_mem_weightPiece b hp) w p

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
  rw [polynomialTranslation_X]
  have h : MvPolynomial.IsWeightedHomogeneous
      (fun i : Σ _ : ℕ, ι => (i.1 : ℤ) + 1)
      (((i.1 : R) + 1) • (MvPolynomial.X ⟨i.1 + 1, i.2⟩ :
        MvPolynomial (Σ _ : ℕ, ι) R)) ((i.1 + 1 : ℕ) + 1 : ℤ) :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule ..).1 <|
    Submodule.smul_mem (MvPolynomial.weightedHomogeneousSubmodule R
      (fun i : Σ _ : ℕ, ι => (i.1 : ℤ) + 1) ((i.1 + 1 : ℕ) + 1 : ℤ)) ((i.1 : R) + 1)
      (MvPolynomial.isWeightedHomogeneous_X R
        (fun j : Σ _ : ℕ, ι => (j.1 : ℤ) + 1) ⟨i.1 + 1, i.2⟩)
  simpa only [Nat.cast_add, Nat.cast_one] using h

end TauCeti.HeisenbergFockSpace
