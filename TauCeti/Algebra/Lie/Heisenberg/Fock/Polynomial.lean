/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The polynomial Heisenberg Fock action in any chosen basis

For a basis b of H, variables X ⟨j, a⟩ represent the negative-mode states
(b a)(-(j+1))|0⟩. Creation multiplies by the coordinate linear polynomial;
annihilation contracts with the Gram matrix of the arbitrary form B.
No nondegeneracy or nonzero-level assumption is needed.
The file also defines polynomial translation and proves that the basis equivalence carries Fock
translation to it.

## References

* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed.,
  American Mathematical Society (2004), §2.1.
* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed.,
  American Mathematical Society (1998), §3.5.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private def polynomialAnnihilation (b : Module.Basis I R H) (B : LinearMap.BilinForm R H)
    (j : ℕ) : H →ₗ[R] Derivation R (MvPolynomial (Σ _ : ℕ, I) R)
      (MvPolynomial (Σ _ : ℕ, I) R) :=
  (MvPolynomial.mkDerivationEquiv R).toLinearMap ∘ₗ
    LinearMap.pi (fun ia : Σ _ : ℕ, I =>
      if ia.1 = j then (B.flip (b ia.2)).smulRight 1 else 0)

/-- The polynomial oscillator for any chosen basis. Creation uses the finite support of
b.repr h; annihilation is the derivation specified by its constant Gram contractions. -/
def polynomialModeOperator (b : Module.Basis I R H) (B : LinearMap.BilinForm R H) :
    ℤ → H →ₗ[R] Module.End R (MvPolynomial (Σ _ : ℕ, I) R)
  | .ofNat 0 => 0
  | .ofNat (j + 1) =>
      let D := polynomialAnnihilation b B j
      ((j : R) + 1) •
        { toFun := fun h => (D h).toLinearMap
          map_add' := by intro h k; rw [map_add]; rfl
          map_smul' := by intro r h; rw [map_smul]; rfl }
  | .negSucc j =>
      LinearMap.mul R (MvPolynomial (Σ _ : ℕ, I) R) ∘ₗ
        b.constr R (fun a => MvPolynomial.X ⟨j, a⟩)

/-- The zero polynomial mode vanishes. -/
@[simp]
theorem polynomialModeOperator_zero (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) : polynomialModeOperator b B 0 = 0 :=
  (rfl)

/-- A negative mode multiplies by the finitely supported chosen-basis coordinates. -/
theorem polynomialModeOperator_negSucc_sparse (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.negSucc j) h =
      LinearMap.mulLeft R ((b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩) := by
  apply LinearMap.ext
  intro p
  simp only [polynomialModeOperator, LinearMap.comp_apply, Module.Basis.constr_apply,
    LinearMap.mul_apply', LinearMap.mulLeft_apply]

/-- A positive mode is the derivation with the specified constant Gram contractions. -/
theorem polynomialModeOperator_ofNat_succ_derivation (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.ofNat (j + 1)) h =
      ((j : R) + 1) • (MvPolynomial.mkDerivation R
        (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0)).toLinearMap := by
  have hd : (LinearMap.pi (fun ia : Σ _ : ℕ, I =>
      if ia.1 = j then (B.flip (b ia.2)).smulRight (1 : MvPolynomial (Σ _ : ℕ, I) R)
      else 0)) h = fun ia => if ia.1 = j then B h (b ia.2) • 1 else 0 := by
    funext ia
    change (if ia.1 = j then (B.flip (b ia.2)).smulRight
      (1 : MvPolynomial (Σ _ : ℕ, I) R) else 0) h = _
    split <;> rfl
  apply LinearMap.ext
  intro p
  simp [polynomialModeOperator, polynomialAnnihilation, MvPolynomial.mkDerivationEquiv, hd]

/-- The negative constructor-indexed mode in a finite basis is the full coordinate sum. -/
theorem polynomialModeOperator_negSucc [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.negSucc j) h =
      LinearMap.mulLeft R (∑ a, b.repr h a • MvPolynomial.X ⟨j, a⟩) := by
  rw [polynomialModeOperator_negSucc_sparse, Finsupp.sum_fintype]
  intro a
  simp

/-- The positive constructor-indexed mode in a finite basis is the full partial-derivative sum. -/
theorem polynomialModeOperator_ofNat_succ [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.ofNat (j + 1)) h =
      ((j : R) + 1) • ∑ a, B h (b a) • (MvPolynomial.pderiv ⟨j, a⟩).toLinearMap := by
  classical
  have hd : MvPolynomial.mkDerivation R
      (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0) =
      ∑ a, B h (b a) • MvPolynomial.pderiv ⟨j, a⟩ := by
    apply MvPolynomial.derivation_ext
    rintro ⟨l, a⟩
    by_cases hl : l = j
    · subst l
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    · simp [MvPolynomial.pderiv_X, hl]
  rw [polynomialModeOperator_ofNat_succ_derivation, hd, Derivation.coe_sum_linearMap]
  simp only [Derivation.coe_smul_linearMap]

/-- Every negative mode uses only the finite support of the creation vector coordinates. -/
theorem polynomialModeOperator_neg_natCast_sub_one_apply_sparse (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B (-(j : ℤ) - 1) h p =
      ((b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩) * p := by
  rw [show -(j : ℤ) - 1 = Int.negSucc j by omega, polynomialModeOperator_negSucc_sparse,
    LinearMap.mulLeft_apply]

/-- Every negative mode in a finite basis multiplies by the full coordinate polynomial. -/
@[simp]
theorem polynomialModeOperator_neg_natCast_sub_one_apply [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B (-(j : ℤ) - 1) h p =
      (∑ a, b.repr h a • MvPolynomial.X ⟨j, a⟩) * p := by
  rw [show -(j : ℤ) - 1 = Int.negSucc j by omega, polynomialModeOperator_negSucc,
    LinearMap.mulLeft_apply]

/-- Every positive mode in a finite basis is the weighted full partial-derivative sum. -/
@[simp]
theorem polynomialModeOperator_natCast_add_one_apply [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B ((j : ℤ) + 1) h p =
      ((j : R) + 1) • ∑ a, B h (b a) • MvPolynomial.pderiv ⟨j, a⟩ p := by
  rw [← Nat.cast_succ, ← Int.ofNat_eq_natCast, polynomialModeOperator_ofNat_succ]
  simp

private theorem equivMvPolynomial_ι_single_sparse (b : Module.Basis I R H)
    (j : ℕ) (h : H) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
      (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j h)) =
      (b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩ := by
  conv_lhs =>
    rw [← b.linearCombination_repr h, Finsupp.linearCombination_apply, Finsupp.single_sum]
  simp only [map_finsuppSum, ← Finsupp.smul_single, map_smul,
    equivMvPolynomial_ι_single_basis]

private theorem equivMvPolynomial_annihilation (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) (annihilation B j h p) =
      (((j : R) + 1) • MvPolynomial.mkDerivation R
        (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0))
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) p) := by
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
  let D : Derivation R (MvPolynomial (Σ _ : ℕ, I) R)
      (MvPolynomial (Σ _ : ℕ, I) R) := ((j : R) + 1) • MvPolynomial.mkDerivation R
    (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0)
  have key : e.toLinearMap ∘ₗ (annihilation B j h).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R (ℕ →₀ H) =
      D.toLinearMap ∘ₗ e.toLinearMap ∘ₗ SymmetricAlgebra.ι R (ℕ →₀ H) := by
    apply (Finsupp.basis fun _ : ℕ => b).ext
    rintro ⟨l, a⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply]
    rw [Finsupp.coe_basis, annihilation_ι_single]
    simp only [e, equivMvPolynomial_ι_single_basis]
    by_cases hl : l = j
    · subst l
      simp [D, Algebra.smul_def, map_mul]
    · simp [D, hl]
  change e (annihilation B j h p) = D (e p)
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp [e]
  | ι v => exact LinearMap.congr_fun key v
  | mul p q hp hq => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hq]
  | add p q hp hq => simp [hp, hq]

/-- The chosen-basis equivalence intertwines every Fock mode on every state,
without a finiteness assumption on the basis index. -/
theorem equivMvPolynomial_modeOperator (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (n : ℤ) (h : H) (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) (modeOperator B n h p) =
      polynomialModeOperator b B n h
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) p) := by
  cases n with
  | ofNat j =>
    cases j with
    | zero => simp
    | succ j =>
      rw [modeOperator_ofNat_succ, polynomialModeOperator_ofNat_succ_derivation]
      exact equivMvPolynomial_annihilation b B j h p
  | negSucc j =>
    rw [modeOperator_negSucc, LinearMap.mulLeft_apply, map_mul,
      equivMvPolynomial_ι_single_sparse, polynomialModeOperator_negSucc_sparse,
      LinearMap.mulLeft_apply]

/-- The inverse chosen-basis equivalence carries every polynomial mode to its Fock mode. -/
theorem equivMvPolynomial_symm_polynomialModeOperator (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (n : ℤ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm
      (polynomialModeOperator b B n h p) =
      modeOperator B n h
        ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm p) := by
  exact (AlgEquiv.symm_apply_eq _).2 (by
    rw [equivMvPolynomial_modeOperator, AlgEquiv.apply_symm_apply])

section Translation

/-- The polynomial translation sends X ⟨j, a⟩ to (j+1) • X ⟨j + 1, a⟩.
It is defined on all polynomial states by the derivation constructor. -/
def polynomialTranslation (R I : Type*) [CommRing R] :
    Derivation R (MvPolynomial (Σ _ : ℕ, I) R) (MvPolynomial (Σ _ : ℕ, I) R) :=
  MvPolynomial.mkDerivation R fun ia ↦ ((ia.1 : R) + 1) •
    MvPolynomial.X ⟨ia.1 + 1, ia.2⟩

/-- Polynomial translation advances each oscillator variable by one with its mode weight. -/
@[simp]
theorem polynomialTranslation_X (j : ℕ) (a : I) :
    polynomialTranslation R I (MvPolynomial.X ⟨j, a⟩) =
      ((j : R) + 1) • MvPolynomial.X ⟨j + 1, a⟩ := by
  simp [polynomialTranslation]

/-- The basis equivalence assembled from `b` carries Fock `translation` to
`polynomialTranslation R I` on every state. -/
theorem equivMvPolynomial_translation (b : Module.Basis I R H)
    (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : ℕ => b)
        (translation p) =
      polynomialTranslation R I (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : ℕ => b) p) := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
  have key : e.toLinearMap ∘ₗ translation.toLinearMap ∘ₗ
        SymmetricAlgebra.ι R (ℕ →₀ H) =
      (polynomialTranslation R I).toLinearMap ∘ₗ e.toLinearMap ∘ₗ
        SymmetricAlgebra.ι R (ℕ →₀ H) := by
    apply (Finsupp.basis fun _ : ℕ => b).ext
    rintro ⟨j, a⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply]
    rw [Finsupp.coe_basis, translation_ι_single, map_smul]
    simp only [e, equivMvPolynomial_ι_single_basis, polynomialTranslation_X]
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι v => exact LinearMap.congr_fun key v
  | mul p q hp hq => simp [Derivation.leibniz, hp, hq]
  | add p q hp hq => simp [hp, hq]

/-- The inverse basis equivalence carries polynomial translation back to Fock translation. -/
theorem equivMvPolynomial_symm_polynomialTranslation (b : Module.Basis I R H)
    (p : MvPolynomial (Σ _ : ℕ, I) R) :
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basis fun _ : ℕ => b)).symm
        (polynomialTranslation R I p) =
      translation ((SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : ℕ => b)).symm p) := by
  exact (AlgEquiv.symm_apply_eq _).2 (by
    rw [equivMvPolynomial_translation, AlgEquiv.apply_symm_apply])

end Translation

end TauCeti.HeisenbergFockSpace
