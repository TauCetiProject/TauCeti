/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The polynomial Heisenberg Fock action in a finite basis

For a basis b of H, variables X(j,a) represent the negative-mode states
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

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H] [Fintype I]

/-- The polynomial oscillator in basis b for form B. A negative mode multiplies by the
coordinate polynomial ∑ a, b.repr h a • X (j,a). Mode j+1 acts by
(j+1) • ∑ a, B h (b a) • pderiv (j,a), and mode zero vanishes. -/
def polynomialModeOperator (b : Module.Basis I R H) (B : LinearMap.BilinForm R H) :
    ℤ → H →ₗ[R] Module.End R (MvPolynomial (ℕ × I) R)
  | .ofNat 0 => 0
  | .ofNat (j + 1) =>
      ((j : R) + 1) • ∑ a, (B.flip (b a)).smulRight (MvPolynomial.pderiv (j, a)).toLinearMap
  | .negSucc j =>
      LinearMap.mul R (MvPolynomial (ℕ × I) R) ∘ₗ
        ∑ a, (b.coord a).smulRight (MvPolynomial.X (j, a))

/-- The zero polynomial mode vanishes. -/
@[simp]
theorem polynomialModeOperator_zero (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) : polynomialModeOperator b B 0 = 0 :=
  (rfl)

/-- The negative constructor-indexed mode is multiplication by the coordinate polynomial. -/
theorem polynomialModeOperator_negSucc (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.negSucc j) h =
      LinearMap.mulLeft R (∑ a, b.repr h a • MvPolynomial.X (j, a)) := by
  apply LinearMap.ext
  intro p
  simp only [polynomialModeOperator, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, Module.Basis.coord_apply, LinearMap.mul_apply',
    LinearMap.mulLeft_apply]

/-- The positive constructor-indexed mode contracts through the Gram matrix of B. -/
theorem polynomialModeOperator_ofNat_succ (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.ofNat (j + 1)) h =
      ((j : R) + 1) • ∑ a, B h (b a) • (MvPolynomial.pderiv (j, a)).toLinearMap := by
  simp [polynomialModeOperator]

/-- Every negative mode multiplies a polynomial by the coordinate polynomial of h. -/
@[simp]
theorem polynomialModeOperator_neg_natCast_sub_one_apply (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (ℕ × I) R) :
    polynomialModeOperator b B (-(j : ℤ) - 1) h p =
      (∑ a, b.repr h a • MvPolynomial.X (j, a)) * p := by
  rw [show -(j : ℤ) - 1 = Int.negSucc j by omega, polynomialModeOperator_negSucc,
    LinearMap.mulLeft_apply]

/-- Every positive mode is the sum of partial derivatives weighted by the Gram matrix. -/
@[simp]
theorem polynomialModeOperator_natCast_add_one_apply (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (ℕ × I) R) :
    polynomialModeOperator b B ((j : ℤ) + 1) h p =
      ((j : R) + 1) • ∑ a, B h (b a) • MvPolynomial.pderiv (j, a) p := by
  rw [← Nat.cast_succ, ← Int.ofNat_eq_natCast, polynomialModeOperator_ofNat_succ]
  simp

private theorem annihilation_eq_sum (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (c : Module.Basis (ℕ × I) R (ℕ →₀ H))
    (hc : ∀ j a, c (j, a) = Finsupp.single j (b a)) (j : ℕ) (h : H) :
    annihilation B j h =
      ((j : R) + 1) • ∑ a, B h (b a) • SymmetricAlgebra.pderiv (c.coord (j, a)) := by
  classical
  apply SymmetricAlgebra.derivation_ext
  have key :
      (annihilation B j h).toLinearMap ∘ₗ SymmetricAlgebra.ι R (ℕ →₀ H) =
        (((j : R) + 1) • ∑ a, B h (b a) •
          SymmetricAlgebra.pderiv (c.coord (j, a))).toLinearMap ∘ₗ
            SymmetricAlgebra.ι R (ℕ →₀ H) := by
    apply c.ext
    rintro ⟨l, a⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
    conv_lhs => rw [hc l a, annihilation_ι_single]
    by_cases hl : l = j
    · subst l
      simp [SymmetricAlgebra.pderiv_ι, Module.Basis.coord_apply,
        Algebra.smul_def, Finsupp.single_apply]
    · simp [SymmetricAlgebra.pderiv_ι, Module.Basis.coord_apply,
        Algebra.smul_def, hl, Ne.symm hl]
  exact LinearMap.congr_fun key

private theorem equivMvPolynomial_ι_single (b : Module.Basis I R H)
    (c : Module.Basis (ℕ × I) R (ℕ →₀ H))
    (hc : ∀ j a, c (j, a) = Finsupp.single j (b a)) (j : ℕ) (h : H) :
    SymmetricAlgebra.equivMvPolynomial c
        (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j h)) =
      ∑ a, b.repr h a • MvPolynomial.X (j, a) := by
  let f := (SymmetricAlgebra.equivMvPolynomial c).toLinearMap ∘ₗ
    SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j
  change f h = _
  conv_lhs => rw [← b.sum_repr h, map_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [map_smul]
  change b.repr h a • SymmetricAlgebra.equivMvPolynomial c
    (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j (b a))) = _
  rw [← hc j a, SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- The symmetric-algebra equivalence for the basis assembled from b intertwines every
Fock mode with the polynomial oscillator for the arbitrary form B. -/
theorem equivMvPolynomial_modeOperator (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (n : ℤ) (h : H) (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))
        (modeOperator B n h p) =
      polynomialModeOperator b B n h (SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I)) p) := by
  classical
  let c := (Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I)
  have hc (j : ℕ) (a : I) : c (j, a) = Finsupp.single j (b a) := by
    simp [c, Finsupp.coe_basis]
  change SymmetricAlgebra.equivMvPolynomial c (modeOperator B n h p) =
    polynomialModeOperator b B n h (SymmetricAlgebra.equivMvPolynomial c p)
  cases n with
  | ofNat j =>
    cases j with
    | zero => simp
    | succ j =>
      rw [modeOperator_ofNat_succ, annihilation_eq_sum b B c hc,
        polynomialModeOperator_ofNat_succ]
      simp only [Derivation.coe_smul_linearMap, Derivation.coe_sum_linearMap,
        LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Derivation.coeFn_coe]
      congr 1
      apply Finset.sum_congr rfl
      intro a _ha
      simpa only [map_smul] using congrArg (B h (b a) • ·)
        (SymmetricAlgebra.equivMvPolynomial_pderiv_coord c (j, a) p)
  | negSucc j =>
    rw [modeOperator_negSucc, LinearMap.mulLeft_apply, map_mul,
      equivMvPolynomial_ι_single b c hc, polynomialModeOperator_negSucc,
      LinearMap.mulLeft_apply]

/-- The inverse equivalence carries each polynomial oscillator back to the Fock mode. -/
theorem equivMvPolynomial_symm_polynomialModeOperator (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (n : ℤ) (h : H) (p : MvPolynomial (ℕ × I) R) :
    (SymmetricAlgebra.equivMvPolynomial
      ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))).symm
        (polynomialModeOperator b B n h p) =
      modeOperator B n h ((SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))).symm p) := by
  let e := SymmetricAlgebra.equivMvPolynomial
    ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))
  change e.symm (polynomialModeOperator b B n h p) = modeOperator B n h (e.symm p)
  apply e.injective
  have key : e (modeOperator B n h (e.symm p)) =
      polynomialModeOperator b B n h (e (e.symm p)) :=
    equivMvPolynomial_modeOperator b B n h (e.symm p)
  simpa only [e.apply_symm_apply] using key.symm

section Translation

omit [Fintype I]

/-- The polynomial translation sends X(j,a) to (j+1) • X(j+1,a).
It is defined on all polynomial states by the derivation constructor. -/
def polynomialTranslation (R I : Type*) [CommRing R] :
    Derivation R (MvPolynomial (ℕ × I) R) (MvPolynomial (ℕ × I) R) :=
  MvPolynomial.mkDerivation R fun ia ↦ ((ia.1 : R) + 1) •
    MvPolynomial.X (ia.1 + 1, ia.2)

/-- Polynomial translation advances each oscillator variable by one with its mode weight. -/
@[simp]
theorem polynomialTranslation_X (j : ℕ) (a : I) :
    polynomialTranslation R I (MvPolynomial.X (j, a)) =
      ((j : R) + 1) • MvPolynomial.X (j + 1, a) := by
  simp [polynomialTranslation]

/-- The basis equivalence assembled from `b` carries Fock `translation` to
`polynomialTranslation R I` on every state. -/
theorem equivMvPolynomial_translation (b : Module.Basis I R H)
    (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))
        (translation p) =
      polynomialTranslation R I (SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I)) p) := by
  classical
  let c := (Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I)
  let e := SymmetricAlgebra.equivMvPolynomial c
  have hc (j : ℕ) (a : I) : c (j, a) = Finsupp.single j (b a) := by
    simp [c, Finsupp.coe_basis]
  have key : e.toLinearMap ∘ₗ translation.toLinearMap ∘ₗ
        SymmetricAlgebra.ι R (ℕ →₀ H) =
      (polynomialTranslation R I).toLinearMap ∘ₗ e.toLinearMap ∘ₗ
        SymmetricAlgebra.ι R (ℕ →₀ H) := by
    apply c.ext
    rintro ⟨j, a⟩
    change e (translation (SymmetricAlgebra.ι R (ℕ →₀ H) (c (j, a)))) =
      polynomialTranslation R I (e (SymmetricAlgebra.ι R (ℕ →₀ H) (c (j, a))))
    rw [hc j a, translation_ι_single, map_smul, ← hc (j + 1) a, ← hc j a]
    simp [e, polynomialTranslation_X]
  change e (translation p) = polynomialTranslation R I (e p)
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp [e]
  | ι v => exact LinearMap.congr_fun key v
  | mul p q hp hq => simp [Derivation.leibniz, hp, hq]
  | add p q hp hq => simp [hp, hq]

/-- The inverse basis equivalence carries polynomial translation back to Fock translation. -/
theorem equivMvPolynomial_symm_polynomialTranslation (b : Module.Basis I R H)
    (p : MvPolynomial (ℕ × I) R) :
    (SymmetricAlgebra.equivMvPolynomial
      ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))).symm
        (polynomialTranslation R I p) =
      translation ((SymmetricAlgebra.equivMvPolynomial
        ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))).symm p) := by
  let e := SymmetricAlgebra.equivMvPolynomial
    ((Finsupp.basis fun _ : ℕ => b).reindex (Equiv.sigmaEquivProd ℕ I))
  change e.symm (polynomialTranslation R I p) = translation (e.symm p)
  apply e.injective
  have key : e (translation (e.symm p)) = polynomialTranslation R I (e (e.symm p)) :=
    equivMvPolynomial_translation b (e.symm p)
  simpa only [e.apply_symm_apply] using key.symm

end Translation

end TauCeti.HeisenbergFockSpace
