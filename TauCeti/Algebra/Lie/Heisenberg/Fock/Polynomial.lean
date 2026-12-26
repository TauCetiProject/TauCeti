/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.RingTheory.MvPolynomial.Derivation

/-!
# The polynomial Heisenberg Fock action in any chosen basis

Let `b` be a basis of an `R`-module `H`, and let `B` be an arbitrary bilinear form.
The variable `X ⟨j, a⟩` represents the creation state `(b a)(-(j+1))|0⟩`.
The mode `-(j+1)` of `h` multiplies by the finite coordinate polynomial
`(b.repr h).sum fun a c => c • X ⟨j, a⟩`. The mode `j+1` is `((j : R) + 1)`
times the derivation sending `X ⟨j, a⟩` to the constant polynomial `B h (b a)`
and every variable with a different first index to zero. Mode zero is zero.
The basis equivalence intertwines these operators with the existing Fock modes.

The file also defines polynomial translation, sending `X ⟨j, a⟩` to
`((j : R) + 1) • X ⟨j+1, a⟩`, and transports actual Fock translation through
the same equivalence. The general statements require no finite basis index,
nondegeneracy, symmetry, nonzero scalar level, or unique divisibility. Finite-basis
partial-derivative sums are specializations. Empty basis types and zero forms are
included.

## Provenance

The creation/annihilation prescription follows Fedor K. Popov's `HeisenbergNFock`
development in [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), as maintained
by [jcguu95 at revision 72b113f](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1).
The maintained file `VOA/Maintained/Examples/Examples/HeisenbergNFock.lean`,
lines 76–109 (`oscN`, `oscN_neg`, `oscN_pos`, `oscN_zero` and their apply lemmas),
uses the complex finite-rank polynomial carrier `MvPolynomial (ℕ × Fin r) ℂ`
at scalar level `k`: negative modes multiply by oscillator variables, positive
modes act by the mode number times `k` times a partial derivative, and mode zero
vanishes. No nonzero-level assumption occurs in those oscillator definitions.
The arbitrary-ring, arbitrary-basis Gram-form construction and its proofs here
extend that concrete prescription through the existing canonical APIs.

The maintained fork's README, Acknowledgements and license, credits Fedor K. Popov
and Leonardo Rastelli for the original LeanVOA work.

## References

* F. K. Popov, `HeisenbergNFock.lean` in the maintained Lean_VOA revision above,
  lines 20–34 and 76–109, for the concrete finite-rank, scalar-level oscillator model.
* E. Frenkel, *Vertex algebras and algebraic curves*, Bourbaki seminar 875 (2000),
  [arXiv:math/0007054](https://arxiv.org/abs/math/0007054), §2.3, printed p. 875-06,
  equation (3) and the following Fock representation: negative modes multiply,
  positive mode `n` acts as `n` times differentiation, and mode zero vanishes.
  This is the complex rank-one, level-one model; it does not itself assert the
  arbitrary-ring, arbitrary-form statements proved here.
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
      if ia.1 = j then (B.flip (b ia.2)).smulRight (1 : MvPolynomial (Σ _ : ℕ, I) R) else 0)

/-- The polynomial oscillator in the chosen basis `b`, with contractions given by `B`.
For `j : ℕ`, mode `-(j+1)` multiplies by
`(b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩`. Mode `j+1` is
`((j : R) + 1)` times the derivation sending `X ⟨j, a⟩` to the constant polynomial
`B h (b a)` and every variable with a different first index to zero. Mode zero is zero.
These formulas use finite-support coordinates and require no finite basis index. -/
def polynomialModeOperator (b : Module.Basis I R H) (B : LinearMap.BilinForm R H) :
    ℤ → H →ₗ[R] Module.End R (MvPolynomial (Σ _ : ℕ, I) R)
  | .ofNat 0 => 0
  | .ofNat (j + 1) =>
      let D := polynomialAnnihilation b B j
      ((j : R) + 1) •
        { toFun := fun h => (D h).toLinearMap
          map_add' := by intro h k; rw [map_add, Derivation.coe_add_linearMap]
          map_smul' := by
            intro r h
            rw [map_smul, Derivation.coe_smul_linearMap, RingHom.id_apply] }
  | .negSucc j =>
      LinearMap.mul R (MvPolynomial (Σ _ : ℕ, I) R) ∘ₗ
        b.constr R (fun a => MvPolynomial.X ⟨j, a⟩)

/-- The zero polynomial mode vanishes. -/
@[simp]
theorem polynomialModeOperator_zero (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) : polynomialModeOperator b B 0 = 0 :=
  (rfl)

/-- A negative mode multiplies by the finitely supported chosen-basis coordinates. -/
theorem polynomialModeOperator_negSucc (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.negSucc j) h =
      LinearMap.mulLeft R ((b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩) := by
  apply LinearMap.ext
  intro p
  simp only [polynomialModeOperator, LinearMap.comp_apply, Module.Basis.constr_apply,
    LinearMap.mul_apply', LinearMap.mulLeft_apply]

/-- Mode `j+1` is `((j : R) + 1)` times the derivation sending `X ⟨j, a⟩` to
the constant polynomial `B h (b a)` and every variable with a different first index to zero. -/
theorem polynomialModeOperator_ofNat_succ (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.ofNat (j + 1)) h =
      ((j : R) + 1) • (MvPolynomial.mkDerivation R
        (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0)).toLinearMap := by
  -- Normalize the composite linear map to the public derivation constructor and its values.
  have hpi : (LinearMap.pi (fun ia : Σ _ : ℕ, I =>
      if ia.1 = j then (B.flip (b ia.2)).smulRight (1 : MvPolynomial (Σ _ : ℕ, I) R)
      else 0)) h = (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0) := by
    funext ia
    by_cases hj : ia.1 = j <;> simp [hj, LinearMap.pi_apply]
  simp [polynomialModeOperator, polynomialAnnihilation, MvPolynomial.mkDerivationEquiv_apply, hpi]

/-- The positive mode `j + 1` is `j + 1` times the Gram contraction derivation. -/
theorem polynomialModeOperator_natCast_add_one (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B ((j : ℤ) + 1) h =
      ((j : R) + 1) • (MvPolynomial.mkDerivation R
        (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0)).toLinearMap := by
  rw [← Nat.cast_succ, ← Int.ofNat_eq_natCast, polynomialModeOperator_ofNat_succ]

/-- A positive mode contracts a variable of the same oscillator level with the Gram form. -/
@[simp]
theorem polynomialModeOperator_natCast_add_one_X (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j l : ℕ) (h : H) (a : I) :
    polynomialModeOperator b B ((j : ℤ) + 1) h (MvPolynomial.X ⟨l, a⟩) =
      if l = j then ((j : R) + 1) • B h (b a) • 1 else 0 := by
  rw [polynomialModeOperator_natCast_add_one]
  by_cases hl : l = j <;> simp [hl]

/-- The negative constructor-indexed mode in a finite basis is the full coordinate sum. -/
theorem polynomialModeOperator_negSucc_fintype [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    polynomialModeOperator b B (Int.negSucc j) h =
      LinearMap.mulLeft R (∑ a, b.repr h a • MvPolynomial.X ⟨j, a⟩) := by
  rw [polynomialModeOperator_negSucc, Finsupp.sum_fintype]
  intro a
  simp

/-- The positive constructor-indexed mode in a finite basis is the full partial-derivative sum. -/
theorem polynomialModeOperator_ofNat_succ_fintype [Fintype I] (b : Module.Basis I R H)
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
  rw [polynomialModeOperator_ofNat_succ, hd, Derivation.coe_sum_linearMap]
  simp only [Derivation.coe_smul_linearMap]

/-- Every negative mode uses only the finite support of the creation vector coordinates. -/
@[simp low]
theorem polynomialModeOperator_neg_natCast_sub_one_apply (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B (-(j : ℤ) - 1) h p =
      ((b.repr h).sum fun a c => c • MvPolynomial.X ⟨j, a⟩) * p := by
  rw [show -(j : ℤ) - 1 = Int.negSucc j by omega, polynomialModeOperator_negSucc,
    LinearMap.mulLeft_apply]

/-- Every negative mode in a finite basis multiplies by the full coordinate polynomial. -/
@[simp]
theorem polynomialModeOperator_neg_natCast_sub_one_apply_fintype [Fintype I]
    (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B (-(j : ℤ) - 1) h p =
      (∑ a, b.repr h a • MvPolynomial.X ⟨j, a⟩) * p := by
  rw [show -(j : ℤ) - 1 = Int.negSucc j by omega, polynomialModeOperator_negSucc_fintype,
    LinearMap.mulLeft_apply]

/-- Every positive mode is the weighted Gram contraction derivation on arbitrary states. -/
@[simp low]
theorem polynomialModeOperator_natCast_add_one_apply (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B ((j : ℤ) + 1) h p =
      ((j : R) + 1) • MvPolynomial.mkDerivation R
        (fun ia : Σ _ : ℕ, I => if ia.1 = j then B h (b ia.2) • 1 else 0) p := by
  simp only [polynomialModeOperator_natCast_add_one, LinearMap.smul_apply,
    Derivation.coeFn_coe]

/-- Every positive mode in a finite basis is the weighted full partial-derivative sum. -/
@[simp]
theorem polynomialModeOperator_natCast_add_one_apply_fintype [Fintype I] (b : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) (p : MvPolynomial (Σ _ : ℕ, I) R) :
    polynomialModeOperator b B ((j : ℤ) + 1) h p =
      ((j : R) + 1) • ∑ a, B h (b a) • MvPolynomial.pderiv ⟨j, a⟩ p := by
  rw [← Nat.cast_succ, ← Int.ofNat_eq_natCast, polynomialModeOperator_ofNat_succ_fintype]
  simp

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
      rw [modeOperator_ofNat_succ, polynomialModeOperator_ofNat_succ]
      let φ : Module.Dual R (ℕ →₀ H) :=
        ((j : R) + 1) • (B h ∘ₗ FunLike.evalLinearMap R (ℕ →₀ H) j)
      have hA : annihilation B j h = SymmetricAlgebra.pderiv φ := by
        apply SymmetricAlgebra.derivation_ext
        intro v
        simp [φ, annihilation_ι, Algebra.smul_def]
      have hD : MvPolynomial.mkDerivation R
          (fun ia : Σ _ : ℕ, I => MvPolynomial.C (φ ((Finsupp.basis fun _ : ℕ => b) ia))) =
          ((j : R) + 1) • MvPolynomial.mkDerivation R
            (fun ia : Σ _ : ℕ, I =>
              if ia.1 = j then B h (b ia.2) • (1 : MvPolynomial (Σ _ : ℕ, I) R) else 0) := by
        apply MvPolynomial.derivation_ext
        rintro ⟨l, a⟩
        by_cases hl : l = j <;> simp [φ, Finsupp.coe_basis, hl, Algebra.smul_def]
      rw [hA]
      simp only [Derivation.coeFn_coe]
      rw [SymmetricAlgebra.equivMvPolynomial_pderiv, hD]
      simp
  | negSucc j =>
    rw [modeOperator_negSucc, LinearMap.mulLeft_apply, map_mul,
      equivMvPolynomial_ι_single, polynomialModeOperator_negSucc,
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
