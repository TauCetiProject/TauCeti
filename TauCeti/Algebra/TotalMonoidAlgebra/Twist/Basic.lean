/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TotalMonoidAlgebra.Convolution
public import TauCeti.Algebra.TotalMonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.Pi

/-!
# Character twists of formal series

A change of coordinates at a cusp can change both the exponent and the coefficient of a
monomial. For an additive equivalence `α : P ≃+ Q`, an isomorphism of coefficients
`σ : R ≃+* S` and a unit-valued character `φ` of `P` in `S`, the rule
`r q^p ↦ φ(p) σ(r) q^(α p)` acts on arbitrary series. The phase is evaluated at the
source exponent and takes values in the target ring.

* `TotalAddMonoidAlgebra.twistLinearEquiv` acts on module-valued coefficients for fixed scalars.
* `TotalAddMonoidAlgebra.twistAlgEquiv` acts on scalar series over a fixed commutative
  semiring. The action on module-valued series respects convolution with this action.
* `TotalAddMonoidAlgebra.twist` incorporates the change of coefficients.
  `TotalAddMonoidAlgebra.twist_trans` gives the composition law, in which the second
  coefficient isomorphism acts on the first phase.

No grading, order or cancellation on the exponents is needed.
-/

public section

open Finset Multiplicative

namespace TotalAddMonoidAlgebra

variable {R S T P Q U N : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommMonoid N] [Module R N]

section Linear

variable [AddZeroClass P] [AddZeroClass Q] [AddZeroClass U]

variable (α : P ≃+ Q) (φ : Multiplicative P →* Rˣ)

/-- Multiply the coefficients by the character and transport them along `α`. -/
def twistLinearEquiv : (P → N) ≃ₗ[R] (Q → N) :=
  (LinearEquiv.piCongrRight fun p : P ↦
    DistribMulAction.toLinearEquiv R N (φ (ofAdd p))).trans
      (LinearEquiv.funCongrLeft R N α.symm.toEquiv)

@[simp]
theorem twistLinearEquiv_apply (f : P → N) (q : Q) :
    twistLinearEquiv α φ f q = φ (ofAdd (α.symm q)) • f (α.symm q) := by
  simp [twistLinearEquiv]

@[simp]
theorem twistLinearEquiv_symm_apply (g : Q → N) (p : P) :
    (twistLinearEquiv α φ).symm g p = (φ (ofAdd p))⁻¹ • g (α p) := by
  rw [eq_inv_smul_iff]
  simpa using congrFun ((twistLinearEquiv α φ).apply_symm_apply g) (α p)

/-- A second change of exponents evaluates its character on the new exponents. -/
theorem twistLinearEquiv_trans (β : Q ≃+ U) (ψ : Multiplicative Q →* Rˣ) :
    (twistLinearEquiv (N := N) α φ).trans (twistLinearEquiv β ψ) =
      twistLinearEquiv (α.trans β) (φ * ψ.comp α.toMultiplicative.toMonoidHom) := by
  apply LinearEquiv.ext
  intro f
  funext u
  simp [← mul_smul, mul_comm]

@[simp]
theorem twistLinearEquiv_refl_one :
    twistLinearEquiv (N := N) (AddEquiv.refl P) (1 : Multiplicative P →* Rˣ) =
      LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro f
  funext p
  simp

variable [HasAntidiagonal P] [HasAntidiagonal Q]

/-- In a convolution of total exponent `p`, every summand receives the phase `φ(p)`. -/
theorem twistLinearEquiv_convolution (x : R⟦P⟧) (f : P → N) :
    twistLinearEquiv α φ (convolution x f) =
      convolution (ofCoeff (twistLinearEquiv α φ x.coeff)) (twistLinearEquiv α φ f) := by
  funext q
  rw [twistLinearEquiv_apply, convolution_apply, Finset.smul_sum, convolution_apply]
  refine sum_equiv (α.toEquiv.prodCongr α.toEquiv) ?_ ?_
  · intro a
    simp [← map_add, ← α.eq_symm_apply]
  · intro a ha
    rw [← mem_antidiagonal.mp ha, ofAdd_add, map_mul]
    simp [Units.smul_def, ← mul_smul, mul_left_comm, mul_comm]

end Linear

variable [AddMonoid P] [AddMonoid Q] [AddMonoid U]
  [HasAntidiagonal P] [HasAntidiagonal Q] [HasAntidiagonal U]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U]

section Algebra

variable (α : P ≃+ Q) (φ : Multiplicative P →* Rˣ)

/-- The algebra equivalence on scalar series given by a unit-valued character and a
change of exponents. -/
def twistAlgEquiv : R⟦P⟧ ≃ₐ[R] R⟦Q⟧ where
  __ := coeffEquiv.trans ((twistLinearEquiv α φ).toEquiv.trans coeffEquiv.symm)
  map_add' x y := by simp
  map_mul' x y := by
    apply coeff_injective
    have h := twistLinearEquiv_convolution α φ x y.coeff
    rw [convolution_coeff] at h
    simpa [← convolution_coeff] using h
  map_smul' r x := by
    apply coeff_injective
    simp

@[simp]
theorem coeff_twistAlgEquiv (x : R⟦P⟧) (q : Q) :
    (twistAlgEquiv α φ x).coeff q = (φ (ofAdd (α.symm q)) : R) * x.coeff (α.symm q) := by
  -- The underlying equivalence transports coefficient functions via coeffEquiv.
  exact twistLinearEquiv_apply α φ x.coeff q

@[simp]
theorem coeff_twistAlgEquiv_symm (y : R⟦Q⟧) (p : P) :
    ((twistAlgEquiv α φ).symm y).coeff p = (↑(φ (ofAdd p))⁻¹ : R) * y.coeff (α p) := by
  -- The inverse transports coefficient functions by the inverse linear equivalence.
  exact twistLinearEquiv_symm_apply α φ y.coeff p

/-- The same twist on scalar coefficients regarded as a family. -/
@[simp]
theorem ofCoeff_twistLinearEquiv (x : R⟦P⟧) :
    ofCoeff (twistLinearEquiv α φ x.coeff) = twistAlgEquiv α φ x := by
  ext; simp [Units.smul_def]

/-- With trivial character the twist is the finite-fibre pushforward along `α`. -/
@[simp]
theorem twistAlgEquiv_one :
    twistAlgEquiv α (1 : Multiplicative P →* Rˣ) = domCongr R α := by
  ext; simp

end Algebra

section Semilinear

variable (σ : R ≃+* S) (α : P ≃+ Q) (φ : Multiplicative P →* Sˣ)

/-- The semilinear twist. Transport coefficients by `σ`, multiply by the character `φ`
and reindex along `α`. -/
def twist : R⟦P⟧ ≃+* S⟦Q⟧ :=
  (RingEquiv.ofRingHom (mapRingHom P σ.toRingHom) (mapRingHom P σ.symm.toRingHom)
    (by ext; simp) (by ext; simp)).trans (twistAlgEquiv α φ).toRingEquiv

@[simp]
theorem coeff_twist (x : R⟦P⟧) (q : Q) :
    (twist σ α φ x).coeff q = (φ (ofAdd (α.symm q)) : S) * σ (x.coeff (α.symm q)) := by
  simp [twist]

@[simp]
theorem coeff_twist_symm (y : S⟦Q⟧) (p : P) :
    ((twist σ α φ).symm y).coeff p = σ.symm ((↑(φ (ofAdd p))⁻¹ : S) * y.coeff (α p)) := by
  simp [twist]

/-- Pullback of a single monomial. -/
@[simp]
theorem twist_single (p : P) (r : R) :
    twist σ α φ (single p r) = single (α p) ((φ (ofAdd p) : S) * σ r) := by
  ext q
  obtain ⟨p', rfl⟩ := α.surjective q
  by_cases h : p' = p <;> simp [h]

@[simp]
theorem twist_symm_single (q : Q) (s : S) :
    (twist σ α φ).symm (single q s) =
      single (α.symm q) (σ.symm ((↑(φ (ofAdd (α.symm q)))⁻¹ : S) * s)) := by
  apply (twist σ α φ).injective
  simp [← mul_assoc]

@[simp]
theorem twist_smul (r : R) (x : R⟦P⟧) :
    twist σ α φ (r • x) = σ r • twist σ α φ x := by
  ext; simp [mul_left_comm]

/-- Composition transports the first phase by `τ` and pulls back the second along `α`. -/
theorem twist_trans (τ : S ≃+* T) (β : Q ≃+ U) (ψ : Multiplicative Q →* Tˣ) :
    (twist σ α φ).trans (twist τ β ψ) =
      twist (σ.trans τ) (α.trans β)
        (((Units.map τ.toMonoidHom).comp φ) * ψ.comp α.toMultiplicative.toMonoidHom) := by
  ext x u
  simp [mul_assoc, mul_comm]

/-- The twist with trivial phase consists of coefficient change and exponent transport. -/
theorem twist_one (x : R⟦P⟧) :
    twist σ α 1 x = domCongr S α (mapRingHom P σ.toRingHom x) := by
  ext; simp

@[simp]
theorem twist_refl (χ : Multiplicative P →* Rˣ) :
    twist (RingEquiv.refl R) α χ = (twistAlgEquiv α χ).toRingEquiv := by
  ext; simp

-- Simplify the identity before twist_refl turns it into a projection of AlgEquiv.refl.
@[simp high]
theorem twist_refl_refl_one :
    twist (RingEquiv.refl R) (AddEquiv.refl P) 1 = RingEquiv.refl R⟦P⟧ := by
  ext; simp

/-- Compatibility with a change of coefficients intertwining the two coefficient actions.
No injectivity or flatness is required. -/
theorem mapRingHom_twist {R' S' : Type*} [CommSemiring R'] [CommSemiring S']
    (σ' : R' ≃+* S') (ρ : R →+* R') (ρ' : S →+* S')
    (h : ∀ r, ρ' (σ r) = σ' (ρ r)) (x : R⟦P⟧) :
    mapRingHom Q ρ' (twist σ α φ x) =
      twist σ' α ((Units.map ρ'.toMonoidHom).comp φ) (mapRingHom P ρ x) := by
  ext; simp [h]

end Semilinear

section AlgebraLaws

variable (α : P ≃+ Q) (φ : Multiplicative P →* Rˣ)

@[simp]
theorem twistAlgEquiv_single (p : P) (r : R) :
    twistAlgEquiv α φ (single p r) = single (α p) ((φ (ofAdd p) : R) * r) := by
  simpa using twist_single (RingEquiv.refl R) α φ p r

@[simp]
theorem twistAlgEquiv_symm_single (q : Q) (r : R) :
    (twistAlgEquiv α φ).symm (single q r) =
      single (α.symm q) ((↑(φ (ofAdd (α.symm q)))⁻¹ : R) * r) := by
  simpa using twist_symm_single (RingEquiv.refl R) α φ q r

theorem twistAlgEquiv_trans (β : Q ≃+ U) (ψ : Multiplicative Q →* Rˣ) :
    (twistAlgEquiv α φ).trans (twistAlgEquiv β ψ) =
      twistAlgEquiv (α.trans β) (φ * ψ.comp α.toMultiplicative.toMonoidHom) := by
  apply AlgEquiv.ext
  intro x
  apply coeff_injective
  simpa [funext_iff, Units.smul_def] using
    LinearEquiv.congr_fun (twistLinearEquiv_trans α φ β ψ) x.coeff

end AlgebraLaws

end TotalAddMonoidAlgebra
