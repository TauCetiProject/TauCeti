/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Group.Semiconj

/-!
# Ore extensions by a skew derivation

This file constructs the Ore extension associated to an algebra endomorphism `σ` and a
`σ`-derivation `δ`. Its elements are finitely supported left-coefficient sequences
`∑ i, aᵢ Xⁱ`, and multiplication is characterized by

`X * C a = C (σ a) * X + C (δ a)`.

The direct finitely supported model makes the left monomials a basis without any injectivity
assumption on `σ`. Multiplication is constructed through the faithful action on the same free
module: `C a` acts coefficientwise on the left, while `X` sends `a Xⁿ` to
`σ(a) Xⁿ⁺¹ + δ(a) Xⁿ`.

## Main definitions

* `TauCeti.SigmaDerivation`: a linear map satisfying the skew Leibniz rule.
* `TauCeti.OreExtension`: the associated Ore extension with left coefficients.
* `TauCeti.OreExtension.C` and `TauCeti.OreExtension.X`: its constants and variable.
* `TauCeti.OreExtension.monomialBasis`: the left monomial basis `Xⁿ` over `R`.
* `TauCeti.OreExtension.CRingHom` and `TauCeti.OreExtension.CAlgHom`: the inclusion of the
  coefficients as a ring and as a `k`-algebra homomorphism.
* `TauCeti.OreExtension.eval₂`: evaluation along a coefficient homomorphism at a chosen element.
* `TauCeti.OreExtension.lift` and `TauCeti.OreExtension.liftAlgHom`: the universal ring and
  `k`-algebra homomorphisms out of the Ore extension.
* `TauCeti.OreExtension.constantCoeff`: for zero skew derivation, the constant coefficient as a
  ring homomorphism.
* `TauCeti.OreExtension.mapRingHom`, `TauCeti.OreExtension.mapAlgHom` and
  `TauCeti.OreExtension.mapAlgEquiv`: the ring homomorphisms, algebra homomorphisms and algebra
  equivalences induced by coefficient maps intertwining the twists and the skew derivations.

## Main statements

* `TauCeti.OreExtension.X_mul_C`: the Ore commutation relation.
* `TauCeti.OreExtension.coeff_X_mul_zero` and `coeff_X_mul_succ`: the coefficient recursion
  for left multiplication by the variable.
* `TauCeti.OreExtension.sum_monomial_eq`: the left-coefficient expansion.
* `TauCeti.OreExtension.X_pow_mul_C` and `TauCeti.OreExtension.coeff_mul_C`: without a skew
  derivation, `Xⁿ * C a = C (σⁿ a) * Xⁿ`, so right multiplication by `C b` multiplies the left
  coefficient in degree `n` on the right by `σⁿ b`.
* `TauCeti.OreExtension.lift_C`, `TauCeti.OreExtension.lift_X`, and
  `TauCeti.OreExtension.ringHom_ext`: the universal property for ring homomorphisms.
* `TauCeti.OreExtension.map_smul_of_map_C_smul_of_map_X_smul`: semilinearity of maps of modules can
  be checked on the coefficients and the variable.
* `TauCeti.OreExtension.liftAlgHom_C`, `TauCeti.OreExtension.liftAlgHom_X`, and
  `TauCeti.OreExtension.algHom_ext`: the universal property for `k`-algebra homomorphisms.

## References

* P. M. Cohn, *Free Rings and Their Relations*, second edition, Chapter 2.
* The finitely supported normal-form design follows Mathlib's `SkewPolynomial`; the extra
  degree-preserving term implements the skew derivation.
-/

public section

noncomputable section

namespace TauCeti

universe u v

variable {k : Type u} {R : Type v} [CommSemiring k] [Semiring R] [Algebra k R]

/-- A `σ`-derivation is a linear map satisfying
`δ (a * b) = σ a * δ b + δ a * b` and sending one to zero. -/
structure SigmaDerivation (σ : R →ₐ[k] R) extends R →ₗ[k] R where
  /-- The skew Leibniz rule. -/
  leibniz' (a b : R) : toLinearMap (a * b) = σ a * toLinearMap b + toLinearMap a * b
  /-- A skew derivation sends one to zero. -/
  map_one' : toLinearMap 1 = 0

namespace SigmaDerivation

variable {σ : R →ₐ[k] R}

instance : Zero (SigmaDerivation σ) where
  zero :=
    { toLinearMap := 0
      leibniz' := by simp
      map_one' := by simp }

instance : FunLike (SigmaDerivation σ) R R where
  coe δ := δ.toLinearMap
  coe_injective := by
    intro δ ε h
    cases δ
    cases ε
    congr
    exact LinearMap.ext (congrFun h)

instance : LinearMapClass (SigmaDerivation σ) k R R where
  map_add δ := δ.toLinearMap.map_add
  map_smulₛₗ δ := δ.toLinearMap.map_smul

/-- Two skew derivations are equal when they agree at every point. -/
@[ext]
theorem ext {δ ε : SigmaDerivation σ} (h : ∀ a, δ a = ε a) : δ = ε :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toLinearMap (δ : SigmaDerivation σ) : ⇑δ.toLinearMap = δ := rfl

@[simp]
theorem coe_zero : ⇑(0 : SigmaDerivation σ) = (0 : R → R) := rfl

/-- The skew Leibniz rule. -/
theorem leibniz (δ : SigmaDerivation σ) (a b : R) :
    δ (a * b) = σ a * δ b + δ a * b :=
  δ.leibniz' a b

/-- A skew derivation sends one to zero. -/
@[simp]
theorem map_one (δ : SigmaDerivation σ) : δ 1 = 0 :=
  δ.map_one'

/-- If `σ` and a skew derivation `δ` map a set `s` into the subalgebra it generates, then `δ`
preserves that subalgebra. -/
theorem apply_mem_adjoin (δ : SigmaDerivation σ) {s : Set R}
    (hσ : ∀ x ∈ s, σ x ∈ Algebra.adjoin k s) (hδ : ∀ x ∈ s, δ x ∈ Algebra.adjoin k s) {x : R}
    (hx : x ∈ Algebra.adjoin k s) : δ x ∈ Algebra.adjoin k s :=
  Subalgebra.apply_mem_of_mem_adjoin (Algebra.adjoin k s) δ.toLinearMap σ
    (fun a _ b _ => by rw [coe_toLinearMap, δ.leibniz, add_comm]) (by simp)
    (fun y hy => Algebra.adjoin_le (S := (Algebra.adjoin k s).comap σ) hσ hy)
    Algebra.subset_adjoin hδ hx

section Neg

variable {S : Type*} [Ring S] [Algebra k S] {τ : S →ₐ[k] S}

/-- The negative of a skew derivation is a skew derivation for the same twist. -/
instance : Neg (SigmaDerivation τ) where
  neg δ :=
    { toLinearMap := -δ.toLinearMap
      leibniz' a b := by simp [δ.leibniz, add_comm]
      map_one' := by simp }

@[simp]
theorem coe_neg (δ : SigmaDerivation τ) : ⇑(-δ) = -⇑δ := rfl

end Neg

end SigmaDerivation

/-- The Ore extension `R[X; σ, δ]`, represented by its finitely supported left coefficients. -/
structure OreExtension (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) where ofFinsupp ::
  /-- The finitely supported sequence of left coefficients. -/
  toFinsupp : ℕ →₀ R

namespace OreExtension

variable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

theorem toFinsupp_injective :
    Function.Injective (toFinsupp : OreExtension σ δ → ℕ →₀ R) := by
  rintro ⟨p⟩ ⟨q⟩ h
  cases h
  rfl

/-- The coefficient of `Xⁿ` in an Ore polynomial. -/
def coeff (p : OreExtension σ δ) (n : ℕ) : R := p.toFinsupp n

theorem coeff_def (p : OreExtension σ δ) (n : ℕ) : coeff p n = p.toFinsupp n := (rfl)

/-- Ore polynomials are equal when all their left coefficients agree. -/
@[ext]
theorem ext {p q : OreExtension σ δ} (h : ∀ n, coeff p n = coeff q n) : p = q :=
  toFinsupp_injective (Finsupp.ext h)

instance : Zero (OreExtension σ δ) := ⟨⟨0⟩⟩

@[no_expose] instance : Add (OreExtension σ δ) :=
  ⟨fun p q => ⟨p.toFinsupp + q.toFinsupp⟩⟩

instance instNSMul : SMul ℕ (OreExtension σ δ) :=
  ⟨fun n p => ⟨n • p.toFinsupp⟩⟩

instance smulZeroClass {S : Type*} [SMulZeroClass S R] : SMulZeroClass S (OreExtension σ δ) where
  smul s p := ⟨s • p.toFinsupp⟩
  smul_zero s := congrArg ofFinsupp (smul_zero s)

@[simp] theorem toFinsupp_zero : (0 : OreExtension σ δ).toFinsupp = 0 := rfl

@[simp] theorem ofFinsupp_zero : (⟨0⟩ : OreExtension σ δ) = 0 := rfl

@[simp] theorem toFinsupp_add (p q : OreExtension σ δ) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := (rfl)

@[simp] theorem toFinsupp_nsmul (p : OreExtension σ δ) (n : ℕ) :
    (n • p).toFinsupp = n • p.toFinsupp := rfl

@[simp] theorem toFinsupp_smul {S : Type*} [SMulZeroClass S R] (s : S) (p : OreExtension σ δ) :
    (s • p).toFinsupp = s • p.toFinsupp := rfl

instance instAddCommMonoid : AddCommMonoid (OreExtension σ δ) :=
  Function.Injective.addCommMonoid toFinsupp toFinsupp_injective toFinsupp_zero
    toFinsupp_add toFinsupp_nsmul

instance module {S : Type*} [Semiring S] [Module S R] : Module S (OreExtension σ δ) :=
  Function.Injective.module S
    ⟨⟨toFinsupp, toFinsupp_zero⟩, toFinsupp_add⟩ toFinsupp_injective toFinsupp_smul

instance smulCommClass {S₁ S₂ : Type*} [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (OreExtension σ δ) :=
  ⟨fun s₁ s₂ p => toFinsupp_injective (smul_comm s₁ s₂ p.toFinsupp)⟩

instance isScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (OreExtension σ δ) :=
  ⟨fun s₁ s₂ p => toFinsupp_injective (smul_assoc s₁ s₂ p.toFinsupp)⟩

/-- The linear equivalence recording the left coefficients of an Ore polynomial. -/
def leftCoeffLinearEquiv : OreExtension σ δ ≃ₗ[R] (ℕ →₀ R) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := toFinsupp_add
  map_smul' := toFinsupp_smul

@[simp]
theorem leftCoeffLinearEquiv_apply (p : OreExtension σ δ) :
    leftCoeffLinearEquiv p = p.toFinsupp := (rfl)

@[simp]
theorem leftCoeffLinearEquiv_symm_apply (f : ℕ →₀ R) :
    (leftCoeffLinearEquiv (σ := σ) (δ := δ)).symm f = ⟨f⟩ := (rfl)

instance [Nontrivial R] : Nontrivial (OreExtension σ δ) := leftCoeffLinearEquiv.nontrivial

/-- The left monomial basis of an Ore extension. -/
noncomputable def monomialBasis : Module.Basis ℕ R (OreExtension σ δ) :=
  Module.Basis.ofRepr leftCoeffLinearEquiv

@[simp]
theorem monomialBasis_repr (p : OreExtension σ δ) : monomialBasis.repr p = p.toFinsupp := (rfl)

/-- The left-coefficient monomial `a Xⁿ`. -/
def monomial (n : ℕ) : R →ₗ[k] OreExtension σ δ where
  toFun a := ⟨Finsupp.single n a⟩
  map_add' a b := by ext; simp [coeff_def]
  map_smul' c a := by ext; simp [coeff_def]

@[simp]
theorem toFinsupp_monomial (n : ℕ) (a : R) :
    (monomial (σ := σ) (δ := δ) n a).toFinsupp = Finsupp.single n a := (rfl)

/-- Induction on an Ore polynomial by adjoining one left monomial at a time. -/
@[elab_as_elim]
theorem induction_on {P : OreExtension σ δ → Prop} (p : OreExtension σ δ)
    (zero : P 0)
    (add : ∀ n a p, n ∉ p.toFinsupp.support → a ≠ 0 → P p → P (monomial n a + p)) : P p := by
  rcases p with ⟨p⟩
  induction p using Finsupp.induction with
  | zero => exact zero
  | @single_add n a p hn ha ih => exact add n a ⟨p⟩ hn ha ih

@[simp]
theorem coeff_monomial (m : ℕ) (a : R) (n : ℕ) :
    coeff (monomial (σ := σ) (δ := δ) m a) n = if m = n then a else 0 := by
  by_cases h : m = n
  · subst n
    simp [coeff_def]
  · simp [coeff_def, h, Ne.symm h]

theorem monomial_injective (n : ℕ) :
    Function.Injective (monomial (σ := σ) (δ := δ) n) := by
  intro a b h
  simpa using congr_arg (fun p ↦ coeff p n) h

@[simp]
theorem monomialBasis_apply (n : ℕ) :
    monomialBasis (σ := σ) (δ := δ) n = monomial n 1 := by
  rw [Module.Basis.apply_eq_iff, monomialBasis_repr, toFinsupp_monomial]

@[simp] theorem coeff_zero (n : ℕ) : coeff (0 : OreExtension σ δ) n = 0 := (rfl)

@[simp] theorem coeff_add (p q : OreExtension σ δ) (n : ℕ) :
    coeff (p + q) n = coeff p n + coeff q n := by simp [coeff_def]

@[simp]
theorem coeff_smul {S : Type*} [SMulZeroClass S R] (s : S) (p : OreExtension σ δ) (n : ℕ) :
    coeff (s • p) n = s • coeff p n := (rfl)

@[simp]
theorem smul_monomial {S : Type*} [SMulZeroClass S R] (s : S) (n : ℕ) (a : R) :
    s • monomial (σ := σ) (δ := δ) n a = monomial n (s • a) := by
  ext m
  by_cases h : n = m <;> simp [h]

/-- Coefficients commute with finite sums. -/
@[simp]
theorem finsetSum_coeff {ι : Type*} (s : Finset ι) (p : ι → OreExtension σ δ) (n : ℕ) :
    coeff (∑ i ∈ s, p i) n = ∑ i ∈ s, coeff (p i) n := by
  simp only [coeff_def, ← leftCoeffLinearEquiv_apply, map_sum, sum_apply]

/-- Every Ore polynomial is the sum of its left-coefficient monomials. -/
theorem sum_monomial_eq (p : OreExtension σ δ) :
    ∑ n ∈ p.toFinsupp.support, monomial n (coeff p n) = p := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, coeff_def, smul_monomial, smul_eq_mul]
    using (monomialBasis (σ := σ) (δ := δ)).linearCombination_repr p

private def xOperator : OreExtension σ δ →ₗ[k] OreExtension σ δ :=
  (Finsupp.lsum k fun n =>
    (monomial (n + 1)).comp σ.toLinearMap + (monomial n).comp δ.toLinearMap).comp
      (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)

@[simp]
private theorem xOperator_monomial (a : R) (n : ℕ) :
    xOperator (σ := σ) (δ := δ) (monomial n a) =
      monomial (n + 1) (σ a) + monomial n (δ a) := by
  simp only [xOperator, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, leftCoeffLinearEquiv_apply, toFinsupp_monomial,
    Finsupp.lsum_single,
    LinearMap.add_apply, AlgHom.toLinearMap_apply, SigmaDerivation.coe_toLinearMap]

private def regularRepresentation : OreExtension σ δ →ₗ[k] Module.End k (OreExtension σ δ) :=
  (Finsupp.lsum k fun n =>
    (LinearMap.mul k (Module.End k (OreExtension σ δ))).flip (xOperator ^ n) ∘ₗ
      (Algebra.lsmul k k (OreExtension σ δ)).toLinearMap).comp
    (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)

@[simp]
private theorem regularRepresentation_monomial (a : R) (n : ℕ) :
    regularRepresentation (σ := σ) (δ := δ) (monomial n a) =
      Algebra.lsmul k k (OreExtension σ δ) a * xOperator ^ n := by
  simp only [regularRepresentation, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, leftCoeffLinearEquiv_apply, toFinsupp_monomial,
    Finsupp.lsum_single,
    LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]

@[no_expose] instance : Mul (OreExtension σ δ) := ⟨fun p q => regularRepresentation p q⟩

private theorem mul_def (p q : OreExtension σ δ) : p * q = regularRepresentation p q := rfl

instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (OreExtension σ δ) where
  left_distrib p q r := by simp only [mul_def, map_add]
  right_distrib p q r := by simp only [mul_def, map_add, LinearMap.add_apply]
  zero_mul p := by simp only [mul_def, map_zero, LinearMap.zero_apply]
  mul_zero p := by simp only [mul_def, map_zero]

@[simp]
private theorem monomial_mul_apply (a : R) (n : ℕ) (p : OreExtension σ δ) :
    monomial n a * p = a • (xOperator ^ n) p := by
  rw [mul_def, regularRepresentation_monomial, mul_apply_eq_comp, Algebra.lsmul_apply]

/-- The constant Ore polynomial. -/
def C : R →ₗ[k] OreExtension σ δ := monomial 0

/-- The Ore variable. -/
def X : OreExtension σ δ := monomial 1 1

@[simp]
theorem monomial_zero_left (a : R) : monomial (σ := σ) (δ := δ) 0 a = C a := (rfl)

theorem X_eq_monomial : X (σ := σ) (δ := δ) = monomial 1 1 := (rfl)

private theorem xOperator_lsmul (a : R) :
    xOperator (σ := σ) (δ := δ) * Algebra.lsmul k k (OreExtension σ δ) a =
      Algebra.lsmul k k _ (σ a) * xOperator + Algebra.lsmul k k _ (δ a) := by
  apply LinearMap.ext
  intro p
  induction p using induction_on with
  | zero => simp
  | add n b p _ _ ih =>
      simp only [map_add, mul_apply_eq_comp, LinearMap.add_apply, Algebra.lsmul_apply] at ih ⊢
      rw [ih]
      congr 1
      simp only [smul_monomial, xOperator_monomial, smul_add, smul_eq_mul,
        SigmaDerivation.leibniz, map_mul]
      ext m
      simp [add_assoc]

private theorem xOperator_regularRepresentation (p : OreExtension σ δ) :
    xOperator * regularRepresentation p = regularRepresentation (xOperator p) := by
  induction p using induction_on with
  | zero => rw [map_zero, mul_zero, map_zero, map_zero]
  | add n a p _ _ ih =>
      rw [map_add, map_add, mul_add, ih]
      simp only [regularRepresentation_monomial, xOperator_monomial, map_add]
      congr 1
      rw [← mul_assoc, xOperator_lsmul, add_mul, mul_assoc, ← pow_succ']

private theorem xOperator_pow_regularRepresentation (n : ℕ) (p : OreExtension σ δ) :
    xOperator ^ n * regularRepresentation p = regularRepresentation ((xOperator ^ n) p) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, ih, xOperator_regularRepresentation, mul_apply_eq_comp]

private theorem regularRepresentation_smul (a : R) (p : OreExtension σ δ) :
    regularRepresentation (a • p) = Algebra.lsmul k k _ a * regularRepresentation p := by
  induction p using induction_on with
  | zero => simp
  | add n b p _ _ ih => simp [ih, mul_add, mul_assoc]

private theorem regularRepresentation_mul (p q : OreExtension σ δ) :
    regularRepresentation (p * q) = regularRepresentation p * regularRepresentation q := by
  induction p using induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add n a p _ _ ih =>
      simp only [add_mul, map_add, ih, monomial_mul_apply, regularRepresentation_smul,
        ← xOperator_pow_regularRepresentation, regularRepresentation_monomial, mul_assoc]

private theorem xOperator_pow_C_one (n : ℕ) :
    (xOperator (σ := σ) (δ := δ) ^ n) (C 1) = monomial n 1 := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self, monomial_zero_left]
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, xOperator_monomial]
      simp

private theorem regularRepresentation_apply_C_one (p : OreExtension σ δ) :
    regularRepresentation p (C 1) = p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih => simp [ih, mul_apply_eq_comp, xOperator_pow_C_one]

private theorem regularRepresentation_injective :
    Function.Injective (regularRepresentation (σ := σ) (δ := δ)) := by
  intro p q h
  rw [← regularRepresentation_apply_C_one p, ← regularRepresentation_apply_C_one q, h]

instance instOne : One (OreExtension σ δ) := ⟨C 1⟩

instance instNatCast : NatCast (OreExtension σ δ) := ⟨Nat.unaryCast⟩

private theorem one_def : (1 : OreExtension σ δ) = monomial 0 1 := rfl

@[simp] theorem toFinsupp_one : (1 : OreExtension σ δ).toFinsupp = Finsupp.single 0 1 := (rfl)

instance instNonUnitalSemiring : NonUnitalSemiring (OreExtension σ δ) where
  mul_assoc p q r := by
    apply regularRepresentation_injective
    simp only [regularRepresentation_mul, mul_assoc]

instance instNonAssocSemiring : NonAssocSemiring (OreExtension σ δ) where
  one_mul p := by
    rw [one_def, monomial_mul_apply, pow_zero, one_apply_eq_self, one_smul]
  mul_one p := by
    rw [mul_def]
    exact regularRepresentation_apply_C_one p

instance : Semiring (OreExtension σ δ) where
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

instance : Algebra k (OreExtension σ δ) :=
  Algebra.ofModule
    (fun c p q => by rw [mul_def, mul_def, map_smul, LinearMap.smul_apply])
    (fun c p q => by rw [mul_def, mul_def, map_smul])

@[simp]
theorem C_one : C (σ := σ) (δ := δ) 1 = 1 := rfl

@[simp]
theorem algebraMap_apply (c : k) :
    algebraMap k (OreExtension σ δ) c = C (algebraMap k R c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← C_one, ← map_smul]

@[simp]
theorem C_mul_monomial (a b : R) (n : ℕ) :
    C (σ := σ) (δ := δ) a * monomial n b = monomial n (a * b) := by
  rw [← monomial_zero_left, monomial_mul_apply, pow_zero, one_apply_eq_self, smul_monomial,
    smul_eq_mul]

@[simp]
theorem C_mul (a b : R) : C (σ := σ) (δ := δ) (a * b) = C a * C b := by
  rw [← monomial_zero_left b, C_mul_monomial, monomial_zero_left]

theorem smul_eq_C_mul (a : R) (p : OreExtension σ δ) : a • p = C a * p := by
  rw [← monomial_zero_left, monomial_mul_apply, pow_zero, one_apply_eq_self]

/-- Over a commutative semiring, constants can be exchanged in front of an Ore polynomial. -/
theorem C_mul_left_comm {R : Type*} [CommSemiring R] [Algebra k R] {σ : R →ₐ[k] R}
    {δ : SigmaDerivation σ} (a b : R) (p : OreExtension σ δ) :
    C a * (C b * p) = C b * (C a * p) := by
  simp only [← smul_eq_C_mul, smul_comm a b]

/-- Left scalar multiplication by `R` associates with multiplication in `R[X; σ, δ]`. -/
instance instIsScalarTowerSelf : IsScalarTower R (OreExtension σ δ) (OreExtension σ δ) where
  smul_assoc a p q := by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- On a module over `R[X; σ, δ]` whose `R`-module structure is the restriction along `C`, the
constants act through the `R`-module structure. -/
@[simp]
theorem C_smul {M : Type*} [AddCommMonoid M] [Module (OreExtension σ δ) M] [SMul R M]
    [IsScalarTower R (OreExtension σ δ) M] (a : R) (m : M) :
    (C a : OreExtension σ δ) • m = a • m := by
  rw [← smul_one_smul (OreExtension σ δ) a m, smul_eq_C_mul, mul_one]

@[simp]
theorem coeff_C_mul (a : R) (p : OreExtension σ δ) (n : ℕ) :
    coeff (C a * p) n = a * coeff p n := by
  rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul]

/-- Constants embed into the Ore extension as a ring homomorphism. -/
def CRingHom : R →+* OreExtension σ δ where
  toFun := C
  map_zero' := map_zero C
  map_one' := C_one
  map_add' := map_add C
  map_mul' := C_mul

@[simp]
theorem CRingHom_eq_C (a : R) : CRingHom (σ := σ) (δ := δ) a = C a := (rfl)

theorem coe_CRingHom : ⇑(CRingHom : R →+* OreExtension σ δ) = C := (rfl)

/-- The inclusion of the constants is multiplicative on powers. -/
@[simp]
theorem C_pow (a : R) (n : ℕ) : C (σ := σ) (δ := δ) (a ^ n) = C a ^ n := by
  rw [← CRingHom_eq_C, map_pow, CRingHom_eq_C]

theorem CRingHom_injective : Function.Injective (CRingHom (σ := σ) (δ := δ)) :=
  monomial_injective 0

@[simp]
theorem C_eq_zero {a : R} : C (σ := σ) (δ := δ) a = 0 ↔ a = 0 :=
  map_eq_zero_iff CRingHom CRingHom_injective

/-- Constants embed into the Ore extension as a `k`-algebra homomorphism. -/
def CAlgHom : R →ₐ[k] OreExtension σ δ where
  __ := CRingHom
  commutes' c := (algebraMap_apply c).symm

@[simp]
theorem CAlgHom_eq_C (a : R) : CAlgHom (σ := σ) (δ := δ) a = C a := (rfl)

@[simp]
theorem coeff_C (a : R) (n : ℕ) : coeff (C (σ := σ) (δ := δ) a) n = if n = 0 then a else 0 := by
  rw [← monomial_zero_left, coeff_monomial]
  simp only [eq_comm]

@[simp]
theorem coeff_X (n : ℕ) : coeff (X (σ := σ) (δ := δ)) n = if n = 1 then 1 else 0 := by
  rw [X_eq_monomial, coeff_monomial]
  simp only [eq_comm]

/-- The defining Ore commutation relation. -/
theorem X_mul_C (a : R) :
    X (σ := σ) (δ := δ) * C a = C (σ a) * X + C (δ a) := by
  simp [X_eq_monomial, ← monomial_zero_left]

theorem X_pow_eq_monomial (n : ℕ) : X (σ := σ) (δ := δ) ^ n = monomial n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', ih, X_eq_monomial, monomial_mul_apply, pow_one, xOperator_monomial]
      simp

@[simp]
theorem C_mul_X_pow_eq_monomial (a : R) (n : ℕ) :
    C (σ := σ) (δ := δ) a * X ^ n = monomial n a := by
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one]

/-- Induction on an Ore polynomial through the constants, the variable, sums and products. -/
@[elab_as_elim]
theorem induction_on_mul {P : OreExtension σ δ → Prop} (p : OreExtension σ δ)
    (C : ∀ a, P (C a)) (X : P X) (add : ∀ p q, P p → P q → P (p + q))
    (mul : ∀ p q, P p → P q → P (p * q)) : P p := by
  have hpow (n : ℕ) : P (OreExtension.X ^ n) := by
    induction n with
    | zero => simpa using C 1
    | succ n ih => simpa [pow_succ] using mul _ _ ih X
  induction p using induction_on with
  | zero => simpa using C 0
  | add n a p _ _ ih => simpa using add _ _ (mul _ _ (C a) (hpow n)) ih

/-- Multiplication by the variable has the skew-derivation coefficient recursion. -/
@[simp]
theorem X_mul_monomial (n : ℕ) (a : R) :
    X (σ := σ) (δ := δ) * monomial n a =
      monomial (n + 1) (σ a) + monomial n (δ a) := by
  simp [X_eq_monomial]

/-- The constant coefficient of left multiplication by the variable. -/
@[simp]
theorem coeff_X_mul_zero (p : OreExtension σ δ) : coeff (X * p) 0 = δ (coeff p 0) := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    simp only [mul_add, coeff_add, X_mul_monomial, map_add, ih]
    by_cases h : n = 0 <;> simp [coeff_monomial, h]

/-- The positive-degree coefficients of left multiplication by the variable. -/
@[simp]
theorem coeff_X_mul_succ (p : OreExtension σ δ) (n : ℕ) :
    coeff (X * p) (n + 1) = σ (coeff p n) + δ (coeff p (n + 1)) := by
  induction p using induction_on with
  | zero => simp
  | add m a p hm _ ih =>
    simp only [mul_add, coeff_add, X_mul_monomial, map_add, ih, coeff_monomial]
    by_cases h : m = n
    · subst m
      simp [add_comm, add_left_comm]
    · by_cases h' : m = n + 1
      · subst m
        simp [add_comm, add_left_comm]
      · simp [h, h']

/-- Right multiplication of `a Xⁿ` by `X` raises its degree by one. -/
theorem monomial_mul_X (n : ℕ) (a : R) :
    monomial (σ := σ) (δ := δ) n a * X = monomial (n + 1) a := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, C_mul_X_pow_eq_monomial]

/-- Right multiplication by `X` clears the constant left coefficient. -/
@[simp]
theorem coeff_mul_X_zero (p : OreExtension σ δ) : coeff (p * X) 0 = 0 := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih => rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih]; simp

/-- Right multiplication by `X` shifts left coefficients upward by one. -/
@[simp]
theorem coeff_mul_X_succ (p : OreExtension σ δ) (n : ℕ) :
    coeff (p * X) (n + 1) = coeff p n := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih => rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih]; simp

/-- The variable of an Ore extension can be cancelled on the right. -/
theorem isRightRegular_X : IsRightRegular (X : OreExtension σ δ) := fun p q h ↦
  OreExtension.ext fun n ↦ by simpa using congr(coeff $h (n + 1))

/-- Right multiplication by `Xᵐ` shifts left coefficients upward by `m`. -/
@[simp]
theorem coeff_mul_X_pow_add (p : OreExtension σ δ) (n m : ℕ) :
    coeff (p * X ^ m) (n + m) = coeff p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, coeff_mul_X_succ, ih]

/-- The left coefficients of `p * Xᵐ`: those of `p` shifted upward by `m`, and zero below `m`. -/
theorem coeff_mul_X_pow' (p : OreExtension σ δ) (m n : ℕ) :
    coeff (p * X ^ m) n = if m ≤ n then coeff p (n - m) else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [coeff_mul_X_pow_add, Nat.add_sub_cancel]
  · induction m generalizing n with
    | zero => omega
    | succ m ih =>
      rw [pow_succ, ← mul_assoc]
      cases n with
      | zero => exact coeff_mul_X_zero _
      | succ n => rw [coeff_mul_X_succ, ih n (by omega)]

section ZeroDerivation

/-- Without a skew derivation, `Xⁿ` moves past a constant by twisting it with `σⁿ`. -/
@[simp]
theorem X_pow_mul_C (n : ℕ) (a : R) :
    X (σ := σ) (δ := 0) ^ n * C a = C ((σ : R → R)^[n] a) * X ^ n :=
  (SemiconjBy.pow_left_iterate (u := X (σ := σ) (δ := 0)) (f := fun a ↦ C a) (φ := σ)
    (fun a ↦ by simp [SemiconjBy, X_mul_C]) n a).eq

/-- Without a skew derivation, right multiplication of a monomial by a constant twists the
constant. -/
theorem monomial_mul_C (n : ℕ) (a b : R) :
    monomial (σ := σ) (δ := 0) n a * C b = monomial n (a * (σ : R → R)^[n] b) := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul_C, ← mul_assoc, ← C_mul,
    C_mul_X_pow_eq_monomial]

/-- Without a skew derivation, right multiplication by `C b` multiplies the left coefficient in
degree `n` on the right by `σⁿ b`. -/
@[simp]
theorem coeff_mul_C (p : OreExtension σ 0) (b : R) (n : ℕ) :
    coeff (p * C b) n = coeff p n * (σ : R → R)^[n] b := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    simp only [add_mul, coeff_add, monomial_mul_C, coeff_monomial, ih]
    split_ifs with h
    · subst h; rfl
    · simp

end ZeroDerivation

section UniversalProperty

variable {S : Type*} [Semiring S]

/-- Evaluate an Ore polynomial along a coefficient homomorphism `f` at an element `x`, without
yet assuming that `x` satisfies the Ore commutation relation. -/
def eval₂ (f : R →+* S) (x : S) : OreExtension σ δ →+ S :=
  (Finsupp.liftAddHom fun n => (AddMonoidHom.mulRight (x ^ n)).comp f.toAddMonoidHom).comp
    leftCoeffLinearEquiv.toLinearMap.toAddMonoidHom

@[simp]
theorem eval₂_monomial (f : R →+* S) (x : S) (n : ℕ) (a : R) :
    eval₂ (σ := σ) (δ := δ) f x (monomial n a) = f a * x ^ n := by
  simp [eval₂]

private theorem eval₂_smul (f : R →+* S) (x : S) (a : R) (p : OreExtension σ δ) :
    eval₂ f x (a • p) = f a * eval₂ f x p := by
  induction p using induction_on with
  | zero => simp
  | add n b p _ _ ih => simp [ih, mul_add, mul_assoc]

private theorem eval₂_xOperator (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (p : OreExtension σ δ) :
    eval₂ f x (xOperator p) = x * eval₂ f x p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
      rw [map_add, xOperator_monomial]
      simp only [map_add, eval₂_monomial, ih]
      rw [mul_add]
      congr 1
      rw [← mul_assoc, h, add_mul, pow_succ', mul_assoc]

private theorem eval₂_xOperator_pow (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (n : ℕ) (p : OreExtension σ δ) :
    eval₂ f x ((xOperator ^ n) p) = x ^ n * eval₂ f x p := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, eval₂_xOperator f x h, ih, pow_succ', mul_assoc]

/-- Evaluation is multiplicative when the chosen image of `X` satisfies the Ore relation. -/
theorem eval₂_mul (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (p q : OreExtension σ δ) :
    eval₂ f x (p * q) = eval₂ f x p * eval₂ f x q := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
      simp [add_mul, ih, eval₂_smul, eval₂_xOperator_pow f x h, mul_assoc]

/-- The universal map from an Ore extension. The chosen image `x` of the variable must satisfy
the defining Ore commutation relation with every coefficient. -/
def lift (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) : OreExtension σ δ →+* S where
  __ := eval₂ f x
  map_one' := by
    rw [AddMonoidHom.toFun_eq_coe, ← C_one, ← monomial_zero_left, eval₂_monomial]
    simp
  map_mul' := eval₂_mul f x h

theorem lift_apply (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (p : OreExtension σ δ) :
    lift f x h p = eval₂ f x p := (rfl)

@[simp]
theorem lift_C (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (a : R) :
    lift f x h (C a) = f a := by
  rw [lift_apply, ← monomial_zero_left, eval₂_monomial, pow_zero, mul_one]

@[simp]
theorem lift_X (f : R →+* S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) : lift f x h X = x := by
  rw [lift_apply, X_eq_monomial, eval₂_monomial, map_one, one_mul, pow_one]

/-- A ring homomorphism from an Ore extension is determined by its values on the coefficients
and the Ore variable. -/
theorem ringHom_ext {f g : OreExtension σ δ →+* S}
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) : f = g := by
  apply DFunLike.ext _ _
  intro p
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
      simp only [map_add, ih, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX]

/-- An additive map `f` from a module over an Ore extension to a module over `S` is semilinear along
a ring homomorphism `φ` as soon as it is compatible with the actions of the coefficients and of the
Ore variable. -/
theorem map_smul_of_map_C_smul_of_map_X_smul {M N F : Type*} [AddCommMonoid M]
    [Module (OreExtension σ δ) M] [AddCommMonoid N] [Module S N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F)
    (φ : OreExtension σ δ →+* S)
    (hC : ∀ a m, f ((C a : OreExtension σ δ) • m) = φ (C a) • f m)
    (hX : ∀ m, f ((X : OreExtension σ δ) • m) = φ X • f m) (p : OreExtension σ δ) (m : M) :
    f (p • m) = φ p • f m := by
  induction p using induction_on_mul generalizing m with
  | C a => exact hC a m
  | X => exact hX m
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | mul p q hp hq => rw [mul_smul, hp, hq, map_mul, mul_smul]

variable [Algebra k S]

/-- The universal `k`-algebra map from an Ore extension. The chosen image `x` of the variable
must satisfy the defining Ore commutation relation with every coefficient. -/
def liftAlgHom (f : R →ₐ[k] S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) : OreExtension σ δ →ₐ[k] S where
  __ := lift (f : R →+* S) x h
  commutes' c :=
    (congrArg (lift (f : R →+* S) x h) (algebraMap_apply c)).trans
      ((lift_C (f : R →+* S) x h _).trans (f.commutes c))

@[simp]
theorem liftAlgHom_C (f : R →ₐ[k] S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) (a : R) :
    liftAlgHom f x h (C a) = f a :=
  lift_C (f : R →+* S) x h a

@[simp]
theorem liftAlgHom_X (f : R →ₐ[k] S) (x : S)
    (h : ∀ a, x * f a = f (σ a) * x + f (δ a)) : liftAlgHom f x h X = x :=
  lift_X (f : R →+* S) x h

/-- A `k`-algebra homomorphism from an Ore extension is determined by its values on the
coefficients and the Ore variable. -/
theorem algHom_ext {f g : OreExtension σ δ →ₐ[k] S}
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) : f = g :=
  AlgHom.toRingHom_injective (ringHom_ext hC hX)

end UniversalProperty

section ConstantCoeff

/-- The constant coefficient of an Ore extension with zero skew derivation, as a ring
homomorphism: the lift sending the variable to `0`. Without a skew derivation the constant
coefficient of a product is the product of the constant coefficients. -/
def constantCoeff : OreExtension σ 0 →+* R :=
  lift (RingHom.id R) 0 fun a ↦ by simp

@[simp]
theorem constantCoeff_apply (p : OreExtension σ 0) : constantCoeff p = coeff p 0 := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, ih, coeff_add, constantCoeff, lift_apply, eval₂_monomial, coeff_monomial]
    cases n <;> simp

/-- Every element of `R` is the constant coefficient of the corresponding constant. -/
theorem constantCoeff_surjective : Function.Surjective (constantCoeff (σ := σ)) :=
  fun a ↦ ⟨C a, by simp⟩

/-- Without a skew derivation, the constant coefficient of a product is the product of the
constant coefficients. -/
@[simp]
theorem mul_coeff_zero (p q : OreExtension σ 0) : coeff (p * q) 0 = coeff p 0 * coeff q 0 := by
  simpa only [constantCoeff_apply] using map_mul constantCoeff p q

end ConstantCoeff

section Map

section RingHom

variable {k' R' : Type*} [CommSemiring k'] [Semiring R'] [Algebra k' R'] {σ' : R' →ₐ[k'] R'}
  {δ' : SigmaDerivation σ'}

/-- A ring homomorphism of coefficients intertwining the twists and the skew derivations induces a
ring homomorphism of Ore extensions, which is `f` on the coefficients and fixes the variable. The
two Ore extensions may have different scalars `k` and `k'`. -/
def mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a)) (hδ : ∀ a, f (δ a) = δ' (f a)) :
    OreExtension σ δ →+* OreExtension σ' δ' :=
  lift (CRingHom.comp f) X fun a ↦ by simp [X_mul_C, hσ, hδ]

@[simp]
theorem mapRingHom_C (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (a : R) : mapRingHom f hσ hδ (C a) = C (f a) :=
  lift_C _ _ _ a

@[simp]
theorem mapRingHom_X (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) : mapRingHom f hσ hδ X = X :=
  lift_X _ _ _

@[simp]
theorem mapRingHom_monomial (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (n : ℕ) (a : R) :
    mapRingHom f hσ hδ (monomial n a) = monomial n (f a) := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mapRingHom_C, mapRingHom_X]

/-- The map of Ore extensions induced by `f` applies `f` to every coefficient. -/
@[simp]
theorem coeff_mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapRingHom f hσ hδ p) n = f (coeff p n) := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ hp => simp [hp, coeff_monomial, apply_ite f]

/-- The map of Ore extensions induced by `f` is semilinear over `f`. -/
@[simp]
theorem mapRingHom_smul (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (a : R) (p : OreExtension σ δ) :
    mapRingHom f hσ hδ (a • p) = f a • mapRingHom f hσ hδ p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, mapRingHom_C]

/-- An Ore polynomial is in the range of the map of Ore extensions induced by `f` exactly when its
coefficients are in the range of `f`. -/
theorem mem_range_mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) {p : OreExtension σ' δ'} :
    p ∈ Set.range (mapRingHom f hσ hδ) ↔ ∀ n, coeff p n ∈ Set.range f := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩ n
    exact ⟨coeff p n, (coeff_mapRingHom f hσ hδ p n).symm⟩
  · obtain ⟨q, hq⟩ : p.toFinsupp ∈ Set.range (Finsupp.mapRange f (map_zero f)) := by
      simpa only [Finsupp.range_mapRange, Set.mem_ofPred_eq, coeff_def] using h
    refine ⟨⟨q⟩, OreExtension.ext fun n ↦ ?_⟩
    rw [coeff_mapRingHom, coeff_def, coeff_def, ← hq, Finsupp.mapRange_apply]

/-- The identity of the coefficients induces the identity of the Ore extension. -/
@[simp]
theorem mapRingHom_id :
    mapRingHom (σ := σ) (δ := δ) (RingHom.id R) (fun _ ↦ rfl) (fun _ ↦ rfl) = RingHom.id _ :=
  ringHom_ext (by simp) (by simp)

/-- The maps of Ore extensions induced by ring homomorphisms are compatible with composition. -/
theorem mapRingHom_comp {k'' R'' : Type*} [CommSemiring k''] [Semiring R''] [Algebra k'' R'']
    {σ'' : R'' →ₐ[k''] R''} {δ'' : SigmaDerivation σ''} (g : R' →+* R'') (f : R →+* R')
    (hσ' : ∀ a, g (σ' a) = σ'' (g a)) (hδ' : ∀ a, g (δ' a) = δ'' (g a))
    (hσ : ∀ a, f (σ a) = σ' (f a)) (hδ : ∀ a, f (δ a) = δ' (f a)) :
    (mapRingHom g hσ' hδ').comp (mapRingHom f hσ hδ) =
      mapRingHom (g.comp f) (fun a ↦ by simp [hσ, hσ']) (fun a ↦ by simp [hδ, hδ']) :=
  ringHom_ext (by simp) (by simp)

end RingHom

variable {R' : Type*} [Semiring R'] [Algebra k R'] {σ' : R' →ₐ[k] R'} {δ' : SigmaDerivation σ'}

/-- An algebra map of coefficients intertwining the twists and the skew derivations induces a
`k`-algebra map of Ore extensions, which is `f` on the coefficients and fixes the variable. Its
underlying ring homomorphism is `TauCeti.OreExtension.mapRingHom`. -/
def mapAlgHom (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a)) (hδ : ∀ a, f (δ a) = δ' (f a)) :
    OreExtension σ δ →ₐ[k] OreExtension σ' δ' where
  __ := mapRingHom (f : R →+* R') hσ hδ
  commutes' c :=
    (congrArg (mapRingHom (f : R →+* R') hσ hδ) (algebraMap_apply c)).trans
      ((mapRingHom_C (f : R →+* R') hσ hδ _).trans (by simp))

theorem toRingHom_mapAlgHom (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) :
    (mapAlgHom f hσ hδ : OreExtension σ δ →+* OreExtension σ' δ') =
      mapRingHom (f : R →+* R') hσ hδ :=
  (rfl)

@[simp]
theorem mapAlgHom_C (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (a : R) : mapAlgHom f hσ hδ (C a) = C (f a) :=
  mapRingHom_C (f : R →+* R') hσ hδ a

@[simp]
theorem mapAlgHom_X (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) :
    mapAlgHom f hσ hδ X = X :=
  mapRingHom_X (f : R →+* R') hσ hδ

@[simp]
theorem mapAlgHom_monomial (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (n : ℕ) (a : R) :
    mapAlgHom f hσ hδ (monomial n a) = monomial n (f a) :=
  mapRingHom_monomial (f : R →+* R') hσ hδ n a

/-- The map of Ore extensions induced by `f` applies `f` to every coefficient. -/
@[simp]
theorem coeff_mapAlgHom (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapAlgHom f hσ hδ p) n = f (coeff p n) :=
  coeff_mapRingHom (f : R →+* R') hσ hδ p n

/-- The map of Ore extensions induced by `f` is semilinear over `f`. -/
@[simp]
theorem mapAlgHom_smul (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (a : R) (p : OreExtension σ δ) :
    mapAlgHom f hσ hδ (a • p) = f a • mapAlgHom f hσ hδ p :=
  mapRingHom_smul (f : R →+* R') hσ hδ a p

/-- An algebra equivalence of coefficients intertwining the twists and the skew derivations
induces a `k`-algebra equivalence of Ore extensions, which is `e` on the coefficients and fixes
the variable. -/
def mapAlgEquiv (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a)) (hδ : ∀ a, e (δ a) = δ' (e a)) :
    OreExtension σ δ ≃ₐ[k] OreExtension σ' δ' :=
  have hσ' : ∀ b, e.symm (σ' b) = σ (e.symm b) :=
    Function.Semiconj.inverse_left hσ e.symm_apply_apply e.apply_symm_apply
  have hδ' : ∀ b, e.symm (δ' b) = δ (e.symm b) :=
    Function.Semiconj.inverse_left hδ e.symm_apply_apply e.apply_symm_apply
  AlgEquiv.ofAlgHom (mapAlgHom (e : R →ₐ[k] R') hσ hδ) (mapAlgHom (e.symm : R' →ₐ[k] R) hσ' hδ')
    (algHom_ext
      (fun b ↦ (congrArg (mapAlgHom (e : R →ₐ[k] R') hσ hδ) (mapAlgHom_C _ hσ' hδ' b)).trans
        ((mapAlgHom_C _ hσ hδ _).trans (by simp)))
      ((congrArg (mapAlgHom (e : R →ₐ[k] R') hσ hδ) (mapAlgHom_X _ hσ' hδ')).trans
        (mapAlgHom_X _ hσ hδ)))
    (algHom_ext
      (fun a ↦ (congrArg (mapAlgHom (e.symm : R' →ₐ[k] R) hσ' hδ') (mapAlgHom_C _ hσ hδ a)).trans
        ((mapAlgHom_C _ hσ' hδ' _).trans (by simp)))
      ((congrArg (mapAlgHom (e.symm : R' →ₐ[k] R) hσ' hδ') (mapAlgHom_X _ hσ hδ)).trans
        (mapAlgHom_X _ hσ' hδ')))

@[simp]
theorem mapAlgEquiv_C (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (a : R) : mapAlgEquiv e hσ hδ (C a) = C (e a) :=
  mapAlgHom_C _ hσ hδ a

@[simp]
theorem mapAlgEquiv_X (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) : mapAlgEquiv e hσ hδ X = X :=
  mapAlgHom_X _ hσ hδ

@[simp]
theorem mapAlgEquiv_symm_C (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (b : R') : (mapAlgEquiv e hσ hδ).symm (C b) = C (e.symm b) := by
  rw [AlgEquiv.symm_apply_eq, mapAlgEquiv_C, AlgEquiv.apply_symm_apply]

@[simp]
theorem mapAlgEquiv_symm_X (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) : (mapAlgEquiv e hσ hδ).symm X = X := by
  rw [AlgEquiv.symm_apply_eq, mapAlgEquiv_X]

end Map

section Ring

variable {S : Type*} [Ring S] [Algebra k S] {τ : S →ₐ[k] S} {ε : SigmaDerivation τ}

instance instAddCommGroup : AddCommGroup (OreExtension τ ε) :=
  Module.addCommMonoidToAddCommGroup S

instance instRing : Ring (OreExtension τ ε) where

/-- Negation acts coefficientwise on Ore polynomials. -/
@[simp]
theorem coeff_neg (p : OreExtension τ ε) (n : ℕ) : coeff (-p) n = -coeff p n := by
  simp [← add_eq_zero_iff_eq_neg, ← coeff_add, neg_add_cancel p]

/-- Subtraction acts coefficientwise on Ore polynomials. -/
@[simp]
theorem coeff_sub (p q : OreExtension τ ε) (n : ℕ) :
    coeff (p - q) n = coeff p n - coeff q n := by
  simp [sub_eq_add_neg]

/-- The signs of an Ore extension are constants. -/
theorem C_neg_one_pow (n : ℕ) : C (σ := τ) (δ := ε) ((-1) ^ n) = (-1) ^ n := by
  rw [C_pow, map_neg, C_one]

/-- The monomials in `-X`: `a (-X)ⁿ = (a (-1)ⁿ) Xⁿ`. -/
theorem C_mul_neg_X_pow_eq_monomial (a : S) (n : ℕ) :
    C a * (-X) ^ n = monomial (σ := τ) (δ := ε) n (a * (-1) ^ n) := by
  rw [neg_pow, ← C_neg_one_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]

/-- For the identity twist, the commutator of the variable with an Ore polynomial applies the
skew derivation to each left coefficient: `X * p - p * X = ∑ ε (aₙ) Xⁿ` for `p = ∑ aₙ Xⁿ`. -/
theorem coeff_X_mul_sub_mul_X {ε : SigmaDerivation (AlgHom.id k S)}
    (p : OreExtension (AlgHom.id k S) ε) (n : ℕ) : coeff (X * p - p * X) n = ε (coeff p n) := by
  cases n with
  | zero => simp
  | succ n => simp

end Ring

end OreExtension

end TauCeti
