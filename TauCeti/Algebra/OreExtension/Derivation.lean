/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.OreExtension.Degree
import TauCeti.Algebra.Algebra.Tower

/-!
# Differential operator rings

An ordinary derivation `δ` of an associative `R`-algebra `A`, that is an element of the
derivation Lie algebra `TauCeti.derivationLieAlgebra R A`, is a skew derivation for the identity
twist (`TauCeti.derivationLieAlgebra.toSigmaDerivation`). The Ore extension `A[X; δ]` it defines
is the ring of differential operators with coefficients in `A`: its variable satisfies

`X * C a - C a * X = C (δ a)`,

so the inner derivation of `X` restricts to `δ` on the coefficients
(`TauCeti.OreExtension.X_mul_C_sub_C_mul_X`). For instance, the enveloping algebra of a Lie algebra
with an adjoined derivation is such a ring.

For a commutative algebra `A` and Mathlib's `D : Derivation R A A` this is the ring
`Derivation.OperatorRing D` of linear differential operators `∑ aᵢ Xⁱ`
(`Derivation.toSigmaDerivation_derivationEquivDerivationLieAlgebra`). It acts on `A`, with `X`
acting by `D` (`Derivation.operatorRingEnd`, `Derivation.OperatorRing.smul_eq_sum`), and more
generally with `X` acting by `D + a` for a fixed `a : A` (`Derivation.shiftedOperatorRingEnd`), or
by `Y + D` for a central variable `Y` (`Derivation.operatorRingEndPolynomial`). It is functorial in
`A` (`Derivation.OperatorRing.map`).

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, §1.2, for differential
  operator rings as Ore extensions with identity twist.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace derivationLieAlgebra

/-- An ordinary derivation, as a skew derivation for the identity twist. -/
def toSigmaDerivation (δ : derivationLieAlgebra R A) : SigmaDerivation (AlgHom.id R A) where
  toLinearMap := δ
  leibniz' a b := by rw [leibniz, AlgHom.id_apply, add_comm]
  map_one' := apply_one_eq_zero δ

@[simp]
theorem coe_toSigmaDerivation (δ : derivationLieAlgebra R A) :
    ⇑(toSigmaDerivation δ) = ⇑(δ : Module.End R A) :=
  (rfl)

end derivationLieAlgebra

namespace OreExtension

/-- **The commutator of the variable with a coefficient** in the differential operator ring
`A[X; δ]` is `X * C a - C a * X = C (δ a)`. -/
theorem X_mul_C_sub_C_mul_X (δ : derivationLieAlgebra R A) (a : A) :
    X (σ := AlgHom.id R A) (δ := derivationLieAlgebra.toSigmaDerivation δ) * C a - C a * X =
      C ((δ : Module.End R A) a) := by
  rw [X_mul_C, AlgHom.id_apply, derivationLieAlgebra.coe_toSigmaDerivation, add_sub_cancel_left]

end OreExtension

end TauCeti

namespace Derivation

open TauCeti TauCeti.OreExtension

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (D : Derivation R A A)

/-- A derivation of a commutative algebra, as a skew derivation for the identity twist. -/
def toSigmaDerivation : SigmaDerivation (AlgHom.id R A) where
  toLinearMap := D
  leibniz' a b := by simp [mul_comm]
  map_one' := D.map_one_eq_zero

@[simp]
theorem toSigmaDerivation_apply (a : A) : D.toSigmaDerivation a = D a :=
  (rfl)

/-- The skew derivation of `D` is that of `D` regarded as an element of the derivation Lie
algebra. -/
@[simp]
theorem toSigmaDerivation_derivationEquivDerivationLieAlgebra {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (D : Derivation R A A) :
    derivationLieAlgebra.toSigmaDerivation (derivationEquivDerivationLieAlgebra D) =
      D.toSigmaDerivation := by
  ext a
  simp

/-- The ring of linear differential operators `∑ aᵢ Xⁱ` with coefficients in a commutative algebra
`A` with a derivation `D`. The variable `X` stands for `D`, so that `X * C a = C a * X + C (D a)`
(`Derivation.OperatorRing.X_mul_C`). -/
abbrev OperatorRing : Type _ :=
  OreExtension (AlgHom.id R A) D.toSigmaDerivation

/-- **The commutation rule of differential operators**: `X * a = a * X + D a`. -/
theorem OperatorRing.X_mul_C (a : A) :
    (X : D.OperatorRing) * C a = C a * X + C (D a) := by
  simp [OreExtension.X_mul_C]

/-- The commutation rule for the shifted variable: `(X + w) * a = a * (X + w) + D a`. -/
theorem OperatorRing.X_add_C_mul_C (w a : A) :
    (X + C w : D.OperatorRing) * C a = C a * (X + C w) + C (D a) := by
  rw [add_mul, OperatorRing.X_mul_C, mul_add, ← C_mul, ← C_mul, mul_comm w, add_right_comm]

/-- The product `X * (a • P)` of the variable with a multiple of a differential operator. -/
theorem OperatorRing.X_mul_smul (a : A) (P : D.OperatorRing) :
    X * a • P = a • (X * P) + D a • P := by
  simp only [smul_eq_C_mul, ← mul_assoc, OperatorRing.X_mul_C, add_mul]

/-- **The classical Miura factorization**: `(X - v) (X + v) = X² - (v² - D v)`. -/
theorem OperatorRing.X_sub_C_mul_X_add_C {A : Type*} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (v : A) :
    (X - C v) * (X + C v) = (X ^ 2 - C (v ^ 2 - D v) : D.OperatorRing) := by
  simp only [mul_add, sub_mul, OperatorRing.X_mul_C, C_mul, map_sub, pow_two]
  abel

/-- The action of the differential operators `∑ aᵢ Xⁱ` on `A`, in which `X` acts by `D`. -/
noncomputable def operatorRingEnd : D.OperatorRing →ₐ[R] Module.End R A :=
  liftAlgHom (Algebra.lmul R A) (D : A →ₗ[R] A) fun a ↦ LinearMap.ext fun b ↦ by
    simp [mul_comm]

@[simp]
theorem operatorRingEnd_C (a b : A) : D.operatorRingEnd (C a) b = a * b := by
  simp [operatorRingEnd]

@[simp]
theorem operatorRingEnd_X (b : A) : D.operatorRingEnd X b = D b := by
  simp [operatorRingEnd]

/-- The action of the differential operators `∑ bᵢ Xⁱ` on `A` in which `X` acts by the rank one
connection `D + a`. For `a = 0` it is `Derivation.operatorRingEnd`. -/
noncomputable def shiftedOperatorRingEnd (a : A) : D.OperatorRing →ₐ[R] Module.End R A :=
  liftAlgHom (Algebra.lmul R A) ((D : A →ₗ[R] A) + Algebra.lmul R A a) fun b ↦
    LinearMap.ext fun c ↦ by simp [mul_comm, mul_left_comm, mul_add, add_comm, add_assoc]

@[simp]
theorem shiftedOperatorRingEnd_C (a b c : A) : D.shiftedOperatorRingEnd a (C b) c = b * c := by
  simp [shiftedOperatorRingEnd]

@[simp]
theorem shiftedOperatorRingEnd_X (a b : A) :
    D.shiftedOperatorRingEnd a X b = D b + a * b := by
  simp [shiftedOperatorRingEnd]

@[simp]
theorem shiftedOperatorRingEnd_zero : D.shiftedOperatorRingEnd 0 = D.operatorRingEnd :=
  algHom_ext (fun a ↦ LinearMap.ext fun b ↦ by simp) (LinearMap.ext fun b ↦ by simp)

/-- If `D` kills `a`, then the action of `∑ bᵢ Xⁱ` with `X` acting by `D + a` sends `1` to the value
`∑ bᵢ aⁱ` at `a` of the polynomial with the same coefficients. -/
theorem shiftedOperatorRingEnd_apply_one {a : A} (ha : D a = 0) (P : D.OperatorRing) :
    D.shiftedOperatorRingEnd a P 1 = P.toFinsupp.sum fun n b ↦ b * a ^ n := by
  have hX (n : ℕ) : (D.shiftedOperatorRingEnd a X ^ n) 1 = a ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, shiftedOperatorRingEnd_X]
      simp [D.leibniz_pow, ha, pow_succ']
  conv_lhs => rw [← sum_monomial_eq P]
  simp [← C_mul_X_pow_eq_monomial, hX, Finsupp.sum, coeff_def]

/-- The action of the differential operators `P = ∑ aᵢ Xⁱ` on `A` with the variable translated by a
central variable `Y`: the homomorphism `P ↦ ∑ aᵢ (Y + D)ⁱ` to the polynomials in `Y` whose
coefficients are endomorphisms of `A`. -/
noncomputable def operatorRingEndPolynomial : D.OperatorRing →ₐ[R] Polynomial (Module.End R A) :=
  liftAlgHom (Polynomial.CAlgHom.comp (Algebra.lmul R A))
    (Polynomial.X + Polynomial.C (D : A →ₗ[R] A)) fun a ↦ by
      have h : (D : A →ₗ[R] A) * Algebra.lmul R A a =
          Algebra.lmul R A a * (D : A →ₗ[R] A) + Algebra.lmul R A (D a) := by
        ext b
        simp [mul_comm]
      simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, AlgHom.id_apply,
        toSigmaDerivation_apply, add_mul, mul_add, Polynomial.X_mul_C, ← Polynomial.C_mul, h,
        Polynomial.C_add, add_assoc]

@[simp]
theorem operatorRingEndPolynomial_C (a : A) :
    D.operatorRingEndPolynomial (C a) = Polynomial.C (Algebra.lmul R A a) := by
  simp [operatorRingEndPolynomial]

@[simp]
theorem operatorRingEndPolynomial_X :
    D.operatorRingEndPolynomial X = Polynomial.X + Polynomial.C (D : A →ₗ[R] A) := by
  simp [operatorRingEndPolynomial]

/-- The coefficients of `∑ aᵢ (Y + D)ⁱ` as operators on `A`, by the binomial theorem. -/
theorem coeff_operatorRingEndPolynomial_apply {P : D.OperatorRing} {n : ℕ} (hP : P.natDegree ≤ n)
    (j : ℕ) (b : A) : (D.operatorRingEndPolynomial P).coeff j b =
      ∑ l ∈ Finset.range (n + 1), l.choose j • (coeff P l * D^[l - j] b) := by
  conv_lhs => rw [eq_sum_fin_monomial (B := P) (n := n + 1) fun i hi ↦
    coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [map_sum, Polynomial.finsetSum_coeff, LinearMap.sum_apply,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ l.choose j • (coeff P l * D^[l - j] b))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, operatorRingEndPolynomial_C,
    operatorRingEndPolynomial_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
    mul_apply_eq_comp, mul_apply_eq_comp]
  simp [pow_apply_eq_iterate, iterate_map_nsmul, natCast_apply_eq_smul, -nsmul_eq_mul]

/-- Applied to `1`, the coefficients of `∑ aᵢ (Y + D)ⁱ` are the coefficients `aᵢ`. -/
@[simp]
theorem coeff_operatorRingEndPolynomial_apply_one (P : D.OperatorRing) (j : ℕ) :
    (D.operatorRingEndPolynomial P).coeff j 1 = coeff P j := by
  have hD (k : ℕ) (hk : k ≠ 0) : D^[k] 1 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Function.iterate_succ_apply, D.map_one_eq_zero, iterate_map_zero]
  rw [coeff_operatorRingEndPolynomial_apply D (le_max_left P.natDegree j),
    Finset.sum_eq_single_of_mem j (by simp)]
  · simp
  · intro l _ hl
    rcases hl.lt_or_gt with h | h
    · rw [Nat.choose_eq_zero_of_lt h, zero_smul]
    · rw [hD _ (by omega), mul_zero, smul_zero]

namespace OperatorRing

/-- The algebra `A` is a left module over its differential operators, with `X` acting by `D`. -/
noncomputable instance instModule : Module D.OperatorRing A :=
  Module.compHom A D.operatorRingEnd.toRingHom

theorem smul_eq_operatorRingEnd (P : D.OperatorRing) (a : A) :
    P • a = D.operatorRingEnd P a :=
  (rfl)

@[simp]
theorem X_smul (a : A) : (X : D.OperatorRing) • a = D a := by
  rw [smul_eq_operatorRingEnd, operatorRingEnd_X]

/-- The power `Xⁿ` acts by the `n`-th iterate of `D`. -/
@[simp]
theorem X_pow_smul (n : ℕ) (a : A) : (X ^ n : D.OperatorRing) • a = D^[n] a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, X_smul, Function.iterate_succ_apply']

instance instIsScalarTower : IsScalarTower A D.OperatorRing A where
  smul_assoc a P b := by
    simp [smul_eq_operatorRingEnd, smul_eq_C_mul]

/-- The action of the differential operators is compatible with the action of the scalars `R`. -/
instance instIsScalarTowerBase : IsScalarTower R D.OperatorRing A :=
  D.operatorRingEnd.isScalarTower_compHom (M := A)

/-- The differential operators of an `S`-linear derivation `D`, regarded as a derivation over `R`,
act `S`-linearly. -/
instance instSMulCommClassRestrictScalars {S : Type*} [CommSemiring S] [Algebra S A]
    (D : Derivation S A A) [LinearMap.CompatibleSMul A A R S] :
    SMulCommClass (D.restrictScalars R).OperatorRing S A where
  smul_comm P s a :=
    (map_smul_of_map_C_smul_of_map_X_smul (DistribSMul.toAddMonoidHom A s) (RingHom.id _)
      (fun b c ↦ by simp [C_smul]) (fun b ↦ by simp) P a).symm

/-- The differential operator `b Xⁿ` acts by `a ↦ b D^[n] a`. -/
@[simp]
theorem monomial_smul (n : ℕ) (b a : A) :
    (monomial n b : D.OperatorRing) • a = b * D^[n] a := by
  rw [← C_mul_X_pow_eq_monomial, mul_smul, C_smul, X_pow_smul, smul_eq_mul]

/-- The differential operator `P = ∑ bᵢ Xⁱ` acts by `a ↦ ∑ bᵢ D^[i] a`. -/
theorem smul_eq_sum (P : D.OperatorRing) (a : A) :
    P • a = ∑ i ∈ P.toFinsupp.support, coeff P i * D^[i] a := by
  conv_lhs => rw [← sum_monomial_eq P, Finset.sum_smul]
  simp only [monomial_smul]

section Map

variable {R' A' : Type*} [CommSemiring R'] [CommSemiring A'] [Algebra R' A'] {D}
  {D' : Derivation R' A' A'} (φ : A →+* A') (hφ : ∀ a, φ (D a) = D' (φ a))

/-- A ring homomorphism which commutes with the derivations induces a homomorphism of the rings of
differential operators, which fixes `X`. The derivations may be linear over different rings `R` and
`R'`, as for a change of the coefficients of power series. If `φ` is a homomorphism of algebras over
`R = R'`, this is the ring homomorphism underlying `TauCeti.OreExtension.mapAlgHom`. -/
noncomputable def map : D.OperatorRing →+* D'.OperatorRing :=
  mapRingHom φ (fun _ ↦ rfl) (by simpa using hφ)

@[simp]
theorem map_C (a : A) : map φ hφ (C a) = C (φ a) :=
  mapRingHom_C ..

@[simp]
theorem map_X : map φ hφ X = X :=
  mapRingHom_X ..

@[simp]
theorem map_monomial (n : ℕ) (a : A) : map φ hφ (monomial n a) = monomial n (φ a) :=
  mapRingHom_monomial ..

/-- The homomorphism of rings of differential operators induced by `φ` applies `φ` to every
coefficient. -/
@[simp]
theorem coeff_map (P : D.OperatorRing) (k : ℕ) : coeff (map φ hφ P) k = φ (coeff P k) :=
  coeff_mapRingHom ..

/-- The homomorphism of rings of differential operators induced by `φ` is semilinear over `φ`. -/
@[simp]
protected theorem map_smul (a : A) (P : D.OperatorRing) :
    map φ hφ (a • P) = φ a • map φ hφ P :=
  mapRingHom_smul ..

/-- The coefficients of the image of `P` under the homomorphism induced by `φ`, as a finitely
supported function. -/
@[simp]
theorem toFinsupp_map (P : D.OperatorRing) :
    (map φ hφ P).toFinsupp = P.toFinsupp.mapRange φ (map_zero φ) :=
  Finsupp.ext fun n ↦ by simpa [coeff_def] using coeff_map φ hφ P n

/-- The image of the differential operator `P = ∑ bᵢ Xⁱ` under the homomorphism induced by `φ` acts
by `x ↦ ∑ φ bᵢ D'^[i] x`. The case `φ = id` is `Derivation.OperatorRing.smul_eq_sum`. -/
theorem map_smul_eq_sum (P : D.OperatorRing) (x : A') :
    map φ hφ P • x = P.toFinsupp.sum fun i b ↦ φ b * D'^[i] x := by
  simp only [smul_eq_sum, coeff_def, toFinsupp_map]
  exact Finsupp.sum_mapRange_index (h := fun i b ↦ b * D'^[i] x) (by simp)

/-- An operator comes from `D.OperatorRing` along `φ` exactly when its coefficients are in the range
of `φ`. -/
theorem mem_range_map {P : D'.OperatorRing} :
    P ∈ Set.range (map φ hφ) ↔ ∀ k, coeff P k ∈ Set.range φ :=
  mem_range_mapRingHom ..

/-- The identity of `A` induces the identity of the ring of differential operators. -/
@[simp]
theorem map_id : map (D := D) (RingHom.id A) (fun _ ↦ rfl) = RingHom.id D.OperatorRing :=
  mapRingHom_id

/-- The homomorphisms of rings of differential operators are compatible with composition. -/
theorem map_comp {R'' A'' : Type*} [CommSemiring R''] [CommSemiring A''] [Algebra R'' A'']
    {D'' : Derivation R'' A'' A''} (ψ : A' →+* A'') (hψ : ∀ a, ψ (D' a) = D'' (ψ a)) :
    (map ψ hψ).comp (map φ hφ) = map (ψ.comp φ) (fun a ↦ by simp [hφ, hψ]) :=
  mapRingHom_comp ..

/-- The actions of the differential operators on `A` and on `A'` are compatible: a homomorphism `φ`
which commutes with the derivations carries `P • a` to the action of the image of `P` on `φ a`. -/
theorem map_smul_map (P : D.OperatorRing) (a : A) : map φ hφ P • φ a = φ (P • a) :=
  (map_smul_of_map_C_smul_of_map_X_smul φ (map φ hφ) (fun b c ↦ by simp [C_smul])
    (fun b ↦ by simp [hφ]) P a).symm

end Map

end OperatorRing

end Derivation
