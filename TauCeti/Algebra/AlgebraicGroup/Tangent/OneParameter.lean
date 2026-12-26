/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.PolynomialCurve
public import TauCeti.RingTheory.Derivation.Flow
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Data.Nat.Choose.Cast

/-!
# One-parameter subgroups from locally nilpotent invariant vector fields

A tangent vector whose invariant derivation is locally nilpotent integrates to a
polynomial family of points. Its coordinate map is the counit applied coefficientwise
to the Taylor expansion of the invariant derivation. The coefficient of degree one is
the original tangent vector.

Over a rational base ring this family satisfies the additive parameter law in
every commutative value algebra, including nonreduced algebras. Thus it defines an
algebraic one-parameter subgroup, rather than just a homomorphism on field-valued points.
Hence `exp (n • d) = exp d ^ n` for natural numbers `n`, and `exp (-d) = (exp d)⁻¹` over a Hopf
algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Chapter 1.

The construction uses `TauCeti.Bialgebra.expPoint` and
`Derivation.taylorExpPolynomial`.
-/

public section

open Polynomial LinearMap TensorProduct
open scoped TensorProduct

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H]
  [_root_.Bialgebra R H] [Algebra ℚ H]
variable (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)

/-- The polynomial-valued exponential point associated to a locally nilpotent invariant
vector field. -/
noncomputable def expPointPolynomial : H →ₐ[R] R[X] :=
  (Polynomial.mapAlgHom (_root_.Bialgebra.counitAlgHom R H)).comp
    ((leftInvariantDerivation d).taylorExpPolynomial hd)

/-- The coefficients of the exponential curve are the counits of the divided iterates
of its invariant derivation. -/
@[simp]
theorem coeff_expPointPolynomial (h : H) (n : ℕ) :
    (expPointPolynomial d hd h).coeff n =
      Coalgebra.counit (R := R)
        ((n.factorial : ℚ)⁻¹ • (leftInvariantDerivation d)^[n] h) := by
  simp [expPointPolynomial, Polynomial.coeff_map]

/-- The velocity of the exponential curve at zero is its specified tangent vector. -/
theorem coeff_one_expPointPolynomial (h : H) :
    (expPointPolynomial d hd h).coeff 1 = CounitAlgebra.algEquivSelf R H R (d h) := by
  simpa only [coeff_expPointPolynomial, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, Function.iterate_one] using counit_leftInvariantDerivation d h

/-- Evaluate the exponential curve in any commutative value algebra. -/
noncomputable def expPointAt {B : Type*} [CommRing B] [Algebra R B] (t : B) :
    WithConv (H →ₐ[R] B) :=
  WithConv.toConv ((aeval t).comp (expPointPolynomial d hd))

/-- The exponential point is obtained by evaluating the polynomial coordinate map. -/
theorem expPointAt_def {B : Type*} [CommRing B] [Algebra R B] (t : B) :
    expPointAt d hd t = WithConv.toConv ((aeval t).comp (expPointPolynomial d hd)) := (rfl)

/-- Evaluation of the polynomial-valued point gives the exponential curve. -/
@[simp]
theorem expPointAt_apply {B : Type*} [CommRing B] [Algebra R B] (t : B) (h : H) :
    expPointAt d hd t h = aeval t (expPointPolynomial d hd h) := (rfl)

/-- The exponential curve is natural under homomorphisms of value algebras. -/
theorem mapValue_expPointAt {B C : Type*} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) (t : B) :
    AlgHom.mapValue f (expPointAt d hd t) = expPointAt d hd (f t) := by
  apply WithConv.ext
  ext h
  simp only [AlgHom.mapValue_apply, expPointAt, WithConv.ofConv_toConv,
    AlgHom.comp_apply]
  exact (AlgHom.congr_fun (Polynomial.aeval_algHom f t) (expPointPolynomial d hd h)).symm

/-- Over the base ring the exponential curve is the counit of the polynomial flow. -/
theorem expPointAt_apply_eq_counit_taylorExpAt (t : R) (h : H) :
    expPointAt d hd t h =
      Coalgebra.counit (R := R) ((leftInvariantDerivation d).taylorExpAt hd t h) := by
  simpa [expPointPolynomial, Derivation.taylorExpAt_apply] using
    (Polynomial.map_aeval_eq_aeval_map
      (φ := (_root_.Bialgebra.counitAlgHom R H).toRingHom)
      (ψ := (_root_.Bialgebra.counitAlgHom R H).toRingHom) (by simp)
      ((leftInvariantDerivation d).taylorExpPolynomial hd h) (algebraMap R H t)).symm

/-- The exponential curve starts at the identity in every value algebra. -/
@[simp]
theorem expPointAt_zero {B : Type*} [CommRing B] [Algebra R B] :
    expPointAt d hd (0 : B) = 1 := by
  apply WithConv.ext
  ext h
  simp [expPointAt_apply, ← Polynomial.coeff_zero_eq_aeval_zero',
    coeff_expPointPolynomial]

/-- Evaluating the polynomial exponential curve at zero recovers the identity point. -/
@[simp]
theorem aeval_zero_comp_expPointPolynomial :
    (aeval (0 : R)).comp (expPointPolynomial d hd) = _root_.Bialgebra.counitAlgHom R H := by
  ext h
  rw [AlgHom.comp_apply, ← Polynomial.coeff_zero_eq_aeval_zero']
  simp [coeff_expPointPolynomial]

/-- The velocity at zero of the intrinsic exponential curve is its tangent vector. -/
@[simp]
theorem curveVelocity_expPointPolynomial
    {hzero : (aeval (0 : R)).comp (expPointPolynomial d hd) =
      _root_.Bialgebra.counitAlgHom R H} :
    curveVelocity (expPointPolynomial d hd) hzero = d := by
  ext h
  apply (CounitAlgebra.algEquivSelf R H R).injective
  rw [algEquivSelf_curveVelocity_apply, coeff_one_expPointPolynomial]

/-- After a bialgebra morphism, the velocity of an intrinsic exponential curve is the
image of its tangent vector under the differential. -/
@[simp]
theorem curveVelocity_expPointPolynomial_comp {K : Type*} [CommRing K]
    [_root_.Bialgebra R K] (f : K →ₐc[R] H)
    {hzero : (aeval (0 : R)).comp ((expPointPolynomial d hd).comp f.toAlgHom) =
      _root_.Bialgebra.counitAlgHom R K} :
    curveVelocity ((expPointPolynomial d hd).comp f.toAlgHom) hzero =
      derivationComp f d := by
  ext h
  apply (CounitAlgebra.algEquivSelf R K R).injective
  rw [algEquivSelf_curveVelocity_apply, AlgHom.comp_apply,
    coeff_one_expPointPolynomial, algEquivSelf_derivationComp_apply]

/-- At parameter one, the curve recovers the invariant-vector-field exponential. -/
theorem expPointAt_one : expPointAt d hd (1 : R) = WithConv.toConv (expPoint d hd) := by
  apply WithConv.ext
  ext h
  rw [expPointAt_apply_eq_counit_taylorExpAt, expPoint_apply, Derivation.taylorExpAt_one]

/-- Evaluating the polynomial exponential curve at one recovers the exponential point. -/
theorem aeval_one_comp_expPointPolynomial :
    (aeval (1 : R)).comp (expPointPolynomial d hd) = expPoint d hd := by
  apply WithConv.toConv_injective
  simpa only [expPointAt_def] using expPointAt_one d hd

/-- Evaluating the exponential curve at a base-ring scalar `t : R` agrees with the exponential
point of the rescaled tangent vector `t • d`. -/
theorem expPointAt_eq_toConv_expPoint (t : R) :
    expPointAt d hd t =
      WithConv.toConv (expPoint (t • d)
        (exists_iterate_leftInvariantDerivation_smul_eq_zero hd t)) := by
  apply WithConv.ext
  ext x
  rw [expPointAt_apply_eq_counit_taylorExpAt, expPoint_apply]
  simp only [leftInvariantDerivation_smul]
  rw [Derivation.taylorExpAt_eq_taylorExp_smul]

/-- The polynomial flow of an invariant vector field is translation by its
exponential curve. -/
theorem taylorExpAt_leftInvariantDerivation_apply (t : R) (h : H) :
    (leftInvariantDerivation d).taylorExpAt hd t h =
      tensorComponent (expPointAt d hd t).ofConv.toLinearMap (Coalgebra.comul (R := R) h) := by
  rw [expPointAt_eq_toConv_expPoint, Derivation.taylorExpAt_eq_taylorExp_smul]
  simpa only [leftInvariantDerivation_smul] using taylorExp_leftInvariantDerivation_apply (t • d)
    (exists_iterate_leftInvariantDerivation_smul_eq_zero hd t) h

/-- Substitute the sum of two independent parameters in the exponential curve. -/
private noncomputable def expPointAddPolynomial : H →ₐ[R] R[X][X] :=
  (aeval (C X + X : R[X][X])).comp (expPointPolynomial d hd)

/-- Multiply the exponential points at two independent parameters. -/
private noncomputable def expPointMulPolynomial : H →ₐ[R] R[X][X] :=
  (Algebra.TensorProduct.lift
    (Polynomial.CAlgHom.comp (expPointPolynomial d hd))
    ((Polynomial.mapAlgHom (Algebra.ofId R R[X])).comp (expPointPolynomial d hd))
    (fun _ _ => Commute.all ..)).comp (_root_.Bialgebra.comulAlgHom R H)

private theorem eval_expPointAddPolynomial {B : Type*} [CommRing B] [Algebra R B]
    (r s : B) (h : H) :
    aevalAeval r s (expPointAddPolynomial d hd h) = expPointAt d hd (r + s) h := by
  have he : (aevalAeval r s).comp (aeval (C X + X : R[X][X])) = aeval (r + s) := by
    ext
    simp
  exact AlgHom.congr_fun
    (congrArg (fun f => f.comp (expPointPolynomial d hd)) he) h

private theorem eval_expPointMulPolynomial {B : Type*} [CommRing B] [Algebra R B]
    (r s : B) (h : H) :
    aevalAeval r s (expPointMulPolynomial d hd h) =
      (expPointAt d hd r * expPointAt d hd s) h := by
  have he : (aevalAeval r s).comp
      (Polynomial.mapAlgHom (Algebra.ofId R R[X])) = aeval s := by
    ext
    simp
  simp only [expPointMulPolynomial, AlgHom.comp_apply, _root_.Bialgebra.comulAlgHom_apply,
    AlgHom.convMul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.comp_apply,
      Polynomial.CAlgHom_apply, aevalAeval_C, expPointAt_apply]
    exact congrArg (fun z => aeval r (expPointPolynomial d hd x) * z)
      (AlgHom.congr_fun he (expPointPolynomial d hd y))
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coeff_expPointAddPolynomial (h : H) (i j : ℕ) :
    ((expPointAddPolynomial d hd h).coeff j).coeff i =
      ((i + j).choose j : R) * Coalgebra.counit (R := R)
        (((i + j).factorial : ℚ)⁻¹ • (leftInvariantDerivation d)^[i + j] h) := by
  simp only [expPointAddPolynomial, AlgHom.comp_apply, coeff_coeff_aeval_C_X_add_Y,
    coeff_expPointPolynomial]

private theorem expPointAddPolynomial_eq_expPointMulPolynomial (h : H) :
    expPointAddPolynomial d hd h = expPointMulPolynomial d hd h := by
  -- The counit supplies the rational scalars needed to compare divided coefficients.
  let : Algebra ℚ R :=
    ((_root_.Bialgebra.counitAlgHom R H).toRingHom.comp (algebraMap ℚ H)).toAlgebra
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary R h
  ext j i
  rw [coeff_expPointAddPolynomial, map_rat_smul, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  rw [← Nat.choose_symm_add, ← Nat.inv_factorial_mul_inv_factorial,
    counit_iterate_add_leftInvariantDerivation d h 𝓡, Finset.smul_sum]
  simp only [expPointMulPolynomial, AlgHom.comp_apply, _root_.Bialgebra.comulAlgHom_apply,
    ← 𝓡.eq, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  simp [Algebra.TensorProduct.lift_tmul,
    Polynomial.CAlgHom_apply, Polynomial.coe_mapAlgHom,
    Polynomial.coeff_map,
    coeff_expPointPolynomial, map_rat_smul (Coalgebra.counit (R := R)), smul_smul, mul_comm]

/-- The exponential curve respects addition in every commutative value algebra. -/
theorem expPointAt_add {B : Type*} [CommRing B] [Algebra R B] (r s : B) :
    expPointAt d hd (r + s) = expPointAt d hd r * expPointAt d hd s := by
  apply WithConv.ext
  ext h
  rw [← eval_expPointAddPolynomial, expPointAddPolynomial_eq_expPointMulPolynomial,
    eval_expPointMulPolynomial]

/-- At a primitive element `t` of a bialgebra, the comultiplication of the exponential curve is the
convolution product of its images in the two tensor factors. -/
theorem mapValue_comulAlgHom_expPointAt {A : Type*} [CommRing A] [_root_.Bialgebra R A] {t : A}
    (ht : Coalgebra.comul (R := R) t = t ⊗ₜ[R] 1 + 1 ⊗ₜ[R] t) :
    AlgHom.mapValue (_root_.Bialgebra.comulAlgHom R A) (expPointAt d hd t) =
      AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A) (expPointAt d hd t) *
        AlgHom.mapValue (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
          (expPointAt d hd t) := by
  simp only [mapValue_expPointAt, ← expPointAt_add, _root_.Bialgebra.comulAlgHom_apply, ht,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

/-- Evaluation of the polynomial exponential coordinate map respects addition in every
commutative value algebra. -/
theorem aeval_comp_expPointPolynomial_add {B : Type*} [CommRing B] [Algebra R B]
    (r s : B) :
    WithConv.toConv ((aeval (r + s)).comp (expPointPolynomial d hd)) =
      WithConv.toConv ((aeval r).comp (expPointPolynomial d hd)) *
        WithConv.toConv ((aeval s).comp (expPointPolynomial d hd)) := by
  simpa only [expPointAt_def] using expPointAt_add d hd r s

/-- The exponential curve as a one-parameter homomorphism on any value algebra. -/
noncomputable def expPointHom (B : Type*) [CommRing B] [Algebra R B] :
    Multiplicative B →* WithConv (H →ₐ[R] B) where
  toFun t := expPointAt d hd t.toAdd
  map_one' := expPointAt_zero d hd
  map_mul' t u := expPointAt_add d hd t.toAdd u.toAdd

/-- The one-parameter homomorphism evaluates the polynomial exponential curve. -/
@[simp]
theorem expPointHom_apply {B : Type*} [CommRing B] [Algebra R B] (t : Multiplicative B) :
    expPointHom d hd B t = expPointAt d hd t.toAdd := (rfl)

/-- **Multiples of the parameter give powers on the exponential curve**:
`exp ((n • t) d) = exp (t d) ^ n` for a natural number `n`. -/
theorem expPointAt_nsmul {B : Type*} [CommRing B] [Algebra R B] (n : ℕ) (t : B) :
    expPointAt d hd (n • t) = expPointAt d hd t ^ n := by
  simpa only [expPointHom_apply, toAdd_pow, toAdd_ofAdd] using
    map_pow (expPointHom d hd B) (Multiplicative.ofAdd t) n

/-- **Powers of an exponential point**: `exp (n • d) = exp d ^ n` for a natural number `n`. -/
theorem toConv_expPoint_nsmul (n : ℕ)
    (hn : ∀ h, ∃ m, (leftInvariantDerivation (n • d))^[m] h = 0) :
    WithConv.toConv (expPoint (n • d) hn) = WithConv.toConv (expPoint d hd) ^ n := by
  have hsmul : (n • (1 : R)) • d = n • d := by
    rw [nsmul_one]
    exact Nat.cast_smul_eq_nsmul R n d
  have h := expPointAt_eq_toConv_expPoint d hd (n • (1 : R))
  simp only [hsmul] at h
  rw [← h, expPointAt_nsmul, expPointAt_one]

section Neg

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [Algebra ℚ H]
  (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)

/-- **The exponential of a negated tangent vector** is the inverse point: `exp (-d) = (exp d)⁻¹`. -/
theorem toConv_expPoint_neg (hn : ∀ h, ∃ n, (leftInvariantDerivation (-d))^[n] h = 0) :
    WithConv.toConv (expPoint (-d) hn) = (WithConv.toConv (expPoint d hd))⁻¹ := by
  have hneg : (-1 : R) • d = -d := neg_one_smul R d
  have h := expPointAt_eq_toConv_expPoint d hd (-1)
  simp only [hneg] at h
  rw [eq_inv_iff_mul_eq_one, ← h, ← expPointAt_one, ← expPointAt_add, neg_add_cancel,
    expPointAt_zero]

end Neg

end TauCeti.Bialgebra
