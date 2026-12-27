/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Commute
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange
import TauCeti.Algebra.Group.ForwardDiff.Basic

/-!
# The exponential of a tangent vector with values in an algebra

Let `G = Spec H` be an affine group over a commutative ring `R` and let `A` be a commutative
`R`-algebra such that `A ⊗[R] H` is a `ℚ`-algebra. An `A`-valued tangent vector `d` of `G` at the
identity is a tangent vector of the base change `G_A`. If its left-invariant vector field on `G_A`
is locally nilpotent, then the polynomial exponential of `G_A` is defined at `d`, and its value is
a point of `G(A)`. This file defines this point, `TauCeti.Bialgebra.expValuePoint d hd`, and proves
its properties:

* `exp (d + e) = exp d * exp e` if `⁅d, e⁆ = 0`, so `exp ((s + t) d) = exp (s d) * exp (t d)`;
* `f (exp d) = exp (df d)` for a homomorphism `f` of groups, and `φ (exp d) = exp (φ ∘ d)` for a
  homomorphism `φ` of coefficient algebras;
* `exp (Ad g d) = g * exp d * g⁻¹` for `g` in `G(A)`;
* `exp d` determines `d`;
* every `A`-valued point which is locally unipotent on `G_A` is such an exponential.

The coordinates of `(exp d) ^ m` are polynomials in `m`, whose coefficients are the values of the
convolution powers of `d`, divided by factorials. So a function `f` on `G` is constant on the powers
of `exp d` if and only if all positive convolution powers of `d` vanish at `f`.

If `G` is unipotent over a field of characteristic zero, the condition on `d` always holds, and the
exponential is the bijection `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv`. Here `G` is
arbitrary, and the condition is on `d` alone.

## Main declarations

* `TauCeti.Bialgebra.expValuePoint`: the exponential of a coefficient-valued tangent vector.
* `TauCeti.Bialgebra.expValuePoint_add_of_lie_eq_zero` and
  `TauCeti.Bialgebra.expValuePoint_add_smul`: the additive law for commuting tangent vectors, and on
  a line.
* `TauCeti.Bialgebra.expValuePoint_nsmul`: `exp (n • d) = (exp d) ^ n`.
* `TauCeti.Bialgebra.expValuePoint_neg`: `exp (-d) = (exp d)⁻¹`.
* `BialgHom.mapDomain_expValuePoint` and `AlgHom.mapValue_expValuePoint`: naturality.
* `TauCeti.Bialgebra.expValuePoint_adDerivation`: equivariance for the adjoint action.
* `TauCeti.Bialgebra.expValuePoint_inj`: the exponential is injective.
* `TauCeti.HopfAlgebra.exists_expValuePoint_eq`: locally unipotent points are exponentials.
* `TauCeti.Bialgebra.expValuePoint_smul_apply`: the coordinates of `exp (a • d)` are polynomials in
  the scalar `a`.
* `TauCeti.Bialgebra.pow_expValuePoint_apply`: the coordinates of `(exp d) ^ m` are polynomials
  in `m`.
* `TauCeti.Bialgebra.forall_pow_expValuePoint_apply_eq_iff`: the functions which are constant on
  the powers of `exp d`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
-/

public section

open TensorProduct WithConv

namespace TauCeti.Bialgebra

section Bialgebra

variable {R H A : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H] [CommRing A]
  [Algebra R A] [Algebra ℚ (A ⊗[R] H)]

/-- **The exponential of an `A`-valued tangent vector** `d` of `Spec H`, as an `A`-valued point: the
point that corresponds to the exponential of the extension of `d` to a tangent vector of the base
change `A ⊗[R] H`. The left-invariant vector field of this extension is assumed to be locally
nilpotent. -/
noncomputable def expValuePoint (d : Derivation R H (CounitAlgebra R H A))
    (hd : ∀ x : A ⊗[R] H, ∃ n,
      (leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0) :
    WithConv (H →ₐ[R] A) :=
  AlgHom.baseChangePointsMulEquiv.symm (toConv (expPoint (tangentBaseChangeLieEquiv d) hd))

variable {d : Derivation R H (CounitAlgebra R H A)}
  (hd : ∀ x : A ⊗[R] H, ∃ n, (leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)

/-- The point of the base change attached to the exponential of an `A`-valued tangent vector is the
exponential of its extension. -/
@[simp]
theorem baseChangePointsMulEquiv_expValuePoint :
    AlgHom.baseChangePointsMulEquiv (expValuePoint d hd) =
      toConv (expPoint (tangentBaseChangeLieEquiv d) hd) := by
  rw [expValuePoint, MulEquiv.apply_symm_apply]

/-- The value of the exponential at `h` is the value at `1 ⊗ h` of the exponential over `A`. -/
theorem expValuePoint_apply (h : H) :
    expValuePoint d hd h = expPoint (tangentBaseChangeLieEquiv d) hd (1 ⊗ₜ[R] h) := by
  rw [← AlgHom.baseChangePointsMulEquiv_symm_apply (toConv _) h, expValuePoint]

/-- **The exponential of a sum of commuting tangent vectors** is the product of the exponentials:
`exp (d + e) = exp d * exp e` if `⁅d, e⁆ = 0`. -/
theorem expValuePoint_add_of_lie_eq_zero {e : Derivation R H (CounitAlgebra R H A)} (he)
    (hde : ⁅d, e⁆ = 0) (h) :
    expValuePoint (d + e) h = expValuePoint d hd * expValuePoint e he := by
  have hc : ⁅tangentBaseChangeLieEquiv (R := R) (K := A) (H := H) d,
      tangentBaseChangeLieEquiv (R := R) (K := A) (H := H) e⁆ = 0 := by
    rw [← LieEquiv.map_lie, hde, map_zero]
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  simp only [map_mul, baseChangePointsMulEquiv_expValuePoint, map_add]
  exact toConv_expPoint_add_of_commute _ _ (commute_leftInvariantDerivation_iff.mpr hc)

/-- **The additive law on a line**: `exp ((a + b) d) = exp (a d) * exp (b d)`. -/
theorem expValuePoint_add_smul (d : Derivation R H (CounitAlgebra R H A)) (a b : A) (hab) (ha)
    (hb) :
    expValuePoint ((a + b) • d) hab = expValuePoint (a • d) ha * expValuePoint (b • d) hb := by
  simp only [add_smul]
  exact expValuePoint_add_of_lie_eq_zero ha hb (by simp) _

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem expValuePoint_zero (h0) :
    expValuePoint (0 : Derivation R H (CounitAlgebra R H A)) h0 = 1 := by
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePoint, map_one]
  simp only [map_zero, expPoint_zero, toConv_counitAlgHom]

/-- **The exponential of a natural multiple** of a tangent vector is a power of the exponential:
`exp (n • d) = (exp d) ^ n`. -/
theorem expValuePoint_nsmul (n : ℕ) (hn) :
    expValuePoint (n • d) hn = expValuePoint d hd ^ n := by
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePoint, map_pow, baseChangePointsMulEquiv_expValuePoint]
  simp only [map_nsmul]
  exact toConv_expPoint_nsmul _ hd n _

/-- **The exponential is injective** on the tangent vectors with locally nilpotent vector field. -/
@[simp]
theorem expValuePoint_inj {e : Derivation R H (CounitAlgebra R H A)} (he) :
    expValuePoint d hd = expValuePoint e he ↔ d = e := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' := congrArg (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)) h
  rw [baseChangePointsMulEquiv_expValuePoint, baseChangePointsMulEquiv_expValuePoint] at h'
  exact tangentBaseChangeLieEquiv.injective
    (Derivation.eq_of_expPoint_eq _ _ hd he (toConv_injective h'))

/-- **The exponential is natural in the coefficient algebra**: `φ (exp d) = exp (φ ∘ d)`. -/
theorem _root_.AlgHom.mapValue_expValuePoint {B : Type*} [CommRing B] [Algebra R B]
    [Algebra ℚ (B ⊗[R] H)] (φ : A →ₐ[R] B) (hφ) :
    AlgHom.mapValue φ (expValuePoint d hd) = expValuePoint (Derivation.mapValue φ d) hφ := by
  apply WithConv.ext
  ext h
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, expValuePoint_apply,
    expValuePoint_apply, ← φ.expPoint_tangentBaseChangeLieEquiv_mapValue_map d hd]
  simp

/-- **The exponential is natural in the group**: a homomorphism `f` sends `exp d` to the
exponential of the image of `d` under the differential of `f`. -/
theorem _root_.BialgHom.mapDomain_expValuePoint {K : Type*} [CommRing K] [_root_.Bialgebra R K]
    [Algebra ℚ (A ⊗[R] K)] (f : K →ₐc[R] H) (hf) :
    BialgHom.mapDomain f (expValuePoint d hd) = expValuePoint (derivationComp f d) hf := by
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := K) (R := A)).injective
  rw [f.baseChangePointsMulEquiv_mapDomain, baseChangePointsMulEquiv_expValuePoint,
    baseChangePointsMulEquiv_expValuePoint]
  simp only [f.tangentBaseChangeLieEquiv_derivationComp]
  exact (Bialgebra.TensorProduct.map (BialgHom.id A A) f).mapDomain_toConv_expPoint _ hd _

/-- **The Taylor coefficients of the exponential are convolution powers.** The `n`-th coefficient of
the coordinate `h` of the curve `t ↦ exp (t d)` is the value at `h` of the `n`-th convolution power
of `d`, divided by `n!`. -/
theorem factorial_smul_coeff_expPointPolynomial_one_tmul (n : ℕ) (h : H) :
    n.factorial • (expPointPolynomial (tangentBaseChangeLieEquiv d) hd (1 ⊗ₜ[R] h)).coeff n =
      (toConv ((CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ d.toLinearMap) ^ n).ofConv h := by
  have hcounit := LinearMap.congr_fun (congrArg ofConv
    (toConv_counit_comp_pow_leftInvariantDerivation (tangentBaseChangeLieEquiv d) n)) (1 ⊗ₜ[R] h)
  simp only [LinearMap.comp_apply, FunLike.coe_pow_eq_iterate, Derivation.coeFn_coe] at hcounit
  rw [coeff_expPointPolynomial, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, hcounit]
  clear hcounit
  -- Convolution powers over `A ⊗[R] H` restrict to convolution powers over `H`.
  induction n generalizing h with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine LinearMap.map_convMul_apply_one_tmul (RingHom.id A) _ _ _ _ ih (fun c ↦ ?_) h
    -- Keep the comparison maps, so that `algEquivSelf` cancels its inverse.
    simp [-CounitAlgebra.algEquivSelf_apply, -CounitAlgebra.algEquivSelf_symm_apply]

omit [Algebra ℚ (A ⊗[R] H)] in
private theorem tangentBaseChangeLieEquiv_smul (a : A) (d : Derivation R H (CounitAlgebra R H A)) :
    tangentBaseChangeLieEquiv (R := R) (K := A) (H := H) (a • d) =
      a • tangentBaseChangeLieEquiv d :=
  _root_.map_smul _ a d

/-- **The exponential on a line is polynomial**: the value of `exp (a • d)` at `h` is a polynomial
in `a`. -/
theorem expValuePoint_smul_apply (a : A) (h : H) :
    (expValuePoint (a • d) (by
        simpa only [tangentBaseChangeLieEquiv_smul] using
          exists_iterate_leftInvariantDerivation_smul_eq_zero hd a)).ofConv h =
      (expPointPolynomial (tangentBaseChangeLieEquiv d) hd (1 ⊗ₜ[R] h)).eval a := by
  rw [← Polynomial.coe_aeval_eq_eval, ← expPointAt_apply, expPointAt_eq_toConv_expPoint]
  refine (expValuePoint_apply _ h).trans ?_
  simp only [tangentBaseChangeLieEquiv_smul]

/-- **The coordinates of the powers of an exponential are polynomials in the exponent.** -/
theorem pow_expValuePoint_apply (m : ℕ) (h : H) :
    (expValuePoint d hd ^ m).ofConv h =
      (expPointPolynomial (tangentBaseChangeLieEquiv d) hd (1 ⊗ₜ[R] h)).eval (m : A) := by
  have hm : ∀ x : A ⊗[R] H, ∃ n,
      (leftInvariantDerivation (tangentBaseChangeLieEquiv (m • d)))^[n] x = 0 := by
    simpa only [map_nsmul] using exists_iterate_leftInvariantDerivation_nsmul_eq_zero hd m
  rw [← expValuePoint_nsmul hd m hm]
  simp only [← Nat.cast_smul_eq_nsmul A m d]
  exact expValuePoint_smul_apply hd _ h

/-- **The functions which are constant on the powers of an exponential.** A function `f` on the
group takes the value `f 1` at all powers `(exp d) ^ m` if and only if all positive convolution
powers of the tangent vector `d` vanish at `f`. The algebra `A` can have zero divisors. -/
theorem forall_pow_expValuePoint_apply_eq_iff (f : H) :
    (∀ m : ℕ, (expValuePoint d hd ^ m).ofConv f = algebraMap R A (Coalgebra.counit f)) ↔
      ∀ n, 0 < n →
        (toConv ((CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ d.toLinearMap) ^ n).ofConv f =
          0 := by
  have := hasUniqueDiv_of_algebra_rat A (A ⊗[R] H) A
  simp only [pow_expValuePoint_apply, ← factorial_smul_coeff_expPointPolynomial_one_tmul hd]
  set q := expPointPolynomial (tangentBaseChangeLieEquiv d) hd (1 ⊗ₜ[R] f)
  have h0 : q.coeff 0 = algebraMap R A (Coalgebra.counit f) := by
    simpa only [Nat.factorial_zero, one_smul, pow_zero, LinearMap.convOne_apply] using
      factorial_smul_coeff_expPointPolynomial_one_tmul hd 0 f
  refine ⟨fun h n hn ↦ ?_, fun h m ↦ ?_⟩
  · have hq : q - Polynomial.C (algebraMap R A (Coalgebra.counit f)) = 0 :=
      Polynomial.eq_zero_of_eval_natCast_eq_zero _ fun m _ ↦ by simp [h m]
    rw [sub_eq_zero.mp hq, Polynomial.coeff_C_of_ne_zero hn.ne', smul_zero]
  · have hq : q = Polynomial.C (q.coeff 0) := by
      ext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Polynomial.coeff_C_of_ne_zero hn.ne']
        exact HasUniqueDiv.nsmul_right_injective n.factorial_ne_zero (by simpa using h n hn)
    rw [hq, Polynomial.eval_C, h0]

end Bialgebra

section HopfAlgebra

variable {R H A : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing A]
  [Algebra R A] [Algebra ℚ (A ⊗[R] H)]

/-- **The exponential of the opposite tangent vector** is the inverse point:
`exp (-d) = (exp d)⁻¹`. -/
@[simp]
theorem expValuePoint_neg {d : Derivation R H (CounitAlgebra R H A)}
    (hn : ∀ x : A ⊗[R] H, ∃ n,
      (leftInvariantDerivation (tangentBaseChangeLieEquiv (-d)))^[n] x = 0) :
    expValuePoint (-d) hn = (expValuePoint d (by
      simpa only [map_neg, neg_neg] using
        exists_iterate_leftInvariantDerivation_neg_eq_zero hn))⁻¹ := by
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePoint, map_inv, baseChangePointsMulEquiv_expValuePoint]
  simp only [map_neg]
  exact toConv_expPoint_neg _ _ _

/-- **The exponential is equivariant for the adjoint action**: `exp (Ad g d) = g * exp d * g⁻¹`
for each `A`-valued point `g`. -/
theorem expValuePoint_adDerivation {d : Derivation R H (CounitAlgebra R H A)}
    (hd : ∀ x : A ⊗[R] H, ∃ n, (leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0)
    (g : WithConv (H →ₐ[R] A)) (hg) :
    expValuePoint (Derivation.adDerivation A ((CounitAlgebra.pointsMulEquiv R H A).symm g) d) hg =
      g * expValuePoint d hd * g⁻¹ := by
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePoint, map_mul, map_mul, map_inv,
    baseChangePointsMulEquiv_expValuePoint]
  simp only [tangentBaseChangeLieEquiv_adDerivation]
  exact WithConv.toConv_expPoint_pointConjugation _ _ hd _

/-- **Locally unipotent points are exponentials.** Let `g` be an `A`-valued point of the group whose
right translation on the base change `A ⊗[R] H` is locally unipotent. Then `g` is the exponential of
an `A`-valued tangent vector with locally nilpotent vector field. -/
theorem _root_.TauCeti.HopfAlgebra.exists_expValuePoint_eq (g : WithConv (H →ₐ[R] A))
    (hg : ∀ x : A ⊗[R] H, ∃ n : ℕ, (((HopfAlgebra.rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := A) g)).toLinearMap - 1) ^ n) x = 0) :
    ∃ (d : Derivation R H (CounitAlgebra R H A)) (hd : _), expValuePoint d hd = g := by
  obtain ⟨⟨e, he⟩, h⟩ := HopfAlgebra.expPointEquiv.surjective ⟨_, hg⟩
  obtain ⟨d, rfl⟩ := tangentBaseChangeLieEquiv.surjective e
  refine ⟨d, he, ?_⟩
  apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePoint]
  exact (HopfAlgebra.coe_expPointEquiv_apply _).symm.trans (congrArg Subtype.val h)

end HopfAlgebra

end TauCeti.Bialgebra
