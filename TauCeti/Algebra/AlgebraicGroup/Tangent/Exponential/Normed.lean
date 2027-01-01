/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# The convergent exponential of a tangent vector

Let `H` be a commutative bialgebra over `𝕜 = ℝ` or `ℂ`, and let `d` be a tangent vector at the
identity of the affine monoid `G = Spec H`, with left-invariant derivation `D` of `H`. For an
element `b` of a complete normed `𝕜`-algebra `B`, the **exponential** of `d` at `b` is
the point

```text
exp(b d) : H → B,   h ↦ ∑ₙ ε(Dⁿ h) / n! * bⁿ
```

of `G` with values in `B`. No finiteness or smoothness of `H` is needed. The definition, the series,
the scaling of `d` and the velocity at `0` do not need `B` to be commutative. The value at `0`, the
group laws, naturality and the comparison with `expPointAt` are stated for commutative `B`, for
which the points form a monoid.

The coefficients `ε(Dⁿ h) / n!` are those of the formal integral curve `Derivation.formalCurve` of
`D` at the identity, which is an algebra homomorphism `H → 𝕜⟦X⟧`, and the exponential is its value
`PowerSeries.evalAt` at `b`. The series converges because every function `h` lies in a
finite-dimensional subcomodule of `H`. This is stable under `D`, so `ε(Dⁿ h)` grows at most
geometrically with `n`.

If `D` is locally nilpotent, then the series is a finite sum, and the exponential is the algebraic
`TauCeti.Bialgebra.expPointAt`, which exists over any base ring containing `ℚ`.

## Main definitions

* `TauCeti.Bialgebra.normedExp`: the exponential of a tangent vector.
* `TauCeti.Bialgebra.normedExpHom`: the exponential as a one-parameter homomorphism.

## Main results

* `TauCeti.Bialgebra.hasSum_normedExp_apply`: the values of the exponential as sums of series.
* `TauCeti.Bialgebra.normedExp_add`: the one-parameter law `exp((a + b) d) = exp(a d) * exp(b d)`.
* `TauCeti.Bialgebra.normedExp_neg`: for an affine group, `exp(-b d)` is the inverse of `exp(b d)`.
* `TauCeti.Bialgebra.mapValue_normedExp`, `BialgHom.mapDomain_normedExp`: naturality in the value
  algebra and in the group.
* `TauCeti.Bialgebra.normedExp_eq_expPointAt`: agreement with the algebraic exponential.
* `TauCeti.Bialgebra.hasDerivAt_normedExp_smul_apply`: the curve `t ↦ exp(t b d)` has velocity `b d`
  at `t = 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* T. A. Springer, *Linear Algebraic Groups*, second edition, §4.4.
-/

public section

open WithConv Finset

open scoped Nat

namespace TauCeti.Bialgebra

/-- The values at the identity of the iterates of a left-invariant derivation on a fixed function
grow at most geometrically. The base field can be any normed field. -/
theorem exists_forall_norm_counit_iterate_leftInvariantDerivation_le {𝕜 H : Type*} [NormedField 𝕜]
    [CommRing H] [Bialgebra 𝕜 H] (d : Derivation 𝕜 H (CounitAlgebra 𝕜 H 𝕜)) (h : H) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧
      ∀ n : ℕ, ‖Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)‖ ≤ C * r ^ n := by
  obtain ⟨N, hN, hh⟩ := Subcomodule.exists_finite_subcomodule_mem (R := 𝕜) (C := H) h
  have : Module.Finite 𝕜 N := hN
  obtain ⟨C, r, hC, hr, hle⟩ := Module.End.exists_forall_norm_dual_pow_apply_le
    (Comodule.differential (R := 𝕜) (H := H) (M := N) d)
    (Coalgebra.counit (R := 𝕜) (A := H) ∘ₗ N.toSubmodule.subtype) ⟨h, hh⟩
  refine ⟨C, r, hC, hr, fun n ↦ ?_⟩
  have hn := (semiconj_subtypeVal_differential_leftInvariantDerivation N d).iterate_right n ⟨h, hh⟩
  rw [← FunLike.coe_pow_eq_iterate] at hn
  rw [← hn]
  exact hle n

variable {𝕜 H : Type*} [RCLike 𝕜] [CommRing H] [Bialgebra 𝕜 H]
  (d : Derivation 𝕜 H (CounitAlgebra 𝕜 H 𝕜))

/-- The coefficients of the exponential series are those of the formal integral curve of the
left-invariant derivation at the identity. -/
private theorem coeff_formalCurve_leftInvariantDerivation (n : ℕ) (h : H) :
    PowerSeries.coeff n ((leftInvariantDerivation d).formalCurve
      (_root_.Bialgebra.counitAlgHom 𝕜 H) h) =
        (n ! : 𝕜)⁻¹ * Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h) := by
  rw [Derivation.coeff_formalCurve, _root_.Bialgebra.counitAlgHom_apply]

section Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]

/-- The exponential series of a tangent vector converges absolutely on every function. -/
theorem summable_norm_normedExp (b : B) (h : H) :
    Summable fun n : ℕ ↦ ‖((n ! : 𝕜)⁻¹ *
      Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)) • b ^ n‖ := by
  obtain ⟨C, r, hC, hr, hle⟩ := exists_forall_norm_counit_iterate_leftInvariantDerivation_le d h
  refine .of_norm_bounded_eventually_nat
    ((Real.summable_pow_div_factorial (r * ‖b‖)).mul_left C) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [norm_norm, norm_smul, norm_mul, norm_inv, RCLike.norm_natCast]
  calc (n ! : ℝ)⁻¹ * ‖Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)‖ * ‖b ^ n‖
      ≤ (n ! : ℝ)⁻¹ * (C * r ^ n) * ‖b‖ ^ n := by
        gcongr
        exacts [hle n, norm_pow_le' b hn]
    _ = C * ((r * ‖b‖) ^ n / n !) := by rw [mul_pow]; ring

/-- The evaluation of the formal integral curve at `b` converges absolutely. -/
private theorem summable_norm_coeff_formalCurve_smul_pow (b : B) (h : H) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n ((leftInvariantDerivation d).formalCurve
      (_root_.Bialgebra.counitAlgHom 𝕜 H) h) • b ^ n‖ := by
  simpa only [coeff_formalCurve_leftInvariantDerivation] using summable_norm_normedExp d b h

variable [CompleteSpace B]

/-- **The convergent exponential of a tangent vector** `d` at an element `b` of a complete normed
algebra `B`: the `B`-valued point `h ↦ ∑ₙ ε(Dⁿ h) / n! * bⁿ`, where `D` is the
left-invariant derivation with value `d` at the identity. -/
noncomputable def normedExp (b : B) : WithConv (H →ₐ[𝕜] B) :=
  toConv <| AlgHom.ofLinearMap
    { toFun h := ((leftInvariantDerivation d).formalCurve
        (_root_.Bialgebra.counitAlgHom 𝕜 H) h).evalAt b
      map_add' x y := by
        rw [map_add, PowerSeries.evalAt_add_of_summable_norm
          (summable_norm_coeff_formalCurve_smul_pow d b x)
          (summable_norm_coeff_formalCurve_smul_pow d b y)]
      map_smul' c x := by
        rw [map_smul, RingHom.id_apply, PowerSeries.evalAt_smul_of_summable
          (summable_norm_coeff_formalCurve_smul_pow d b x).of_norm] }
    (by rw [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.evalAt_one])
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, PowerSeries.evalAt_mul_of_summable_norm
        (summable_norm_coeff_formalCurve_smul_pow d b x)
        (summable_norm_coeff_formalCurve_smul_pow d b y)]

/-- The exponential is the value at `b` of the formal integral curve. -/
private theorem normedExp_apply_eq_evalAt (b : B) (h : H) :
    (normedExp d b).ofConv h = ((leftInvariantDerivation d).formalCurve
      (_root_.Bialgebra.counitAlgHom 𝕜 H) h).evalAt b :=
  rfl

/-- The value of the exponential at a function is the sum of its exponential series. -/
theorem hasSum_normedExp_apply (b : B) (h : H) :
    HasSum (fun n : ℕ ↦ ((n ! : 𝕜)⁻¹ *
      Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)) • b ^ n)
      ((normedExp d b).ofConv h) := by
  simpa only [normedExp_apply_eq_evalAt, coeff_formalCurve_leftInvariantDerivation] using
    PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_coeff_formalCurve_smul_pow d b h)

/-- The value of the exponential at a function, as an infinite sum. -/
theorem normedExp_apply (b : B) (h : H) :
    (normedExp d b).ofConv h = ∑' n : ℕ, ((n ! : 𝕜)⁻¹ *
      Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)) • b ^ n :=
  (hasSum_normedExp_apply d b h).tsum_eq.symm

/-- Scaling the tangent vector scales the parameter of the exponential. -/
theorem normedExp_smul (c : 𝕜) (b : B) : normedExp (c • d) b = normedExp d (c • b) := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  refine (hasSum_normedExp_apply _ b h).unique ?_
  convert hasSum_normedExp_apply d (c • b) h using 2 with n
  rw [leftInvariantDerivation_smul, Derivation.iterate_smul_apply, smul_pow, map_smul,
    smul_eq_mul, smul_smul]
  ring_nf

/-- **The velocity of the exponential curve** `t ↦ exp(t b d)` at `t = 0` is `b d`. -/
theorem hasDerivAt_normedExp_smul_apply (b : B) (h : H) :
    HasDerivAt (fun t : 𝕜 ↦ (normedExp d (t • b)).ofConv h)
      (CounitAlgebra.algEquivSelf 𝕜 H 𝕜 (d h) • b) 0 := by
  let p : FormalMultilinearSeries 𝕜 𝕜 B := fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n)
    (((n ! : 𝕜)⁻¹ * Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)) • b ^ n)
  have hcoeff (n : ℕ) : p.coeff n =
      ((n ! : 𝕜)⁻¹ * Coalgebra.counit (R := 𝕜) ((leftInvariantDerivation d)^[n] h)) • b ^ n := by
    simp only [p, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
      Pi.one_apply, prod_const_one, one_smul]
  have hp : HasFPowerSeriesAt (fun t : 𝕜 ↦ (normedExp d (t • b)).ofConv h) p 0 := by
    refine hasFPowerSeriesAt_iff.2 (.of_forall fun t ↦ ?_)
    convert hasSum_normedExp_apply d (t • b) h using 2 with n
    · rw [hcoeff, smul_pow, smul_comm]
    · rw [zero_add]
  convert hp.hasDerivAt using 1
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, prod_const_one, one_smul, hcoeff,
    Function.iterate_one, counit_leftInvariantDerivation, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, pow_one]

end Ring

variable {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]

/-- The exponential at `0` is the identity. -/
@[simp]
theorem normedExp_zero : normedExp d (0 : B) = 1 := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  rw [normedExp_apply_eq_evalAt, PowerSeries.evalAt_at_zero, Derivation.constantCoeff_formalCurve,
    _root_.Bialgebra.counitAlgHom_apply, AlgHom.convOne_apply]

/-- The exponential of the zero tangent vector is the identity. -/
@[simp]
theorem normedExp_zero_left (b : B) :
    normedExp (0 : Derivation 𝕜 H (CounitAlgebra 𝕜 H 𝕜)) b = 1 := by
  have h := normedExp_smul (0 : Derivation 𝕜 H (CounitAlgebra 𝕜 H 𝕜)) (0 : 𝕜) b
  rwa [smul_zero, zero_smul, normedExp_zero] at h

/-- **The one-parameter law.** The exponential turns addition of parameters into the
multiplication of points. -/
theorem normedExp_add (a b : B) : normedExp d (a + b) = normedExp d a * normedExp d b := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  let 𝓡 := Coalgebra.Repr.arbitrary 𝕜 h
  have hmul : (normedExp d a * normedExp d b).ofConv h =
      ∑ k ∈ 𝓡.index, (normedExp d a).ofConv (𝓡.left k) * (normedExp d b).ofConv (𝓡.right k) :=
    𝓡.convMul_apply _ _
  simp only [hmul, normedExp_apply, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_normedExp d a _) (summable_norm_normedExp d b _)]
  rw [← Summable.tsum_finsetSum fun k _ ↦
    Summable.of_norm (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (summable_norm_normedExp d a _) (summable_norm_normedExp d b _))]
  refine tsum_congr fun n ↦ ?_
  rw [sum_comm, (Commute.all a b).add_pow', smul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rw [← hij, counit_iterate_add_leftInvariantDerivation d h 𝓡, mul_sum, sum_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_smul_comm, mul_mul_mul_comm, ← Nat.inv_factorial_mul_choose _ _ _ rfl,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  ring_nf

/-- The exponential of a tangent vector as a one-parameter homomorphism on the value algebra. -/
noncomputable def normedExpHom (B : Type*) [NormedCommRing B] [NormedAlgebra 𝕜 B]
    [CompleteSpace B] : Multiplicative B →* WithConv (H →ₐ[𝕜] B) where
  toFun b := normedExp d b.toAdd
  map_one' := normedExp_zero d
  map_mul' a b := normedExp_add d a.toAdd b.toAdd

/-- The one-parameter homomorphism evaluates the exponential. -/
@[simp]
theorem normedExpHom_apply (b : Multiplicative B) : normedExpHom d B b = normedExp d b.toAdd :=
  (rfl)

/-- For an affine group, the exponential sends the negative of a parameter to the inverse point. -/
theorem normedExp_neg {H : Type*} [CommRing H] [HopfAlgebra 𝕜 H]
    (d : Derivation 𝕜 H (CounitAlgebra 𝕜 H 𝕜)) (b : B) :
    normedExp d (-b) = (normedExp d b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← normedExp_add, neg_add_cancel, normedExp_zero]

/-- The exponential is natural in the value algebra. -/
theorem mapValue_normedExp {C : Type*} [NormedCommRing C] [NormedAlgebra 𝕜 C] [CompleteSpace C]
    (f : B →ₐ[𝕜] C) (hf : Continuous f) (b : B) :
    AlgHom.mapValue f (normedExp d b) = normedExp d (f b) := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  refine HasSum.unique ?_ (hasSum_normedExp_apply d (f b) h)
  simpa [Function.comp_def, AlgHom.mapValue_apply] using (hasSum_normedExp_apply d b h).map f hf

/-- The exponential is natural in the group: a homomorphism sends the exponential of `d` to the
exponential of the image of `d` under the differential. -/
theorem _root_.BialgHom.mapDomain_normedExp {K : Type*} [CommRing K] [Bialgebra 𝕜 K]
    (f : K →ₐc[𝕜] H) (b : B) :
    BialgHom.mapDomain f (normedExp d b) = normedExp (derivationComp f d) b := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  have hf := hasSum_normedExp_apply d b (f h)
  simp only [← BialgHom.map_iterate_leftInvariantDerivation,
    CoalgHomClass.counit_comp_apply] at hf
  exact (BialgHom.mapDomain_apply_apply f _ h).trans (hf.unique (hasSum_normedExp_apply _ b h))

/-- If the left-invariant derivation of the tangent vector is locally nilpotent, then the
exponential series is a finite sum, and the exponential is the algebraic one. -/
theorem normedExp_eq_expPointAt [Algebra ℚ H]
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (b : B) :
    normedExp d b = expPointAt d hd b := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  have hcurve : (leftInvariantDerivation d).formalCurve (_root_.Bialgebra.counitAlgHom 𝕜 H) h =
      expPointPolynomial d hd h := by
    ext n
    rw [coeff_formalCurve_leftInvariantDerivation, Polynomial.coeff_coe, coeff_expPointPolynomial,
      map_rat_smul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  rw [normedExp_apply_eq_evalAt, hcurve, PowerSeries.evalAt_coe]
  exact (expPointAt_apply d hd b h).symm

end TauCeti.Bialgebra
