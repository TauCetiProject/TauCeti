/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.StarAlgebra.GNS.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.StarAlgebra.GNS.AutomaticContinuity
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments

/-!
# An unbounded Gaussian positive functional on polynomials

Positive functionals on a unital Banach star algebra with isometric involution are automatically
continuous, and their GNS representations act by bounded operators
(`TauCeti.StarPositiveFunctional.norm_apply_le_mul_norm`,
`TauCeti.StarPositiveFunctional.exists_gns`). This file shows that completeness cannot be dropped.

The algebra `Poly` is a copy of `ℂ[X]` with coefficientwise conjugation as involution and the
supremum norm on `[-1, 1]`, obtained by restricting polynomials to continuous functions on
`[-1, 1]` (`toContinuousMap`, which is injective). It is a commutative unital normed star algebra
satisfying the C⋆-identity, so in particular its involution is isometric, but it is not complete.
On it, the Gaussian functional `gaussianFunctional p = ∫ p(t) exp (-t ^ 2) dt` is positive,
since `star p * p` restricts to `|p|²` on the real line.

## Main results

* `gaussianFunctional_X_pow_two_mul`: the even moments `φ (X ^ (2 * n)) = Γ(n + 1 / 2)`, while
  `norm_X_pow` says `‖X ^ n‖ = 1`.
* `not_continuous_gaussianFunctional`: the Gaussian functional is not continuous. Hence
  `not_completeSpace`: `Poly` is not complete, since it satisfies every other hypothesis of the
  automatic continuity theorem `TauCeti.StarPositiveFunctional.continuous`.
* `norm_classMap_X_pow_succ_sq`: in the GNS pre-Hilbert space, the successive ratios
  `‖[X ^ (n + 1)]‖² / ‖[X ^ n]‖²` equal `n + 1 / 2`; the first values are
  `‖[1]‖² = √π` and `‖[X]‖² = √π / 2`.
* `eventually_mul_pow_lt_norm_classMap_X_pow_sq`: the GNS norms `‖[X ^ n]‖²` eventually exceed
  every geometric sequence.
* `not_continuous_leftMul_X`: multiplication by the coordinate is an unbounded operator on the
  GNS space.
* `exists_inner_ne_gaussianFunctional`: the Gaussian functional is not the vector functional
  `p ↦ ⟪ξ, π p ξ⟫` of any multiplicative map `π` into the bounded operators on an inner product
  space. So algebraic positivity on a normed star algebra does not give a representation by
  bounded operators.

## References

* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Polynomial ComplexOrder InnerProductSpace Nat Topology

namespace TauCeti.GaussianExample

/-- A copy of `ℂ[X]`, to carry the supremum norm on `[-1, 1]` and coefficientwise conjugation. -/
def Poly : Type := ℂ[X]
deriving CommRing, Algebra ℂ, Nontrivial, IsDomain

/-- The identification of `Poly` with `ℂ[X]`, as complex algebras. -/
def polynomialEquiv : Poly ≃ₐ[ℂ] ℂ[X] := AlgEquiv.refl

/-- The coordinate of `Poly`. -/
def X : Poly := polynomialEquiv.symm Polynomial.X

/-- The coordinate of `Poly` corresponds to the variable of `ℂ[X]`. -/
@[simp]
theorem polynomialEquiv_X : polynomialEquiv X = Polynomial.X :=
  polynomialEquiv.apply_symm_apply _

/-- Restriction of a polynomial to a continuous complex-valued function on `[-1, 1]`. -/
def toContinuousMap : Poly →ₐ[ℂ] C(Set.Icc (-1 : ℝ) 1, ℂ) :=
  (Polynomial.aeval (⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩ : C(Set.Icc (-1 : ℝ) 1, ℂ))).comp
    polynomialEquiv.toAlgHom

/-- The restriction of a polynomial evaluates it at real points of `[-1, 1]`. -/
@[simp]
theorem toContinuousMap_apply (p : Poly) (t : Set.Icc (-1 : ℝ) 1) :
    toContinuousMap p t = (polynomialEquiv p).eval ((t : ℝ) : ℂ) := by
  simp [toContinuousMap, Polynomial.aeval_continuousMap_apply]

/-- A polynomial is determined by its values on `[-1, 1]`. -/
theorem toContinuousMap_injective : Function.Injective toContinuousMap := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => polynomialEquiv.injective ?_
  rw [map_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot _ <|
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
      Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  simpa using DFunLike.congr_fun hp ⟨t, ht⟩

instance : NormedCommRing Poly :=
  NormedCommRing.induced Poly C(Set.Icc (-1 : ℝ) 1, ℂ) toContinuousMap toContinuousMap_injective

instance : NormedAlgebra ℂ Poly :=
  NormedAlgebra.induced ℂ Poly C(Set.Icc (-1 : ℝ) 1, ℂ) toContinuousMap

/-- The norm of `Poly` is the supremum norm of the restriction to `[-1, 1]`. -/
@[simp]
theorem norm_toContinuousMap (p : Poly) : ‖toContinuousMap p‖ = ‖p‖ :=
  -- the norm of `Poly` is induced by `toContinuousMap`
  (rfl)

/-- A polynomial has norm at most `C ≥ 0` exactly when it is bounded by `C` on `[-1, 1]`. -/
theorem norm_le_iff {p : Poly} {C : ℝ} (hC : 0 ≤ C) :
    ‖p‖ ≤ C ↔ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖(polynomialEquiv p).eval (t : ℂ)‖ ≤ C := by
  rw [← norm_toContinuousMap, ContinuousMap.norm_le _ hC]
  simp

/-- The value of a polynomial at a point of `[-1, 1]` is bounded by its norm. -/
theorem norm_eval_le_norm (p : Poly) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(polynomialEquiv p).eval (t : ℂ)‖ ≤ ‖p‖ :=
  (norm_le_iff (norm_nonneg p)).1 le_rfl t ht

/-- Every power of the coordinate has norm one. -/
@[simp]
theorem norm_X_pow (n : ℕ) : ‖X ^ n‖ = 1 := by
  refine le_antisymm ((norm_le_iff zero_le_one).2 fun t ht => ?_) ?_
  · simpa using pow_le_one₀ (abs_nonneg t) (abs_le.2 ht)
  · simpa using norm_eval_le_norm (X ^ n) (Set.right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))

/-- The coordinate has norm one. -/
@[simp]
theorem norm_X : ‖X‖ = 1 := by
  simpa using norm_X_pow 1

/-- Coefficientwise complex conjugation. -/
instance : Star Poly where
  star p := polynomialEquiv.symm ((polynomialEquiv p).map (starRingEnd ℂ))

/-- The involution of `Poly` conjugates the coefficients. -/
@[simp]
theorem polynomialEquiv_star (p : Poly) :
    polynomialEquiv (star p) = (polynomialEquiv p).map (starRingEnd ℂ) :=
  polynomialEquiv.apply_symm_apply _

instance : StarRing Poly where
  star_involutive p := polynomialEquiv.injective <| by
    ext n
    simp [Polynomial.coeff_map]
  star_mul p q := polynomialEquiv.injective <| by simp [Polynomial.map_mul, mul_comm]
  star_add p q := polynomialEquiv.injective <| by simp [Polynomial.map_add]

instance : StarModule ℂ Poly where
  star_smul c p := polynomialEquiv.injective <| by simp [Polynomial.map_smul]

/-- The coordinate is self-adjoint. -/
@[simp]
theorem star_X : star X = X :=
  polynomialEquiv.injective <| by simp

/-- At real points, the conjugate polynomial takes the conjugate values. -/
theorem eval_polynomialEquiv_star (p : Poly) (t : ℝ) :
    (polynomialEquiv (star p)).eval (t : ℂ) =
      starRingEnd ℂ ((polynomialEquiv p).eval (t : ℂ)) := by
  rw [polynomialEquiv_star, Polynomial.eval_map, ← Complex.conj_ofReal t,
    Polynomial.eval₂_at_apply, Complex.conj_ofReal]

/-- Restriction to `[-1, 1]` commutes with the involutions. -/
@[simp]
theorem toContinuousMap_star (p : Poly) :
    toContinuousMap (star p) = star (toContinuousMap p) := by
  ext t
  simpa using eval_polynomialEquiv_star p t

/-- The supremum norm on `[-1, 1]` satisfies the C⋆-identity; in particular the involution of
`Poly` is isometric. -/
instance : CStarRing Poly where
  norm_mul_self_le p := by
    rw [← norm_toContinuousMap, ← norm_toContinuousMap, map_mul, toContinuousMap_star]
    exact CStarRing.norm_star_mul_self.ge

/-- The Gaussian functional `p ↦ ∫ p(t) exp (-t ^ 2) dt`, positive on every `star p * p`. -/
def gaussianFunctional : StarPositiveFunctional Poly where
  toFun p := ∫ t : ℝ, (polynomialEquiv p).eval (t : ℂ) * (Real.exp (-t ^ 2) : ℂ)
  map_add' p q := by
    simp only [map_add, Polynomial.eval_add, add_mul]
    refine integral_add ?_ ?_ <;>
      simpa using (polynomialEquiv _).integrable_eval_mul_exp_neg_mul_sq one_pos
  map_smul' c p := by
    simp only [map_smul, Polynomial.eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul c _
  square_nonneg p := by
    have h : ∀ t : ℝ, (polynomialEquiv (star p * p)).eval (t : ℂ) * (Real.exp (-t ^ 2) : ℂ) =
        ((‖(polynomialEquiv p).eval (t : ℂ)‖ ^ 2 * Real.exp (-t ^ 2) : ℝ) : ℂ) := fun t => by
      rw [map_mul, Polynomial.eval_mul, eval_polynomialEquiv_star, Complex.conj_mul']
      push_cast
      ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, h, integral_complex_ofReal]
    exact Complex.zero_le_real.2 (integral_nonneg fun t => by positivity)

/-- The Gaussian functional integrates a polynomial against `exp (-t ^ 2)` over the real line. -/
theorem gaussianFunctional_apply (p : Poly) :
    gaussianFunctional p =
      ∫ t : ℝ, (polynomialEquiv p).eval (t : ℂ) * (Real.exp (-t ^ 2) : ℂ) :=
  (rfl)

/-- The even moments of the Gaussian functional: `φ (X ^ (2 * n)) = Γ(n + 1 / 2)`. -/
theorem gaussianFunctional_X_pow_two_mul (n : ℕ) :
    gaussianFunctional (X ^ (2 * n)) = Real.Gamma (n + 1 / 2) := by
  have h : ∀ t : ℝ, (polynomialEquiv (X ^ (2 * n))).eval (t : ℂ) * (Real.exp (-t ^ 2) : ℂ) =
      ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) := fun t => by simp
  simp_rw [gaussianFunctional_apply, h, integral_complex_ofReal,
    integral_pow_two_mul_mul_exp_neg_mul_sq, Real.Gamma_nat_add_half_eq_factorial]
  norm_num [pow_mul]

/-- The GNS norms of the powers of the coordinate are the even Gaussian moments:
`‖[X ^ n]‖² = Γ(n + 1 / 2)`. -/
theorem norm_classMap_X_pow_sq (n : ℕ) :
    ‖gaussianFunctional.classMap (X ^ n)‖ ^ 2 = Real.Gamma (n + 1 / 2) := by
  rw [StarPositiveFunctional.norm_classMap_sq, star_pow, star_X, ← pow_add, ← two_mul,
    gaussianFunctional_X_pow_two_mul, Complex.ofReal_re]

/-- The GNS norm of the cyclic vector: `‖[1]‖² = √π`. -/
theorem norm_classMap_one_sq : ‖gaussianFunctional.classMap 1‖ ^ 2 = √Real.pi := by
  rw [← Real.Gamma_one_half_eq]
  simpa using norm_classMap_X_pow_sq 0

/-- The GNS norm of the coordinate: `‖[X]‖² = √π / 2`. -/
theorem norm_classMap_X_sq : ‖gaussianFunctional.classMap X‖ ^ 2 = √Real.pi / 2 := by
  have h := norm_classMap_X_pow_sq 1
  norm_num [Real.Gamma_three_halves] at h
  exact h

/-- Multiplying by the coordinate multiplies the squared GNS norms of its powers by `n + 1 / 2`:
`‖[X ^ (n + 1)]‖² = (n + 1 / 2) ‖[X ^ n]‖²`. -/
theorem norm_classMap_X_pow_succ_sq (n : ℕ) :
    ‖gaussianFunctional.classMap (X ^ (n + 1))‖ ^ 2 =
      (n + 1 / 2) * ‖gaussianFunctional.classMap (X ^ n)‖ ^ 2 := by
  rw [norm_classMap_X_pow_sq, norm_classMap_X_pow_sq, Nat.cast_succ, add_right_comm,
    Real.Gamma_add_one (by positivity)]

/-- The squared GNS norms of the powers of the coordinate eventually exceed every geometric
sequence `K * r ^ n`. -/
theorem eventually_mul_pow_lt_norm_classMap_X_pow_sq (K r : ℝ) :
    ∀ᶠ n in atTop, K * r ^ n < ‖gaussianFunctional.classMap (X ^ n)‖ ^ 2 := by
  -- The recursion gives the lower bound `√π n! / 2 ^ n`, which eventually beats `K r ^ n`.
  have hlow : ∀ n : ℕ,
      √Real.pi * (n ! / 2 ^ n) ≤ ‖gaussianFunctional.classMap (X ^ n)‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp [norm_classMap_one_sq]
    | succ n ih =>
      rw [norm_classMap_X_pow_succ_sq]
      calc √Real.pi * ((n + 1)! / 2 ^ (n + 1))
          = ((n + 1) / 2 : ℝ) * (√Real.pi * (n ! / 2 ^ n)) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            ring
        _ ≤ (n + 1 / 2) * ‖gaussianFunctional.classMap (X ^ n)‖ ^ 2 :=
            mul_le_mul (by linarith) ih (by positivity) (by positivity)
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * |r|)).const_mul (|K| + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (Real.sqrt_pos.2 Real.pi_pos))] with n hn
  calc K * r ^ n ≤ (|K| + 1) * |r| ^ n := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (|K| + 1) * ((2 * |r|) ^ n / n !) * (n ! / 2 ^ n) := by
        rw [mul_pow]
        field_simp
    _ < √Real.pi * (n ! / 2 ^ n) := mul_lt_mul_of_pos_right hn (by positivity)
    _ ≤ _ := hlow n

/-- The Gaussian functional is not continuous: `‖X ^ (2 * n)‖ = 1`, while its values
`Γ(n + 1 / 2)` at these polynomials are unbounded. -/
theorem not_continuous_gaussianFunctional : ¬ Continuous gaussianFunctional := by
  intro h
  obtain ⟨C, -, hC⟩ := SemilinearMapClass.bound_of_continuous gaussianFunctional.toLinearMap h
  obtain ⟨n, hn⟩ := (eventually_mul_pow_lt_norm_classMap_X_pow_sq C 1).exists
  have hle := hC (X ^ (2 * n))
  rw [one_pow, mul_one, norm_classMap_X_pow_sq] at hn
  rw [StarPositiveFunctional.toLinearMap_apply, gaussianFunctional_X_pow_two_mul, norm_X_pow,
    mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  linarith [le_abs_self (Real.Gamma (n + 1 / 2))]

/-- `Poly` is not complete. Every hypothesis of the automatic continuity theorem
`TauCeti.StarPositiveFunctional.continuous` other than completeness holds for `Poly`, while the
Gaussian functional is positive but not continuous. -/
theorem not_completeSpace : ¬ CompleteSpace Poly := fun _ =>
  not_continuous_gaussianFunctional gaussianFunctional.continuous

/-- Multiplication by the coordinate is unbounded on the GNS space of the Gaussian
functional. -/
theorem not_continuous_leftMul_X : ¬ Continuous (gaussianFunctional.leftMul X) := by
  intro h
  obtain ⟨C, hC0, hC⟩ := SemilinearMapClass.bound_of_continuous (gaussianFunctional.leftMul X) h
  have hpow : ∀ n : ℕ, ‖gaussianFunctional.classMap (X ^ n)‖ ≤
      C ^ n * ‖gaussianFunctional.classMap 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc ‖gaussianFunctional.classMap (X ^ (n + 1))‖
          = ‖gaussianFunctional.leftMul X (gaussianFunctional.classMap (X ^ n))‖ := by
            rw [StarPositiveFunctional.leftMul_classMap, pow_succ']
        _ ≤ C * ‖gaussianFunctional.classMap (X ^ n)‖ := hC _
        _ ≤ C * (C ^ n * ‖gaussianFunctional.classMap 1‖) := by gcongr
        _ = C ^ (n + 1) * ‖gaussianFunctional.classMap 1‖ := by ring
  obtain ⟨n, hn⟩ :=
    (eventually_mul_pow_lt_norm_classMap_X_pow_sq (‖gaussianFunctional.classMap 1‖ ^ 2)
      (C ^ 2)).exists
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpow n) 2
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at hsq
  linarith

/-- The Gaussian functional is not the vector functional `p ↦ ⟪ξ, π p ξ⟫` of any multiplicative
map `π` from `Poly` into the bounded operators on a complex inner product space, in particular of
no `⋆`-representation by bounded operators on a Hilbert space. -/
theorem exists_inner_ne_gaussianFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : Type*} [FunLike F Poly (H →L[ℂ] H)]
    [MulHomClass F Poly (H →L[ℂ] H)] (π : F) (ξ : H) :
    ∃ p : Poly, ⟪ξ, π p ξ⟫_ℂ ≠ gaussianFunctional p := by
  by_contra! h
  obtain ⟨n, hn⟩ := ((tendsto_add_atTop_nat 1).eventually
    (eventually_mul_pow_lt_norm_classMap_X_pow_sq (‖ξ‖ ^ 2) (‖π X‖ ^ 2))).exists
  rw [norm_classMap_X_pow_sq] at hn
  have hle : Real.Gamma ((n + 1 : ℕ) + 1 / 2) ≤ ‖ξ‖ ^ 2 * (‖π X‖ ^ 2) ^ (n + 1) := by
    calc Real.Gamma ((n + 1 : ℕ) + 1 / 2)
        = ‖gaussianFunctional (X ^ (2 * (n + 1)))‖ := by
          rw [gaussianFunctional_X_pow_two_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
      _ = ‖⟪ξ, π (X ^ (2 * n + 1 + 1)) ξ⟫_ℂ‖ := by rw [h]; ring_nf
      _ ≤ ‖ξ‖ * (‖π X‖ ^ (2 * n + 1 + 1) * ‖ξ‖) := by
          rw [map_pow_succ]
          refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact ((π X ^ (2 * n + 1 + 1)).le_opNorm ξ).trans
            (mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos _)) (norm_nonneg _))
      _ = ‖ξ‖ ^ 2 * (‖π X‖ ^ 2) ^ (n + 1) := by ring
  linarith

end TauCeti.GaussianExample
