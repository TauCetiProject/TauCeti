/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Reduction
public import TauCeti.NumberTheory.Padics.IntegralClosure
public import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Norms on the integers of the local cyclotomic tower

Let `Ω` be an algebraically closed field containing `ℚ_p`, with a norm making it a normed
`ℚ_p`-algebra, for instance the algebraic closure `PadicAlgCl p` with its spectral norm or `ℂ_p`.
Such a norm is ultrametric, because it is bounded on the natural numbers. The level
`K n = ℚ_p(ρ n)` of the local cyclotomic tower and its ring of integers
`O n = integralClosure ℤ_p (K n)` carry the norm inherited from `Ω`, with no renormalization by
the degree.

This file computes the metric structure of `O n` specific to the cyclotomic levels, for every
prime `p`. The scalar map `ℤ_p → O n` preserves norms, every element of `O n` has norm at most one
and the norm topology of `O n` is linear; these hold for the integers of any intermediate field
`ℚ_p ⊆ K ⊆ Ω` and are proved in `TauCeti.NumberTheory.Padics.IntegralClosure`. Here:

* the units of `O n` are the elements of norm one, and the maximal ideal is the open unit ball;
  hence reduction `O n → ZMod p` is locally constant, so continuous for the discrete topology;
* an element of `K n` is integral over `ℤ_p` exactly when its norm is at most one;
* the uniformizer `ϖ n = ζ n - 1` satisfies `‖ϖ n‖ ^ (p ^ n * (p - 1)) = p⁻¹`, which follows from
  `ϖ n ^ (p ^ n * (p - 1)) = p u` for a unit `u`; in particular `‖ϖ n‖ < 1`;
* `O n` is compact, being a finite module over the compact ring `ℤ_p`.

Compactness, completeness and linearity of the topology, together with `‖ϖ n‖ < 1`, are what
convergent evaluation of power series in `ℤ_p⟦T⟧` at `ϖ n` requires.

## Main results

* `TauCeti.padicCyclotomicField.isUnit_iff_norm_eq_one`: `x : O n` is a unit if and only if
  `‖x‖ = 1`.
* `TauCeti.padicCyclotomicField.mem_maximalIdeal_iff_norm_lt_one`: `x : O n` lies in the maximal
  ideal if and only if `‖x‖ < 1`.
* `TauCeti.padicCyclotomicField.isIntegral_iff_norm_le_one`: `x : K n` is integral over `ℤ_p` if
  and only if `‖x‖ ≤ 1`.
* `TauCeti.padicCyclotomicField.norm_integralRoot_sub_one_pow`:
  `‖ϖ n‖ ^ (p ^ n * (p - 1)) = p⁻¹`.
* `TauCeti.padicCyclotomicField.norm_integralRoot_sub_one_lt_one`: `‖ϖ n‖ < 1`.
* `TauCeti.padicCyclotomicField.reduction_eq_zero_iff_norm_lt_one`: an element of `O n` reduces
  to `0` exactly when its norm is less than one.
* `TauCeti.padicCyclotomicField.continuous_reduction`: reduction `O n → ZMod p` is continuous.
* The instance `CompactSpace (O n)`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §9 and Lemma 10.1.
-/

public section

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] [IsAlgClosed Ω]

/-- The norm of the uniformizer `ζ n - 1` satisfies `‖ζ n - 1‖ ^ (p ^ n * (p - 1)) = p⁻¹`. -/
theorem norm_integralRoot_sub_one_pow (n : ℕ) :
    ‖integralRoot p Ω n - 1‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ := by
  obtain ⟨u, hu⟩ := associated_integralRoot_sub_one_pow p Ω n
  have h := congrArg norm hu
  rwa [norm_mul, norm_integralClosure_eq_one_of_isUnit p Ω u.isUnit, mul_one, norm_pow,
    ← map_natCast (algebraMap ℤ_[p] _), norm_algebraMap_integralClosure, PadicInt.norm_p] at h

/-- The uniformizer `ζ n - 1` has norm strictly less than one. -/
theorem norm_integralRoot_sub_one_lt_one (n : ℕ) : ‖integralRoot p Ω n - 1‖ < 1 := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hd : p ^ n * (p - 1) ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd).mp ?_
  rw [norm_integralRoot_sub_one_pow]
  exact inv_lt_one_of_one_lt₀ hp

/-- Elements of the maximal ideal of the integers of a cyclotomic level, the multiples of the
uniformizer `ζ n - 1`, have norm less than one. -/
private theorem norm_lt_one_of_mem_maximalIdeal {n : ℕ}
    (x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) (hx : x ∈ IsLocalRing.maximalIdeal _) :
    ‖x‖ < 1 := by
  rw [maximalIdeal_eq_span_integralRoot_sub_one, Ideal.mem_span_singleton'] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_integralClosure_le_one p Ω z)).trans_lt
    (norm_integralRoot_sub_one_lt_one p Ω n)

-- `TauCeti.norm_map_eq_one_iff_isUnit` and `TauCeti.norm_map_lt_one_iff_mem_maximalIdeal` state
-- the next two results for a general local ring, but unifying their `IsLocalRing` instance with
-- the one coming from the discrete valuation ring structure exhausts the heartbeat budget.
/-- An element of the integers of a cyclotomic level is a unit if and only if it has norm one. -/
theorem isUnit_iff_norm_eq_one {n : ℕ} {x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} :
    IsUnit x ↔ ‖x‖ = 1 :=
  ⟨norm_integralClosure_eq_one_of_isUnit p Ω, fun hx ↦ by_contra fun h ↦
    (norm_lt_one_of_mem_maximalIdeal p Ω x ((IsLocalRing.mem_maximalIdeal x).mpr h)).ne hx⟩

/-- The maximal ideal of the integers of a cyclotomic level is their open unit ball. -/
theorem mem_maximalIdeal_iff_norm_lt_one {n : ℕ}
    {x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} :
    x ∈ IsLocalRing.maximalIdeal _ ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one,
    (norm_integralClosure_le_one p Ω x).lt_iff_ne]

/-- The chosen root `ζ n` has norm one. -/
theorem norm_integralRoot (n : ℕ) : ‖integralRoot p Ω n‖ = 1 :=
  (isUnit_iff_norm_eq_one p Ω).mp ((isPrimitiveRoot_integralRoot p Ω n).isUnit (NeZero.ne _))

/-- An element of the cyclotomic level `ℚ_p(ρ n)` is integral over `ℤ_p` if and only if its norm
is at most one. -/
theorem isIntegral_iff_norm_le_one {n : ℕ} {x : padicCyclotomicField p Ω n} :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx ↦ norm_integralClosure_le_one p Ω ⟨x, hx⟩, fun hx ↦ ?_⟩
  have := integralClosure.isFractionRing_of_finite_extension ℚ_[p] (padicCyclotomicField p Ω n)
    (A := ℤ_[p])
  rcases ValuationRing.isInteger_or_isInteger
    (integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) x with ⟨y, rfl⟩ | ⟨y, hy⟩
  · rw [Subalgebra.algebraMap_apply]
    exact y.property
  -- Otherwise `x⁻¹ = y` is integral; `y` is a unit, since a nonunit would give `‖x‖ > 1`.
  by_cases hx0 : x = 0
  · rw [hx0]
    exact isIntegral_zero
  rw [Subalgebra.algebraMap_apply] at hy
  have hy1 : ‖y‖ = ‖x‖⁻¹ := by rw [AddSubgroupClass.coe_norm, hy, norm_inv]
  have hyu : IsUnit y := (isUnit_iff_norm_eq_one p Ω).mpr <|
    le_antisymm (norm_integralClosure_le_one p Ω y)
      (hy1 ▸ (one_le_inv₀ (norm_pos_iff.mpr hx0)).mpr hx)
  obtain ⟨u, rfl⟩ := hyu
  have hxu : x = algebraMap _ (padicCyclotomicField p Ω n)
      (↑u⁻¹ : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) := by
    rw [map_units_inv, Subalgebra.algebraMap_apply, hy, inv_inv]
  rw [hxu, Subalgebra.algebraMap_apply]
  exact (↑u⁻¹ : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)).property

/-- The integers of a cyclotomic level are compact, being a finite module over `ℤ_p`. -/
instance compactSpace (n : ℕ) :
    CompactSpace (integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) :=
  Module.Finite.compactSpace ℤ_[p] _

/-- An integer of a cyclotomic level reduces to `0` in `ZMod p` exactly when its norm is less
than one, the kernel of the reduction being the maximal ideal. -/
theorem reduction_eq_zero_iff_norm_lt_one {n : ℕ}
    {x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} :
    reduction p Ω n x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal _ (ZMod.ringHom_surjective _),
    mem_maximalIdeal_iff_norm_lt_one]

/-- Integers of a cyclotomic level at distance less than one have the same reduction. -/
theorem reduction_eq_of_norm_sub_lt_one {n : ℕ}
    {x y : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} (h : ‖x - y‖ < 1) :
    reduction p Ω n x = reduction p Ω n y :=
  sub_eq_zero.mp <| by rwa [← map_sub, reduction_eq_zero_iff_norm_lt_one]

/-- Reduction from the integers of a level of the cyclotomic tower to `ZMod p` is continuous:
it is constant on the open balls of radius one, which are the cosets of the maximal ideal. -/
@[continuity, fun_prop]
theorem continuous_reduction (n : ℕ) : Continuous (reduction p Ω n) :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun _ hy ↦
      reduction_eq_of_norm_sub_lt_one p Ω (mem_ball_iff_norm.mp hy)⟩

end TauCeti.padicCyclotomicField
