/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Reduction
public import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Algebra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Norms on the integers of the local cyclotomic tower

Let `Ω` be an algebraically closed field containing `ℚ_p`, with a norm making it a normed
`ℚ_p`-algebra, for instance the algebraic closure `PadicAlgCl p` with its spectral norm or `ℂ_p`.
Such a norm is ultrametric, because it is bounded on the natural numbers. The level
`K n = ℚ_p(ρ n)` of the local cyclotomic tower and its ring of integers
`O n = integralClosure ℤ_p (K n)` carry the norm inherited from `Ω`, with no renormalization by
the degree.

This file computes the basic metric structure of `O n`, for every prime `p`:

* the scalar map `ℤ_p → O n` preserves norms, so it is an isometry, and every element of `O n`
  has norm at most one; both hold for the integers of any intermediate field `ℚ_p ⊆ K ⊆ Ω`;
* the units of `O n` are the elements of norm one, and the maximal ideal is the open unit ball;
* an element of `K n` is integral over `ℤ_p` exactly when its norm is at most one;
* the uniformizer `ϖ n = ζ n - 1` satisfies `‖ϖ n‖ ^ (p ^ n * (p - 1)) = p⁻¹`, which follows from
  `ϖ n ^ (p ^ n * (p - 1)) = p u` for a unit `u`; in particular `‖ϖ n‖ < 1`;
* `O n` is compact, being a finite module over the compact ring `ℤ_p`;
* the norm topology of `O n` is linear: the open balls about zero are ideals; this holds for the
  integers of any intermediate field `ℚ_p ⊆ K ⊆ Ω`.

Compactness, completeness and linearity of the topology, together with `‖ϖ n‖ < 1`, are what
convergent evaluation of power series in `ℤ_p⟦T⟧` at `ϖ n` requires.

## Main results

* `TauCeti.padicCyclotomicField.norm_algebraMap`: `‖(a : O n)‖ = ‖a‖` for `a : ℤ_p`, and more
  generally for the integers of any intermediate field `ℚ_p ⊆ K ⊆ Ω`.
* `TauCeti.padicCyclotomicField.norm_le_one`: `‖x‖ ≤ 1` for `x : O n`, and more generally for
  the integers of any intermediate field `ℚ_p ⊆ K ⊆ Ω`.
* `TauCeti.padicCyclotomicField.isUnit_iff_norm_eq_one`: `x : O n` is a unit if and only if
  `‖x‖ = 1`.
* `TauCeti.padicCyclotomicField.mem_maximalIdeal_iff_norm_lt_one`: `x : O n` lies in the maximal
  ideal if and only if `‖x‖ < 1`.
* `TauCeti.padicCyclotomicField.isIntegral_iff_norm_le_one`: `x : K n` is integral over `ℤ_p` if
  and only if `‖x‖ ≤ 1`.
* `TauCeti.padicCyclotomicField.norm_integralRoot_sub_one_pow`:
  `‖ϖ n‖ ^ (p ^ n * (p - 1)) = p⁻¹`.
* `TauCeti.padicCyclotomicField.norm_integralRoot_sub_one_lt_one`: `‖ϖ n‖ < 1`.
* The instances `CompactSpace (O n)` and `IsLinearTopology (O n) (O n)`, the latter for the
  integers of any intermediate field `ℚ_p ⊆ K ⊆ Ω`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §9 and Lemma 10.1.
-/

public section

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The norm of a `p`-adic integer in `Ω` is its `p`-adic norm. -/
private theorem norm_algebraMap_padicInt (a : ℤ_[p]) : ‖algebraMap ℤ_[p] Ω a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω, norm_algebraMap', PadicInt.algebraMap_apply,
    PadicInt.norm_def]

/-- The norm of a `p`-adic integer in the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω`, such
as a cyclotomic level, is its `p`-adic norm. -/
theorem norm_algebraMap (K : IntermediateField ℚ_[p] Ω) (a : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a‖ = ‖a‖ := by
  have h : ((algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a : K) : Ω) = algebraMap ℤ_[p] Ω a := by
    simp [IsScalarTower.algebraMap_apply ℤ_[p] K Ω]
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm, h, norm_algebraMap_padicInt]

/-- The scalar map `ℤ_p → integralClosure ℤ_p K` into the integers of an intermediate field
`ℚ_p ⊆ K ⊆ Ω`, such as a cyclotomic level, is an isometry. -/
theorem isometry_algebraMap (K : IntermediateField ℚ_[p] Ω) :
    Isometry (algebraMap ℤ_[p] (integralClosure ℤ_[p] K)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap p Ω K)

/-- The integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω`, such as a cyclotomic level, are a
topological `ℤ_p`-module. -/
instance continuousSMul (K : IntermediateField ℚ_[p] Ω) :
    ContinuousSMul ℤ_[p] (integralClosure ℤ_[p] K) :=
  continuousSMul_of_algebraMap _ _ (isometry_algebraMap p Ω K).continuous

/-- Every element of the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω`, such as a cyclotomic
level, has norm at most one. -/
theorem norm_le_one {K : IntermediateField ℚ_[p] Ω} (x : integralClosure ℤ_[p] K) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  have hx : IsIntegral ℤ_[p] (x : Ω) := x.property.algebraMap
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
  exact IsUltrametricDist.isNonarchimedean_norm.apply_le_one_of_isIntegral_of_isPowMul
    norm_nonneg norm_mul_le (fun x n _ ↦ norm_pow x n)
    (fun a ↦ (norm_algebraMap_padicInt p Ω a).trans_le (PadicInt.norm_le_one a)) hx

/-- Every unit of the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω`, such as a cyclotomic level,
has norm one. -/
theorem norm_eq_one_of_isUnit {K : IntermediateField ℚ_[p] Ω} {x : integralClosure ℤ_[p] K}
    (hx : IsUnit x) : ‖x‖ = 1 :=
  TauCeti.norm_map_eq_one_of_isUnit (φ := (integralClosure ℤ_[p] _).val.toRingHom)
    (norm_le_one p Ω) hx

/-- The norm topology on the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω`, such as a cyclotomic
level, is linear: the open balls about zero are ideals, since every element has norm at most
one. -/
instance isLinearTopology (K : IntermediateField ℚ_[p] Ω) :
    IsLinearTopology (integralClosure ℤ_[p] K) (integralClosure ℤ_[p] K) :=
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  isLinearTopology_of_norm_le_one (norm_le_one p Ω)

variable [IsAlgClosed Ω]

/-- The norm of the uniformizer `ζ n - 1` satisfies `‖ζ n - 1‖ ^ (p ^ n * (p - 1)) = p⁻¹`. -/
theorem norm_integralRoot_sub_one_pow (n : ℕ) :
    ‖integralRoot p Ω n - 1‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ := by
  obtain ⟨u, hu⟩ := associated_integralRoot_sub_one_pow p Ω n
  have h := congrArg norm hu
  rwa [norm_mul, norm_eq_one_of_isUnit p Ω u.isUnit, mul_one, norm_pow,
    ← map_natCast (algebraMap ℤ_[p] _), norm_algebraMap, PadicInt.norm_p] at h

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
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one p Ω z)).trans_lt
    (norm_integralRoot_sub_one_lt_one p Ω n)

-- `TauCeti.norm_map_eq_one_iff_isUnit` and `TauCeti.norm_map_lt_one_iff_mem_maximalIdeal` state
-- the next two results for a general local ring, but unifying their `IsLocalRing` instance with
-- the one coming from the discrete valuation ring structure exhausts the heartbeat budget.
/-- An element of the integers of a cyclotomic level is a unit if and only if it has norm one. -/
theorem isUnit_iff_norm_eq_one {n : ℕ} {x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} :
    IsUnit x ↔ ‖x‖ = 1 :=
  ⟨norm_eq_one_of_isUnit p Ω, fun hx ↦ by_contra fun h ↦
    (norm_lt_one_of_mem_maximalIdeal p Ω x ((IsLocalRing.mem_maximalIdeal x).mpr h)).ne hx⟩

/-- The maximal ideal of the integers of a cyclotomic level is their open unit ball. -/
theorem mem_maximalIdeal_iff_norm_lt_one {n : ℕ}
    {x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)} :
    x ∈ IsLocalRing.maximalIdeal _ ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one,
    (norm_le_one p Ω x).lt_iff_ne]

/-- The chosen root `ζ n` has norm one. -/
theorem norm_integralRoot (n : ℕ) : ‖integralRoot p Ω n‖ = 1 :=
  (isUnit_iff_norm_eq_one p Ω).mp ((isPrimitiveRoot_integralRoot p Ω n).isUnit (NeZero.ne _))

/-- An element of the cyclotomic level `ℚ_p(ρ n)` is integral over `ℤ_p` if and only if its norm
is at most one. -/
theorem isIntegral_iff_norm_le_one {n : ℕ} {x : padicCyclotomicField p Ω n} :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx ↦ norm_le_one p Ω ⟨x, hx⟩, fun hx ↦ ?_⟩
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
    le_antisymm (norm_le_one p Ω y) (hy1 ▸ (one_le_inv₀ (norm_pos_iff.mpr hx0)).mpr hx)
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

end TauCeti.padicCyclotomicField
