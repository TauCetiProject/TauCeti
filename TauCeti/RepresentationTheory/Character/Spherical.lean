/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Invariants

/-!
# Spherical functions from finite subgroup averages

Averaging a character on left cosets of a finite subgroup gives a bi-invariant
function. When the subgroup order is invertible, this is the trace of translation
composed with projection to the fixed space. When `V` is finite-dimensional and the
fixed space is a line, the compressed translation acts on that line by this trace.
The spherical product formula requires neither irreducibility nor a finite ambient group.

We use the character itself in the average. Over the complex numbers for a finite
group this gives Macdonald's function for the dual representation.

## Main results

* `Representation.sphericalFunction_mem_range_ratCast`: the spherical function of a representation
  with rational character has rational values.
* `Representation.sphericalFunction_eq_trace` identifies the average with a trace.
* `Representation.averageMap_mul_apply_mul_averageMap` computes the compressed action.
* `Representation.isIntegral_sphericalFunction_of_mem_normalizer`: the average of a character over
  the coset `xK` of an element `x` of finite order normalizing `K` is an algebraic integer.
* `Representation.sphericalFunction_product_formula` averages over the middle factor
  in a product of two group elements.

## Reference

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1, (1.3)–(1.10).
-/

public section

namespace Representation

open Module

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (K : Subgroup G) [Fintype K]

/-- The left coset average of the character of `ρ`. This is normalized at the identity
when the fixed space is a line, `V` is finite-dimensional and the subgroup order is
invertible. If the order vanishes in `k`, the function is zero. -/
noncomputable def sphericalFunction (x : G) : k :=
  (Fintype.card K : k)⁻¹ * ∑ a : K, ρ.character (x * a)

/-- The character formula for the spherical function. -/
theorem sphericalFunction_apply (x : G) :
    ρ.sphericalFunction K x = (Fintype.card K : k)⁻¹ * ∑ a : K, ρ.character (x * a) :=
  (rfl)

/-- The spherical function of a representation with rational character has rational values. -/
theorem sphericalFunction_mem_range_ratCast [CharZero k]
    (hρ : ∀ g, ρ.character g ∈ Set.range ((↑) : ℚ → k)) (x : G) :
    ρ.sphericalFunction K x ∈ Set.range ((↑) : ℚ → k) := by
  choose q hq using hρ
  exact ⟨(Fintype.card K : ℚ)⁻¹ * ∑ a : K, q (x * a), by simp [sphericalFunction_apply, hq]⟩

/-- The coset average of a character is constant on double cosets. -/
theorem biInvariant_sphericalFunction : K.BiInvariant (ρ.sphericalFunction K) := by
  rw [Subgroup.biInvariant_iff]
  intro a b x
  rw [sphericalFunction_apply, sphericalFunction_apply]
  congr 1
  refine Fintype.sum_equiv ((Equiv.mulLeft b).trans (Equiv.mulRight a)) _ _ fun c ↦ ?_
  simp only [_root_.Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
    Subgroup.coe_mul, mul_assoc]
  rw [char_mul_comm ρ _ (a : G), mul_assoc, mul_assoc]

/-- Inverting the argument averages the character on inverses of coset elements.
This form transports inversion laws for characters to their coset averages. -/
theorem sphericalFunction_inv (x : G) :
    ρ.sphericalFunction K x⁻¹ = (Fintype.card K : k)⁻¹ * ∑ a : K, ρ.character (x * a)⁻¹ := by
  rw [sphericalFunction_apply]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun a ↦ ?_
  rw [mul_inv_rev, char_mul_comm]
  simp

/-- Averaging the dual character amounts to inverting the argument. -/
@[simp]
theorem sphericalFunction_dual (x : G) :
    ρ.dual.sphericalFunction K x = ρ.sphericalFunction K x⁻¹ := by
  rw [sphericalFunction_inv, sphericalFunction_apply]
  simp only [character_dual]

/-- Complex conjugation inverts the argument of a finite group's spherical function. -/
@[simp]
theorem conj_sphericalFunction {W : Type*} [AddCommGroup W] [Module ℂ W] [Finite G]
    (σ : Representation ℂ G W) (H : Subgroup G) [Fintype H] (x : G) :
    starRingEnd ℂ (σ.sphericalFunction H x) = σ.sphericalFunction H x⁻¹ := by
  rw [sphericalFunction_inv, sphericalFunction_apply]
  simp only [map_mul, map_inv₀, map_natCast, map_sum, conj_char]

section Projection

variable [Invertible (Fintype.card K : k)]

/-- The character average is the trace of translation composed with the averaging
projection for the restricted representation. -/
theorem sphericalFunction_eq_trace (x : G) :
    ρ.sphericalFunction K x =
      LinearMap.trace k V (ρ x * averageMap (ρ.comp K.subtype)) := by
  simpa only [mul_one, invOf_eq_inv, sphericalFunction_apply, character] using
    (ρ.trace_mul_averageMap_mul K x 1).symm

/-- The trace of translation compressed to the fixed space is the spherical function,
even when the subgroup is not normal. -/
theorem trace_compression_eq_sphericalFunction [FiniteDimensional k V] (x : G) :
    LinearMap.trace k (invariants (ρ.comp K.subtype))
      ((isProj_averageMap (ρ.comp K.subtype)).codRestrict ∘ₗ
        (ρ x ∘ₗ (invariants (ρ.comp K.subtype)).subtype)) = ρ.sphericalFunction K x := by
  -- Adapt the cyclic trace argument of Representation.character_quotientToInvariants_mk
  -- (Character/QuotientInvariants.lean at c3f54c2e8b4c61f172fb7429e824067a355e3128).
  rw [← LinearMap.trace_comp_comm' (isProj_averageMap (ρ.comp K.subtype)).codRestrict,
    LinearMap.comp_assoc, LinearMap.IsProj.subtype_comp_codRestrict,
    sphericalFunction_eq_trace, Module.End.mul_eq_comp]

/-- At the identity the average counts fixed dimensions. In particular the value
is one for a one-dimensional fixed space. -/
@[simp]
theorem sphericalFunction_one [FiniteDimensional k V] :
    ρ.sphericalFunction K 1 = (finrank k (invariants (ρ.comp K.subtype)) : k) := by
  rw [sphericalFunction_eq_trace, map_one, one_mul, (isProj_averageMap (ρ.comp K.subtype)).trace]

/-- Compression of translation to a fixed space of dimension at most one acts by
the spherical function. This also covers a vanishing fixed space. -/
theorem averageMap_mul_apply_mul_averageMap [FiniteDimensional k V]
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) (x : G) :
    averageMap (ρ.comp K.subtype) * ρ x * averageMap (ρ.comp K.subtype) =
      ρ.sphericalFunction K x • averageMap (ρ.comp K.subtype) := by
  let σ : Representation k K V := ρ.comp K.subtype
  let I := σ.invariants
  let π := σ.isProj_averageMap.codRestrict
  let T := π ∘ₗ (ρ x ∘ₗ I.subtype)
  have hT : T = ρ.sphericalFunction K x • LinearMap.id := by
    rcases Nat.eq_zero_or_pos (finrank k I) with hz | hp
    · have := finrank_zero_iff.mp hz
      exact Subsingleton.elim _ _
    have hI : finrank k I = 1 := le_antisymm h hp
    rw [← ρ.trace_compression_eq_sphericalFunction K x]
    exact LinearMap.eq_trace_smul_one_of_finrank_eq_one hI T
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← σ.isProj_averageMap.subtype_comp_codRestrict]
  calc
    _ = I.subtype ∘ₗ T ∘ₗ π := by simp only [T, π, I, LinearMap.comp_assoc]
    _ = _ := by rw [hT, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul]

end Projection

/-- **Averages of a character over the cosets of normalizing elements are algebraic integers.** If
`x` has finite order and normalizes the finite subgroup `K`, the average of the character of `ρ`
over the coset `xK` is integral over `ℤ`. When `|K|` is invertible in `k` and `V` is
finite-dimensional, it is the trace of `x` on the `K`-invariants; otherwise it is `0`. For an
element `x` that does not normalize `K` the average need not be integral. -/
theorem isIntegral_sphericalFunction_of_mem_normalizer {x : G}
    (hx : x ∈ Subgroup.normalizer (K : Set G)) (hfin : IsOfFinOrder x) :
    IsIntegral ℤ (ρ.sphericalFunction K x) := by
  by_cases hV : FiniteDimensional k V
  swap
  · simpa [sphericalFunction_apply, ρ.character_eq_zero_of_not_finite hV] using isIntegral_zero
  by_cases hK : (Fintype.card K : k) = 0
  · simpa [sphericalFunction_apply, hK] using isIntegral_zero
  let _ := invertibleOfNonzero hK
  let σ : Representation k K V := ρ.comp K.subtype
  have hmaps (v : V) (hv : v ∈ σ.invariants) : ρ x v ∈ σ.invariants :=
    apply_mem_invariants_of_mem_normalizer hx hv
  have h : σ.isProj_averageMap.codRestrict ∘ₗ (ρ x ∘ₗ σ.invariants.subtype) =
      (ρ x).restrict hmaps :=
    LinearMap.ext fun v ↦ σ.isProj_averageMap.codRestrict_apply_cod ⟨_, hmaps v v.property⟩
  rw [← ρ.trace_compression_eq_sphericalFunction K x, h]
  refine Module.End.isIntegral_trace_of_pow_eq_one hfin.orderOf_pos.ne' ?_
  rw [Module.End.pow_restrict]
  ext v
  simp [← map_pow, pow_orderOf_eq_one]

/-- **Spherical product formula.** Averaging the middle translate factors the
spherical function when there is at most one independent fixed vector. -/
theorem sphericalFunction_product_formula (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1)
    (x y : G) :
    (Fintype.card K : k)⁻¹ * ∑ a : K, ρ.sphericalFunction K (x * a * y) =
      ρ.sphericalFunction K x * ρ.sphericalFunction K y := by
  by_cases hK : (Fintype.card K : k) = 0
  · simp [sphericalFunction_apply, hK]
  by_cases hV : FiniteDimensional k V
  swap
  · simp [sphericalFunction_apply, ρ.character_eq_zero_of_not_finite hV]
  let := invertibleOfNonzero hK
  calc
    _ = LinearMap.trace k V (ρ x * averageMap (ρ.comp K.subtype) *
        (ρ y * averageMap (ρ.comp K.subtype))) := by
      rw [trace_mul_averageMap_mul, invOf_eq_inv]
      simp only [sphericalFunction_eq_trace, map_mul, mul_assoc]
    _ = _ := by
      rw [mul_assoc, ← mul_assoc (averageMap _), ρ.averageMap_mul_apply_mul_averageMap K h,
        mul_smul_comm, map_smul, smul_eq_mul, ← sphericalFunction_eq_trace, mul_comm]

end Representation
