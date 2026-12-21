/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
public import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.LinearAlgebra.Trace.Basic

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

* `Representation.sphericalFunction_eq_trace` identifies the average with a trace.
* `Representation.averageMap_mul_apply_mul_averageMap` computes the compressed action.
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

open TauCeti.ClassFunction in
/-- Averaging the dual character amounts to inverting the argument. -/
@[simp]
theorem sphericalFunction_dual (x : G) :
    ρ.dual.sphericalFunction K x = ρ.sphericalFunction K x⁻¹ := by
  rw [sphericalFunction_inv, sphericalFunction_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa only [invMap_apply, ofCharacter_apply] using
    congrArg (fun f : TauCeti.ClassFunction k G ↦ f.val (x * a)) (invMap_ofCharacter ρ).symm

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
  simp only [sphericalFunction_apply, averageMap_eq_invOf_card_smul_norm, norm,
    mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul, invOf_eq_inv,
    character, map_mul, MonoidHom.comp_apply, Subgroup.subtype_apply]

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
    -- Adapt the cyclic trace argument of Representation.character_quotientToInvariants_mk
    -- (Character/QuotientInvariants.lean at c3f54c2e8b4c61f172fb7429e824067a355e3128).
    -- For a possibly non-normal subgroup we compress instead of taking a quotient action.
    have ht : ρ.sphericalFunction K x = LinearMap.trace k I T := by
      rw [sphericalFunction_eq_trace, Module.End.mul_eq_comp,
        ← σ.isProj_averageMap.subtype_comp_codRestrict, ← LinearMap.comp_assoc,
        LinearMap.trace_comp_comm' π]
    rw [ht]
    exact LinearMap.eq_trace_smul_one_of_finrank_eq_one hI T
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← σ.isProj_averageMap.subtype_comp_codRestrict]
  calc
    _ = I.subtype ∘ₗ T ∘ₗ π := by simp only [T, π, I, LinearMap.comp_assoc]
    _ = _ := by rw [hT, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul]

end Projection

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
  let P := averageMap (ρ.comp K.subtype)
  calc
    _ = LinearMap.trace k V (ρ x * P * ρ y * P) := by
      -- Expand just the middle projection, keeping the final one inside the trace.
      unfold P
      nth_rw 1 [averageMap_eq_invOf_card_smul_norm (ρ.comp K.subtype)]
      simp only [sphericalFunction_eq_trace,
        norm, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
        map_smul, map_sum, smul_eq_mul, invOf_eq_inv, map_mul, MonoidHom.comp_apply,
        Subgroup.subtype_apply]
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← mul_assoc P, ρ.averageMap_mul_apply_mul_averageMap K h,
        mul_smul_comm, map_smul, smul_eq_mul, ← sphericalFunction_eq_trace, mul_comm]

end Representation
