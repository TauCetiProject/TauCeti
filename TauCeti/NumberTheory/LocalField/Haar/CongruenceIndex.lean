/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Haar.BlockScalarModulus
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Double cosets of principal congruence subgroups and the modulus character

Let `F` be a nonarchimedean local field, let `P = M N` be the parabolic subgroup of `GL m F` of the
block upper triangular matrices for a ranking `b : m → α` of the indices, and let `K` be the
principal congruence subgroup of level `𝓂[F] ^ r`. For a family `a` in the negative cone of the
block-scalar torus (`TauCeti.blockNegativeCone`), conjugation by the block-scalar matrix `t` of `a`
maps `K ∩ N` into itself, and conjugation by `t⁻¹` maps the intersection of `K` with the opposite
unipotent radical into itself. If `r ≠ 0`, then `K` has an Iwahori factorization, and the number
`[K : K ∩ t K t⁻¹]` of left cosets of `K` in `K t K` is therefore the inverse of the modulus
`δ_P(a)`. The same number counts the cosets modulo the centre of `GL m F`
(`Matrix.GeneralLinearGroup.relIndex_conjAct_diagGL_smul_sup_center`), so that
`δ_P(a) vol(K t K) = vol(K)` for a left-invariant measure on the quotient by the centre.

## Main results

* `TauCeti.leviBlockScalar_mem_positiveSubmonoid_of_mem_blockNegativeCone`: the negative cone
  consists of positive elements.
* `TauCeti.blockScalarModulus_mul_relIndex_eq_one`: `δ_P(a) [K : K ∩ t K t⁻¹] = 1`, for an open
  subgroup `K` with an Iwahori factorization and compact `K ∩ N`, for which `t` is positive.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset`:
  `δ_P(a) vol(K t K) = vol(K)`.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_integralGL_le`:
  `δ_P(a) vol(K₀ t K₀) ≤ [K₀ : K] vol(K₀)` for `K₀ = GL m 𝒪[F]`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Lemma 1.5.1 and §4.4.
-/

public section

open MeasureTheory Matrix ValuativeRel OrderDual
open scoped ENNReal NNReal Pointwise

namespace TauCeti

open BlockTriangularGroup

variable {F m α : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α}

/-- **The negative cone consists of positive elements**: the block-scalar matrix of a family in the
negative cone is positive with respect to every principal congruence subgroup. -/
theorem leviBlockScalar_mem_positiveSubmonoid_of_mem_blockNegativeCone {a : α → Fˣ}
    (ha : a ∈ blockNegativeCone F b) (r : ℕ) :
    leviBlockScalar b a ∈
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).positiveSubmonoid (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype := by
  refine leviBlockScalar_mem_positiveSubmonoid fun i j hij ↦ ?_
  have h : (a (b i) : F) * ((a (b j))⁻¹ : Fˣ) ∈ 𝒪[F] := by
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul, Units.val_inv_eq_inv_val,
      map_inv₀]
    exact mul_inv_le_one_of_le₀ (mem_blockNegativeCone_iff.1 ha i j hij) zero_le
  exact ⟨⟨_, h⟩, Algebra.algebraMap_ofSubsemiring_apply _ _⟩

/-- **The index of a conjugate of a subgroup with an Iwahori factorization.** Let `K` be an open
subgroup of `GL m F` with an Iwahori factorization along `b`, whose intersection with the unipotent
radical is compact, and let the block-scalar matrix `t` of `a` be positive for `K`. Then
`δ_P(a) [K : K ∩ t K t⁻¹] = 1`. -/
theorem blockScalarModulus_mul_relIndex_eq_one {K : Subgroup (GL m F)}
    (hKo : IsOpen (K : Set (GL m F)))
    (hKc : IsCompact ((K ⊓ unitriangularSubgroup b F : Subgroup (GL m F)) : Set (GL m F)))
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : leviBlockScalar b a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) :
    blockScalarModulus F b a *
      (ConjAct.toConjAct (blockScalar b a : GL m F) • K).relIndex K = 1 := by
  have hmem : (leviBlockScalar b a : GL m F) ∈
      Subgroup.normalizer (unitriangularSubgroup b F : Set (GL m F)) :=
    leviSubgroup_le_normalizer_unitriangularSubgroup F b (leviBlockScalar b a).property
  have h := Subgroup.conjModulus_mul_relIndex_eq_one_of_subset_mul
    (by
      rw [Subgroup.inf_subgroupOf_right, Subgroup.coe_subgroupOf, Subgroup.coe_subtype]
      exact hKo.preimage continuous_subtypeVal)
    hKc
    (hf.subset_mul_conjAct_smul ha fun _ ↦ inv_leviBlockScalar_mul_mul_mem a)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid ha) hmem
  have ht : (⟨leviBlockScalar b a, hmem⟩ :
      Subgroup.normalizer (unitriangularSubgroup b F : Set (GL m F))) =
        Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
          (blockScalar b a) := Subtype.ext (coe_leviBlockScalar a)
  rw [← conjModulus_blockScalar, ← ht, ← coe_leviBlockScalar]
  simpa only [Subgroup.subtype_apply] using h

/-- `TauCeti.blockScalarModulus_mul_relIndex_eq_one` for a principal congruence subgroup and a
family in the negative cone, as an equation in `ℝ≥0∞`. -/
private theorem coe_blockScalarModulus_mul_relIndex_eq_one {a : α → Fˣ}
    (ha : a ∈ blockNegativeCone F b) {r : ℕ} (hr : r ≠ 0) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) *
      (ConjAct.toConjAct (blockScalar b a : GL m F) •
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).relIndex
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) = 1 := by
  have h := blockScalarModulus_mul_relIndex_eq_one (isOpen_map_ker_map_quotientMk r)
    (by
      rw [Subgroup.coe_inf]
      exact (isCompact_map_ker_map_quotientMk r).inter_right (isClosed_unitriangularSubgroup F b))
    (hasIwahoriFactorization_map_ker_map_quotientMk_pow b hr)
    (leviBlockScalar_mem_positiveSubmonoid_of_mem_blockNegativeCone ha r)
  simpa only [NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_one, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_one] using congrArg (fun q : ℚ≥0 ↦ ((q : ℝ≥0) : ℝ≥0∞)) h

/-- **The volume of a double coset modulo the centre.** For a family `a` in the negative cone with
block-scalar matrix `t`, a principal congruence subgroup `K` of positive level and a left-invariant
measure on the quotient of `GL m F` by its centre, `δ_P(a) vol(K t K) = vol(K)`. -/
theorem _root_.MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset
    [MeasurableSpace (GL m F)] [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]
    (μ : Measure (GL m F ⧸ Subgroup.center (GL m F))) [μ.IsMulLeftInvariant] {a : α → Fˣ}
    (ha : a ∈ blockNegativeCone F b) {r : ℕ} (hr : r ≠ 0) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) * μ (QuotientGroup.mk '' DoubleCoset.doubleCoset
        (blockScalar b a : GL m F)
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) =
      μ (QuotientGroup.mk '' (((GeneralLinearGroup.map (n := m)
        (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
          Subgroup (GL m F)) : Set (GL m F))) := by
  rw [QuotientGroup.measure_image_mk_doubleCoset (isCompact_map_ker_map_quotientMk r)
    (isOpen_map_ker_map_quotientMk r), ← mul_assoc, coe_blockScalar,
    GeneralLinearGroup.relIndex_conjAct_diagGL_smul_sup_center
      (IsLocalRing.maximalIdeal_pow_le_jacobson hr), ← coe_blockScalar,
    coe_blockScalarModulus_mul_relIndex_eq_one ha hr, one_mul]

/-- **The volume of a double coset of `GL m 𝒪[F]` modulo the centre.** For a family `a` in the
negative cone with block-scalar matrix `t`, `K₀ = GL m 𝒪[F]`, a principal congruence subgroup `K` of
positive level and a left-invariant measure on the quotient of `GL m F` by its centre,
`δ_P(a) vol(K₀ t K₀) ≤ [K₀ : K] vol(K₀)`. -/
theorem
    _root_.MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_integralGL_le
    [MeasurableSpace (GL m F)] [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]
    (μ : Measure (GL m F ⧸ Subgroup.center (GL m F))) [μ.IsMulLeftInvariant] {a : α → Fˣ}
    (ha : a ∈ blockNegativeCone F b) {r : ℕ} (hr : r ≠ 0) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) * μ (QuotientGroup.mk '' DoubleCoset.doubleCoset
        (blockScalar b a : GL m F) (HeckeRing.GLn.integralGL 𝒪[F] F m)
        (HeckeRing.GLn.integralGL 𝒪[F] F m)) ≤
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).relIndex (HeckeRing.GLn.integralGL 𝒪[F] F m) *
        μ (QuotientGroup.mk '' (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))) := by
  have hK₀ := HeckeRing.GLn.isCompact_integralGL_integer F m
  have hle := Subgroup.relIndex_conjAct_smul_sup_le (Z := Subgroup.center (GL m F))
    (isOpen_map_ker_map_quotientMk (I := m) (F := F) r) (Subgroup.map_le_range _ _) hK₀
    (blockScalar b a : GL m F)
  rw [QuotientGroup.measure_image_mk_doubleCoset hK₀
    (HeckeRing.GLn.isOpen_integralGL_integer F m), ← mul_assoc]
  refine mul_le_mul_left ?_ _
  refine (mul_le_mul_right (Nat.cast_le.2 hle) _).trans_eq ?_
  rw [Nat.cast_mul, ← mul_assoc, coe_blockScalarModulus_mul_relIndex_eq_one ha hr, one_mul]

end TauCeti
