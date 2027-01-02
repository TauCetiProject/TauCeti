/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.NumberTheory.LocalField.Haar.BlockScalarModulus
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume

/-!
# Double cosets of compact open subgroups and the modulus character

Let `F` be a nonarchimedean local field, let `P = M N` be the parabolic subgroup of `GL m F` of the
block upper triangular matrices for a ranking `b : m → α` of the indices, and let `K` be a compact
open subgroup with an Iwahori factorization along `b`. Let `t` be the block-scalar matrix of a
family `a`, and suppose that `t` is positive for `K`: conjugation by `t` maps `K ∩ N` into itself,
and conjugation by `t⁻¹` maps the intersection of `K` with the opposite unipotent radical into
itself. Then the number `[K : K ∩ t K t⁻¹]` of left cosets of `K` in `K t K` is the inverse of the
modulus `δ_P(a)`. The same number counts the cosets modulo the centre of `GL m F`, because the
factorization is unique and the centre lies in `M`. So `δ_P(a) vol(K t K) = vol(K)` for a
left-invariant measure on the quotient by the centre.

These hypotheses hold for the principal congruence subgroups of positive level
(`TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk_pow`) and the families `a` in the negative
cone of the block-scalar torus (`TauCeti.blockNegativeCone`).

## Main results

* `TauCeti.leviBlockScalar_mem_positiveSubmonoid_of_mem_blockNegativeCone`: the negative cone
  consists of positive elements for the principal congruence subgroups.
* `TauCeti.blockScalarModulus_mul_relIndex_eq_one`: `δ_P(a) [K : K ∩ t K t⁻¹] = 1`; here it suffices
  that `K ∩ N` is compact.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset`:
  `δ_P(a) vol(K t K) = vol(K)`.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_le`:
  `δ_P(a) vol(K₀ t K₀) ≤ [K₀ : K] vol(K₀)` for a compact subgroup `K₀` containing `K`.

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
    (hf.subset_mul_conjAct_smul ha
      (Subgroup.inv_mul_mul_mem_of_mem_center (leviBlockScalar_mem_center a)))
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid ha) hmem
  have ht : (⟨leviBlockScalar b a, hmem⟩ :
      Subgroup.normalizer (unitriangularSubgroup b F : Set (GL m F))) =
        Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
          (blockScalar b a) := Subtype.ext (coe_leviBlockScalar a)
  rw [← conjModulus_blockScalar, ← ht, ← coe_leviBlockScalar]
  simpa only [Subgroup.subtype_apply] using h

/-- `TauCeti.blockScalarModulus_mul_relIndex_eq_one` for a compact open subgroup, as an equation in
`ℝ≥0∞`. -/
private theorem coe_blockScalarModulus_mul_relIndex_eq_one {K : Subgroup (GL m F)}
    (hKo : IsOpen (K : Set (GL m F))) (hKc : IsCompact (K : Set (GL m F)))
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : leviBlockScalar b a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) *
      (ConjAct.toConjAct (blockScalar b a : GL m F) • K).relIndex K = 1 := by
  have h := blockScalarModulus_mul_relIndex_eq_one hKo
    (by rw [Subgroup.coe_inf]; exact hKc.inter_right (isClosed_unitriangularSubgroup F b)) hf ha
  simpa only [NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_one, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_one] using congrArg (fun q : ℚ≥0 ↦ ((q : ℝ≥0) : ℝ≥0∞)) h

/-- **The volume of a double coset modulo the centre.** Let `K` be a compact open subgroup of
`GL m F` with an Iwahori factorization along `b`, and let the block-scalar matrix `t` of `a` be
positive for `K`. For a left-invariant measure on the quotient of `GL m F` by its centre,
`δ_P(a) vol(K t K) = vol(K)`. -/
theorem _root_.MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset
    [MeasurableSpace (GL m F)] [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]
    (μ : Measure (GL m F ⧸ Subgroup.center (GL m F))) [μ.IsMulLeftInvariant]
    {K : Subgroup (GL m F)} (hKo : IsOpen (K : Set (GL m F))) (hKc : IsCompact (K : Set (GL m F)))
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : leviBlockScalar b a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) *
        μ (QuotientGroup.mk '' DoubleCoset.doubleCoset (blockScalar b a : GL m F) K K) =
      μ (QuotientGroup.mk '' (K : Set (GL m F))) := by
  have hi : (ConjAct.toConjAct (blockScalar b a : GL m F) • K ⊔ Subgroup.center _).relIndex K =
      (ConjAct.toConjAct (blockScalar b a : GL m F) • K).relIndex K := by
    refine Subgroup.relIndex_conjAct_smul_sup_center fun k hk z hz hx ↦ ?_
    obtain ⟨n, hn, l, hl, n', hn', rfl⟩ := hf.exists_eq_mul k hk
    obtain ⟨n₁, hn₁, l₁, hl₁, n₁', hn₁', h⟩ := hf.exists_eq_mul _ hx
    have hz' : z ∈ leviSubgroup b F := by
      obtain ⟨u, rfl⟩ := GeneralLinearGroup.center_eq_range_scalar.le hz
      rw [← coe_blockScalar_const (b := b), ← coe_leviBlockScalar]
      exact (leviBlockScalar b fun _ ↦ u).property
    rw [Subgroup.subtype_apply, Subgroup.subtype_apply] at h
    have hl' (x : GL m F) : (blockScalar b a : GL m F)⁻¹ * (l * (blockScalar b a * x)) = l * x := by
      rw [← mul_assoc (l : GL m F), ← (commute_blockScalar a l.property).eq, mul_assoc,
        inv_mul_cancel_left]
    rw [coe_blockScalar] at h hl'
    -- As `t` commutes with `l`, this is `(t n t⁻¹) (l z) (t n' t⁻¹) = n₁ l₁ n₁'`.
    obtain ⟨-, h₂, -⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq
      (diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ a (b i)) hn.2) (mul_mem l.property hz')
      (diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ a (b i)) hn'.2) hn₁.2 l₁.property
      hn₁'.2 <| by
        rw [← h, mul_assoc, mul_assoc _ z, ← Subgroup.mem_center_iff.1 hz]
        simp only [mul_assoc, hl']
    exact eq_inv_mul_of_mul_eq h₂ ▸ mul_mem (inv_mem hl) hl₁
  rw [QuotientGroup.measure_image_mk_doubleCoset hKc hKo, hi, ← mul_assoc,
    coe_blockScalarModulus_mul_relIndex_eq_one hKo hKc hf ha, one_mul]

/-- **The volume of a double coset of a larger subgroup modulo the centre.** Let `K ≤ K₀` be
subgroups of `GL m F` with `K` open and `K₀` compact, let `K` have an Iwahori factorization along
`b`, and let the block-scalar matrix `t` of `a` be positive for `K`. For a left-invariant measure on
the quotient of `GL m F` by its centre, `δ_P(a) vol(K₀ t K₀) ≤ [K₀ : K] vol(K₀)`. -/
theorem _root_.MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_le
    [MeasurableSpace (GL m F)] [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]
    (μ : Measure (GL m F ⧸ Subgroup.center (GL m F))) [μ.IsMulLeftInvariant]
    {K K₀ : Subgroup (GL m F)} (hKo : IsOpen (K : Set (GL m F))) (hle : K ≤ K₀)
    (hK₀ : IsCompact (K₀ : Set (GL m F)))
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : leviBlockScalar b a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) :
    ((blockScalarModulus F b a : ℝ≥0) : ℝ≥0∞) *
        μ (QuotientGroup.mk '' DoubleCoset.doubleCoset (blockScalar b a : GL m F) K₀ K₀) ≤
      K.relIndex K₀ * μ (QuotientGroup.mk '' (K₀ : Set (GL m F))) := by
  have hKc := hK₀.of_isClosed_subset (K.isClosed_of_isOpen hKo) hle
  have hi := Subgroup.relIndex_conjAct_smul_sup_le (Z := Subgroup.center (GL m F)) hKo hle hK₀
    (blockScalar b a : GL m F)
  rw [QuotientGroup.measure_image_mk_doubleCoset hK₀ (Subgroup.isOpen_mono hle hKo), ← mul_assoc]
  refine mul_le_mul_left ((mul_le_mul_right (Nat.cast_le.2 hi) _).trans_eq ?_) _
  rw [Nat.cast_mul, ← mul_assoc, coe_blockScalarModulus_mul_relIndex_eq_one hKo hKc hf ha, one_mul]

end TauCeti
