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
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

/-!
# Double cosets of principal congruence subgroups and the modulus character

Let `F` be a nonarchimedean local field, let `P = M N` be the parabolic subgroup of `GL m F` of the
block upper triangular matrices for a ranking `b : m → α` of the indices, and let `K` be the
principal congruence subgroup of level `𝓂[F] ^ r`. For a family `a` in the negative cone of the
block-scalar torus (`TauCeti.blockNegativeCone`), conjugation by the block-scalar matrix `t` of `a`
maps `K ∩ N` into itself, and conjugation by `t⁻¹` maps the intersection of `K` with the opposite
unipotent radical into itself. If `r ≠ 0`, then `K` has an Iwahori factorization, and the number
`[K : K ∩ t K t⁻¹]` of left cosets of `K` in `K t K` is therefore the inverse of the modulus
`δ_P(a)`. The same number counts the cosets modulo the centre of `GL m F`, so that
`δ_P(a) vol(K t K) = vol(K)` for a left-invariant measure on the quotient by the centre.

## Main results

* `TauCeti.blockScalar_mem_positiveSubmonoid`: the negative cone consists of positive elements.
* `TauCeti.blockScalarModulus_mul_relIndex`: `δ_P(a) [K : K ∩ t K t⁻¹] = 1`.
* `TauCeti.relIndex_conjAct_diagGL_smul_sup_center`: the index modulo the centre.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset`:
  `δ_P(a) vol(K t K) = vol(K)`.
* `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_le`:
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

/-- If `|c i| ≤ |c j|` whenever `b i < b j`, then conjugation by the diagonal matrix of `c` maps the
intersection of a principal congruence subgroup with the unipotent radical into itself. -/
theorem diagGL_mul_mul_inv_mem_map_ker_inf {c : m → Fˣ}
    (hc : ∀ i j, b i < b j →
      normalizedAbsoluteValue F (c i : F) ≤ normalizedAbsoluteValue F (c j : F)) {r : ℕ}
    {u : GL m F}
    (hu : u ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) ⊓ unitriangularSubgroup b F) :
    GeneralLinearGroup.diagonal c * u * (GeneralLinearGroup.diagonal c)⁻¹ ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) ⊓ unitriangularSubgroup b F := by
  obtain ⟨huK, huN⟩ := hu
  have hN : GeneralLinearGroup.diagonal c * u * (GeneralLinearGroup.diagonal c)⁻¹ ∈
      unitriangularSubgroup b F :=
    (Subgroup.mem_normalizer_iff.1 (leviSubgroup_le_normalizer_unitriangularSubgroup F b
      (diagGL_mem_leviSubgroup b c)) u).1 huN
  refine ⟨(mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hN).2 fun i j hij ↦ ?_, hN⟩
  obtain ⟨x, hx, hxu⟩ := (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup huN).1 huK hij
  have hy : (c i : F) * (c j : F)⁻¹ ∈ 𝒪[F] := by
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hc i j hij) zero_le
  refine ⟨⟨_, hy⟩ * x, Ideal.mul_mem_left _ _ hx, ?_⟩
  rw [map_mul, hxu, diagGL_mul_mul_inv_apply, Algebra.algebraMap_ofSubsemiring_apply,
    Units.val_inv_eq_inv_val, mul_right_comm]

/-- **The negative cone consists of positive elements**: the block-scalar matrix of a family in the
negative cone is positive with respect to every principal congruence subgroup. -/
theorem blockScalar_mem_positiveSubmonoid {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) (r : ℕ) :
    leviBlockScalar b a ∈
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).positiveSubmonoid (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype := by
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Subgroup.subtype_apply, coe_leviBlockScalar, coe_blockScalar]
    exact diagGL_mul_mul_inv_mem_map_ker_inf (mem_blockNegativeCone_iff.1 ha) hu
  · have h := diagGL_mul_mul_inv_mem_map_ker_inf (c := fun i ↦ (a (b i))⁻¹) (fun i j hij ↦ by
      have h1 : b j < b i := hij
      simpa using inv_anti₀ ((normalizedAbsoluteValue F).pos (Units.ne_zero _))
        (mem_blockNegativeCone_iff.1 ha j i h1)) hu
    have h2 : GeneralLinearGroup.diagonal (fun i ↦ (a (b i))⁻¹) =
        (GeneralLinearGroup.diagonal fun i ↦ a (b i))⁻¹ :=
      map_inv GeneralLinearGroup.diagonal fun i ↦ a (b i)
    rw [h2, inv_inv] at h
    rwa [Subgroup.subtype_apply, coe_leviBlockScalar, coe_blockScalar]

/-- **The index of a conjugate of a principal congruence subgroup.** For a family `a` in the
negative cone with block-scalar matrix `t`, and a principal congruence subgroup `K` of positive
level, `δ_P(a) [K : K ∩ t K t⁻¹] = 1`. -/
theorem blockScalarModulus_mul_relIndex {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) {r : ℕ}
    (hr : r ≠ 0) :
    blockScalarModulus F b a *
      (ConjAct.toConjAct (blockScalar b a : GL m F) •
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).relIndex
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) = 1 := by
  have hJ : 𝓂[F] ^ r ≤ Ring.jacobson 𝒪[F] :=
    (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  have hpos := blockScalar_mem_positiveSubmonoid ha r
  have hf := hasIwahoriFactorization_map_ker_map_quotientMk (L := F) (b := b) hJ
  have hKo := isOpen_map_ker_map_quotientMk (I := m) (F := F) r
  have hKc := isCompact_map_ker_map_quotientMk (I := m) (F := F) r
  -- The remaining argument only uses these four properties of the congruence subgroup.
  generalize (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
    (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) = K at hpos hf hKo hKc ⊢
  have hmem : (leviBlockScalar b a : GL m F) ∈
      Subgroup.normalizer (unitriangularSubgroup b F : Set (GL m F)) :=
    leviSubgroup_le_normalizer_unitriangularSubgroup F b (leviBlockScalar b a).property
  have h := Subgroup.conjModulus_mul_relIndex_eq_one_of_subset_mul
    (by rw [Subgroup.inf_subgroupOf_right]; exact hKo.preimage continuous_subtypeVal)
    (hKc.inter_right (isClosed_unitriangularSubgroup F b))
    (hf.subset_mul_conjAct_smul hpos fun _ ↦ inv_leviBlockScalar_mul_mul_mem a)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid hpos) hmem
  have ht : (⟨leviBlockScalar b a, hmem⟩ :
      Subgroup.normalizer (unitriangularSubgroup b F : Set (GL m F))) =
        Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
          (blockScalar b a) := Subtype.ext (coe_leviBlockScalar a)
  rw [← conjModulus_blockScalar, ← ht, ← coe_leviBlockScalar]
  exact h

/-- The scalar matrix of an element of the unit filtration of depth `r` lies in the principal
congruence subgroup of level `𝓂[F] ^ r`. -/
private theorem scalar_mem_map_ker_of_mem_unitFiltration [Nonempty m] {r : ℕ} {t : Fˣ}
    (ht : t ∈ unitFiltration F r) :
    GeneralLinearGroup.scalar m t ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) := by
  obtain ⟨u, hu, hut⟩ := mem_unitFiltration_iff_exists.1 ht
  refine ⟨GeneralLinearGroup.scalar m u,
    (GeneralLinearGroup.scalar_mem_ker_map_quotientMk_iff m _ u).2 hu, ?_⟩
  rw [GeneralLinearGroup.map_scalar]
  exact congrArg _ (Units.ext hut)

/-- The diagonal entries of an element of a principal congruence subgroup of level `r ≠ 0` lie in
the unit filtration of depth `r`. -/
private theorem exists_mem_unitFiltration_eq_of_mem_ker {r : ℕ} (hr : r ≠ 0) {g : GL m 𝒪[F]}
    (hg : g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker) (i : m) :
    ∃ u ∈ unitFiltration F r, (u : F) = algebraMap 𝒪[F] F (g i i) := by
  have hu := isUnit_apply_self_of_mem_ker_map_quotientMk
    ((Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge) hg i
  refine ⟨Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) hu.unit,
    mem_unitFiltration_iff_exists.2 ⟨hu.unit, ?_, rfl⟩, rfl⟩
  simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 hg i i

/-- If `c k c⁻¹ z = x` for elements `k` and `x` of a principal congruence subgroup, a diagonal
matrix `c` and a central matrix `z`, then `z` lies in this subgroup. -/
private theorem mem_map_ker_of_mem_center {r : ℕ} (c : m → Fˣ) {k x : GL m 𝒪[F]}
    (hk : k ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker)
    (hx : x ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker)
    {z : GL m F} (hz : z ∈ Subgroup.center (GL m F))
    (h : GeneralLinearGroup.diagonal c * GeneralLinearGroup.map (algebraMap 𝒪[F] F) k *
      (GeneralLinearGroup.diagonal c)⁻¹ * z = GeneralLinearGroup.map (algebraMap 𝒪[F] F) x) :
    z ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) := by
  cases isEmpty_or_nonempty m with
  | inl _ => exact Subsingleton.elim 1 z ▸ one_mem _
  | inr h0 =>
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨t, rfl⟩ := hz
    refine scalar_mem_map_ker_of_mem_unitFiltration ?_
    rcases eq_or_ne r 0 with rfl | hr
    · -- At level `0`, compare the absolute values of the determinants.
      have h1 := congrArg GeneralLinearGroup.det h
      rw [map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h1
      have h2 (g : GL m 𝒪[F]) : normalizedAbsoluteValue F
          (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap 𝒪[F] F) g) : F) = 1 := by
        rw [GeneralLinearGroup.map_det]
        exact normalizedAbsoluteValue_coe_unit (GeneralLinearGroup.det g)
      have h3 := congrArg (fun u : Fˣ ↦ normalizedAbsoluteValue F (u : F)) h1
      simp only [Units.val_mul, map_mul, h2, one_mul, GeneralLinearGroup.det_scalar,
        Units.val_pow_eq_pow_val, map_pow] at h3
      exact (mem_unitFiltration_zero t).2 <| (normalizedAbsoluteValue_eq_one_iff _).1 <|
        (pow_eq_one_iff_of_nonneg zero_le Fintype.card_ne_zero).1 h3
    · -- At positive level, compare the entries at `(i, i)`.
      obtain ⟨i⟩ := h0
      obtain ⟨u, hu, huk⟩ := exists_mem_unitFiltration_eq_of_mem_ker hr hk i
      obtain ⟨w, hw, hwx⟩ := exists_mem_unitFiltration_eq_of_mem_ker hr hx i
      have h1 := congrArg (fun g : GL m F ↦ (g : Matrix m m F) i i) h
      simp only [Units.val_mul _ (GeneralLinearGroup.scalar m t : GL m F),
        GeneralLinearGroup.coe_scalar, scalar_apply, Matrix.mul_diagonal,
        diagGL_mul_mul_inv_apply_self, GeneralLinearGroup.map_apply, ← huk, ← hwx] at h1
      have h2 : t = u⁻¹ * w := eq_inv_mul_of_mul_eq (Units.ext h1)
      exact h2 ▸ mul_mem (inv_mem hu) hw

/-- For a diagonal matrix `c` and a principal congruence subgroup `K`, the index of `K ∩ c K c⁻¹` in
`K` does not change when `c K c⁻¹` is enlarged by the centre. -/
theorem relIndex_conjAct_diagGL_smul_sup_center (r : ℕ) (c : m → Fˣ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal c) •
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) ⊔ Subgroup.center (GL m F)).relIndex
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal c) •
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).relIndex
        ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
          (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) := by
  refine Subgroup.relIndex_conjAct_smul_sup_center ?_
  rintro _ ⟨k, hk, rfl⟩ z hz ⟨x, hx, hxz⟩
  exact mem_map_ker_of_mem_center c hk hx hz hxz.symm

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
  have h := congrArg (fun q : ℚ≥0 ↦ ((q : ℝ≥0) : ℝ≥0∞)) (blockScalarModulus_mul_relIndex ha hr)
  simp only [NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_one, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_one] at h
  rw [QuotientGroup.measure_image_mk_doubleCoset (isCompact_map_ker_map_quotientMk r)
    (isOpen_map_ker_map_quotientMk r), ← mul_assoc, coe_blockScalar,
    relIndex_conjAct_diagGL_smul_sup_center r, ← coe_blockScalar, h, one_mul]

/-- **The volume of a double coset of `GL m 𝒪[F]` modulo the centre.** For a family `a` in the
negative cone with block-scalar matrix `t`, `K₀ = GL m 𝒪[F]`, a principal congruence subgroup `K` of
positive level and a left-invariant measure on the quotient of `GL m F` by its centre,
`δ_P(a) vol(K₀ t K₀) ≤ [K₀ : K] vol(K₀)`. -/
theorem _root_.MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_le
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
  have h := congrArg (fun q : ℚ≥0 ↦ ((q : ℝ≥0) : ℝ≥0∞)) (blockScalarModulus_mul_relIndex ha hr)
  simp only [NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_one, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_one] at h
  have hle := Subgroup.relIndex_conjAct_smul_sup_le (Z := Subgroup.center (GL m F))
    (isOpen_map_ker_map_quotientMk (I := m) (F := F) r) (Subgroup.map_le_range _ _) hK₀
    (blockScalar b a : GL m F)
  rw [QuotientGroup.measure_image_mk_doubleCoset hK₀
    (HeckeRing.GLn.isOpen_integralGL_integer F m), ← mul_assoc]
  refine mul_le_mul_left ?_ _
  refine (mul_le_mul_right (Nat.cast_le.2 hle) _).trans_eq ?_
  rw [Nat.cast_mul, ← mul_assoc, h, one_mul]

end TauCeti
