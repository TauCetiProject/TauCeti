/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.NumberTheory.LocalField.Haar.BlockScalarModulus
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Double cosets of principal congruence subgroups and the modulus character

Let `F` be a nonarchimedean local field, let `P = M N` be the parabolic subgroup of `GL m F` of the
block upper triangular matrices for a ranking `b : m → α` of the indices, and let `K` be the
principal congruence subgroup of level `𝓂[F] ^ r`. For a family `a` in the negative cone of the
block-scalar torus (`TauCeti.blockNegativeCone`), the block-scalar matrix `t` of `a` is positive
with respect to the Iwahori factorization of `K`. If `r ≠ 0`, the number `[K : K ∩ t K t⁻¹]` of left
cosets of `K` in `K t K` is therefore the inverse of the modulus `δ_P(a)`. The same number counts
the cosets modulo the centre of `GL m F`, so that `δ_P(a) vol(K t K) = vol(K)` for a left-invariant
measure on the quotient by the centre.

## Main results

* `TauCeti.blockScalar_mem_positiveSubmonoid`: the negative cone consists of positive elements.
* `TauCeti.blockScalarModulus_mul_relIndex`: `δ_P(a) [K : K ∩ t K t⁻¹] = 1`.
* `TauCeti.relIndex_conjAct_diagGL_smul_sup_center`: the index modulo the centre.
* `TauCeti.blockScalarModulus_mul_measure_image_mk_doubleCoset`: `δ_P(a) vol(K t K) = vol(K)`.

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
  rw [map_mul, hxu, ← map_inv, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_right_comm]
  -- The inclusion of `𝒪[F]` in `F` is the coercion.
  rw [Algebra.algebraMap_ofSubsemiring_apply]
  simp

/-- **The negative cone consists of positive elements**: the block-scalar matrix of a family in the
negative cone is positive with respect to every principal congruence subgroup. -/
theorem blockScalar_mem_positiveSubmonoid {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) (r : ℕ) :
    (⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ : leviSubgroup b F) ∈
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).positiveSubmonoid (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype := by
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Subgroup.subtype_apply, coe_blockScalar]
    exact diagGL_mul_mul_inv_mem_map_ker_inf (mem_blockNegativeCone_iff.1 ha) hu
  · have h := diagGL_mul_mul_inv_mem_map_ker_inf (c := fun i ↦ (a (b i))⁻¹) (fun i j hij ↦ by
      have h1 : b j < b i := hij
      simpa using inv_anti₀ ((normalizedAbsoluteValue F).pos (Units.ne_zero _))
        (mem_blockNegativeCone_iff.1 ha j i h1)) hu
    have h2 : GeneralLinearGroup.diagonal (fun i ↦ (a (b i))⁻¹) =
        (blockScalar b a : GL m F)⁻¹ := by rw [coe_blockScalar, ← map_inv]; rfl
    rwa [h2, inv_inv] at h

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
  rw [← conjModulus_blockScalar]
  refine Subgroup.conjModulus_mul_relIndex_eq_one_of_subset_mul ?_
    (hKc.inter_right (isClosed_unitriangularSubgroup F b))
    (hf.subset_mul_conjAct_smul hpos fun x hx ↦ ?_)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid hpos) _
  · rw [Subgroup.inf_subgroupOf_right]
    exact hKo.preimage continuous_subtypeVal
  · have h : Commute (⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ : leviSubgroup b F) x :=
      Subtype.ext (commute_blockScalar a x.property).eq
    rwa [mul_assoc, ← h.eq, inv_mul_cancel_left]

/-- The diagonal entries of an element of a principal congruence subgroup of positive level are
units congruent to `1`. -/
private theorem exists_units_eq_of_mem_ker {r : ℕ} (hr : r ≠ 0) {g : GL m 𝒪[F]}
    (hg : g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker) (i : m) :
    ∃ u : 𝒪[F]ˣ, (u : 𝒪[F]) = g i i ∧
      Units.map (Ideal.Quotient.mk (𝓂[F] ^ r) : 𝒪[F] →* 𝒪[F] ⧸ 𝓂[F] ^ r) u = 1 := by
  have h := (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 hg i i
  rw [one_apply_eq] at h
  have hu : IsUnit ((g : Matrix m m 𝒪[F]) i i) := by
    by_contra hn
    have h1 := sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hn) (Ideal.pow_le_self hr h)
    rw [sub_sub_cancel] at h1
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top h1
  refine ⟨hu.unit, rfl, Units.ext ?_⟩
  simpa using Ideal.Quotient.eq.2 h

/-- A scalar matrix which relates two diagonal entries of elements of a principal congruence
subgroup of positive level lies in this subgroup. -/
private theorem scalar_mem_map_ker {r : ℕ} (hr : r ≠ 0) {k x : GL m 𝒪[F]}
    (hk : k ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker)
    (hx : x ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker) {t : Fˣ} {i : m}
    (ht : algebraMap 𝒪[F] F (k i i) * t = algebraMap 𝒪[F] F (x i i)) :
    GeneralLinearGroup.scalar m t ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) := by
  obtain ⟨u, hu, hu1⟩ := exists_units_eq_of_mem_ker hr hk i
  obtain ⟨w, hw, hw1⟩ := exists_units_eq_of_mem_ker hr hx i
  have h : Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) (u⁻¹ * w) = t := by
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
    exact Units.ext (by simpa [hu, hw] using ht.symm)
  refine ⟨GeneralLinearGroup.scalar m (u⁻¹ * w), ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, GeneralLinearGroup.map_scalar, map_mul, map_inv, hu1,
      hw1]
    simp
  · rw [GeneralLinearGroup.map_scalar, h]

/-- A scalar matrix `t` with `|t ^ n| = 1`, where `n` is the size of the matrices, comes from a
scalar matrix over the ring of integers. -/
private theorem scalar_mem_map_ker_zero [Nonempty m] {t : Fˣ}
    (ht : normalizedAbsoluteValue F (t : F) ^ Fintype.card m = 1) :
    GeneralLinearGroup.scalar m t ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ 0))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) := by
  have h1 : normalizedAbsoluteValue F (t : F) = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le Fintype.card_ne_zero).1 ht
  obtain ⟨u, hu⟩ := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F)) (x := ⟨t,
      (mem_integer_iff_normalizedAbsoluteValue_le_one _).2 h1.le⟩)).2
        ((normalizedAbsoluteValue_eq_one_iff _).1 h1)
  refine ⟨GeneralLinearGroup.scalar m u, ?_, ?_⟩
  · refine (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun i j ↦ ?_
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · rw [GeneralLinearGroup.map_scalar]
    exact congrArg _ (Units.ext (congrArg Subtype.val hu))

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
    rcases eq_or_ne r 0 with rfl | hr
    · refine scalar_mem_map_ker_zero ?_
      have h1 := congrArg GeneralLinearGroup.det h
      rw [map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h1
      have h2 (g : GL m 𝒪[F]) : normalizedAbsoluteValue F
          (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap 𝒪[F] F) g) : F) = 1 := by
        rw [GeneralLinearGroup.map_det]
        exact normalizedAbsoluteValue_coe_unit (GeneralLinearGroup.det g)
      have h3 := congrArg (fun u : Fˣ ↦ normalizedAbsoluteValue F (u : F)) h1
      simp only [Units.val_mul, map_mul, h2, one_mul] at h3
      rw [← h3, GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, map_pow]
    obtain ⟨i⟩ := h0
    refine scalar_mem_map_ker hr hk hx (i := i) ?_
    have h1 := congrArg (fun g : GL m F ↦ (g : Matrix m m F) i i) h
    rw [← map_inv, ← diagGL_const] at h1
    simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, GeneralLinearGroup.map_apply] at h1
    rw [← h1, mul_right_comm _ _ ((c⁻¹ i : Fˣ) : F)]
    simp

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
theorem blockScalarModulus_mul_measure_image_mk_doubleCoset [MeasurableSpace (GL m F)]
    [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]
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
  rw [QuotientGroup.measure_image_mk_doubleCoset (isOpen_map_ker_map_quotientMk r)
    (isCompact_map_ker_map_quotientMk r), ← mul_assoc, coe_blockScalar,
    relIndex_conjAct_diagGL_smul_sup_center r, ← coe_blockScalar, h, one_mul]

end TauCeti
