/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Topology.Algebra.MvPolynomial.Aeval
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# Mahler's compactness criterion for `GL_n` over the adeles

Let `K` be a number field with adele ring `𝔸`, and let `ι` be a finite type. For `y ∈ GL_ι(𝔸)` and a
neighbourhood `U` of `0` in `𝔸^ι`, say that `y` has no vectors in `U` if `y⁻¹ ξ ∉ U` for every
nonzero `ξ ∈ K^ι`. This file proves the adelic form of Mahler's criterion: a subset `S` of
`GL_ι(𝔸)` lies in `GL_ι(K) C` for some compact set `C` if and only if `|det y|` is bounded below by
a positive constant on `S` and, for some `U`, no `y ∈ S` has vectors in `U`
(`Matrix.GeneralLinearGroup.exists_isCompact_subset_range_map_mul_iff`).

If `y = γ k` with `γ ∈ GL_ι(K)` and `k ∈ C`, then `k (y⁻¹ ξ) = γ⁻¹ ξ` is a rational vector, and it
is small if `y⁻¹ ξ` is small, so it is `0` because `K` is discrete in `𝔸`. Conversely, reduction
theory (`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`)
writes `y⁻¹ Y = m D(x)` with `Y ∈ GL_ι(K)`, `m` in a fixed compact set and `D(x) = diag(2_∞ ^ x i)`.
If some `x j` is very negative, then the `j`-th column of `Y`, multiplied by a fixed nonzero element
of `K` that takes care of the finite places, is a vector of `y` in `U`. So every `x j` is bounded
below. Since `∑ j, x j` is bounded above, only finitely many `x` occur, and `y⁻¹ Y` lies in a
compact set.

The second part of the file gives a consequence of the absence of vectors in `U`, and a way to
prove it. By Minkowski's first theorem `|det y|` is then bounded above. And `y ∈ S` has no vectors
in some `U` if there are polynomials without constant term, not all vanishing at any nonzero
`ξ ∈ K^ι`, whose nonzero values `f(ξ)` stay away from `0` in the idele norm when `ξ` is replaced by
`y⁻¹ ξ`.

## Main results

* `Matrix.GeneralLinearGroup.exists_isCompact_subset_range_map_mul_iff`: **Mahler's criterion**.
* `Matrix.GeneralLinearGroup.exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero` and
  `Matrix.GeneralLinearGroup.exists_isCompact_forall_mem_range_map_mul`: its two directions.
* `Matrix.GeneralLinearGroup.exists_ideleNorm_det_le_of_forall_inv_mulVec_mem_eq_zero`: if `y` has
  no vectors in `U`, then `|det y|` is bounded above.
* `Matrix.GeneralLinearGroup.exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_aeval`: the
  criterion by polynomials.

## References

* K. Mahler, *On lattice points in `n`-dimensional star bodies I*, Proc. Roy. Soc. London Ser. A 187
  (1946), 151–187, for lattices in `ℝⁿ`.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30.
* R. Godement, *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 257 (1963), for
  the use of the criterion, and of invariant polynomials, in proofs of compactness.
-/

public section

open IsDedekindDomain Module NumberField Matrix MvPolynomial Set Topology
open scoped NumberField.AdeleRing NNReal Pointwise

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrices in `GL_ι(K) C` have no small vectors.** For a compact subset `C` of `GL_ι(𝔸_K)` there
is a neighbourhood `U` of `0` in `𝔸_K^ι` such that `y⁻¹ ξ ∉ U` for all `y ∈ GL_ι(K) C` and all
nonzero `ξ ∈ K^ι`. -/
theorem exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero {C : Set (GL ι 𝔸[K])}
    (hC : IsCompact C) :
    ∃ U ∈ 𝓝 (0 : ι → 𝔸[K]), ∀ y ∈ ((map (n := ι) (algebraMap K 𝔸[K])).range : Set (GL ι 𝔸[K])) * C,
      ∀ ξ : ι → K, (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  obtain ⟨N, hN, hN0⟩ := exists_mem_nhds_zero_eq_zero_of_algebraMap_mem K
  -- `k *ᵥ v` is small for `k ∈ C` when `v` is small
  have hnhds : ∀ᶠ v in 𝓝 (0 : ι → 𝔸[K]), ∀ k ∈ C,
      (k : Matrix ι ι 𝔸[K]) *ᵥ v ∈ Set.univ.pi fun _ ↦ N := by
    refine hC.eventually_forall_of_forall_eventually fun k _ ↦ ?_
    have hcont : Continuous fun p : (ι → 𝔸[K]) × GL ι 𝔸[K] ↦ (p.2 : Matrix ι ι 𝔸[K]) *ᵥ p.1 :=
      (Units.continuous_val.comp continuous_snd).matrix_mulVec continuous_fst
    refine hcont.continuousAt.preimage_mem_nhds (set_pi_mem_nhds finite_univ fun i _ ↦ ?_)
    simpa using hN
  refine ⟨_, hnhds, ?_⟩
  rintro _ ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ ξ hξ
  -- `γ⁻¹ ξ = k (y⁻¹ ξ)` is a rational vector with small coordinates, so it is `0`
  have h0 : (↑γ⁻¹ : Matrix ι ι K) *ᵥ ξ = 0 := by
    refine funext fun i ↦ hN0 _ ?_
    have h := hξ k hk i (mem_univ i)
    rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mulVec, ← map_inv] at h
    rwa [RingHom.map_mulVec]
  rw [← GeneralLinearGroup.mulVec_inv_mulVec γ ξ, h0, mulVec_zero]

/-- **Rescaling a compact set into a neighbourhood of `0`.** Let `U` be a neighbourhood of `0` and
`B` a compact set in `𝔸_K^ι`. If `e` is small enough and `y⁻¹ ξ ∉ U` for all nonzero `ξ ∈ K^ι`, then
also `2_∞ ^ (-e) y⁻¹ ξ ∉ B` for all nonzero `ξ ∈ K^ι`. The bound on `e` does not depend on `y`. -/
private theorem exists_forall_le_forall_twoInf_zpow_neg_mul_inv_mulVec_mem_eq_zero
    {U B : Set (ι → 𝔸[K])} (hU : U ∈ 𝓝 0) (hB : IsCompact B) :
    ∃ c : ℤ, ∀ e ≤ c, ∀ y : GL ι 𝔸[K],
      (∀ ξ : ι → K, (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0) →
      ∀ ξ : ι → K, (fun i ↦ ((twoInf K ^ (-e) : 𝔸[K]ˣ) : 𝔸[K]) *
        ((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i) ∈ B → ξ = 0 := by
  obtain ⟨r, hr, c, hc⟩ := exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem_pi hU hB
  refine ⟨c, fun e he y h0 ξ hξ ↦ (smul_eq_zero.1 (h0 (r • ξ) ?_)).resolve_left hr⟩
  rw [map_comp_smul (algebraMap K 𝔸[K]), mulVec_smul, Pi.smul_def]
  simpa only [_root_.zpow_neg, Units.mul_inv_cancel_left, smul_eq_mul] using hc e he _ hξ

/-- The case `c = 1` of `exists_isCompact_forall_mem_range_map_mul`. -/
private theorem exists_isCompact_forall_mem_range_map_mul_of_one_le {U : Set (ι → 𝔸[K])}
    (hU : U ∈ 𝓝 0) :
    ∃ C : Set (GL ι 𝔸[K]), IsCompact C ∧ ∀ y : GL ι 𝔸[K],
      1 ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ) →
      (∀ ξ : ι → K, (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0) →
      y ∈ ((map (n := ι) (algebraMap K 𝔸[K])).range : Set (GL ι 𝔸[K])) * C := by
  obtain ⟨M, c, hM, hred⟩ :=
    exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem (K := K) (ι := ι)
  -- the columns of the matrices in `M` form a compact set
  have hB : IsCompact (⋃ j, (fun A : GL ι 𝔸[K] ↦ (A : Matrix ι ι 𝔸[K]).col j) '' M) :=
    isCompact_iUnion fun j ↦ hM.image
      (continuous_pi fun i ↦ Units.continuous_val.matrix_elem i j)
  obtain ⟨b, hb⟩ := exists_forall_le_forall_twoInf_zpow_neg_mul_inv_mulVec_mem_eq_zero hU hB
  -- so the profiles of matrices without small vectors lie in a finite set
  have hfin : {x : ι → ℤ | (∀ i, b < x i) ∧ ∑ i, x i ≤ c}.Finite := by
    refine (Set.finite_Icc (fun _ : ι ↦ b) fun _ ↦ c - Fintype.card ι * b + b).subset
      fun x hx ↦ ⟨fun i ↦ (hx.1 i).le, fun i ↦ ?_⟩
    have h := Finset.single_le_sum (f := fun i ↦ x i - b) (fun i _ ↦ (sub_pos.2 (hx.1 i)).le)
      (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith [hx.2]
  refine ⟨(⋃ x ∈ {x : ι → ℤ | (∀ i, b < x i) ∧ ∑ i, x i ≤ c},
      (· * GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) '' M)⁻¹,
    (hfin.isCompact_biUnion fun x _ ↦ hM.image (continuous_mul_const _)).inv, fun y hy h0 ↦ ?_⟩
  obtain ⟨x, Y, hxY, hx⟩ := hred y
  refine mem_mul.2 ⟨_, ⟨Y, rfl⟩, (map (algebraMap K 𝔸[K]) Y)⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
  rw [Set.mem_inv, _root_.mul_inv_rev, inv_inv]
  refine mem_iUnion₂.2 ⟨x, ⟨fun j ↦ ?_, hx hy⟩, _, hxY, inv_mul_cancel_right _ _⟩
  -- otherwise the `j`-th column of `Y` is `0`
  by_contra! hj
  have hcol : (Y : Matrix ι ι K) *ᵥ Pi.single j 1 = 0 := by
    rw [mulVec_single_one]
    refine hb (x j) hj y h0 _ (mem_iUnion.2 ⟨j, _, hxY, funext fun i ↦ ?_⟩)
    exact coe_inv_mul_map_mul_inv_diagGL_twoInf_zpow_apply y Y x i j
  have h1 := congrFun (GeneralLinearGroup.inv_mulVec_mulVec Y (Pi.single j 1)) j
  rw [hcol, mulVec_zero] at h1
  simp at h1

/-- **Matrices without small vectors lie in `GL_ι(K) C`.** For a neighbourhood `U` of `0` in `𝔸_K^ι`
and `c > 0` there is a compact subset `C` of `GL_ι(𝔸_K)` such that `GL_ι(K) C` contains every `y`
with `|det y| ≥ c` and `y⁻¹ ξ ∉ U` for all nonzero `ξ ∈ K^ι`. -/
theorem exists_isCompact_forall_mem_range_map_mul {U : Set (ι → 𝔸[K])} (hU : U ∈ 𝓝 0) {c : ℝ}
    (hc : 0 < c) :
    ∃ C : Set (GL ι 𝔸[K]), IsCompact C ∧ ∀ y : GL ι 𝔸[K],
      c ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ) →
      (∀ ξ : ι → K, (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0) →
      y ∈ ((map (n := ι) (algebraMap K 𝔸[K])).range : Set (GL ι 𝔸[K])) * C := by
  -- multiplication by a scalar matrix `t = 2_∞ ^ N` makes the norm of the determinant at least `1`
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c⁻¹
    (one_lt_pow₀ (one_lt_two (α := ℝ)) (finrank_pos (R := ℚ) (M := K)).ne')
  set t : GL ι 𝔸[K] := GeneralLinearGroup.diagonal fun _ ↦ twoInf K ^ (N : ℤ)
  obtain ⟨C, hC, hmem⟩ := exists_isCompact_forall_mem_range_map_mul_of_one_le
    (U := ((t : Matrix ι ι 𝔸[K]) *ᵥ ·) ⁻¹' U) <|
      (Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.preimage_mem_nhds
        (by rwa [id, mulVec_zero])
  have hdet (y : GL ι 𝔸[K]) (hy : c ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ)) :
      1 ≤ ((ideleNorm (det (y * t)) : ℝ≥0) : ℝ) := by
    rcases isEmpty_or_nonempty ι with h | h
    · simp [Subsingleton.elim (y * t) 1]
    · rw [map_mul, map_mul, Units.val_mul, NNReal.coe_mul, coe_ideleNorm_det_diagGL_twoInf_zpow,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast]
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
        _ ≤ _ := by
          gcongr
          exact hN.le.trans (pow_le_pow_right₀ (one_le_pow₀ one_le_two)
            (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  refine ⟨(· * t⁻¹) '' C, hC.image (continuous_mul_const _), fun y hy h0 ↦ ?_⟩
  obtain ⟨γ, hγ, k, hk, hγk⟩ := mem_mul.1 <| hmem (y * t) (hdet y hy) fun ξ hξ ↦ h0 ξ (by
    rwa [mem_preimage, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec,
      GeneralLinearGroup.mulVec_inv_mulVec] at hξ)
  exact mem_mul.2 ⟨γ, hγ, _, mem_image_of_mem _ hk, by rw [← mul_assoc, hγk, mul_inv_cancel_right]⟩

/-- **Mahler's compactness criterion over the adeles.** A subset `S` of `GL_ι(𝔸_K)` lies in
`GL_ι(K) C` for a compact set `C` if and only if `|det y|` is bounded below by a positive constant
for `y ∈ S`, and there is a neighbourhood `U` of `0` in `𝔸_K^ι` such that `y⁻¹ ξ ∉ U` for all
`y ∈ S` and all nonzero `ξ ∈ K^ι`. -/
theorem exists_isCompact_subset_range_map_mul_iff {S : Set (GL ι 𝔸[K])} :
    (∃ C : Set (GL ι 𝔸[K]), IsCompact C ∧
      S ⊆ ((map (n := ι) (algebraMap K 𝔸[K])).range : Set (GL ι 𝔸[K])) * C) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, c ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ)) ∧
      ∃ U ∈ 𝓝 (0 : ι → 𝔸[K]), ∀ y ∈ S, ∀ ξ : ι → K,
        (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  refine ⟨fun ⟨C, hC, hS⟩ ↦ ⟨?_, ?_⟩, fun ⟨⟨c, hc, hdet⟩, U, hU, h0⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hcC⟩ := hC.exists_forall_le' (f := fun y ↦ ((ideleNorm (det y) : ℝ≥0) : ℝ))
      (continuous_coe_ideleNorm.comp GeneralLinearGroup.continuous_det).continuousOn (a := 0)
      fun y _ ↦ NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
    refine ⟨c, hc, fun y hy ↦ ?_⟩
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := hS hy
    simpa using hcC k hk
  · obtain ⟨U, hU, h0⟩ := exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero (K := K) hC
    exact ⟨U, hU, fun y hy ↦ h0 y (hS hy)⟩
  · obtain ⟨C, hC, hmem⟩ := exists_isCompact_forall_mem_range_map_mul (K := K) hU hc
    exact ⟨C, hC, fun y hy ↦ hmem y (hdet y hy) (h0 y hy)⟩

/-- **Minkowski's first theorem for matrices without small vectors.** For a neighbourhood `U` of `0`
in `𝔸_K^ι`, the idele norm `|det y|` is bounded above on the `y ∈ GL_ι(𝔸_K)` such that `y⁻¹ ξ ∉ U`
for all nonzero `ξ ∈ K^ι`. -/
theorem exists_ideleNorm_det_le_of_forall_inv_mulVec_mem_eq_zero {U : Set (ι → 𝔸[K])}
    (hU : U ∈ 𝓝 0) :
    ∃ R : ℝ, ∀ y : GL ι 𝔸[K],
      (∀ ξ : ι → K, (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0) →
      ((ideleNorm (det y) : ℝ≥0) : ℝ) ≤ R := by
  obtain ⟨c, hc⟩ := exists_forall_le_forall_twoInf_zpow_neg_mul_inv_mulVec_mem_eq_zero hU
    (isCompact_univ_pi fun _ : ι ↦ isCompact_closedAdeleBox K 1)
  set B : ℝ≥0 :=
    (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖NumberField.discr K‖₊) ^ Fintype.card ι
  set D : ℝ := ((2 : ℝ) ^ finrank ℚ K) ^ ∑ _i : ι, c
  refine ⟨B / D, fun y h0 ↦ (le_div_iff₀ (by positivity)).2 (le_of_not_gt fun hlt ↦ ?_)⟩
  -- by Minkowski's first theorem for `y 2_∞ ^ c`, some `ξ ≠ 0` has `2_∞ ^ (-c) y⁻¹ ξ` in the unit
  -- box
  obtain ⟨ξ, hξ0, hξ⟩ := exists_ne_zero_inv_mulVec_mem
    (y * GeneralLinearGroup.diagonal fun _ ↦ twoInf K ^ c) (by
      rw [← NNReal.coe_lt_coe, map_mul, map_mul, Units.val_mul, NNReal.coe_mul,
        coe_ideleNorm_det_diagGL_twoInf_zpow]
      exact hlt)
  refine hξ0 (hc c le_rfl y h0 ξ fun i hi ↦ adeleBox_subset_closedAdeleBox 1 ?_)
  have h := hξ i hi
  rwa [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, coe_inv_diagGL_twoInf_zpow,
    mulVec_diagonal] at h

/-- **Polynomials that exclude small vectors.** Let `S` be a subset of `GL_ι(𝔸_K)` and `P` a set of
polynomials over `K` without constant term, such that every nonzero `ξ ∈ K^ι` has `f(ξ) ≠ 0` for
some `f ∈ P`. Suppose that `f(y⁻¹ ξ)` is an idele of norm at least `δ > 0` whenever `f ∈ P`, `y ∈ S`
and `f(ξ) ≠ 0`. Then there is a neighbourhood `U` of `0` in `𝔸_K^ι` such that `y⁻¹ ξ ∉ U` for all
`y ∈ S` and all nonzero `ξ ∈ K^ι`. -/
theorem exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_aeval {S : Set (GL ι 𝔸[K])}
    {P : Set (MvPolynomial ι K)} {δ : ℝ} (hδ : 0 < δ) (hP : ∀ f ∈ P, constantCoeff f = 0)
    (hS : ∀ f ∈ P, ∀ y ∈ S, ∀ ξ : ι → K, eval ξ f ≠ 0 → ∃ u : 𝔸[K]ˣ,
      δ ≤ ((ideleNorm u : ℝ≥0) : ℝ) ∧
        aeval ((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) f = u)
    (hξ : ∀ ξ : ι → K, ξ ≠ 0 → ∃ f ∈ P, eval ξ f ≠ 0) :
    ∃ U ∈ 𝓝 (0 : ι → 𝔸[K]), ∀ y ∈ S, ∀ ξ : ι → K,
      (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  -- finitely many of the polynomials generate the same ideal as `P`
  obtain ⟨P', hP', hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset P |>.1
    (IsNoetherian.noetherian (Ideal.span P))
  -- an adele in `W` is not an idele of norm at least `δ`
  obtain ⟨W, hW, hWδ⟩ := Filter.mem_comap.1
    (tendsto_coe_ideleNorm_comap_nhds_zero (K := K) (Iio_mem_nhds hδ))
  refine ⟨⋂ f ∈ P', (fun v ↦ aeval v f) ⁻¹' W, (Filter.biInter_finset_mem _).2 fun f hf ↦ ?_,
    fun y hy ξ hyξ ↦ ?_⟩
  · refine (MvPolynomial.continuous_aeval f).continuousAt.preimage_mem_nhds ?_
    rwa [aeval_zero, hP f (hP' hf), map_zero]
  · by_contra hne
    obtain ⟨f, hf, hfξ⟩ := hξ ξ hne
    -- some polynomial of the finite family does not vanish at `ξ`
    obtain ⟨g, hg, hgξ⟩ : ∃ g ∈ P', eval ξ g ≠ 0 := by
      by_contra! h
      have hle : Ideal.span (P' : Set (MvPolynomial ι K)) ≤ RingHom.ker (eval ξ) :=
        Ideal.span_le.2 h
      exact hfξ (hle (hspan.le (Ideal.subset_span hf)))
    obtain ⟨u, hu, hgu⟩ := hS g (hP' hg) y hy ξ hgξ
    exact (hWδ (hgu ▸ mem_iInter₂.1 hyξ g hg : (u : 𝔸[K]) ∈ W)).not_ge hu

end Matrix.GeneralLinearGroup
