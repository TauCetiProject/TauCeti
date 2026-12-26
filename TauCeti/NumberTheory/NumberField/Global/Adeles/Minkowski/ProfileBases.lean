/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices

/-!
# The rational bases of a given dyadic profile

Let `K` be a number field of degree `d`, `ι` a finite type and `D(x) = diag(2_∞ ^ x i)` the dyadic
diagonal matrix of `x ∈ ℤ^ι`. For a set `M ⊆ GL_ι(𝔸_K)`, a *basis of profile `x` at
`y ∈ GL_ι(𝔸_K)`* is a matrix `Y ∈ GL_ι(K)` with `y⁻¹ Y D(x)⁻¹ ∈ M`
(`Matrix.GeneralLinearGroup.profileBases`). Reduction theory
(`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`) gives
one compact `M` for which every `y` has a basis of some profile.

This file counts these bases. For compact `M` they are finite in number, and one basis of profile
`x` gives many for a larger compact set: at least a constant times
`2 ^ (d * ∑ i, ∑ j, max (x i - x j) 0)`. If column `j` of `Y` is longer than column `i`, one may add
to it any integral multiple of column `i` that is not too long, and Minkowski's first theorem
counts the choices. Dividing by this number of bases is what makes the integral of a count of
rational points over an arithmetic quotient converge.

## Main definitions

* `Matrix.GeneralLinearGroup.profileBases`: the bases of profile `x` at `y` for the set `M`.

## Main results

* `Matrix.GeneralLinearGroup.profileBases_map_mul`: the bases at `γ y`, for `γ ∈ GL_ι(K)`, are the
  products `γ Y` with `Y` a basis at `y`. So their number is a function on `GL_ι(K) \ GL_ι(𝔸_K)`
  (`Matrix.GeneralLinearGroup.encard_profileBases_map_mul`).
* `Matrix.GeneralLinearGroup.finite_profileBases`: they are finite in number if `M` is compact.
* `Matrix.GeneralLinearGroup.exists_isCompact_forall_two_pow_le_mul_encard_profileBases`: the lower
  bound for their number.
* `Matrix.GeneralLinearGroup.exists_encard_setOf_inv_mul_map_mem_le`: at a point with a basis of
  profile `x`, an upper bound for the number of rational matrices `ξ` with `y⁻¹ ξ` in a compact set.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* Adapted from `New.Core.profileBases` in `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` and
  `New.Core.two_pow_sq_le_encard_profileBases` and `New.Space.exists_encard_le_of_mem_profileBases`
  in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean), stated there for CM fields; here `K` is any
  number field.
-/

public section

noncomputable section

open Module NumberField Matrix Set TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal ENNReal Pointwise

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **rational bases of profile `x`** at `y ∈ GL_ι(𝔸_K)`, for a set `M ⊆ GL_ι(𝔸_K)`: the
`Y ∈ GL_ι(K)` with `y⁻¹ Y D(x)⁻¹ ∈ M`, where `D(x)` is the diagonal matrix with entries
`2_∞ ^ x i`. -/
def profileBases (M : Set (GL ι 𝔸[K])) (x : ι → ℤ) (y : GL ι 𝔸[K]) : Set (GL ι K) :=
  {Y | y⁻¹ * map (algebraMap K 𝔸[K]) Y *
    (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ ∈ M}

/-- `Y` is a basis of profile `x` at `y` for `M` exactly when `y⁻¹ Y D(x)⁻¹ ∈ M`. -/
@[simp]
theorem mem_profileBases {M : Set (GL ι 𝔸[K])} {x : ι → ℤ} {y : GL ι 𝔸[K]} {Y : GL ι K} :
    Y ∈ profileBases M x y ↔ y⁻¹ * map (algebraMap K 𝔸[K]) Y *
      (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ ∈ M :=
  Iff.rfl

/-- A larger set `M` has more bases of each profile. -/
@[gcongr]
theorem profileBases_mono {M N : Set (GL ι 𝔸[K])} (h : M ⊆ N) (x : ι → ℤ) (y : GL ι 𝔸[K]) :
    profileBases M x y ⊆ profileBases N x y :=
  fun _ hY ↦ h hY

/-- Left translation of the point by `γ ∈ GL_ι(K)` translates its bases of profile `x` by `γ`. -/
theorem profileBases_map_mul (M : Set (GL ι 𝔸[K])) (x : ι → ℤ) (γ : GL ι K) (y : GL ι 𝔸[K]) :
    profileBases M x (map (algebraMap K 𝔸[K]) γ * y) = γ • profileBases M x y := by
  ext Y
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_profileBases, map_mul, map_inv,
    _root_.mul_inv_rev, mul_assoc]

/-- The matrix `Y` is a basis of profile `x` at `γ y`, for `γ ∈ GL_ι(K)`, exactly when `γ⁻¹ Y` is
one at `y`. -/
theorem mem_profileBases_map_mul {M : Set (GL ι 𝔸[K])} {x : ι → ℤ} {γ : GL ι K}
    {y : GL ι 𝔸[K]} {Y : GL ι K} :
    Y ∈ profileBases M x (map (algebraMap K 𝔸[K]) γ * y) ↔ γ⁻¹ * Y ∈ profileBases M x y := by
  rw [profileBases_map_mul, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The number of bases of profile `x` at `y` depends only on the class of `y` in
`GL_ι(K) \ GL_ι(𝔸_K)`. -/
@[simp]
theorem encard_profileBases_map_mul (M : Set (GL ι 𝔸[K])) (x : ι → ℤ) (γ : GL ι K)
    (y : GL ι 𝔸[K]) :
    (profileBases M x (map (algebraMap K 𝔸[K]) γ * y)).encard = (profileBases M x y).encard := by
  rw [profileBases_map_mul, Set.encard_smul_set]

/-- For a compact set `M` there are finitely many bases of a given profile at a given point. -/
theorem finite_profileBases {M : Set (GL ι 𝔸[K])} (hM : IsCompact M) (x : ι → ℤ)
    (y : GL ι 𝔸[K]) : (profileBases M x y).Finite := by
  have hC : IsCompact ((fun A : GL ι 𝔸[K] ↦ ((y * A *
      GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K])) '' M) :=
    hM.image (Units.continuous_val.comp (by fun_prop))
  refine ((finite_setOf_map_mem_of_isCompact hC).preimage Units.val_injective.injOn).subset
    fun Y hY ↦ ⟨_, mem_profileBases.1 hY, ?_⟩
  simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
  ext i j
  simp

/-- Let `ξ (i, j) ∈ K` be integral, and smaller than `2 ^ max (x j - x i) 0` at the infinite places.
Then `1 + ξ` has determinant `1`, and the entries of `D(x) (1 + ξ) D(x)⁻¹` lie in the closed unit
box. -/
private theorem exists_det_eq_one_forall_diagGL_mul_mul_inv_mem {x : ι → ℤ} {ξ : ι × ι → K}
    (hξ : ∀ p : ι × ι, ((twoInf K ^ (-((x p.2 - x p.1).toNat : ℤ)) : 𝔸[K]ˣ) : 𝔸[K]) *
      algebraMap K 𝔸[K] (ξ p) ∈ adeleBox K 1) :
    ∃ A : GL ι K, det A = 1 ∧ (∀ i j, (A : Matrix ι ι K) i j = (1 : Matrix ι ι K) i j + ξ (i, j)) ∧
      ∀ i j, (((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) * map (algebraMap K 𝔸[K]) A *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j ∈
          closedAdeleBox K 1 := by
  -- an integer smaller than `1` at every infinite place is `0`
  have hzero (i j : ι) (hij : x j ≤ x i) : ξ (i, j) = 0 := by
    have h : algebraMap K 𝔸[K] (ξ (i, j)) ∈ adeleBox K 1 := by
      simpa [Int.toNat_of_nonpos (sub_nonpos.2 hij)] using hξ (i, j)
    obtain ⟨h_inf, h_fin⟩ := mem_adeleBox.1 h
    exact eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles
      (by simpa only [NNReal.coe_one] using h_inf) h_fin
  -- so `1 + ξ` is unitriangular for the order of the `x i`
  have hdet : (1 + Matrix.of fun i j ↦ ξ (i, j)).det = 1 := by
    refine BlockUnitriangular.det_eq_one (b := x) (blockUnitriangular_iff.2 ⟨fun i j hij ↦ ?_,
      fun i j hij ↦ ?_⟩)
    · have hne : i ≠ j := by rintro rfl; exact hij.false
      simp [hne, hzero i j hij.le]
    · simp [hzero i j hij.ge]
  have hunit : IsUnit (1 + Matrix.of fun i j ↦ ξ (i, j)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hdet])
  have hentry (i j : ι) : (hunit.unit : Matrix ι ι K) i j = (1 : Matrix ι ι K) i j + ξ (i, j) := by
    simp [IsUnit.unit_spec]
  refine ⟨hunit.unit, Units.ext ?_, hentry, fun i j ↦ ?_⟩
  · rw [GeneralLinearGroup.val_det_apply, IsUnit.unit_spec, hdet, Units.val_one]
  rw [diagGL_mul_mul_inv_apply, GeneralLinearGroup.map_apply, hentry, mul_right_comm]
  simp only [← _root_.zpow_neg, ← Units.val_mul, ← _root_.zpow_add, ← sub_eq_add_neg]
  obtain rfl | hne := eq_or_ne i j
  · rw [hzero i i le_rfl, sub_self]
    refine mem_closedAdeleBox.2 ⟨fun w ↦ ?_, ?_⟩
    · rw [norm_fst_twoInf_zpow_mul_algebraMap_apply]
      simp
    · rw [snd_twoInf_zpow_mul]
      simp [one_mem]
  rw [Matrix.one_apply_ne hne, zero_add]
  obtain hij | hij := le_total (x j) (x i)
  · rw [hzero i j hij]
    simp [zero_mem]
  · have h := adeleBox_subset_closedAdeleBox 1 (hξ (i, j))
    rwa [Int.toNat_of_nonneg (sub_nonneg.2 hij), neg_sub] at h

/-- **One basis of profile `x` gives many.** For a compact set `M ⊆ GL_ι(𝔸_K)` there is a compact
set `N` such that, whenever `y` has a basis of profile `x` for `M`, the number of bases of profile
`x` at `y` for `N` is at least `2 ^ (d * ∑ i, ∑ j, max (x i - x j) 0)` divided by
`(2 ^ r √|disc K|) ^ (n ^ 2)`, where `d = [K : ℚ]`, `r` is the number of infinite places and
`n` the cardinality of `ι`. -/
theorem exists_isCompact_forall_two_pow_le_mul_encard_profileBases {M : Set (GL ι 𝔸[K])}
    (hM : IsCompact M) :
    ∃ N : Set (GL ι 𝔸[K]), IsCompact N ∧
      ∀ (x : ι → ℤ) (y : GL ι 𝔸[K]), (profileBases M x y).Nonempty →
        (2 : ℝ≥0∞) ^ (finrank ℚ K * ∑ i, ∑ j, (x i - x j).toNat) ≤
          ((2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^
            (Fintype.card ι * Fintype.card ι) * (profileBases N x y).encard := by
  refine ⟨M * {A : GL ι 𝔸[K] | (A : Matrix ι ι 𝔸[K]) ∈ (closedAdeleBox K 1).matrix ∧
    1 ≤ ((ideleNorm (det A) : ℝ≥0) : ℝ)}, hM.mul (isCompact_setOf_mem_and_le_ideleNorm_det
      (isCompact_closedAdeleBox K 1).matrix one_pos), ?_⟩
  rintro x y ⟨Y, hY⟩
  -- the rational matrices `ξ` with `ξ (i, j)` integral, and smaller than `2 ^ max (x j - x i) 0`
  -- at the infinite places, are counted by Minkowski's first theorem for the diagonal matrix `D`
  let e : ι × ι → ℤ := fun p ↦ ((x p.2 - x p.1).toNat : ℤ)
  let D : GL (ι × ι) 𝔸[K] := GeneralLinearGroup.diagonal fun p ↦ twoInf K ^ e p
  have hdet : (ideleNorm (det D) : ℝ≥0) =
      2 ^ (finrank ℚ K * ∑ i, ∑ j, (x i - x j).toNat) := by
    have hsum : ∑ p, e p = ((∑ i, ∑ j, (x i - x j).toNat : ℕ) : ℤ) := by
      simp only [e, Fintype.sum_prod_type, Nat.cast_sum]
      exact Finset.sum_comm
    rw [← NNReal.coe_inj, coe_ideleNorm_det_diagGL_twoInf_zpow, hsum, zpow_natCast, ← pow_mul,
      NNReal.coe_pow, NNReal.coe_ofNat]
  calc (2 : ℝ≥0∞) ^ (finrank ℚ K * ∑ i, ∑ j, (x i - x j).toNat)
    _ = ((ideleNorm (det D) : ℝ≥0) : ℝ≥0∞) := by rw [hdet, ENNReal.coe_pow, ENNReal.coe_ofNat]
    _ ≤ _ := ideleNorm_det_le_mul_encard D
    _ ≤ _ := by
      rw [Fintype.card_prod]
      gcongr
      -- each such `ξ` gives the basis `Y (1 + ξ)`, and is `Y⁻¹ (Y (1 + ξ)) - 1`
      refine (Set.encard_le_encard (t := (fun (Z : GL ι K) (p : ι × ι) ↦
        ((Y⁻¹ * Z : GL ι K) : Matrix ι ι K) p.1 p.2 - (1 : Matrix ι ι K) p.1 p.2) '' _)
          fun ξ hξ ↦ ?_).trans (Set.encard_image_le _ _)
      obtain ⟨A, hdetA, hA, hbox⟩ := exists_det_eq_one_forall_diagGL_mul_mul_inv_mem (x := x)
        (ξ := ξ) fun p ↦ by
          simpa [D, e, ← map_inv, mulVec_diagonal, ← _root_.zpow_neg] using mem_univ_pi.1 hξ p
      refine ⟨Y * A, ?_, funext fun p ↦ by simp [hA]⟩
      rw [mem_profileBases, map_mul, show ∀ a b c d : GL ι 𝔸[K], a * (b * c) * d⁻¹ =
        a * b * d⁻¹ * (d * c * d⁻¹) from fun a b c d ↦ by group]
      exact Set.mul_mem_mul (mem_profileBases.1 hY)
        (Set.mem_ofPred.2 ⟨Set.mem_matrix.2 hbox, by simp [GeneralLinearGroup.map_det, hdetA]⟩)

/-- **Rational matrices near a point with a basis of given profile.** For compact sets
`M ⊆ GL_n(𝔸)` and `Ω` of adelic `n × t` matrices there is a constant `C` with the following
property: if `y` has a rational basis of profile `x` for `M`, then at most
`C * 4 ^ (f * t * ∑ i, max (-x i) 0)` rational matrices `ξ` have `y⁻¹ ξ ∈ Ω`, where `f` is the
number of infinite places. -/
theorem exists_encard_setOf_inv_mul_map_mem_le {τ : Type*} [Fintype τ] {M : Set (GL ι 𝔸[K])}
    (hM : IsCompact M) {Ω : Set (Matrix ι τ 𝔸[K])} (hΩ : IsCompact Ω) :
    ∃ C : ℕ, ∀ (x : ι → ℤ) (y : GL ι 𝔸[K]),
      (profileBases M x y).Nonempty →
        {ξ : Matrix ι τ K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *
          ξ.map (algebraMap K 𝔸[K]) ∈ Ω}.encard ≤
          (C * 4 ^ (Fintype.card (InfinitePlace K) *
            (Fintype.card τ * ∑ i, (-x i).toNat)) : ℕ) := by
  -- the row `i` of `Y⁻¹ ξ` is `2_∞ ^ (-x i)` times the row `i` of `A⁻¹ η`, for `A ∈ M`, `η ∈ Ω`
  have hB : IsCompact ((fun (q : GL ι 𝔸[K] × Matrix ι τ 𝔸[K]) (p : ι × τ) ↦
      (((q.1⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) * q.2) p.1 p.2) '' (M ×ˢ Ω)) := by
    refine (hM.prod hΩ).image (continuous_pi fun p ↦ Continuous.matrix_elem ?_ _ _)
    exact (Units.continuous_coe_inv.comp continuous_fst).matrix_mul continuous_snd
  obtain ⟨C, hC⟩ := exists_encard_setOf_twoInf_zpow_mul_mem_le_four_pow hB
  refine ⟨C, fun x y ⟨Y, hY⟩ ↦ ?_⟩
  refine (Set.encard_le_encard_of_injOn (f := fun (ξ : Matrix ι τ K) (p : ι × τ) ↦
    (((Y⁻¹ : GL ι K) : Matrix ι ι K) * ξ) p.1 p.2) ?_ ?_).trans
      ((hC fun p ↦ -x p.1).trans_eq ?_)
  · intro ξ hξ
    refine ⟨(_, _), ⟨mem_profileBases.1 hY, hξ⟩, funext fun p ↦ ?_⟩
    have h : (((y⁻¹ * map (algebraMap K 𝔸[K]) Y *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹)⁻¹ : GL ι 𝔸[K]) :
          Matrix ι ι 𝔸[K]) * (((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *
            ξ.map (algebraMap K 𝔸[K])) =
        diagonal (fun i ↦ ((twoInf K ^ x i : 𝔸[K]ˣ) : 𝔸[K])) *
          (((Y⁻¹ : GL ι K) : Matrix ι ι K) * ξ).map (algebraMap K 𝔸[K]) := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Matrix.map_mul, ← Matrix.mul_assoc]
      congr 1
      have : (y⁻¹ * map (algebraMap K 𝔸[K]) Y *
          (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹)⁻¹ * y⁻¹ =
          (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) *
            map (algebraMap K 𝔸[K]) Y⁻¹ := by
        rw [map_inv]
        group
      exact congrArg Units.val this
    have h' := congrArg (fun A : Matrix ι τ 𝔸[K] ↦ A p.1 p.2) h
    simp only [diagonal_mul, map_apply] at h'
    simpa only [neg_neg] using h'
  · intro ξ _ ξ' _ h
    have h' : ((Y⁻¹ : GL ι K) : Matrix ι ι K) * ξ = ((Y⁻¹ : GL ι K) : Matrix ι ι K) * ξ' :=
      Matrix.ext fun i j ↦ congrFun h (i, j)
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using
      congrArg (fun A ↦ (Y : Matrix ι ι K) * A) h'
  · simp [Fintype.sum_prod_type, Finset.mul_sum]

end Matrix.GeneralLinearGroup
