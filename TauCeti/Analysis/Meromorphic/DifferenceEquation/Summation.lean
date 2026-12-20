/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockEquation
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-!
# Meromorphic summation of integral-slope q-difference systems

For a contracting multiplier `q : ℂˣ` (`‖(q : ℂ)‖ < 1`), an integral slope labelling `μ : ι → ℤ`
on a finite index type `ι`, and a block-diagonal constant matrix `C ∈ TauCeti.leviSubgroup μ ℂ`,
this file constructs the meromorphic summation `F_c` (`TauCeti.meromorphicSummation`) from the
graded model `scaleRowsBySlopeFun μ C.val` (`z^(-μ i) * C i j`) to any block upper triangular
system `A` on `ℂˣ` with the same diagonal blocks and holomorphic strictly upper entries, along
any admissible direction `c : ℂˣ`.

The gauge `F_c` satisfies `HasSlopePoleBound q μ c F_c` and
`F_c (q * z) * scaleRowsBySlopeFun μ C.val z = A z * F_c z` on `admissibleDomain q c`, is unique
on `admissibleDomain q c` (`eqOn_meromorphicSummation`), depends only on the class of `c` in
`ℂˣ ⧸ Subgroup.zpowers q` (`meromorphicSummation_eqOn_of_quotientGroup_mk_eq`), and yields the
unique pole-bounded comparison gauge `F₂ * F₁⁻¹` between two systems with the same graded model
(`hasSlopePoleBound_meromorphicSummation_mul_inv`, `eqOn_meromorphicSummation_mul_inv`) and the
Stokes transition `F_c⁻¹ * F_d` on `admissibleDomain q c ∩ admissibleDomain q d`
(`stokesTransition_blockUnitriangular`, `stokesTransition_analyticOnNhd`,
`stokesTransition_gauge_eq`).

It also provides pointwise analytic representatives `scaleRowsBySlopeFun` and
`birkhoffGuentherFun` matching the germ-level constructions in `BirkhoffGuenther.lean`.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Set TauCeti.BlockTriangularGroup Topology

namespace TauCeti

/-! ### Pointwise graded and Birkhoff–Guenther matrix functions -/

section PointwiseModels

variable {K ι : Type*} [Field K]

/-- Pointwise row-scaled matrix `z^(-μ i) * C i j`, representing the graded model on `ℂˣ`. -/
def scaleRowsBySlopeFun (μ : ι → ℤ) (C : Matrix ι ι K) (z : K) : Matrix ι ι K :=
  Matrix.of fun i j ↦ z ^ (-μ i) * C i j

/-- Entrywise formula for `scaleRowsBySlopeFun`. -/
@[simp]
theorem scaleRowsBySlopeFun_apply (μ : ι → ℤ) (C : Matrix ι ι K) (z : K) (i j : ι) :
    scaleRowsBySlopeFun μ C z i j = z ^ (-μ i) * C i j := (rfl)

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlopeFun μ C z`. -/
theorem blockTriangular_scaleRowsBySlopeFun (μ : ι → ℤ) {C : Matrix ι ι K}
    (hC : C.BlockTriangular μ) (z : K) : (scaleRowsBySlopeFun μ C z).BlockTriangular μ :=
  fun i j hij ↦ by simp [hC hij]

/-- Pointwise Birkhoff–Guenther matrix function with graded part `(μ, C)` and coordinates `u`. -/
def birkhoffGuentherFun (μ : ι → ℤ) (C : Matrix ι ι K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) : Matrix ι ι K :=
  Matrix.of fun i j ↦
    if μ i < μ j then ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j)
    else if μ i = μ j then scaleRowsBySlopeFun μ C z i j else 0

/-- Entrywise formula for `birkhoffGuentherFun` strictly above the diagonal blocks. -/
@[simp]
theorem birkhoffGuentherFun_apply_of_lt (μ : ι → ℤ) (C : Matrix ι ι K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : ι} (h : μ i < μ j) :
    birkhoffGuentherFun μ C u z i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j) := by
  simp only [birkhoffGuentherFun, Matrix.of_apply, ite_eq_left h]

/-- Entrywise formula for `birkhoffGuentherFun` on the diagonal blocks. -/
@[simp]
theorem birkhoffGuentherFun_apply_of_eq (μ : ι → ℤ) (C : Matrix ι ι K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : ι} (h : μ i = μ j) :
    birkhoffGuentherFun μ C u z i j = scaleRowsBySlopeFun μ C z i j := by
  simp only [birkhoffGuentherFun, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_left h]

/-- Entrywise formula for `birkhoffGuentherFun` strictly below the diagonal blocks. -/
@[simp]
theorem birkhoffGuentherFun_apply_of_gt (μ : ι → ℤ) (C : Matrix ι ι K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : ι} (h : μ j < μ i) :
    birkhoffGuentherFun μ C u z i j = 0 := by
  simp only [birkhoffGuentherFun, Matrix.of_apply, ite_eq_right (by omega : ¬ μ i < μ j),
    ite_eq_right (by omega : μ i ≠ μ j)]

/-- Every pointwise Birkhoff–Guenther matrix is block upper triangular for `μ`. -/
theorem blockTriangular_birkhoffGuentherFun (μ : ι → ℤ) (C : Matrix ι ι K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) :
    (birkhoffGuentherFun μ C u z).BlockTriangular μ :=
  fun _ _ hij ↦ birkhoffGuentherFun_apply_of_gt μ C u z hij

/-- Zero Birkhoff–Guenther coordinates give the row-scaled block diagonal part of `C`. -/
@[simp]
theorem birkhoffGuentherFun_zero (μ : ι → ℤ) (C : Matrix ι ι K) (z : K) :
    birkhoffGuentherFun μ C 0 z = scaleRowsBySlopeFun μ (C.blockDiagonalPart μ) z := by
  ext i j
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp [birkhoffGuentherFun_apply_of_lt _ _ _ _ h, Matrix.blockDiagonalPart_apply, h.ne]
  · simp [h]
  · simp [birkhoffGuentherFun_apply_of_gt _ _ _ _ h, Matrix.blockDiagonalPart_apply, h.ne.symm]

end PointwiseModels

section PointwiseRegularity

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

private theorem meromorphicGerms_mk_sum {α : Type*} (s : Finset α) (f : α → 𝕜 → 𝕜)
    (hf : ∀ r, MeromorphicAt (f r) 0) :
    ∑ r ∈ s, meromorphicGerms.mk (f r) (hf r) =
      meromorphicGerms.mk (fun z ↦ ∑ r ∈ s, f r z)
        (MeromorphicAt.fun_sum fun r _ ↦ hf r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [meromorphicGerms.mk_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ih,
      ← meromorphicGerms.mk_add (hf a) (MeromorphicAt.fun_sum fun r _ ↦ hf r),
      meromorphicGerms.mk_eq_mk_iff]
    filter_upwards with z
    simp [Finset.sum_insert ha]

/-- Each entry of `scaleRowsBySlopeFun` is meromorphic at `0`. -/
theorem meromorphicAt_scaleRowsBySlopeFun_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    MeromorphicAt (fun z ↦ scaleRowsBySlopeFun μ C z i j) 0 :=
  ((MeromorphicAt.id (0 : 𝕜)).zpow (-μ i)).mul (MeromorphicAt.const (C i j) 0)

/-- The germ at `0` of `scaleRowsBySlopeFun` equals `meromorphicGerms.scaleRowsBySlope`. -/
theorem meromorphicGerms_mk_scaleRowsBySlopeFun (μ : ι → ℤ) (C : Matrix ι ι 𝕜) (i j : ι) :
    meromorphicGerms.mk (fun z ↦ scaleRowsBySlopeFun μ C z i j)
        (meromorphicAt_scaleRowsBySlopeFun_apply μ C i j) =
      meromorphicGerms.scaleRowsBySlope μ C i j := by
  rw [meromorphicGerms.scaleRowsBySlope_apply, Algebra.smul_def, meromorphicGerms.coordinate_eq_mk,
    ← meromorphicGerms.mk_const, ← meromorphicGerms.mk_zpow, ← meromorphicGerms.mk_mul,
    meromorphicGerms.mk_eq_mk_iff]
  filter_upwards with z; simp [scaleRowsBySlopeFun_apply, mul_comm]

/-- Each entry of `birkhoffGuentherFun` is meromorphic at `0`. -/
theorem meromorphicAt_birkhoffGuentherFun_apply (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : ι) :
    MeromorphicAt (fun z ↦ birkhoffGuentherFun μ C u z i j) 0 := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherFun_apply_of_lt _ _ _ _ h]
    exact MeromorphicAt.fun_sum fun r _ ↦
      (MeromorphicAt.const (u i j r) 0).mul ((MeromorphicAt.id (0 : 𝕜)).zpow ((r : ℤ) - μ j))
  · simp_rw [birkhoffGuentherFun_apply_of_eq _ _ _ _ h]
    exact meromorphicAt_scaleRowsBySlopeFun_apply μ C i j
  · simp_rw [birkhoffGuentherFun_apply_of_gt _ _ _ _ h]
    exact MeromorphicAt.const 0 0

/-- The germ at `0` of `birkhoffGuentherFun` equals `meromorphicGerms.birkhoffGuentherMatrix`. -/
theorem meromorphicGerms_mk_birkhoffGuentherFun (μ : ι → ℤ) (C : Matrix ι ι 𝕜)
    (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : ι) :
    meromorphicGerms.mk (fun z ↦ birkhoffGuentherFun μ C u z i j)
        (meromorphicAt_birkhoffGuentherFun_apply μ C u i j) =
      meromorphicGerms.birkhoffGuentherMatrix μ C u i j := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_lt _ _ _ h]
    let f (r : Fin (μ j - μ i).toNat) (z : 𝕜) : 𝕜 := u i j r * z ^ ((r : ℤ) - μ j)
    have hf : ∀ r, MeromorphicAt (f r) 0 := fun r ↦
      (MeromorphicAt.const (u i j r) 0).mul ((MeromorphicAt.id (0 : 𝕜)).zpow ((r : ℤ) - μ j))
    have hterm (r : Fin (μ j - μ i).toNat) :
        u i j r • meromorphicGerms.coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j) =
          meromorphicGerms.mk (f r) (hf r) := by
      rw [Algebra.smul_def, meromorphicGerms.coordinate_eq_mk, ← meromorphicGerms.mk_const,
        ← meromorphicGerms.mk_zpow, ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
      filter_upwards with z; simp [f]
    have hsum : ∑ r : Fin (μ j - μ i).toNat,
        u i j r • meromorphicGerms.coordinate (0 : 𝕜) ^ ((r : ℤ) - μ j) =
        meromorphicGerms.mk (fun z ↦ ∑ r, f r z)
          (MeromorphicAt.fun_sum fun r _ ↦ hf r) := by
      rw [← meromorphicGerms_mk_sum Finset.univ f hf]
      exact Finset.sum_congr rfl fun r _ ↦ hterm r
    rw [hsum, meromorphicGerms.mk_eq_mk_iff]
    filter_upwards with z; simp [f, birkhoffGuentherFun_apply_of_lt _ _ _ _ h]
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_eq _ _ _ h,
      ← meromorphicGerms_mk_scaleRowsBySlopeFun μ C i j, meromorphicGerms.mk_eq_mk_iff]
    filter_upwards with z; simp [birkhoffGuentherFun_apply_of_eq _ _ _ _ h]
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_gt _ _ _ h,
      ← meromorphicGerms.mk_zero (a := (0 : 𝕜)), meromorphicGerms.mk_eq_mk_iff]
    filter_upwards with z; simp [birkhoffGuentherFun_apply_of_gt _ _ _ _ h]

/-- Each entry of `scaleRowsBySlopeFun` over `ℂ` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_scaleRowsBySlopeFun_apply (μ : ι → ℤ) (C : Matrix ι ι ℂ) (i j : ι) :
    DifferentiableOn ℂ (fun z ↦ scaleRowsBySlopeFun μ C z i j) {0}ᶜ :=
  (differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)).mul_const (C i j)

/-- Each entry of `birkhoffGuentherFun` over `ℂ` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_birkhoffGuentherFun_apply (μ : ι → ℤ) (C : Matrix ι ι ℂ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (i j : ι) :
    DifferentiableOn ℂ (fun z ↦ birkhoffGuentherFun μ C u z i j) {0}ᶜ := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherFun_apply_of_lt _ _ _ _ h]
    exact DifferentiableOn.fun_sum fun r _ ↦
      (differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)).const_mul (u i j r)
  · simp_rw [birkhoffGuentherFun_apply_of_eq _ _ _ _ h]
    exact differentiableOn_scaleRowsBySlopeFun_apply μ C i j
  · simp_rw [birkhoffGuentherFun_apply_of_gt _ _ _ _ h]
    exact differentiableOn_const 0

end PointwiseRegularity

/-! ### Theta-conjugated holomorphic system -/

section ThetaConjugated

variable {ι : Type*}

private def thetaDiag [DecidableEq ι] (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ) (z : ℂ) : Matrix ι ι ℂ :=
  diagonal fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i

private def scaledLevi (μ : ι → ℤ) (c : ℂˣ) (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (c : ℂ) ^ (-μ i) * C i j

private def conjugatedSystem (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ) (A : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    if μ i ≤ μ j then
      (c : ℂ) ^ (-μ i) * z ^ (μ i) * multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * A z i j
    else 0

private theorem multTheta_div_mul_left (q c : ℂˣ) {z : ℂ} (hz : z ≠ 0) :
    multTheta (q : ℂ) (((q : ℂ) * z) / c) = ((c : ℂ) / z) * multTheta (q : ℂ) (z / c) := by
  rw [mul_div_assoc, multTheta_mul_left (Units.ne_zero q) (div_ne_zero hz (Units.ne_zero c)),
    inv_div]

private theorem thetaDiag_mul_conjugatedSystem [Fintype ι] [DecidableEq ι] (q : ℂˣ) (μ : ι → ℤ)
    (c : ℂˣ) {A : ℂ → Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hA_tri : (A z).BlockTriangular μ) :
    thetaDiag q μ c ((q : ℂ) * z) * conjugatedSystem q μ c A z = A z * thetaDiag q μ c z := by
  have hz' := (mem_admissibleDomain_iff _ _ _).mp hz
  ext i j
  simp only [thetaDiag, conjugatedSystem, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hij : μ i ≤ μ j
  · rw [ite_eq_left hij, multTheta_div_mul_left q c hz'.1, mul_zpow, div_zpow, div_eq_mul_inv,
      ← _root_.zpow_neg]
    have hcz : (c : ℂ) ^ μ i * (c : ℂ) ^ (-μ i) = 1 := by
      rw [← zpow_add₀ (Units.ne_zero c), add_neg_cancel, zpow_zero]
    have hzz : z ^ (-μ i) * z ^ μ i = 1 := by
      rw [← zpow_add₀ hz'.1, neg_add_cancel, zpow_zero]
    have hθ := zpow_mul_pow_toNat_sub hz'.2 hij
    calc
      (c : ℂ) ^ μ i * z ^ (-μ i) * multTheta (q : ℂ) (z / c) ^ μ i *
          ((c : ℂ) ^ (-μ i) * z ^ μ i * multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * A z i j)
          = ((c : ℂ) ^ μ i * (c : ℂ) ^ (-μ i)) * (z ^ (-μ i) * z ^ μ i) *
              (multTheta (q : ℂ) (z / c) ^ μ i * multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat) *
              A z i j := by ring
      _ = A z i j * multTheta (q : ℂ) (z / c) ^ μ j := by rw [hcz, hzz, hθ]; ring
  · rw [ite_eq_right hij, mul_zero, hA_tri (not_le.mp hij), zero_mul]

private theorem thetaDiag_mul_scaledLevi [Fintype ι] [DecidableEq ι] (q : ℂˣ) {μ : ι → ℤ}
    (c : ℂˣ) {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    thetaDiag q μ c ((q : ℂ) * z) * scaledLevi μ c C.val =
      scaleRowsBySlopeFun μ C.val z * thetaDiag q μ c z := by
  have hz' := (mem_admissibleDomain_iff _ _ _).mp hz
  ext i j
  simp only [thetaDiag, scaledLevi, scaleRowsBySlopeFun_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hij : μ i = μ j
  · rw [multTheta_div_mul_left q c hz'.1, mul_zpow, div_zpow, div_eq_mul_inv, ← _root_.zpow_neg,
      hij]
    have hc1 : (c : ℂ) ^ μ j * (c : ℂ) ^ (-μ j) = 1 := by
      rw [← zpow_add₀ (Units.ne_zero c), add_neg_cancel, zpow_zero]
    calc
      (c : ℂ) ^ μ j * z ^ (-μ j) * multTheta (q : ℂ) (z / c) ^ μ j *
          ((c : ℂ) ^ (-μ j) * C.val i j)
          = ((c : ℂ) ^ μ j * (c : ℂ) ^ (-μ j)) * (z ^ (-μ j) * C.val i j) *
              multTheta (q : ℂ) (z / c) ^ μ j := by ring
      _ = z ^ (-μ j) * C.val i j * multTheta (q : ℂ) (z / c) ^ μ j := by rw [hc1, one_mul]
  · simp [(mem_leviSubgroup μ).mp hC i j hij]

private theorem isUnit_thetaDiag [Fintype ι] [DecidableEq ι] (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) : IsUnit (thetaDiag q μ c z) := by
  rw [thetaDiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero _ (multTheta_div_ne_zero_of_mem_admissibleDomain hz))

private theorem differentiableOn_conjugatedSystem_apply {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : ι → ℤ} (c : ℂˣ) {C : Matrix ι ι ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) (i j : ι) :
    DifferentiableOn ℂ (fun z ↦ conjugatedSystem q μ c A z i j) {0}ᶜ := by
  rcases lt_trichotomy (μ i) (μ j) with hlt | heq | hgt
  · simp only [conjugatedSystem, Matrix.of_apply, ite_eq_left hlt.le]
    have hθ : DifferentiableOn ℂ (fun z ↦ multTheta (q : ℂ) (z / c)) {0}ᶜ := fun z hz ↦
      (analyticAt_multTheta_div hq (Units.ne_zero c) hz).differentiableAt.differentiableWithinAt
    exact ((((differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)).const_mul _).mul
      (hθ.pow _)).mul (hA_diff i j hlt))
  · refine (differentiableOn_const ((c : ℂ) ^ (-μ i) * C i j)).congr fun z (hz : z ≠ 0) ↦ ?_
    have hz1 : z ^ μ j * z ^ (-μ j) = 1 := by
      rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
    simp only [conjugatedSystem, Matrix.of_apply, heq, le_refl, ↓reduceIte, sub_self,
      Int.toNat_zero, pow_zero, mul_one, hA_diag z hz i j heq, scaleRowsBySlopeFun_apply]
    rw [show (c : ℂ) ^ (-μ j) * z ^ μ j * (z ^ (-μ j) * C i j) =
      (c : ℂ) ^ (-μ j) * (z ^ μ j * z ^ (-μ j)) * C i j by ring, hz1, mul_one]
  · simp only [conjugatedSystem, Matrix.of_apply, ite_eq_right (not_le.mpr hgt)]
    exact differentiableOn_const 0

private theorem blockTriangular_conjugatedSystem (q : ℂˣ) (μ : ι → ℤ) (c : ℂˣ)
    (A : ℂ → Matrix ι ι ℂ) (z : ℂ) : (conjugatedSystem q μ c A z).BlockTriangular μ :=
  fun _ _ hij ↦ by simp [conjugatedSystem, not_le.mpr hij]

private theorem toSquareBlock_conjugatedSystem [Fintype ι] [DecidableEq ι] (q : ℂˣ) {μ : ι → ℤ}
    (c : ℂˣ) {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) {A : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    (conjugatedSystem q μ c A z).toSquareBlock μ m =
      (c : ℂ) ^ (-m) • (leviDiagBlock hC m).val := by
  ext i j
  have hi : μ i.val = m := i.property
  have hj : μ j.val = m := j.property
  have hz1 : z ^ m * z ^ (-m) = 1 := by rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  simp only [Matrix.toSquareBlock_def, Matrix.toBlock_apply, conjugatedSystem, Matrix.of_apply,
    hi, hj, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, pow_zero, mul_one,
    hA_diag z hz i.val j.val (hi.trans hj.symm), scaleRowsBySlopeFun_apply, Matrix.smul_apply,
    smul_eq_mul, coe_leviDiagBlock]
  rw [show (c : ℂ) ^ (-m) * z ^ m * (z ^ (-m) * C.val i.val j.val) =
    (c : ℂ) ^ (-m) * (z ^ m * z ^ (-m)) * C.val i.val j.val by ring, hz1, mul_one]

private theorem blockTriangular_scaledLevi [Fintype ι] [DecidableEq ι] {μ : ι → ℤ} (c : ℂˣ)
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) : (scaledLevi μ c C.val).BlockTriangular μ :=
  fun i j hij ↦ by simp [scaledLevi, (mem_leviSubgroup μ).mp hC i j hij.ne']

private theorem toSquareBlock_scaledLevi [Fintype ι] [DecidableEq ι] {μ : ι → ℤ} (c : ℂˣ)
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) (m : ℤ) :
    (scaledLevi μ c C.val).toSquareBlock μ m = (c : ℂ) ^ (-m) • (leviDiagBlock hC m).val := by
  ext i j
  simp [Matrix.toSquareBlock_def, scaledLevi, coe_leviDiagBlock, i.property]

private theorem nonresonant_toSquareBlock [Fintype ι] [DecidableEq ι] {q c : ℂˣ} {μ : ι → ℤ}
    {C : GL ι ℂ} (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    (hC : C ∈ leviSubgroup μ ℂ) {m n : ℤ} (hmn : m < n) :
    ∀ α ∈ spectrum ℂ ((c : ℂ) ^ (n - m) • (leviDiagBlock hC m).val),
      ∀ β ∈ spectrum ℂ (leviDiagBlock hC n).val, ∀ k : ℤ, (q : ℂ) ^ k * β ≠ α := by
  intro α hα β hβ k
  by_cases hm : m ∈ Set.range μ
  · by_cases hn : n ∈ Set.range μ
    · exact hc.nonresonant (i := ⟨m, hm⟩) (j := ⟨n, hn⟩) hmn α
        (by simpa [coe_leviDiagBlock] using hα) β (by simpa [coe_leviDiagBlock] using hβ) k
    · have : IsEmpty {i // μ i = n} := ⟨fun ⟨i, hi⟩ ↦ hn ⟨i, hi⟩⟩
      simp [spectrum.of_subsingleton] at hβ
  · have : IsEmpty {i // μ i = m} := ⟨fun ⟨i, hi⟩ ↦ hm ⟨i, hi⟩⟩
    simp [spectrum.of_subsingleton] at hα

private theorem isUnit_zpow_smul_gl {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℂˣ) (d : ℤ) (A : GL α ℂ) : IsUnit ((c : ℂ) ^ d • A.val) := by
  have hu : IsUnit ((c : ℂ) ^ d) := isUnit_iff_ne_zero.mpr (zpow_ne_zero d (Units.ne_zero c))
  simpa only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] using
    (hu.map (algebraMap ℂ (Matrix α α ℂ))).mul A.isUnit

private theorem toBlock_holomorphicGauge_diff [Fintype ι] [DecidableEq ι] {q : ℂˣ} {μ : ι → ℤ}
    (c : ℂˣ) {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) {A : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    {D : ℂ → Matrix ι ι ℂ} {m n : ℤ} {z : ℂ} (hz : z ≠ 0)
    (hD : ∀ i j, μ j - μ i < n - m → D z i j = 0)
    (hDq : ∀ i j, μ j - μ i < n - m → D ((q : ℂ) * z) i j = 0) :
    (D ((q : ℂ) * z) * scaledLevi μ c C.val - conjugatedSystem q μ c A z * D z).toBlock
        (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      (c : ℂ) ^ (-n) •
        ((D ((q : ℂ) * z)).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) *
            (leviDiagBlock hC n).val -
          ((c : ℂ) ^ (n - m) • (leviDiagBlock hC m).val) *
            (D z).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n)) := by
  have hsub : (D ((q : ℂ) * z) * scaledLevi μ c C.val -
        conjugatedSystem q μ c A z * D z).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      (D ((q : ℂ) * z) * scaledLevi μ c C.val).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) -
      (conjugatedSystem q μ c A z * D z).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) :=
    Matrix.ext fun _ _ ↦ rfl
  rw [hsub, (blockTriangular_scaledLevi c hC).toBlock_mul_of_left_support m n hDq,
    (blockTriangular_conjugatedSystem q μ c A z).toBlock_mul_of_right_support m n hD,
    toSquareBlock_scaledLevi c hC n, toSquareBlock_conjugatedSystem q c hC hA_diag hz m,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.smul_mul, smul_smul,
    ← zpow_add₀ (Units.ne_zero c), show -n + (n - m) = -m by omega]

private theorem mul_eq_zero_of_support_eq [Fintype ι] {μ : ι → ℤ} {M Δ : Matrix ι ι ℂ}
    (hM : M.BlockTriangular μ) {N : ℕ} (hΔ : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → Δ i j = 0)
    {i j : ι} (hij : μ j - μ i ≤ N) : (M * Δ) i j = 0 ∧ (Δ * M) i j = 0 :=
  ⟨by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases h : μ k < μ i
        · rw [hM h, zero_mul]
        · rw [hΔ k j (by omega), mul_zero],
   by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases h : μ j < μ k
        · rw [hM h, mul_zero]
        · rw [hΔ i k (by omega), zero_mul]⟩

private theorem differentiableOn_matrix_mul [Fintype ι] {M P : ℂ → Matrix ι ι ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z ↦ M z a b) {0}ᶜ)
    (hP : ∀ a b, DifferentiableOn ℂ (fun z ↦ P z a b) {0}ᶜ) (i j : ι) :
    DifferentiableOn ℂ (fun z ↦ (M z * P z) i j) {0}ᶜ := by
  simp_rw [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ ↦ (hM i k).mul (hP k j)

private theorem differentiableOn_gaugeResidual [Fintype ι] [DecidableEq ι] {q c : ℂˣ}
    (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} {A H : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) (i j : ι) :
    DifferentiableOn ℂ (fun z ↦
      (conjugatedSystem q μ c A z * H z - H ((q : ℂ) * z) * scaledLevi μ c C.val) i j) {0}ᶜ :=
  (differentiableOn_matrix_mul (differentiableOn_conjugatedSystem_apply hq c hA_diag hA_diff)
    hH_diff i j).sub
    (differentiableOn_matrix_mul (P := fun _ ↦ scaledLevi μ c C.val)
      (fun a b ↦ (hH_diff a b).comp (differentiableOn_id.const_mul _) fun _ hz ↦
        mul_ne_zero (Units.ne_zero q) hz)
      (fun _ _ ↦ differentiableOn_const _) i j)

private theorem exists_holomorphicConjugatedGauge_step [Fintype ι] [DecidableEq ι] {q c : ℂˣ}
    (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    {N : ℕ} {H : ℂ → Matrix ι ι ℂ} (hH_uni : ∀ z, (H z).BlockUnitriangular μ)
    (hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ)
    (hH_eq : ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N →
      (H ((q : ℂ) * z) * scaledLevi μ c C.val) i j = (conjugatedSystem q μ c A z * H z) i j) :
    ∃ H' : ℂ → Matrix ι ι ℂ,
      (∀ z, (H' z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H' z i j) {0}ᶜ) ∧
      ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ (N + 1 : ℕ) →
        (H' ((q : ℂ) * z) * scaledLevi μ c C.val) i j =
          (conjugatedSystem q μ c A z * H' z) i j := by
  let R (z : ℂ) := conjugatedSystem q μ c A z * H z - H ((q : ℂ) * z) * scaledLevi μ c C.val
  choose X hX_diff hX_eq using fun m : ℤ ↦
    exists_differentiableOn_rescale_mul_sub_mul_eq (q := q) hq
      (isUnit_zpow_smul_gl c (N + 1 : ℤ) (leviDiagBlock hC m))
      (leviDiagBlock hC (m + (N + 1 : ℤ))).isUnit
      (by simpa [show m + (N + 1 : ℤ) - m = (N + 1 : ℤ) by omega] using
        nonresonant_toSquareBlock hc hC (by omega : m < m + (N + 1 : ℤ)))
      (Y := fun z ↦ (c : ℂ) ^ (m + (N + 1 : ℤ)) •
        (R z).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = m + (N + 1 : ℤ)))
      (fun a b ↦
        (differentiableOn_gaugeResidual hq hA_diag hA_diff hH_diff a.val b.val).const_mul _)
  let Δ (z : ℂ) : Matrix ι ι ℂ := Matrix.ofGradeBlocks μ μ (N + 1 : ℤ) (fun m ↦ X m z)
  have hΔ_supp (z : ℂ) : ∀ i j, μ j - μ i ≠ (N + 1 : ℤ) → Δ z i j = 0 :=
    fun _ _ h ↦ Matrix.ofGradeBlocks_apply_of_ne μ μ (N + 1 : ℤ) _ h
  refine ⟨fun z ↦ H z + Δ z,
    fun z ↦ blockUnitriangular_iff_forall_le.mpr fun i j hle ↦ by
      dsimp only
      rw [Matrix.add_apply, hΔ_supp z i j (by omega), add_zero]
      exact blockUnitriangular_iff_forall_le.mp (hH_uni z) i j hle,
    fun i j ↦ (hH_diff i j).add <| by
      by_cases h : μ j - μ i = (N + 1 : ℤ)
      · simp_rw [Δ, Matrix.ofGradeBlocks_apply_of_eq μ μ (N + 1 : ℤ) _ h]
        exact hX_diff (μ i) ⟨i, rfl⟩ ⟨j, by omega⟩
      · simp_rw [hΔ_supp _ i j h]; exact differentiableOn_const 0,
    fun z hz i j hij ↦ ?_⟩
  rcases lt_or_eq_of_le hij with hlt | heq
  · have hle : μ j - μ i ≤ N := by omega
    rw [show ((H ((q : ℂ) * z) + Δ ((q : ℂ) * z)) * scaledLevi μ c C.val) i j =
        (H ((q : ℂ) * z) * scaledLevi μ c C.val) i j +
        (Δ ((q : ℂ) * z) * scaledLevi μ c C.val) i j by rw [Matrix.add_mul, Matrix.add_apply],
      show (conjugatedSystem q μ c A z * (H z + Δ z)) i j =
        (conjugatedSystem q μ c A z * H z) i j +
        (conjugatedSystem q μ c A z * Δ z) i j by rw [Matrix.mul_add, Matrix.add_apply],
      hH_eq z hz i j hle,
      (mul_eq_zero_of_support_eq (blockTriangular_scaledLevi c hC) (hΔ_supp _) hle).2,
      (mul_eq_zero_of_support_eq (blockTriangular_conjugatedSystem q μ c A z)
        (hΔ_supp z) hle).1]
  · have hblk := toBlock_holomorphicGauge_diff c hC hA_diag hz (D := Δ) (m := μ i)
      (n := μ i + (N + 1 : ℤ)) (fun a b hab ↦ hΔ_supp z a b (by omega))
      (fun a b hab ↦ hΔ_supp ((q : ℂ) * z) a b (by omega))
    simp only [Δ, Matrix.ofGradeBlocks_toBlock, show μ i + (N + 1 : ℤ) - μ i = (N + 1 : ℤ)
      by omega] at hblk
    rw [hX_eq (μ i) z hz, smul_smul, ← zpow_add₀ (Units.ne_zero c), neg_add_cancel,
      zpow_zero, one_smul] at hblk
    have hblk' := congrFun (congrFun hblk ⟨i, rfl⟩) ⟨j, by omega⟩
    simp only [Matrix.toBlock_apply, Matrix.sub_apply, R] at hblk'
    dsimp only
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply]
    linear_combination hblk'

private theorem exists_holomorphicConjugatedGauge [Fintype ι] [DecidableEq ι] {q c : ℂˣ}
    (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) :
    ∃ H : ℂ → Matrix ι ι ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      ∀ z ≠ 0, H ((q : ℂ) * z) * scaledLevi μ c C.val = conjugatedSystem q μ c A z * H z := by
  have hind : ∀ N : ℕ, ∃ H : ℂ → Matrix ι ι ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N →
        (H ((q : ℂ) * z) * scaledLevi μ c C.val) i j =
          (conjugatedSystem q μ c A z * H z) i j := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ blockUnitriangular_one,
        fun _ _ ↦ differentiableOn_const _, fun z hz i j hij ↦ ?_⟩
      rw [Matrix.one_mul, Matrix.mul_one]
      rcases lt_or_eq_of_le (by omega : μ j ≤ μ i) with hlt | heq
      · rw [blockTriangular_scaledLevi c hC hlt,
          blockTriangular_conjugatedSystem q μ c A z hlt]
      · exact (congrFun (congrFun (toSquareBlock_scaledLevi c hC (μ i)) ⟨i, rfl⟩) ⟨j, heq⟩).trans
          (congrFun (congrFun
            (toSquareBlock_conjugatedSystem q c hC hA_diag hz (μ i)) ⟨i, rfl⟩) ⟨j, heq⟩).symm
    | succ N ih =>
      obtain ⟨H, hH_uni, hH_diff, hH_eq⟩ := ih
      exact exists_holomorphicConjugatedGauge_step hq hC hc hA_diag hA_diff hH_uni hH_diff hH_eq
  obtain ⟨N, hN⟩ := Finite.exists_le fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat
  obtain ⟨H, hH_uni, hH_diff, hH_eq⟩ := hind N
  exact ⟨H, hH_uni, hH_diff, fun z hz ↦ Matrix.ext fun i j ↦
    hH_eq z hz i j ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hN (i, j))))⟩

private theorem eqOn_holomorphicConjugatedGauge [Fintype ι] [DecidableEq ι] {q c : ℂˣ}
    {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A H₁ H₂ : ℂ → Matrix ι ι ℂ}
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hH₁_uni : ∀ z ≠ 0, (H₁ z).BlockUnitriangular μ)
    (hH₁_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₁ z i j) {0}ᶜ)
    (hH₁_eq : ∀ z ≠ 0, H₁ ((q : ℂ) * z) * scaledLevi μ c C.val =
      conjugatedSystem q μ c A z * H₁ z)
    (hH₂_uni : ∀ z ≠ 0, (H₂ z).BlockUnitriangular μ)
    (hH₂_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₂ z i j) {0}ᶜ)
    (hH₂_eq : ∀ z ≠ 0, H₂ ((q : ℂ) * z) * scaledLevi μ c C.val =
      conjugatedSystem q μ c A z * H₂ z) :
    Set.EqOn H₁ H₂ {0}ᶜ := by
  let D (z : ℂ) : Matrix ι ι ℂ := H₁ z - H₂ z
  have hDeq (z : ℂ) (hz : z ≠ 0) :
      D ((q : ℂ) * z) * scaledLevi μ c C.val - conjugatedSystem q μ c A z * D z = 0 := by
    simp only [D, Matrix.sub_mul, Matrix.mul_sub]
    rw [sub_sub_sub_comm, hH₁_eq z hz, hH₂_eq z hz, sub_self, sub_self, sub_self]
  have hind : ∀ N : ℕ, ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N → D z i j = 0 := by
    intro N
    induction N with
    | zero =>
      intro z hz i j hij
      simp only [D, Matrix.sub_apply,
        blockUnitriangular_iff_forall_le.mp (hH₁_uni z hz) i j (by omega),
        blockUnitriangular_iff_forall_le.mp (hH₂_uni z hz) i j (by omega), sub_self]
    | succ N ih =>
      intro z hz i j hij
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact ih z hz i j (by omega)
      · let m := μ i; let n := μ i + (N + 1 : ℤ)
        have hblk_eq : ∀ w ≠ 0,
            (D ((q : ℂ) * w)).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) *
              (leviDiagBlock hC n).val -
            ((c : ℂ) ^ (n - m) • (leviDiagBlock hC m).val) *
              (D w).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) = 0 := fun w hw ↦ by
          have hblk := toBlock_holomorphicGauge_diff c hC hA_diag hw (D := D) (m := m) (n := n)
            (fun a b hab ↦ ih w hw a b (by omega))
            (fun a b hab ↦ ih ((q : ℂ) * w) (mul_ne_zero (Units.ne_zero q) hw) a b (by omega))
          rw [hDeq w hw, show (0 : Matrix ι ι ℂ).toBlock _ _ = 0 from rfl] at hblk
          exact (smul_eq_zero.mp hblk.symm).resolve_left (zpow_ne_zero _ (Units.ne_zero c))
        have heq0 := eqOn_of_differentiableOn_rescale_mul_sub_mul_eq q
          ((c : ℂ) ^ (n - m) • (leviDiagBlock hC m).val) (leviDiagBlock hC n).val
          (nonresonant_toSquareBlock hc hC (by omega : m < n))
          (X₁ := fun w ↦ (D w).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n))
          (X₂ := fun _ ↦ 0) (Y := fun _ ↦ 0)
          (fun a b ↦ (hH₁_diff a.val b.val).sub (hH₂_diff a.val b.val))
          (fun _ _ ↦ differentiableOn_const 0) hblk_eq (fun _ _ ↦ by simp) hz
        exact congrFun (congrFun heq0 ⟨i, rfl⟩) ⟨j, by omega⟩
  obtain ⟨N, hN⟩ := Finite.exists_le fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat
  intro z hz
  exact sub_eq_zero.mp (Matrix.ext fun i j ↦
    hind N z hz i j ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hN (i, j)))))

private theorem eqOn_compl_zero_of_eqOn_admissibleDomain
    {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (hfg : Set.EqOn f g (admissibleDomain (q : ℂ) (c : ℂ))) : Set.EqOn f g {0}ᶜ := by
  intro z₀ hz₀
  have hfc : Tendsto f (𝓝[≠] z₀) (𝓝 (f z₀)) :=
    (hf.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hz₀)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hgc : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) :=
    (hg.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hz₀)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique hfc (hgc.congr'
    ((Filter.eventually_of_mem (admissibleDomain_mem_nhdsNE hq (Units.ne_zero c) hz₀) hfg).mono
      fun _ h ↦ h.symm))

private theorem thetaDiag_mul_eq_of_eqOn [Fintype ι] [DecidableEq ι] {q c : ℂˣ} {μ : ι → ℤ}
    {F H : ℂ → Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hF_uni : (F z).BlockUnitriangular μ) (hH_uni : (H z).BlockUnitriangular μ)
    (hpow : ∀ i j, μ i < μ j →
      multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j = H z i j) :
    thetaDiag q μ c z * H z = F z * thetaDiag q μ c z := by
  ext i j
  simp only [thetaDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hθ := multTheta_div_ne_zero_of_mem_admissibleDomain hz
  rcases lt_or_ge (μ i) (μ j) with hij | hij
  · rw [← hpow i j hij, ← mul_assoc, zpow_mul_pow_toNat_sub hθ hij.le, mul_comm]
  · rw [blockUnitriangular_iff_forall_le.mp hF_uni i j hij,
      blockUnitriangular_iff_forall_le.mp hH_uni i j hij]
    by_cases heq : i = j
    · subst heq; exact mul_comm _ _
    · simp [Matrix.one_apply_ne heq]

private theorem exists_conjugated_of_hasSlopePoleBound [Fintype ι] [DecidableEq ι] {q c : ℂˣ}
    (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    {A F : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hF : HasSlopePoleBound q μ c F)
    (hFeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F z) :
    ∃ H : ℂ → Matrix ι ι ℂ,
      (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      (∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
        thetaDiag q μ c z * H z = F z * thetaDiag q μ c z) ∧
      ∀ z ≠ 0, H ((q : ℂ) * z) * scaledLevi μ c C.val = conjugatedSystem q μ c A z * H z := by
  classical
  have hF2 := ((hasSlopePoleBound_iff q μ c F).mp hF).2
  choose X hXd hXe using fun i j (hij : μ i < μ j) ↦ hF2 i j hij
  let H (z : ℂ) : Matrix ι ι ℂ :=
    Matrix.of fun i j ↦ if hij : μ i < μ j then X i j hij z else (1 : Matrix ι ι ℂ) i j
  have hH_uni (z : ℂ) : (H z).BlockUnitriangular μ :=
    blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ by simp [H, hij]
  have hH_diff (i j : ι) : DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ := by
    by_cases hij : μ i < μ j
    · simp [H, hij, hXd i j hij]
    · simp [H, hij, differentiableOn_const]
  have hconj (z : ℂ) (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
      thetaDiag q μ c z * H z = F z * thetaDiag q μ c z :=
    thetaDiag_mul_eq_of_eqOn hz (hF.blockUnitriangular hz) (hH_uni z) fun i j hij ↦ by
      simpa only [H, Matrix.of_apply, hij, ↓reduceDIte] using hXe i j hij hz
  refine ⟨H, hH_uni, hH_diff, hconj, fun z hz ↦ Matrix.ext fun i j ↦ ?_⟩
  have hHqz (a b : ι) : DifferentiableOn ℂ (fun w ↦ H ((q : ℂ) * w) a b) {0}ᶜ :=
    (hH_diff a b).comp (differentiableOn_id.const_mul _) fun _ hw ↦
      mul_ne_zero (Units.ne_zero q) hw
  refine eqOn_compl_zero_of_eqOn_admissibleDomain hq (c := c)
    (differentiableOn_matrix_mul (P := fun _ ↦ scaledLevi μ c C.val)
      hHqz (fun _ _ ↦ differentiableOn_const _) i j)
    (differentiableOn_matrix_mul (differentiableOn_conjugatedSystem_apply hq c hA_diag hA_diff)
      hH_diff i j) (fun w hw ↦ ?_) hz
  have hqw := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hw
  have hmat : thetaDiag q μ c ((q : ℂ) * w) * (H ((q : ℂ) * w) * scaledLevi μ c C.val) =
      thetaDiag q μ c ((q : ℂ) * w) * (conjugatedSystem q μ c A w * H w) := by
    calc
      thetaDiag q μ c ((q : ℂ) * w) * (H ((q : ℂ) * w) * scaledLevi μ c C.val)
          = F ((q : ℂ) * w) * (thetaDiag q μ c ((q : ℂ) * w) * scaledLevi μ c C.val) := by
            rw [← Matrix.mul_assoc, hconj _ hqw, Matrix.mul_assoc]
      _ = (F ((q : ℂ) * w) * scaleRowsBySlopeFun μ C.val w) * thetaDiag q μ c w := by
            rw [thetaDiag_mul_scaledLevi q c hC hw, ← Matrix.mul_assoc]
      _ = A w * (F w * thetaDiag q μ c w) := by rw [hFeq w hw, Matrix.mul_assoc]
      _ = (A w * thetaDiag q μ c w) * H w := by rw [← hconj w hw, ← Matrix.mul_assoc]
      _ = thetaDiag q μ c ((q : ℂ) * w) * (conjugatedSystem q μ c A w * H w) := by
            rw [← thetaDiag_mul_conjugatedSystem q μ c hw (hA_tri w hw), Matrix.mul_assoc]
  exact congrFun (congrFun ((isUnit_thetaDiag q μ c hqw).mul_left_cancel hmat) i) j

end ThetaConjugated

/-! ### Meromorphic summation and Stokes transitions -/

section Summation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inv_gauge_eq {q c : ℂˣ} {μ : ι → ℤ} {C : GL ι ℂ} {A F : ℂ → Matrix ι ι ℂ}
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) (hF : HasSlopePoleBound q μ c F)
    (hFeq : F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F z) :
    (F ((q : ℂ) * z))⁻¹ * A z = scaleRowsBySlopeFun μ C.val z * (F z)⁻¹ := by
  have hqw := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hz
  have hd : IsUnit (F z).det := (hF.blockUnitriangular hz).isUnit_det
  have hdq : IsUnit (F ((q : ℂ) * z)).det := (hF.blockUnitriangular hqw).isUnit_det
  calc
    (F ((q : ℂ) * z))⁻¹ * A z
        = (F ((q : ℂ) * z))⁻¹ * (A z * F z) * (F z)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = (F ((q : ℂ) * z))⁻¹ * (F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z) * (F z)⁻¹ := by
          rw [← hFeq]
    _ = scaleRowsBySlopeFun μ C.val z * (F z)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdq, Matrix.one_mul]

/-- Uniqueness on `admissibleDomain q c` of a slope-pole-bounded gauge from the graded model
`scaleRowsBySlopeFun μ C.val` to `A` along an admissible direction `c`. -/
theorem eqOn_of_hasSlopePoleBound_of_gauge_eq {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A F₁ F₂ : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hF₁ : HasSlopePoleBound q μ c F₁)
    (hF₁_eq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₁ ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F₁ z)
    (hF₂ : HasSlopePoleBound q μ c F₂)
    (hF₂_eq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₂ ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F₂ z) :
    Set.EqOn F₁ F₂ (admissibleDomain (q : ℂ) (c : ℂ)) := by
  obtain ⟨H₁, hH₁_uni, hH₁_diff, hH₁_conj, hH₁_eq⟩ :=
    exists_conjugated_of_hasSlopePoleBound hq hC hA_tri hA_diag hA_diff hF₁ hF₁_eq
  obtain ⟨H₂, hH₂_uni, hH₂_diff, hH₂_conj, hH₂_eq⟩ :=
    exists_conjugated_of_hasSlopePoleBound hq hC hA_tri hA_diag hA_diff hF₂ hF₂_eq
  have hH := eqOn_holomorphicConjugatedGauge hC hc hA_diag
    (fun z _ ↦ hH₁_uni z) hH₁_diff hH₁_eq (fun z _ ↦ hH₂_uni z) hH₂_diff hH₂_eq
  intro z hz
  exact (isUnit_thetaDiag q μ c hz).mul_right_cancel
    (by rw [← hH₁_conj z hz, ← hH₂_conj z hz, hH ((mem_admissibleDomain_iff _ _ _).mp hz).1])

/-- Existence of a slope-pole-bounded meromorphic gauge `F_c` from the graded model
`scaleRowsBySlopeFun μ C.val` to `A` along an admissible direction `c`. -/
theorem exists_hasSlopePoleBound_gauge {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) :
    ∃ F : ℂ → Matrix ι ι ℂ, HasSlopePoleBound q μ c F ∧
      ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
        F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F z := by
  obtain ⟨H, hH_uni, hH_diff, hH_eq⟩ := exists_holomorphicConjugatedGauge hq hC hc hA_diag hA_diff
  let F (z : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j ↦
    if μ i < μ j then H z i j / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat
    else (1 : Matrix ι ι ℂ) i j
  have hF_uni (z : ℂ) : (F z).BlockUnitriangular μ :=
    blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ by simp [F, hij]
  have hpow {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) {i j : ι} (hij : μ i < μ j) :
      multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat * F z i j = H z i j := by
    dsimp only [F, Matrix.of_apply]
    rw [ite_eq_left hij, mul_div_cancel₀ _
      (pow_ne_zero _ (multTheta_div_ne_zero_of_mem_admissibleDomain hz))]
  have hconj (z : ℂ) (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
      thetaDiag q μ c z * H z = F z * thetaDiag q μ c z :=
    thetaDiag_mul_eq_of_eqOn hz (hF_uni z) (hH_uni z) fun _ _ hij ↦ hpow hz hij
  refine ⟨F, (hasSlopePoleBound_iff q μ c F).mpr ⟨fun z _ ↦ hF_uni z, fun i j hij ↦
    ⟨fun z ↦ H z i j, hH_diff i j, fun _ hz ↦ hpow hz hij⟩⟩, fun z hz ↦ ?_⟩
  have hqw := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hz
  have hz0 := ((mem_admissibleDomain_iff _ _ _).mp hz).1
  refine (isUnit_thetaDiag q μ c hz).mul_right_cancel ?_
  calc
    F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z * thetaDiag q μ c z
        = (F ((q : ℂ) * z) * thetaDiag q μ c ((q : ℂ) * z)) * scaledLevi μ c C.val := by
          rw [Matrix.mul_assoc, ← thetaDiag_mul_scaledLevi q c hC hz, ← Matrix.mul_assoc]
    _ = thetaDiag q μ c ((q : ℂ) * z) * (H ((q : ℂ) * z) * scaledLevi μ c C.val) := by
          rw [← hconj _ hqw, Matrix.mul_assoc]
    _ = (thetaDiag q μ c ((q : ℂ) * z) * conjugatedSystem q μ c A z) * H z := by
          rw [hH_eq z hz0, Matrix.mul_assoc]
    _ = A z * F z * thetaDiag q μ c z := by
          rw [thetaDiag_mul_conjugatedSystem q μ c hz (hA_tri z hz), Matrix.mul_assoc,
            hconj z hz, ← Matrix.mul_assoc]

/-- The canonical meromorphic summation `F_c` from the graded model `scaleRowsBySlopeFun μ C.val`
to `A` along an admissible direction `c`. -/
def meromorphicSummation {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) :
    ℂ → Matrix ι ι ℂ :=
  (exists_hasSlopePoleBound_gauge hq hC hc hA_tri hA_diag hA_diff).choose

/-- `meromorphicSummation` satisfies the slope pole bound for `(q, μ, c)`. -/
theorem hasSlopePoleBound_meromorphicSummation {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) :
    HasSlopePoleBound q μ c (meromorphicSummation hq hC hc hA_tri hA_diag hA_diff) :=
  (exists_hasSlopePoleBound_gauge hq hC hc hA_tri hA_diag hA_diff).choose_spec.1

/-- `meromorphicSummation` satisfies `F_c (q * z) * A₀(z) = A(z) * F_c(z)` on
`admissibleDomain q c`. -/
theorem meromorphicSummation_gauge_eq {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    meromorphicSummation hq hC hc hA_tri hA_diag hA_diff ((q : ℂ) * z) *
        scaleRowsBySlopeFun μ C.val z =
      A z * meromorphicSummation hq hC hc hA_tri hA_diag hA_diff z :=
  (exists_hasSlopePoleBound_gauge hq hC hc hA_tri hA_diag hA_diff).choose_spec.2 z hz

/-- Uniqueness characterization of `meromorphicSummation` on `admissibleDomain q c`. -/
theorem eqOn_meromorphicSummation {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    {A F : ℂ → Matrix ι ι ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hF : HasSlopePoleBound q μ c F)
    (hF_eq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F ((q : ℂ) * z) * scaleRowsBySlopeFun μ C.val z = A z * F z) :
    Set.EqOn F (meromorphicSummation hq hC hc hA_tri hA_diag hA_diff)
      (admissibleDomain (q : ℂ) (c : ℂ)) :=
  eqOn_of_hasSlopePoleBound_of_gauge_eq hq hC hc hA_tri hA_diag hA_diff hF hF_eq
    (hasSlopePoleBound_meromorphicSummation hq hC hc hA_tri hA_diag hA_diff)
    (fun _ hz ↦ meromorphicSummation_gauge_eq hq hC hc hA_tri hA_diag hA_diff hz)

/-- Independence of the representative `c` modulo `Subgroup.zpowers q`. -/
theorem meromorphicSummation_eqOn_of_quotientGroup_mk_eq {q c₁ c₂ : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc₁ : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c₁)
    (hc₂ : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c₂)
    {A : ℂ → Matrix ι ι ℂ}
    (hA_tri₁ : ∀ z ∈ admissibleDomain (q : ℂ) (c₁ : ℂ), (A z).BlockTriangular μ)
    (hA_tri₂ : ∀ z ∈ admissibleDomain (q : ℂ) (c₂ : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ) :
    Set.EqOn (meromorphicSummation hq hC hc₁ hA_tri₁ hA_diag hA_diff)
      (meromorphicSummation hq hC hc₂ hA_tri₂ hA_diag hA_diff)
      (admissibleDomain (q : ℂ) (c₂ : ℂ)) :=
  eqOn_meromorphicSummation hq hC hc₂ hA_tri₂ hA_diag hA_diff
    ((hasSlopePoleBound_iff_of_quotientGroup_mk_eq μ hmk _).mp
      (hasSlopePoleBound_meromorphicSummation hq hC hc₁ hA_tri₁ hA_diag hA_diff))
    (fun _ hz ↦ meromorphicSummation_gauge_eq hq hC hc₁ hA_tri₁ hA_diag hA_diff
      (admissibleDomain_eq_of_quotientGroup_mk_eq hmk ▸ hz))

/-- The meromorphic summation of the graded model itself agrees with `1` on
`admissibleDomain q c`. -/
theorem meromorphicSummation_scaleRowsBySlopeFun_eqOn_one {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
      (fun m ↦ C.val.toSquareBlock μ m.val) c)
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      (scaleRowsBySlopeFun μ C.val z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j →
      scaleRowsBySlopeFun μ C.val z i j = scaleRowsBySlopeFun μ C.val z i j)
    (hA_diff : ∀ i j, μ i < μ j →
      DifferentiableOn ℂ (fun z ↦ scaleRowsBySlopeFun μ C.val z i j) {0}ᶜ) :
    Set.EqOn (meromorphicSummation hq hC hc hA_tri hA_diag hA_diff) (fun _ ↦ 1)
      (admissibleDomain (q : ℂ) (c : ℂ)) :=
  (eqOn_meromorphicSummation hq hC hc hA_tri hA_diag hA_diff
    (hasSlopePoleBound_one q μ c) (fun _ _ ↦ by rw [Matrix.one_mul, Matrix.mul_one])).symm

section Pairwise

variable {q c : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
variable (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
  (fun m ↦ C.val.toSquareBlock μ m.val) c)
variable {A₁ A₂ : ℂ → Matrix ι ι ℂ}
variable (hA₁_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A₁ z).BlockTriangular μ)
variable (hA₂_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A₂ z).BlockTriangular μ)
variable (hA₁_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₁ z i j = scaleRowsBySlopeFun μ C.val z i j)
variable (hA₂_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₂ z i j = scaleRowsBySlopeFun μ C.val z i j)
variable (hA₁_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A₁ z i j) {0}ᶜ)
variable (hA₂_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A₂ z i j) {0}ᶜ)

/-- For two systems with the same graded model, `F₂ * F₁⁻¹` satisfies `HasSlopePoleBound`. -/
theorem hasSlopePoleBound_meromorphicSummation_mul_inv :
    HasSlopePoleBound q μ c (fun z ↦
      meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff z *
        (meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff z)⁻¹) :=
  (hasSlopePoleBound_meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff).mul
    (hasSlopePoleBound_meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff).inv

/-- For two systems `A₁, A₂` with the same graded model, `F₂ * F₁⁻¹` intertwines `A₁` and `A₂`
on `admissibleDomain q c`. -/
theorem meromorphicSummation_mul_inv_gauge_eq
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    (meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff ((q : ℂ) * z) *
        (meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff ((q : ℂ) * z))⁻¹) * A₁ z =
      A₂ z * (meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff z *
        (meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff z)⁻¹) := by
  rw [Matrix.mul_assoc,
    inv_gauge_eq hz (hasSlopePoleBound_meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff)
      (meromorphicSummation_gauge_eq hq hC hc hA₁_tri hA₁_diag hA₁_diff hz),
    ← Matrix.mul_assoc,
    meromorphicSummation_gauge_eq hq hC hc hA₂_tri hA₂_diag hA₂_diff hz,
    Matrix.mul_assoc]

/-- Uniqueness of the comparison gauge `F₂ * F₁⁻¹` on `admissibleDomain q c`. -/
theorem eqOn_meromorphicSummation_mul_inv {G : ℂ → Matrix ι ι ℂ} (hG : HasSlopePoleBound q μ c G)
    (hG_eq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), G ((q : ℂ) * z) * A₁ z = A₂ z * G z) :
    Set.EqOn G (fun z ↦
      meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff z *
        (meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff z)⁻¹)
      (admissibleDomain (q : ℂ) (c : ℂ)) := by
  let F₁ := meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff
  have hGF₁ := eqOn_meromorphicSummation hq hC hc hA₂_tri hA₂_diag hA₂_diff
    (hG.mul (hasSlopePoleBound_meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff))
    fun z hz ↦ by
      rw [Matrix.mul_assoc, meromorphicSummation_gauge_eq hq hC hc hA₁_tri hA₁_diag hA₁_diff hz,
        ← Matrix.mul_assoc, hG_eq z hz, Matrix.mul_assoc]
  intro z hz
  have hF₁_det : IsUnit (F₁ z).det :=
    ((hasSlopePoleBound_meromorphicSummation hq hC hc hA₁_tri hA₁_diag hA₁_diff).blockUnitriangular
      hz).isUnit_det
  calc
    G z = G z * F₁ z * (F₁ z)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF₁_det, Matrix.mul_one]
    _ = _ := congrArg (· * (F₁ z)⁻¹) (hGF₁ hz)

end Pairwise

section StokesTransition

variable {q c d : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {μ : ι → ℤ} {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ)
variable (hc : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
  (fun m ↦ C.val.toSquareBlock μ m.val) c)
variable (hd : IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
  (fun m ↦ C.val.toSquareBlock μ m.val) d)
variable {A : ℂ → Matrix ι ι ℂ}
variable (hA_tri_c : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
variable (hA_tri_d : ∀ z ∈ admissibleDomain (q : ℂ) (d : ℂ), (A z).BlockTriangular μ)
variable (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeFun μ C.val z i j)
variable (hA_diff : ∀ i j, μ i < μ j → DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)

/-- On `admissibleDomain q c ∩ admissibleDomain q d`, `F_c⁻¹ * F_d` is block upper unitriangular. -/
theorem stokesTransition_blockUnitriangular
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :
    ((meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff z)⁻¹ *
      meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff z).BlockUnitriangular μ :=
  ((hasSlopePoleBound_meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff).blockUnitriangular
    hz.1).inv.mul
    ((hasSlopePoleBound_meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff).blockUnitriangular
      hz.2)

/-- Each entry of `F_c⁻¹ * F_d` is holomorphic on `admissibleDomain q c ∩ admissibleDomain q d`. -/
theorem stokesTransition_analyticOnNhd (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦
      ((meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff z)⁻¹ *
        meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff z) i j)
      (admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) := by
  intro z hz
  have hFc := hasSlopePoleBound_meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff
  have hFd := hasSlopePoleBound_meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff
  have hdet : (meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff z).det ≠ 0 :=
    (hFc.blockUnitriangular hz.1).det_eq_one ▸ one_ne_zero
  exact AnalyticAt.matrix_mul_apply
    (fun a b ↦ AnalyticAt.matrix_inv_apply (fun x y ↦ hFc.analyticOnNhd hq x y z hz.1) hdet a b)
    (fun a b ↦ hFd.analyticOnNhd hq a b z hz.2) i j

/-- On `admissibleDomain q c ∩ admissibleDomain q d`, `F_c⁻¹ * F_d` is a horizontal automorphism
of the graded model `scaleRowsBySlopeFun μ C.val`. -/
theorem stokesTransition_gauge_eq
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :
    ((meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff ((q : ℂ) * z))⁻¹ *
        meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff ((q : ℂ) * z)) *
        scaleRowsBySlopeFun μ C.val z =
      scaleRowsBySlopeFun μ C.val z *
        ((meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff z)⁻¹ *
          meromorphicSummation hq hC hd hA_tri_d hA_diag hA_diff z) := by
  rw [Matrix.mul_assoc,
    meromorphicSummation_gauge_eq hq hC hd hA_tri_d hA_diag hA_diff hz.2,
    ← Matrix.mul_assoc,
    inv_gauge_eq hz.1 (hasSlopePoleBound_meromorphicSummation hq hC hc hA_tri_c hA_diag hA_diff)
      (meromorphicSummation_gauge_eq hq hC hc hA_tri_c hA_diag hA_diff hz.1),
    Matrix.mul_assoc]

end StokesTransition

end Summation

end TauCeti
