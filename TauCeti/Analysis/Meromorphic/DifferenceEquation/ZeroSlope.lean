/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MaxAbsRowSum

/-!
# Slope zero for analytic difference equations

For a constant invertible matrix `C`, the slope-zero operator `x ↦ x(qz) - C x(z)` on
meromorphic vector germs acts diagonally in Laurent degrees by `q^m I - C`. When `q` has
infinite multiplicative order, only finitely many exponents `m : ℤ` have `q^m ∈ spectrum 𝕜 C`.
Laurent projection identifies the kernel and (over a complete field with `‖q‖ < 1`) the cokernel
with the finite products of `ker (q^m I - C)` and `coker (q^m I - C)` over resonant degrees,
giving Euler characteristic zero and bijectivity in the nonresonant case.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §3.1 and Appendix A.7.
-/

public noncomputable section

open Filter Function
open scoped Matrix Topology

namespace TauCeti.meromorphicGerms

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

local notation "K" => meromorphicGerms 𝕜 0

/-- The finite set of integer exponents `m` at which `q^m` lies in the spectrum of `C`. -/
def zeroSlopeResonantFinset (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜) :
    Finset ℤ :=
  (C.finite_spectrum.preimage (f := fun m : ℤ ↦ (q : 𝕜) ^ m) fun a _ b _ hab ↦
    injective_zpow_iff_not_isOfFinOrder.mpr hq
      (Units.ext (by simpa only [Units.val_zpow_eq_zpow_val] using hab))).toFinset

/-- An integer `m` lies in `zeroSlopeResonantFinset q hq C` iff `q^m ∈ spectrum 𝕜 C`. -/
@[simp]
theorem mem_zeroSlopeResonantFinset (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜)
    (m : ℤ) :
    m ∈ zeroSlopeResonantFinset q hq C ↔ (q : 𝕜) ^ m ∈ spectrum 𝕜 C := by
  simp [zeroSlopeResonantFinset]

/-- An integer `m` lies in `zeroSlopeResonantFinset q hq C` iff `q^m I - C` is not a unit. -/
theorem mem_zeroSlopeResonantFinset_iff_not_isUnit (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) (m : ℤ) :
    m ∈ zeroSlopeResonantFinset q hq C ↔ ¬ IsUnit ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C) := by
  rw [mem_zeroSlopeResonantFinset, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]

/-- The slope-zero difference operator acts on degree-`m` Laurent coefficients by `q^m I - C`. -/
theorem vectorLaurentCoeff_rescaleSubMonomial_zero (q : 𝕜ˣ) (C : Matrix ι ι 𝕜)
    (x : ι → K) (m : ℤ) :
    vectorLaurentCoeff m (rescaleSubMonomial q 0 C x) =
      ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C).mulVecLin (vectorLaurentCoeff m x) := by
  rw [vectorLaurentCoeff_rescaleSubMonomial, Nat.cast_zero, sub_zero, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem isUnit_zpow_smul_one_sub_of_notMem (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) {m : ℤ} (hm : m ∉ zeroSlopeResonantFinset q hq C) :
    IsUnit ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C) := by
  rwa [← not_not (a := IsUnit _), ← mem_zeroSlopeResonantFinset_iff_not_isUnit q hq C m]

omit [Fintype ι] [DecidableEq ι] in
private theorem vectorLaurentCoeff_sum_vectorLaurentMonomial (S : Finset ℤ) (v : S → ι → 𝕜)
    (n : ℤ) :
    vectorLaurentCoeff n (∑ m : S, vectorLaurentMonomial m (v m)) =
      if h : n ∈ S then v ⟨n, h⟩ else 0 := by
  rw [map_sum]
  simp only [vectorLaurentCoeff_vectorLaurentMonomial]
  split_ifs with h
  · exact (Finset.sum_eq_single (⟨n, h⟩ : S)
      (fun b _ hbn ↦ ite_eq_right fun hnb ↦ hbn (Subtype.ext hnb.symm))
      (fun hn ↦ (hn (Finset.mem_univ _)).elim)).trans (ite_eq_left rfl)
  · exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun hnb : n = (b : ℤ) ↦ h (hnb ▸ b.property)

private theorem eq_zero_of_mulVec_eq_zero_of_isUnit {A : Matrix ι ι 𝕜} (hA : IsUnit A)
    {v : ι → 𝕜} (hv : A *ᵥ v = 0) : v = 0 := by
  have h := congrArg (A⁻¹ *ᵥ ·) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact h

/-- Projecting to resonant Laurent coefficients identifies the kernel of the slope-zero
difference operator with the finite product of `ker (q^m I - C)`. -/
def zeroSlopeKerEquiv (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜) :
    LinearMap.ker (rescaleSubMonomial q 0 C) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset q hq C) →
        LinearMap.ker (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin) where
  toFun x m := ⟨vectorLaurentCoeff m x.val, by
    rw [LinearMap.mem_ker, ← vectorLaurentCoeff_rescaleSubMonomial_zero,
      LinearMap.mem_ker.mp x.property, map_zero]⟩
  invFun v := ⟨∑ m : zeroSlopeResonantFinset q hq C, vectorLaurentMonomial m (v m).val, by
    rw [LinearMap.mem_ker]
    apply vectorLaurentCoeff_injective
    funext n
    dsimp only
    rw [map_zero, vectorLaurentCoeff_rescaleSubMonomial_zero,
      vectorLaurentCoeff_sum_vectorLaurentMonomial]
    split_ifs with h
    · exact LinearMap.mem_ker.mp (v ⟨n, h⟩).property
    · exact map_zero _⟩
  left_inv x := by
    apply Subtype.ext
    apply vectorLaurentCoeff_injective
    funext n
    dsimp only
    rw [vectorLaurentCoeff_sum_vectorLaurentMonomial]
    split_ifs with h
    · rfl
    · refine (eq_zero_of_mulVec_eq_zero_of_isUnit
        (isUnit_zpow_smul_one_sub_of_notMem q hq C h) ?_).symm
      rw [← Matrix.mulVecLin_apply, ← vectorLaurentCoeff_rescaleSubMonomial_zero,
        LinearMap.mem_ker.mp x.property, map_zero]
  right_inv v := by
    ext m i
    dsimp only
    rw [vectorLaurentCoeff_sum_vectorLaurentMonomial, dite_eq_left m.property]
  map_add' x y := by ext m i; simp
  map_smul' c x := by ext m i; simp

/-- Evaluation of `zeroSlopeKerEquiv` takes the degree-`m` Laurent coefficient. -/
@[simp]
theorem zeroSlopeKerEquiv_apply (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜)
    (x : LinearMap.ker (rescaleSubMonomial q 0 C)) (m : zeroSlopeResonantFinset q hq C) :
    (zeroSlopeKerEquiv q hq C x m).val = vectorLaurentCoeff m x.val := (rfl)

/-- The inverse of `zeroSlopeKerEquiv` sums the resonant Laurent monomials. -/
@[simp]
theorem zeroSlopeKerEquiv_symm_val (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜)
    (v : (m : zeroSlopeResonantFinset q hq C) →
      LinearMap.ker (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin)) :
    ((zeroSlopeKerEquiv q hq C).symm v).val =
      ∑ m : zeroSlopeResonantFinset q hq C, vectorLaurentMonomial m (v m).val := (rfl)

/-- The kernel dimension of the slope-zero difference operator is the sum of the nullities of
`q^m I - C` over the resonant degrees. -/
theorem finrank_ker_rescaleSubMonomial_zero (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (rescaleSubMonomial q 0 C)) =
      ∑ m ∈ zeroSlopeResonantFinset q hq C,
        Module.finrank 𝕜 (LinearMap.ker (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C).mulVecLin)) := by
  rw [(zeroSlopeKerEquiv q hq C).finrank_eq, Module.finrank_pi_fintype,
    ← Finset.sum_coe_sort (zeroSlopeResonantFinset q hq C)]

private theorem exists_bound_maxAbsRowSum_inv_zpow_smul_one_sub (q : 𝕜ˣ)
    (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (Matrix.maxAbsRowSum (((q : 𝕜) ^ n • (1 : Matrix ι ι 𝕜) - C.val)⁻¹) : ℝ) ≤ B := by
  let f (n : ℕ) : Matrix ι ι 𝕜 := (q : 𝕜) ^ n • (1 : Matrix ι ι 𝕜) - C.val
  have hf : Tendsto f atTop (𝓝 (-C.val)) := by
    have hq0 : Tendsto (fun n : ℕ ↦ (q : 𝕜) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    simpa [f] using (hq0.smul_const (1 : Matrix ι ι 𝕜)).sub_const C.val
  have hdet : IsUnit (-C.val).det := (Matrix.isUnit_iff_isUnit_det (-C.val)).mp C.isUnit.neg
  have hinv : Tendsto (fun n : ℕ ↦ (f n)⁻¹) atTop (𝓝 ((-C.val)⁻¹)) :=
    (continuousAt_matrix_inv (-C.val) (NormedRing.inverse_continuousAt hdet.unit)).tendsto.comp hf
  have hev : ∀ᶠ n in atTop, ∀ i j : ι, ‖(f n)⁻¹ i j‖ ≤ ‖(-C.val)⁻¹ i j‖ + 1 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have hij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i) j).norm
    exact (hij.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hn ↦ hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C0 : ℝ := ∑ i : ι, ∑ j : ι, (‖(-C.val)⁻¹ i j‖ + 1)
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let B := max C0 (∑ k ∈ Finset.range N, (Matrix.maxAbsRowSum ((f k)⁻¹) : ℝ))
  refine ⟨B, le_trans hC0 (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (Finset.single_le_sum (s := Finset.range N)
      (f := fun k ↦ (Matrix.maxAbsRowSum ((f k)⁻¹) : ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← Real.coe_toNNReal C0 hC0, NNReal.coe_le_coe, Matrix.maxAbsRowSum_le_iff]
    intro i
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal C0 hC0]
    exact (Finset.sum_le_sum fun j _ ↦ hN n (not_lt.mp hn) i j).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, (‖(-C.val)⁻¹ i j‖ + 1))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i))

private noncomputable def zeroSlopeCokerProj (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) :
    ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C)) →ₗ[𝕜]
      (m : zeroSlopeResonantFinset q hq C) →
        ((ι → 𝕜) ⧸ LinearMap.range (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin)) :=
  Submodule.liftQ _
    (LinearMap.pi fun m ↦
      ((LinearMap.range (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin)).mkQ).comp
        (vectorLaurentCoeff (m : ℤ)))
    (by
      rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      ext m
      simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
        vectorLaurentCoeff_rescaleSubMonomial_zero]
      exact ⟨vectorLaurentCoeff m x, rfl⟩)

private theorem zeroSlopeCokerProj_surjective (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) : Surjective (zeroSlopeCokerProj q hq C) := by
  intro v
  choose a ha using fun m : zeroSlopeResonantFinset q hq C ↦
    Submodule.Quotient.mk_surjective
      (p := LinearMap.range (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin)) (v m)
  refine ⟨Submodule.Quotient.mk (∑ m : zeroSlopeResonantFinset q hq C,
    vectorLaurentMonomial m (a m)), ?_⟩
  ext m
  simp only [zeroSlopeCokerProj, Submodule.liftQ_apply, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, Submodule.mkQ_apply, vectorLaurentCoeff_sum_vectorLaurentMonomial,
    dite_eq_left m.property]
  exact ha m

private theorem exists_preimage_of_zeroSlopeCokerProj_eq_zero [CompleteSpace 𝕜]
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) {y : ι → K}
    (hy : ∀ m ∈ zeroSlopeResonantFinset q (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one)
      C.val, vectorLaurentCoeff m y ∈
        LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) :
    y ∈ LinearMap.range (rescaleSubMonomial q 0 C.val) := by
  classical
  let hq' : ¬ IsOfFinOrder q := fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one
  let S := zeroSlopeResonantFinset q hq' C.val
  let M (m : ℤ) : Matrix ι ι 𝕜 := (q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val
  let c (m : ℤ) : ι → 𝕜 :=
    if hm : m ∈ S then (hy m hm).choose else (M m)⁻¹ *ᵥ vectorLaurentCoeff m y
  have hc (m : ℤ) : M m *ᵥ c m = vectorLaurentCoeff m y := by
    dsimp only [c]
    by_cases hm : m ∈ S
    · rw [dite_eq_left hm]; exact (hy m hm).choose_spec
    · rw [dite_eq_right hm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_zpow_smul_one_sub_of_notMem q hq' C.val hm)),
        Matrix.one_mulVec]
  obtain ⟨N₀, hN₀⟩ := exists_vectorLaurentCoeff_lower_bound y
  let N₁ : ℕ := max N₀ (S.sup Int.natAbs + 1)
  have hneg : ∀ m < -(N₁ : ℤ), c m = 0 := fun m hm ↦ by
    have hmS : m ∉ S := fun hmS ↦ by have := Finset.le_sup (f := Int.natAbs) hmS; omega
    simp only [c, dite_eq_right hmS, hN₀ m (by omega), Matrix.mulVec_zero]
  obtain ⟨r, K₀, hr, hyb⟩ := exists_weighted_vectorLaurentCoeff_bound y
  obtain ⟨B, hB0, hB⟩ := exists_bound_maxAbsRowSum_inv_zpow_smul_one_sub q hq C
  let Npos : ℕ := S.sup Int.natAbs + 1
  let B' : ℝ := max (B * max K₀ 0) (∑ j ∈ Finset.range Npos, ‖r ^ j • c j‖)
  have hcb (n : ℕ) : ‖r ^ n • c n‖ ≤ B' := by
    by_cases hn : n < Npos
    · exact (Finset.single_le_sum (f := fun j : ℕ ↦ ‖r ^ j • c j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hnS : (n : ℤ) ∉ S := fun h ↦ by have := Finset.le_sup (f := Int.natAbs) h; omega
      simp only [c, dite_eq_right hnS]
      rw [← Matrix.mulVec_smul]
      exact ((M n)⁻¹.norm_mulVec_le _).trans <| (mul_le_mul (by simpa [M] using hB n)
        ((hyb n).trans (le_max_left _ _)) (norm_nonneg _) hB0).trans (le_max_left _ _)
  obtain ⟨x, hx⟩ := exists_vector_of_laurentCoeff_bound hr hneg hcb
  refine ⟨x, vectorLaurentCoeff_injective (funext fun m ↦ ?_)⟩
  simpa only [vectorLaurentCoeff_rescaleSubMonomial_zero, Matrix.mulVecLin_apply, hx m] using hc m

section Complete

variable [CompleteSpace 𝕜]

/-- Over a complete field with `‖q‖ < 1`, projecting to resonant Laurent degrees identifies
the cokernel of the slope-zero difference operator with the finite product of
`coker (q^m I - C)`. -/
def zeroSlopeCokerEquiv (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C.val)) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset q
        (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val) →
          ((ι → 𝕜) ⧸ LinearMap.range
            (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) :=
  LinearEquiv.ofBijective
    (zeroSlopeCokerProj q (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val)
    ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun qy hqy ↦ by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      apply exists_preimage_of_zeroSlopeCokerProj_eq_zero q hq C
      intro m hm
      have hm' := congrFun (LinearMap.mem_ker.mp hqy) ⟨m, hm⟩
      simpa [zeroSlopeCokerProj, Submodule.Quotient.mk_eq_zero] using hm'),
      zeroSlopeCokerProj_surjective q _ C.val⟩

/-- Evaluating `zeroSlopeCokerEquiv` on a quotient class projects its resonant Laurent
coefficients. -/
@[simp]
theorem zeroSlopeCokerEquiv_mk (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜) (y : ι → K)
    (m : zeroSlopeResonantFinset q
      (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val) :
    zeroSlopeCokerEquiv q hq C (Submodule.Quotient.mk y) m =
      Submodule.Quotient.mk (vectorLaurentCoeff m y) := (rfl)

/-- Over a complete field with `‖q‖ < 1`, the cokernel dimension of the slope-zero difference
operator is the sum of the cokernel dimensions of `q^m I - C` over the resonant degrees. -/
theorem finrank_quotient_range_rescaleSubMonomial_zero (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C.val)) =
      ∑ m ∈ zeroSlopeResonantFinset q
        (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val,
        Module.finrank 𝕜 ((ι → 𝕜) ⧸
          LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) := by
  rw [(zeroSlopeCokerEquiv q hq C).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort
    (zeroSlopeResonantFinset q (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val)
    fun m ↦ Module.finrank 𝕜 ((ι → 𝕜) ⧸
      LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin))

/-- **Euler characteristic zero at slope zero.** Over a complete field with `‖q‖ < 1`, the
kernel and cokernel of the slope-zero difference operator have the same finite dimension. -/
theorem finrank_ker_eq_finrank_quotient_range_rescaleSubMonomial_zero (q : 𝕜ˣ)
    (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (rescaleSubMonomial q 0 C.val)) =
      Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C.val)) := by
  rw [finrank_ker_rescaleSubMonomial_zero q
      (fun h ↦ hq.ne (Units.isOfFinOrder_val.mpr h).norm_eq_one) C.val,
    finrank_quotient_range_rescaleSubMonomial_zero q hq C]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set f := ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin
  have h1 := (LinearMap.range f).finrank_quotient_add_finrank
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- Over a complete field with `‖q‖ < 1`, a nonresonant slope-zero difference operator is
bijective. -/
theorem rescaleSubMonomial_zero_bijective_of_forall_isUnit (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜)
    (h : ∀ m : ℤ, IsUnit ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val)) :
    Bijective (rescaleSubMonomial q 0 C.val) := by
  let hq' : ¬ IsOfFinOrder q := fun hfin ↦ hq.ne (Units.isOfFinOrder_val.mpr hfin).norm_eq_one
  have hempty : zeroSlopeResonantFinset q hq' C.val = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    exact fun m hm ↦ (mem_zeroSlopeResonantFinset_iff_not_isUnit q hq' C.val m).mp hm (h m)
  have hk : IsEmpty (zeroSlopeResonantFinset q hq' C.val) := Finset.isEmpty_coe_sort.mpr hempty
  refine ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_),
    LinearMap.range_eq_top.mp (Submodule.eq_top_iff'.mpr fun y ↦ ?_)⟩
  · exact congrArg Subtype.val (@Equiv.injective _ _ (zeroSlopeKerEquiv q hq' C.val).toEquiv
      ⟨x, hx⟩ 0 (funext fun m ↦ (hk.false m).elim))
  · exact exists_preimage_of_zeroSlopeCokerProj_eq_zero q hq C
      fun m hm ↦ (hk.false ⟨m, hm⟩).elim

end Complete

end TauCeti.meromorphicGerms
