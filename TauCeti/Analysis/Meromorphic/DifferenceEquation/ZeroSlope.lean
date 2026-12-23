/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Basic
public import TauCeti.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MaxAbsRowSum
import TauCeti.LinearAlgebra.Dimension.Submodule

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

section Scalar

variable (ι) [Nonempty ι] (p c : 𝕜ˣ) (h : ¬ IsOfFinOrder p)

omit [Nonempty ι] in
private theorem scalar_val_eq_algebraMap :
    (Matrix.GeneralLinearGroup.scalar ι c).val = algebraMap 𝕜 (Matrix ι ι 𝕜) (c : 𝕜) := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]

/-- A scalar matrix on a nonzero space resonates exactly at powers equal to the scalar. -/
theorem mem_zeroSlopeResonantFinset_scalar_iff (m : ℤ) :
    m ∈ zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar ι c).val ↔
      p ^ m = c := by
  rw [mem_zeroSlopeResonantFinset, scalar_val_eq_algebraMap,
    spectrum.scalar_eq, Set.mem_singleton_iff, ← Units.val_inj, Units.val_zpow_eq_zpow_val]

/-- Reindex scalar resonant degrees by the corresponding equality of units. -/
def zeroSlopeScalarResonanceEquiv :
    ↥(zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar ι c).val) ≃
      {m : ℤ // p ^ m = c} :=
  Equiv.subtypeEquivRight (mem_zeroSlopeResonantFinset_scalar_iff ι p c h)

@[simp↓] theorem zeroSlopeScalarResonanceEquiv_apply_val
    (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar ι c).val) :
    (zeroSlopeScalarResonanceEquiv ι p c h m).val = m.val :=
  Equiv.subtypeEquivRight_apply_coe _ _

@[simp↓] theorem zeroSlopeScalarResonanceEquiv_symm_apply_val (m : {m : ℤ // p ^ m = c}) :
    ((zeroSlopeScalarResonanceEquiv ι p c h).symm m).val = m.val :=
  Equiv.subtypeEquivRight_symm_apply_coe _ _

omit [Nonempty ι] in
/-- At each scalar resonance the entire coefficient operator vanishes. -/
theorem mulVecLin_sub_scalar_eq_zero_of_mem_zeroSlopeResonantFinset
    (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar ι c).val) :
    ((p : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) -
      (Matrix.GeneralLinearGroup.scalar ι c).val).mulVecLin = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  rw [← Units.val_zpow_eq_zpow_val,
    (mem_zeroSlopeResonantFinset_scalar_iff ι p c h _).mp m.prop,
    scalar_val_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
    sub_self, Matrix.mulVecLin_zero]

end Scalar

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
private theorem vectorLaurentCoeff_sum_coe_sort_vectorLaurentMonomial (S : Finset ℤ)
    (v : S → ι → 𝕜) (n : ℤ) :
    vectorLaurentCoeff n (∑ m : S, vectorLaurentMonomial m (v m)) =
      if h : n ∈ S then v ⟨n, h⟩ else 0 := by
  have h := vectorLaurentCoeff_sum_vectorLaurentMonomial S
    (fun m ↦ if h : m ∈ S then v ⟨m, h⟩ else 0) n
  rw [← Finset.sum_coe_sort] at h
  simp only [Finset.coe_mem, dite_true, Subtype.coe_eta] at h
  rw [h]
  split_ifs <;> rfl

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
      vectorLaurentCoeff_sum_coe_sort_vectorLaurentMonomial]
    split_ifs with h
    · exact LinearMap.mem_ker.mp (v ⟨n, h⟩).property
    · exact map_zero _⟩
  left_inv x := by
    apply Subtype.ext
    apply vectorLaurentCoeff_injective
    funext n
    dsimp only
    rw [vectorLaurentCoeff_sum_coe_sort_vectorLaurentMonomial]
    split_ifs with h
    · rfl
    · refine Eq.symm (Matrix.mulVec_injective_of_isUnit
        (isUnit_zpow_smul_one_sub_of_notMem q hq C h) ?_)
      rw [Matrix.mulVec_zero, ← Matrix.mulVecLin_apply,
        ← vectorLaurentCoeff_rescaleSubMonomial_zero, LinearMap.mem_ker.mp x.property, map_zero]
  right_inv v := by
    ext m i
    dsimp only
    rw [vectorLaurentCoeff_sum_coe_sort_vectorLaurentMonomial, dite_eq_left m.property]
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
  let : NormedAddCommGroup (Matrix ι ι 𝕜) := Matrix.linftyOpNormedAddCommGroup
  obtain ⟨B, hB⟩ := hinv.norm.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  rw [Matrix.coe_maxAbsRowSum_eq_linfty_opNorm]
  exact (hB ⟨n, rfl⟩).trans (le_max_left _ _)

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

private theorem zeroSlopeCokerProj_mk (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q) (C : Matrix ι ι 𝕜)
    (y : ι → K) (m : zeroSlopeResonantFinset q hq C) :
    zeroSlopeCokerProj q hq C (Submodule.Quotient.mk y) m =
      Submodule.Quotient.mk (vectorLaurentCoeff m y) := (rfl)

private theorem zeroSlopeCokerProj_surjective (q : 𝕜ˣ) (hq : ¬ IsOfFinOrder q)
    (C : Matrix ι ι 𝕜) : Surjective (zeroSlopeCokerProj q hq C) := by
  intro v
  choose a ha using fun m : zeroSlopeResonantFinset q hq C ↦
    Submodule.Quotient.mk_surjective
      (p := LinearMap.range (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C).mulVecLin)) (v m)
  refine ⟨Submodule.Quotient.mk (∑ m : zeroSlopeResonantFinset q hq C,
    vectorLaurentMonomial m (a m)), ?_⟩
  ext m
  rw [zeroSlopeCokerProj_mk, vectorLaurentCoeff_sum_coe_sort_vectorLaurentMonomial,
    dite_eq_left m.property]
  exact ha m

private theorem exists_preimage_of_zeroSlopeCokerProj_eq_zero [CompleteSpace 𝕜]
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) {y : ι → K}
    (hy : ∀ m ∈ zeroSlopeResonantFinset q (Units.not_isOfFinOrder_of_norm_ne_one hq.ne)
      C.val, vectorLaurentCoeff m y ∈
        LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) :
    y ∈ LinearMap.range (rescaleSubMonomial q 0 C.val) := by
  classical
  have hq' : ¬ IsOfFinOrder q := Units.not_isOfFinOrder_of_norm_ne_one hq.ne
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
  have hnotMem (m : ℤ) (hm : S.sup Int.natAbs < m.natAbs) : m ∉ S :=
    fun hmS ↦ (Finset.le_sup (f := Int.natAbs) hmS).not_gt hm
  obtain ⟨N₀, hN₀⟩ := exists_vectorLaurentCoeff_lower_bound y
  let N₁ : ℕ := max N₀ (S.sup Int.natAbs + 1)
  have hneg : ∀ m < -(N₁ : ℤ), c m = 0 := fun m hm ↦ by
    simp only [c, dite_eq_right (hnotMem m (by omega)), hN₀ m (by omega), Matrix.mulVec_zero]
  obtain ⟨r, K₀, hr, hyb⟩ := exists_weighted_vectorLaurentCoeff_bound y
  obtain ⟨B, hB0, hB⟩ := exists_bound_maxAbsRowSum_inv_zpow_smul_one_sub q hq C
  have hev : ∀ᶠ n : ℕ in atTop, ‖r ^ n • c n‖ ≤ B * max K₀ 0 :=
    eventually_atTop.mpr ⟨S.sup Int.natAbs + 1, fun n hn ↦ by
      simp only [c, dite_eq_right (hnotMem n (by omega))]
      rw [← Matrix.mulVec_smul]
      exact ((M n)⁻¹.norm_mulVec_le _).trans <| mul_le_mul (by simpa [M] using hB n)
        ((hyb n).trans (le_max_left _ _)) (norm_nonneg _) hB0⟩
  obtain ⟨B', hB'⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
  obtain ⟨x, hx⟩ := exists_vector_of_laurentCoeff_bound hr hneg fun n ↦ hB' ⟨n, rfl⟩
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
        (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val) →
          ((ι → 𝕜) ⧸ LinearMap.range
            (((q : 𝕜) ^ (m : ℤ) • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) :=
  LinearEquiv.ofBijective
    (zeroSlopeCokerProj q (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val)
    ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun qy hqy ↦ by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      apply exists_preimage_of_zeroSlopeCokerProj_eq_zero q hq C
      intro m hm
      have hm' := congrFun (LinearMap.mem_ker.mp hqy) ⟨m, hm⟩
      rwa [Submodule.mkQ_apply, zeroSlopeCokerProj_mk, Pi.zero_apply,
        Submodule.Quotient.mk_eq_zero] at hm'),
      zeroSlopeCokerProj_surjective q _ C.val⟩

/-- Evaluating `zeroSlopeCokerEquiv` on a quotient class projects its resonant Laurent
coefficients. -/
@[simp]
theorem zeroSlopeCokerEquiv_mk (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜) (y : ι → K)
    (m : zeroSlopeResonantFinset q
      (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val) :
    zeroSlopeCokerEquiv q hq C (Submodule.Quotient.mk y) m =
      Submodule.Quotient.mk (vectorLaurentCoeff m y) :=
  zeroSlopeCokerProj_mk q _ C.val y m

/-- Over a complete field with `‖q‖ < 1`, the cokernel dimension of the slope-zero difference
operator is the sum of the cokernel dimensions of `q^m I - C` over the resonant degrees. -/
theorem finrank_quotient_range_rescaleSubMonomial_zero (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C.val)) =
      ∑ m ∈ zeroSlopeResonantFinset q
        (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val,
        Module.finrank 𝕜 ((ι → 𝕜) ⧸
          LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin)) := by
  rw [(zeroSlopeCokerEquiv q hq C).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort
    (zeroSlopeResonantFinset q (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val)
    fun m ↦ Module.finrank 𝕜 ((ι → 𝕜) ⧸
      LinearMap.range (((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val).mulVecLin))

/-- **Euler characteristic zero at slope zero.** Over a complete field with `‖q‖ < 1`, the
kernel and cokernel of the slope-zero difference operator have the same finite dimension. -/
theorem finrank_ker_eq_finrank_quotient_range_rescaleSubMonomial_zero (q : 𝕜ˣ)
    (hq : ‖(q : 𝕜)‖ < 1) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (rescaleSubMonomial q 0 C.val)) =
      Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q 0 C.val)) := by
  rw [finrank_ker_rescaleSubMonomial_zero q
      (Units.not_isOfFinOrder_of_norm_ne_one hq.ne) C.val,
    finrank_quotient_range_rescaleSubMonomial_zero q hq C]
  exact Finset.sum_congr rfl fun m _ ↦
    (LinearMap.finrank_quotient_range_eq_finrank_ker _).symm

/-- Over a complete field with `‖q‖ < 1`, a nonresonant slope-zero difference operator is
bijective. -/
theorem rescaleSubMonomial_zero_bijective_of_forall_isUnit (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    (C : Matrix.GeneralLinearGroup ι 𝕜)
    (h : ∀ m : ℤ, IsUnit ((q : 𝕜) ^ m • (1 : Matrix ι ι 𝕜) - C.val)) :
    Bijective (rescaleSubMonomial q 0 C.val) := by
  have hq' : ¬ IsOfFinOrder q := Units.not_isOfFinOrder_of_norm_ne_one hq.ne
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
