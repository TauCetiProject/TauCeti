/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Weighted
public import TauCeti.Analysis.Sobolev.Conformal.Rellich
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Fredholm.CommonRestriction
import TauCeti.Analysis.Sobolev.Conformal.JetComparison
import TauCeti.Analysis.Sobolev.JetOperator.Couple

/-!
# The Fredholm theory of a Cauchy–Riemann operator does not depend on the exponent

Let `ρ` be a conformal weight of bounded geometry with a height function on an open set `U` of the
plane, for instance the metric of a punctured plane with cylindrical ends, and let `M` be a
Cauchy–Riemann field on `U` with values in a finite-dimensional space `V`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField`). This file proves that if its first-order operator
`D₂ : W^{1,2}_0(U, V) → L²(U, V)` is Fredholm, then `D_p : W^{1,p}_0(U, V) → Lᵖ(U, V)` is Fredholm
for every `2 ≤ p < ∞`, and its kernel and cokernel have the same dimensions
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq`). So `D_p` has the index
of `D₂` (`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq`), and it is onto if
and only if `D₂` is (`TauCeti.ConformalSobolev.IsCauchyRiemannField.surjective_iff`). The hypothesis
can be checked on either realization of `W^{1,2}_0`, by orthonormal jets in `L²(ρ ds dt)`
(`TauCeti.ConformalSobolev.W1p`) or by conformal jets in `L²(ds dt)`
(`TauCeti.ConformalSobolev.H1`), as the two operators are conjugate by isometries
(`TauCeti.ConformalSobolev.isFredholm_jetOperator_W1p_two_iff_H1`).

**Proof.** The kernel of `D₂` is finite-dimensional and its range is closed, and for large `n`
restriction to the set `K_n = {|τ| ≤ n}` is injective on the kernel. So there is an estimate
`‖h‖₂ ≤ C (‖D₂ h‖₂ + ‖ξ‖_{L²(K_n)})`. By the exponential weights along `τ` it holds with `p` in
place of `2`, and Rellich's theorem on the compact set `K_n` shows that `D_p` has closed range. Both
operators restrict to the operator from `W^{1,2}_0 ∩ W^{1,p}_0` to `L² ∩ Lᵖ`
(`TauCeti.jetOperatorInter`), and `L² ∩ Lᵖ` is dense in `L²` and in `Lᵖ`. A jet in `W^{1,2}_0`
whose image lies in `Lᵖ` lies in `W^{1,p}_0`, and conversely, by the regularity theorems which
change the exponent. So the theorem on Fredholm operators with a common restriction
(`ContinuousLinearMap.IsFredholm.isFredholm_and_finrank_eq_of_regularity`) applies.

## Main results

* `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq`: the operator on
  `W^{1,p}` is Fredholm, with kernel and cokernel of the dimensions on `W^{1,2}`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq`: the Fredholm index on
  `W^{1,p}` is the index on `W^{1,2}`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.surjective_iff`: the operator is onto on `W^{1,p}`
  if and only if it is on `W^{1,2}`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq_of_H1`,
  `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq_of_H1` and
  `TauCeti.ConformalSobolev.IsCauchyRiemannField.surjective_iff_of_H1`: the same three theorems from
  the realization of `W^{1,2}` by conformal jets.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.surjective_coprod_iff` and
  `TauCeti.ConformalSobolev.IsCauchyRiemannField.surjective_coprod_iff_of_H1`: surjectivity of the
  extended operators `(ξ, μ) ↦ D ξ + S μ` with a space of parameters `μ` does not depend on the
  exponent either.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the Fredholm index of real linear Cauchy–Riemann operators on `W^{1,p}`.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

open CompatibleCouple (mem_lebesgue_restrict_inter_iff)

variable {V : Type*} [NormedAddCommGroup V] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}

/-! ### The estimate of a Fredholm operator on `W^{1,2}` -/

section Estimate

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- The estimate of
`TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue` for a first-order
operator, in terms of weak jets. -/
private theorem IsHeight.exists_eLpNorm_le_of_isFredholm [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : MemLp M ∞ (areaMeasure U ρ))
    (hF : IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL)) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : ℝ × ℝ → V × V × V,
      IsWeakJet hρ.isOpen ρ h → MemLp h p (areaMeasure U ρ) →
        eLpNorm h p (areaMeasure U ρ) ≤ C * (eLpNorm (fun z ↦ M z (h z)) p (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) p ((areaMeasure U ρ).restrict K)) := by
  obtain ⟨K, hKU, hK, C, hC, hCb⟩ := hτ.exists_norm_le_mul_norm_add_norm_restrictValue hρ
    hF.finite_ker hF.isClosed_range
  refine ⟨K, hKU, hK, ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun h hh hhp ↦ ?_⟩
  let x : W1p V U ρ p := ⟨hhp.toLp h, hh.toLp_mem_W1p hρ hτ hpt hhp⟩
  have hx := hhp.coeFn_toLp
  have h₀ := ENNReal.ofReal_le_ofReal (hCb x)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm,
    ofReal_norm, ofReal_norm] at h₀
  convert h₀ using 2
  · exact (Lp.eNorm_toLp hhp).symm
  · congr 1
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_jetOperator hM (hhp.toLp h), hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) K (hhp.toLp h),
        ae_restrict_of_ae hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm

end Estimate

/-! ### The operator on `W^{1,2}` and on `W^{1,p}` -/

section CauchyRiemann

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V}
  {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- The a priori estimate gives the closed range on `W^{1,p}`. -/
private theorem IsCauchyRiemannField.isClosed_range (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)] {K : Set (ℝ × ℝ)} (hKU : K ⊆ U) (hK : IsCompact K) {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isWeight.isOpen ρ h →
      MemLp h 2 (areaMeasure U ρ) → eLpNorm h 2 (areaMeasure U ρ) ≤
        C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K))) :
    IsClosed (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).range :
      Set (Lp V p (areaMeasure U ρ))) := by
  obtain ⟨C, hC, hCb⟩ := hM.exists_eLpNorm_le hρ hτ hC₂ hE hp hpt
  refine W1p.isClosed_range_of_estimate hρ.isWeight hpt hK hKU _ (C := C.toReal) fun ξ ↦ ?_
  set x := toW1p p hρ.isWeight ξ
  have h := hCb _ (isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ.isWeight x)) (Lp.memLp _)
  have h₁ : eLpNorm (fun z ↦ M z ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) p
      (areaMeasure U ρ) = ‖(jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL x‖ₑ :=
    (eLpNorm_congr_ae (coeFn_jetOperator hM.memLp _)).symm.trans (Lp.eNorm_def _).symm
  have h₂ : eLpNorm (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1) p
      ((areaMeasure U ρ).restrict K) =
        ‖restrictValue V U ρ p K (x : Lp (V × V × V) p (areaMeasure U ρ))‖ₑ :=
    (eLpNorm_congr_ae (coeFn_restrictValue K _)).symm.trans (Lp.eNorm_def _).symm
  rw [h₁, h₂, ← Lp.eNorm_def] at h
  have h₃ := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness), toReal_eNorm,
    toReal_eNorm, toReal_eNorm, Submodule.norm_coe,
    show (x : Lp (V × V × V) p (areaMeasure U ρ)) = jetLp p hρ.isWeight ξ from
      coe_toW1p p hρ.isWeight ξ] at h₃
  exact h₃

/-- A jet in `W^{1,2}` with image in `Lᵖ` is a common jet. -/
private theorem IsCauchyRiemannField.exists_interFst_eq (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)] (x : W1p V U ρ 2)
    (y : (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).inter)
    (h : (jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL x =
      (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).interFst y) :
    ∃ x₀, ((CompatibleCouple.lebesgue ℝ (V × V × V) (areaMeasure U ρ) 2 p).restrict
      (W1p V U ρ 2) (W1p V U ρ p)).interFst x₀ = x := by
  have hx := isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ.isWeight x)
  have hg : (fun z ↦ M z ((x : Lp (V × V × V) 2 (areaMeasure U ρ)) z)) =ᵐ[areaMeasure U ρ]
      (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).interSnd y :=
    ((coeFn_jetOperator hM.memLp _).symm.trans (Lp.ext_iff.1 h)).trans (by
      rw [CompatibleCouple.interFst_apply, CompatibleCouple.interSnd_apply]
      exact CompatibleCouple.mem_lebesgue_inter_iff.1 y.property)
  have hxp := hM.memLp_of_memLp_two hρ hp hpt hx (Lp.memLp _) ((memLp_congr_ae hg).2 (Lp.memLp _))
  exact ⟨⟨(x, ⟨hxp.toLp _, hx.toLp_mem_W1p hρ.isWeight hτ hpt hxp⟩),
    mem_lebesgue_restrict_inter_iff.2 hxp.coeFn_toLp.symm⟩, CompatibleCouple.interFst_apply _ _⟩

/-- A jet in `W^{1,p}` with image in `L²` is a common jet. -/
private theorem exists_interSnd_eq (hρ : IsWeight U ρ) (hM : MemLp M ∞ (areaMeasure U ρ))
    (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) [Fact (1 ≤ p)] {K : Set (ℝ × ℝ)} (hKU : K ⊆ U)
    (hK : IsCompact K) {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h →
      MemLp h 2 (areaMeasure U ρ) → eLpNorm h 2 (areaMeasure U ρ) ≤
        C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K)))
    (x : W1p V U ρ p) (y : (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).inter)
    (h : (jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL x =
      (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).interSnd y) :
    ∃ x₀, ((CompatibleCouple.lebesgue ℝ (V × V × V) (areaMeasure U ρ) 2 p).restrict
      (W1p V U ρ 2) (W1p V U ρ p)).interSnd x₀ = x := by
  have hx := isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ x)
  have hg : (fun z ↦ M z ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) =ᵐ[areaMeasure U ρ]
      (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).interFst y :=
    ((coeFn_jetOperator hM _).symm.trans (Lp.ext_iff.1 h)).trans (by
      rw [CompatibleCouple.interFst_apply, CompatibleCouple.interSnd_apply]
      exact (CompatibleCouple.mem_lebesgue_inter_iff.1 y.property).symm)
  have hx2 := hx.memLp_two_of_memLp hρ hτ hM hC₂ hK hKU hE hp (Lp.memLp _)
    ((memLp_congr_ae hg).2 (Lp.memLp _))
  exact ⟨⟨(⟨hx2.toLp _, hx.toLp_mem_W1p hρ hτ ENNReal.ofNat_ne_top hx2⟩, x),
    mem_lebesgue_restrict_inter_iff.2 hx2.coeFn_toLp⟩, CompatibleCouple.interSnd_apply _ _⟩

/-- If the operator on `W^{1,2}` is Fredholm, the operator on `W^{1,p}` has closed range, and a jet
in `W^{1,p}` with image in `L²` is a common jet. -/
private theorem IsCauchyRiemannField.isClosed_range_and_exists_interSnd_eq
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL)) :
    IsClosed (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).range :
        Set (Lp V p (areaMeasure U ρ))) ∧
      ∀ (x : W1p V U ρ p) (y : (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).inter),
        (jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL x =
          (CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p).interSnd y →
        ∃ x₀, ((CompatibleCouple.lebesgue ℝ (V × V × V) (areaMeasure U ρ) 2 p).restrict
          (W1p V U ρ 2) (W1p V U ρ p)).interSnd x₀ = x := by
  obtain ⟨K, hKU, hK, C₂, hC₂, hE⟩ :=
    hτ.exists_eLpNorm_le_of_isFredholm ENNReal.ofNat_ne_top hρ.isWeight hM.memLp hF
  exact ⟨hM.isClosed_range hρ hτ hp hpt hKU hK hC₂ hE,
    exists_interSnd_eq hρ.isWeight hM.memLp hτ hp hKU hK hC₂ hE⟩

/-- **The kernel and the cokernel do not depend on the exponent.** Let `M` be a Cauchy–Riemann field
over a weight `ρ` of bounded geometry with a height function, and `2 ≤ p < ∞`. If the first-order
operator of `M` is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, V)`, for the norms of the metric
`ρ (ds² + dt²)`, then it is Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, and its kernel and its
cokernel there have the same dimensions as on `W^{1,2}_0(U, V)`. -/
theorem IsCauchyRiemannField.isFredholm_and_finrank_eq (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL)) :
    let D₂ := (jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL
    let D := (jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL
    IsFredholm D ∧ Module.finrank ℝ D.ker = Module.finrank ℝ D₂.ker ∧
      Module.finrank ℝ (Lp V p (areaMeasure U ρ) ⧸ D.range) =
        Module.finrank ℝ (Lp V 2 (areaMeasure U ρ) ⧸ D₂.range) := by
  obtain ⟨hcl, hreg⟩ := hM.isClosed_range_and_exists_interSnd_eq hρ hτ hp hpt hF
  let D := (CompatibleCouple.lebesgue ℝ (V × V × V) (areaMeasure U ρ) 2 p).restrict
    (W1p V U ρ 2) (W1p V U ρ p)
  let C := CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p
  have hC : C.IsRegular := CompatibleCouple.isRegular_lebesgue ENNReal.ofNat_ne_top hpt
  exact hF.isFredholm_and_finrank_eq_of_regularity (E₀ := D.inter) (F₀ := C.inter)
    (T₀ := (jetOperatorInter (W1p V U ρ 2) (W1p V U ρ p) M).toLinearMap)
    (i₁ := D.interFst.toLinearMap) (i₂ := D.interSnd.toLinearMap)
    (j₁ := C.interFst.toLinearMap) (j₂ := C.interSnd.toLinearMap) hcl
    (jetOperator_comp_subtypeL_interFst M) D.interFst_injective
    C.interFst_injective hC.denseRange_interFst (hM.exists_interFst_eq hρ hτ hp hpt)
    (jetOperator_comp_subtypeL_interSnd M) D.interSnd_injective
    C.interSnd_injective hC.denseRange_interSnd hreg

/-- **The Fredholm index does not depend on the exponent.** Let `M` be a Cauchy–Riemann field over a
weight `ρ` of bounded geometry with a height function, and `2 ≤ p < ∞`. If the first-order operator
of `M` is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, V)`, for the norms of the metric
`ρ (ds² + dt²)`, then it is Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, with the same index. -/
theorem IsCauchyRiemannField.isFredholm_and_index_eq (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL)) :
    IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ∧
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).index =
        ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).index := by
  obtain ⟨h, hker, hcoker⟩ := hM.isFredholm_and_finrank_eq hρ hτ hp hpt hF
  exact ⟨h, by rw [index_eq_finrank_sub, index_eq_finrank_sub, hker, hcoker]⟩

/-- **Surjectivity does not depend on the exponent.** Let `M` be a Cauchy–Riemann field over a
weight `ρ` of bounded geometry with a height function, and `2 ≤ p < ∞`. If the first-order operator
of `M` is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, V)`, then it is onto there if and only if it is
onto from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`. -/
theorem IsCauchyRiemannField.surjective_iff (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL)) :
    Function.Surjective ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ↔
      Function.Surjective ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL) := by
  obtain ⟨h, -, hcoker⟩ := hM.isFredholm_and_finrank_eq hρ hτ hp hpt hF
  have := h.finite_coker
  have := hF.finite_coker
  exact LinearMap.surjective_iff_of_finrank_coker_eq hcoker

/-- **Surjectivity of extended operators does not depend on the exponent.** Let `M` be a
Cauchy–Riemann field over a weight `ρ` of bounded geometry with a height function, whose first-order
operator `D₂` is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, V)`, and let `2 ≤ p < ∞`. Let `P` be a
space of parameters and let `S₂ : P → L²(U, V)` and `S : P → Lᵖ(U, V)` be operators for which
`S₂ μ` and `S μ` are the same function for every `μ`. Then `(ξ, μ) ↦ D₂ ξ + S₂ μ` is onto `L²(U, V)`
if and only if `(ξ, μ) ↦ D ξ + S μ`, for the first-order operator `D` of `M` on `W^{1,p}_0(U, V)`,
is onto `Lᵖ(U, V)`. -/
theorem IsCauchyRiemannField.surjective_coprod_iff {P : Type*} [TopologicalSpace P]
    [AddCommGroup P] [Module ℝ P] (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL))
    {S₂ : P →L[ℝ] Lp V 2 (areaMeasure U ρ)} {S : P →L[ℝ] Lp V p (areaMeasure U ρ)}
    (hS : ∀ μ, S₂ μ =ᵐ[areaMeasure U ρ] S μ) :
    Function.Surjective
        (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).coprod S) ↔
      Function.Surjective
        (((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).coprod S₂) := by
  obtain ⟨hcl, hreg⟩ := hM.isClosed_range_and_exists_interSnd_eq hρ hτ hp hpt hF
  let D := (CompatibleCouple.lebesgue ℝ (V × V × V) (areaMeasure U ρ) 2 p).restrict
    (W1p V U ρ 2) (W1p V U ρ p)
  let C := CompatibleCouple.lebesgue ℝ V (areaMeasure U ρ) 2 p
  have hC : C.IsRegular := CompatibleCouple.isRegular_lebesgue ENNReal.ofNat_ne_top hpt
  exact hF.surjective_coprod_iff_of_regularity (E₀ := D.inter) (F₀ := C.inter)
    (T₀ := (jetOperatorInter (W1p V U ρ 2) (W1p V U ρ p) M).toLinearMap)
    (i₁ := D.interFst.toLinearMap) (i₂ := D.interSnd.toLinearMap)
    (j₁ := C.interFst.toLinearMap) (j₂ := C.interSnd.toLinearMap)
    (S₁ := S₂.toLinearMap) (S₂ := S.toLinearMap) hcl
    (jetOperator_comp_subtypeL_interFst M)
    C.interFst_injective hC.denseRange_interFst (hM.exists_interFst_eq hρ hτ hp hpt)
    (jetOperator_comp_subtypeL_interSnd M)
    C.interSnd_injective hC.denseRange_interSnd hreg
    fun μ ↦ ⟨⟨(S₂ μ, S μ), CompatibleCouple.mem_lebesgue_inter_iff.2 (hS μ)⟩,
      CompatibleCouple.interFst_apply _ _, CompatibleCouple.interSnd_apply _ _⟩

end CauchyRiemann

/-- **The kernel and the cokernel do not depend on the exponent**, from the conformal realization of
`W^{1,2}`. Let `M` be a Cauchy–Riemann field over a weight `ρ` of bounded geometry with a height
function, and `2 ≤ p < ∞`. If the first-order operator of `M` is Fredholm on the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` in `L²(U)`, then it is
Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, for the norms of the metric `ρ (ds² + dt²)`, and its
kernel and its cokernel there have the same dimensions as on `TauCeti.ConformalSobolev.H1`. -/
theorem IsCauchyRiemannField.isFredholm_and_finrank_eq_of_H1 [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL)) :
    let D₂ := (jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL
    let D := (jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL
    IsFredholm D ∧ Module.finrank ℝ D.ker = Module.finrank ℝ D₂.ker ∧
      Module.finrank ℝ (Lp V p (areaMeasure U ρ) ⧸ D.range) =
        Module.finrank ℝ (Lp V 2 (volume.restrict U) ⧸ D₂.range) := by
  obtain ⟨h, hker, hcoker⟩ := hM.isFredholm_and_finrank_eq hρ hτ hp hpt
    ((isFredholm_jetOperator_W1p_two_iff_H1 hρ.isWeight).2 hF)
  exact ⟨h, hker.trans (finrank_ker_jetOperator_W1p_two_eq_H1 hρ.isWeight),
    hcoker.trans (finrank_coker_jetOperator_W1p_two_eq_H1 hρ.isWeight)⟩

/-- **The Fredholm index does not depend on the exponent**, from the conformal realization of
`W^{1,2}`: in the situation of
`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq_of_H1`, the first-order
operator is Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, with the same index as on the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets. -/
theorem IsCauchyRiemannField.isFredholm_and_index_eq_of_H1 [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL)) :
    IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ∧
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).index =
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).index := by
  obtain ⟨h, hker, hcoker⟩ := hM.isFredholm_and_finrank_eq_of_H1 hρ hτ hp hpt hF
  exact ⟨h, by rw [index_eq_finrank_sub, index_eq_finrank_sub, hker, hcoker]⟩

/-- **Surjectivity does not depend on the exponent**, from the conformal realization of `W^{1,2}`:
in the situation of
`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq_of_H1`, the first-order
operator is onto from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)` if and only if it is onto from the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets to `L²(U)`. -/
theorem IsCauchyRiemannField.surjective_iff_of_H1 [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL)) :
    Function.Surjective ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ↔
      Function.Surjective ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL) := by
  obtain ⟨h, -, hcoker⟩ := hM.isFredholm_and_finrank_eq_of_H1 hρ hτ hp hpt hF
  have := h.finite_coker
  have := hF.finite_coker
  exact LinearMap.surjective_iff_of_finrank_coker_eq hcoker

/-- **Surjectivity of extended operators does not depend on the exponent**, from the conformal
realization of `W^{1,2}`. In the situation of
`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq_of_H1`, let `D₂` and `D` be
the first-order operators of `M` on the closure `TauCeti.ConformalSobolev.H1` of the conformal jets
and on `W^{1,p}_0(U, V)`, and let `S₂ : P → L²(U)` and `S : P → Lᵖ(U, V)` be operators on a space
`P` of parameters with `S₂ μ = √ρ S μ`. Then `(ξ, μ) ↦ D ξ + S μ` is onto if and only if
`(ξ, μ) ↦ D₂ ξ + S₂ μ` is. -/
theorem IsCauchyRiemannField.surjective_coprod_iff_of_H1 {P : Type*} [TopologicalSpace P]
    [AddCommGroup P] [Module ℝ P] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL))
    {S₂ : P →L[ℝ] Lp V 2 (volume.restrict U)} {S : P →L[ℝ] Lp V p (areaMeasure U ρ)}
    (hS : ∀ μ, S₂ μ =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • S μ z) :
    Function.Surjective
        (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).coprod S) ↔
      Function.Surjective
        (((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).coprod S₂) := by
  have hw := hρ.isWeight
  -- `S₂` read in `L²(U, ρ ds dt)`.
  let S₁ : P →L[ℝ] Lp V 2 (areaMeasure U ρ) :=
    ((sqrtWeightL2Equiv V hw).symm.toContinuousLinearEquiv : _ →L[ℝ] _).comp S₂
  have hS₁ (μ : P) : S₂ μ =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • S₁ μ z := by
    simpa [S₁] using coeFn_sqrtWeightL2Equiv hw (S₁ μ)
  rw [← surjective_coprod_jetOperator_W1p_two_iff_H1 hw hS₁]
  refine hM.surjective_coprod_iff hρ hτ hp hpt ((isFredholm_jetOperator_W1p_two_iff_H1 hw).2 hF)
    fun μ ↦ areaMeasure_absolutelyContinuous.ae_eq ?_
  filter_upwards [hS μ, hS₁ μ, ae_restrict_mem hw.isOpen.measurableSet] with z h h₁ hz
  exact smul_right_injective V (Real.sqrt_pos.2 (hw.pos z hz)).ne' (h₁.symm.trans h)

end TauCeti.ConformalSobolev
