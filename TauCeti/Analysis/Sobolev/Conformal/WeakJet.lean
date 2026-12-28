/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Weak jets for a conformal metric

Let `ρ` be a conformal weight on an open set `U` of the plane. The elements of the Sobolev space
`W^{1,p}_0(U, V)` for the metric `ρ (ds² + dt²)` (`TauCeti.ConformalSobolev.W1p`) are orthonormal
jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` in `Lᵖ(U, ρ ds dt)`, defined as limits of the jets of test
functions. This file describes them without a limit and without fixing the exponent. A field
`f = (ξ, ξ_s, ξ_t)` on `U` is a **weak jet** (`TauCeti.ConformalSobolev.IsWeakJet`) when the
one-form `√ρ ξ_s ds + √ρ ξ_t dt` is the weak derivative of `ξ`. Elements of `W^{1,p}_0` are weak
jets, and conversely:

* a weak jet in `Lᵖ`, `p < ∞`, which vanishes outside a compact subset of `U` lies in `W^{1,p}_0`,
  by mollification;
* so does every weak jet in `Lᵖ` if `U` has an exhaustion by cutoffs whose gradients in the metric
  are bounded uniformly.

The second statement says that a complete metric has no boundary at infinity for `W^{1,p}`, so that
`W^{1,p}_0 = W^{1,p}`. It makes the membership of a jet in `W^{1,p}_0` a question of integrability
only, which is how regularity statements which change the exponent are proved.

## Main definitions

* `TauCeti.ConformalSobolev.jetForm`: the one-form recorded by a jet.
* `TauCeti.ConformalSobolev.IsWeakJet`: weak jets.

## Main results

* `TauCeti.ConformalSobolev.isWeakJet_of_mem_W1p`: elements of `W^{1,p}_0` are weak jets.
* `TauCeti.ConformalSobolev.IsWeakJet.ae_eq_zero`: a weak jet with vanishing value vanishes.
* `TauCeti.ConformalSobolev.IsWeakJet.cutoffCoeff`: the Leibniz rule for a smooth function.
* `TauCeti.ConformalSobolev.IsWeakJet.toLp_mem_W1p_of_isCompact`: weak jets in `Lᵖ` with compact
  support in `U` lie in `W^{1,p}_0`.
* `TauCeti.ConformalSobolev.IsWeakJet.toLp_mem_W1p_of_exhaustion`: weak jets in `Lᵖ` lie in
  `W^{1,p}_0` when `U` is exhausted by cutoffs with bounded gradients.

## References

* N. Meyers and J. Serrin, *H = W*, Proc. Nat. Acad. Sci. USA 51 (1964), 1055-1056.
* E. Hebey, *Nonlinear analysis on manifolds: Sobolev spaces and inequalities*, Courant Lecture
  Notes 5 (1999), on the density of compactly supported functions on complete manifolds.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Distributions Convolution

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} {f : ℝ × ℝ → V × V × V}

/-- The **differential recorded by a jet**: for a field `f = (ξ, ξ_s, ξ_t)`, the one-form
`√ρ ξ_s ds + √ρ ξ_t dt`, whose components in the orthonormal frame `ρ^(-1/2) ∂s`, `ρ^(-1/2) ∂t` of
the metric `ρ (ds² + dt²)` are `ξ_s` and `ξ_t`. -/
def jetForm (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (√(ρ z) • (f z).2.1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (√(ρ z) • (f z).2.2)

/-- The definition of the differential recorded by a jet, as a function of the point. -/
theorem jetForm_def (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) :
    jetForm ρ f = fun z ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (√(ρ z) • (f z).2.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (√(ρ z) • (f z).2.2) :=
  (rfl)

/-- The differential recorded by a jet, evaluated on a vector. -/
theorem jetForm_apply (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) (z v : ℝ × ℝ) :
    jetForm ρ f z v = v.1 • √(ρ z) • (f z).2.1 + v.2 • √(ρ z) • (f z).2.2 := by
  simp [jetForm]

/-- The differential recorded by a jet in `Lᵖ(U, ρ ds dt)` is locally `Lᵖ` on `U` for Lebesgue
measure. -/
theorem memLpLoc_jetForm (hρ : IsWeight U ρ) (hf : MemLp f p (areaMeasure U ρ)) :
    MemLpLoc p U (jetForm ρ f) :=
  memLpLoc_fst_smulRight_add_snd_smulRight hρ hf

/-- A field `f = (ξ, ξ_s, ξ_t)` is a **weak jet** on the open set `U` for the weight `ρ` when the
one-form `√ρ ξ_s ds + √ρ ξ_t dt` (`TauCeti.ConformalSobolev.jetForm`) is a weak derivative of `ξ` on
`U`: then `ξ_s` and `ξ_t` are the weak derivatives of `ξ` in the directions of the orthonormal frame
`ρ^(-1/2) ∂s`, `ρ^(-1/2) ∂t` of the metric `ρ (ds² + dt²)`. -/
def IsWeakJet (hU : IsOpen U) (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) : Prop :=
  HasWeakFDerivOn volume ⟨U, hU⟩ (fun z ↦ (f z).1) (jetForm ρ f)

/-- The definition of a weak jet. -/
theorem isWeakJet_iff {hU : IsOpen U} : IsWeakJet hU ρ f ↔
    HasWeakFDerivOn volume ⟨U, hU⟩ (fun z ↦ (f z).1) (jetForm ρ f) :=
  Iff.rfl

/-- The elements of `W^{1,p}_0(U, V)` are weak jets. -/
theorem isWeakJet_of_mem_W1p [CompleteSpace V] [Fact (1 ≤ p)] (hρ : IsWeight U ρ)
    (x : W1p V U ρ p) :
    IsWeakJet hρ.isOpen ρ (x : Lp (V × V × V) p (areaMeasure U ρ)) :=
  hasWeakFDerivOn_of_mem_W1p hρ x

/-- A field that agrees with a weak jet almost everywhere on `U` is a weak jet. -/
theorem IsWeakJet.congr_ae {hU : IsOpen U} (hf : IsWeakJet hU ρ f) {g : ℝ × ℝ → V × V × V}
    (h : f =ᵐ[volume.restrict U] g) : IsWeakJet hU ρ g :=
  (HasWeakFDerivOn.congr_ae hf (h.mono fun z hz ↦ by simp only [hz])).congr_ae_deriv
    (h.mono fun z hz ↦ by simp only [jetForm_def, hz])

/-- A weak jet with vanishing value vanishes. -/
theorem IsWeakJet.ae_eq_zero [CompleteSpace V] (hρ : IsWeight U ρ) (hf : IsWeakJet hρ.isOpen ρ f)
    (h : ∀ᵐ z ∂volume.restrict U, (f z).1 = 0) : f =ᵐ[volume.restrict U] 0 := by
  have h₀ := (HasWeakFDerivOn.congr_ae hf h).ae_eq hasWeakFDerivOn_zero
  filter_upwards [h, h₀, ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ hz
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  refine Prod.ext h₁ (Prod.ext ?_ ?_)
  · simpa [jetForm_apply, hs] using congr($h₂ (1, 0))
  · simpa [jetForm_apply, hs] using congr($h₂ (0, 1))

/-- **The Leibniz rule for weak jets.** For a weak jet `f` of `ξ` and a function `χ` smooth on `U`,
the coefficient field of `χ` applied to `f` is a weak jet of `χ ξ`. -/
theorem IsWeakJet.cutoffCoeff (hρ : IsWeight U ρ) (hf : IsWeakJet hρ.isOpen ρ f)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) :
    IsWeakJet hρ.isOpen ρ fun z ↦ cutoffCoeff V ρ χ z (f z) := by
  refine ((HasWeakFDerivOn.contDiffOn_smul hf (ψ := χ) hχ).congr_ae
    (.of_forall fun z ↦ by simp)).congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  have hχz (v : ℝ × ℝ) : fderiv ℝ χ z v =
      v.1 * fderiv ℝ χ z (1, 0) + v.2 * fderiv ℝ χ z (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [cutoffCoeff_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, jetForm_apply,
    ContinuousLinearMap.smulRight_apply,
    smul_add, smul_smul, mul_div_cancel₀ _ hs, hχz v, add_smul]
  module

section Approximation

variable [Fact (1 ≤ p)]

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] in
/-- On a compact subset of `U`, the `Lᵖ` norm for the area measure of a field vanishing off that
set is controlled by its `Lᵖ` norm for Lebesgue measure. -/
theorem IsWeight.exists_eLpNorm_areaMeasure_le (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {g : ℝ × ℝ → V}, AEStronglyMeasurable g (volume.restrict U) →
      (∀ z ∉ L, g z = 0) → eLpNorm g p (areaMeasure U ρ) ≤ c * eLpNorm g p (volume.restrict L) := by
  obtain ⟨_, b, -, hb⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  refine ⟨ENNReal.ofReal b ^ (1 / p).toReal,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top, fun {g} hg hgL ↦ ?_⟩
  have hle : (areaMeasure U ρ).restrict L ≤ ENNReal.ofReal b • volume.restrict L := by
    rw [← Measure.restrict_smul, ← Measure.restrict_restrict_of_subset (subset_refl L)]
    exact Measure.restrict_mono_measure
      (restrict_areaMeasure_le_smul_volume hL.measurableSet fun y hy ↦ (hb y hy).2) L
  rw [← eLpNorm_restrict_eq_of_support_subset (hg.mono_ac areaMeasure_absolutelyContinuous)
    (s := L) fun z hz ↦ by_contra fun h ↦ hz (hgL z h)]
  refine (eLpNorm_mono_measure g hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top hpt _ _ (hg.mono_measure (Measure.restrict_mono hLU le_rfl)),
    smul_eq_mul]

/-- The orthonormal jet of `φ` differs from a field `f` by at most `‖φ - ξ‖ + ρ^(-1/2) ‖Dφ - Dξ‖`,
where `ξ` is the value of `f` and `Dξ` the differential recorded by `f`. -/
private theorem norm_orthonormalJet_sub_le {φ : ℝ × ℝ → V} {z : ℝ × ℝ} (hz : 0 < ρ z) :
    ‖orthonormalJet ρ φ z - f z‖ ≤
      ‖φ z - (f z).1‖ + (√(ρ z))⁻¹ * ‖fderiv ℝ φ z - jetForm ρ f z‖ := by
  set D := fderiv ℝ φ z - jetForm ρ f z with hD
  have hs := Real.sqrt_pos.2 hz
  have h (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
      ‖(√(ρ z))⁻¹ • D v‖ ≤ ‖φ z - (f z).1‖ + (√(ρ z))⁻¹ * ‖D‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    exact (mul_le_mul_of_nonneg_left ((D.le_opNorm_of_le hv).trans_eq (mul_one _))
      (inv_nonneg.2 hs.le)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h₁ := h (1, 0) (by simp)
  have h₂ := h (0, 1) (by simp)
  rw [hD, sub_apply, jetForm_apply, smul_sub] at h₁ h₂
  simp only [one_smul, zero_smul, add_zero, zero_add, inv_smul_smul₀ hs.ne'] at h₁ h₂
  rw [orthonormalJet_apply, Prod.norm_def, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hs.le) (norm_nonneg _)))
    (max_le h₁ h₂)

/-- For fields vanishing off a compact subset `L` of `U`, the distance in `Lᵖ(U, ρ ds dt)` between
the orthonormal jet of a test section `φ` and a field `f` with value `ξ` is controlled by the
`Lᵖ(L)` norms of `φ - ξ` and of the difference of the differentials. -/
private theorem exists_eLpNorm_orthonormalJet_sub_le (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {f : ℝ × ℝ → V × V × V} {φ : ℝ × ℝ → V},
      MemLp f p (areaMeasure U ρ) → φ ∈ testSection V U → (∀ z ∉ L, f z = 0) → tsupport φ ⊆ L →
      eLpNorm (orthonormalJet ρ φ - f) p (areaMeasure U ρ) ≤
        c * (eLpNorm (φ - fun z ↦ (f z).1) p (volume.restrict L) +
          eLpNorm (fderiv ℝ φ - jetForm ρ f) p (volume.restrict L)) := by
  obtain ⟨a, b, ha, hab⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  obtain ⟨c, hc, hcL⟩ := hρ.exists_eLpNorm_areaMeasure_le (V := V × V × V) hpt hL hLU
  set A := max 1 (√a)⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨c * ENNReal.ofReal A, by finiteness, fun {f φ} hfp hφ hfL hφL ↦ ?_⟩
  have hLv := Measure.restrict_mono (μ := (volume : Measure (ℝ × ℝ))) hLU le_rfl
  have hfm := hfp.aestronglyMeasurable.mono_ac hρ.volume_restrict_absolutelyContinuous
  have hφ2 := (mem_testSection_iff.1 hφ).1
  have hDm : AEStronglyMeasurable (fderiv ℝ φ - jetForm ρ f) (volume.restrict L) :=
    (hφ2.continuous_fderiv (by norm_num)).aestronglyMeasurable.sub
      (memLpLoc_iff.1 (memLpLoc_jetForm hρ hfp) L hLU hL).aestronglyMeasurable
  have hvm : AEStronglyMeasurable (φ - fun z ↦ (f z).1) (volume.restrict L) :=
    hφ2.continuous.aestronglyMeasurable.sub (hfm.fst.mono_measure hLv)
  have hJm : AEStronglyMeasurable (orthonormalJet ρ φ - f) (volume.restrict U) :=
    (continuous_orthonormalJet hρ hφ).aestronglyMeasurable.sub hfm
  rw [mul_assoc]
  refine (hcL hJm fun z hz ↦ ?_).trans (mul_le_mul_right ?_ c)
  · rw [Pi.sub_apply, hfL z hz, sub_zero,
      orthonormalJet_eq_zero_of_notMem_tsupport fun h ↦ hz (hφL h)]
  calc eLpNorm (orthonormalJet ρ φ - f) p (volume.restrict L)
      ≤ eLpNorm (fun z ↦ A * (‖(φ - fun z ↦ (f z).1) z‖ + ‖(fderiv ℝ φ - jetForm ρ f) z‖)) p
          (volume.restrict L) := by
        refine eLpNorm_mono_ae_real (hJm.mono_measure hLv)
          ((ae_restrict_mem hL.measurableSet).mono fun z hz ↦ ?_)
        refine (norm_orthonormalJet_sub_le (ha.trans_le (hab z hz).1)).trans ?_
        rw [mul_add]
        refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) hA)
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hab z hz).1)).trans
          (le_max_right _ _)
    _ ≤ _ := by
        refine (eLpNorm_const_smul_le (c := A)).trans ?_
        rw [Real.eNorm_of_nonneg (by positivity)]
        gcongr
        refine (eLpNorm_add_le Fact.out).trans_eq ?_
        rw [eLpNorm_norm _ hvm, eLpNorm_norm _ hDm]

/-- **Compactly supported weak jets lie in `W^{1,p}_0`.** For `1 ≤ p < ∞`, a weak jet in
`Lᵖ(U, ρ ds dt)` that vanishes off a compact subset of `U` is the limit of the orthonormal jets of
mollifications of its value. -/
theorem IsWeakJet.toLp_mem_W1p_of_isCompact (hρ : IsWeight U ρ) (hf : IsWeakJet hρ.isOpen ρ f)
    (hpt : p ≠ ∞) (hfp : MemLp f p (areaMeasure U ρ)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hfK : ∀ z ∉ K, f z = 0) : hfp.toLp f ∈ W1p V U ρ p := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDfl := memLpLoc_jetForm hρ hfp
  have hfl : MemLpLoc p U fun z ↦ (f z).1 :=
    memLpLoc_of_memLp_areaMeasure hρ ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hfp)
  have hsupp : tsupport (fun z ↦ (f z).1) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (by simp [hfK z h])) hK.isClosed
  have hcs : HasCompactSupport fun z ↦ (f z).1 :=
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp
  obtain ⟨δ, hδ, hball⟩ := hcs.isCompact.exists_forall_closedBall_subset_of_isOpen hρ.isOpen
    (hsupp.trans hKU)
  -- The mollifications of the value are test functions with supports in a fixed compact set.
  choose φ hφ hφs using fun n ↦ (isWeakJet_iff.1 hf).exists_testFunction_convolution_normed hcs
    (hfl.memLp_of_forall_notMem_eq_zero hK hKU fun z hz ↦ by simp [hfK z hz])
    ((hDfl.memLp_of_forall_notMem_eq_zero hK hKU fun z hz ↦ by
      simp [jetForm_def, hfK z hz]).restrict U) Fact.out Fact.out hball
    (ContDiffBump.shrinking hδ n) (ContDiffBump.rOut_shrinking_le hδ n)
  have hη := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ × ℝ)) hδ
  set K' := Metric.cthickening δ (tsupport fun z ↦ (f z).1)
  have hK'c : IsCompact K' := hcs.isCompact.cthickening
  have hK'U : K' ⊆ U := fun z hz ↦ hball z hz (Metric.mem_closedBall_self hδ.le)
  -- Everything vanishes off the compact set `K ∪ K'`, on which the weight is bounded.
  have hLc : IsCompact (K ∪ K') := hK.union hK'c
  have hLU : K ∪ K' ⊆ U := union_subset hKU hK'U
  have hLcl : closure (K ∪ K') = K ∪ K' := hLc.isClosed.closure_eq
  obtain ⟨c, hc, hle⟩ := exists_eLpNorm_orthonormalJet_sub_le (V := V) hρ hpt hLc hLU
  have hmem (n : ℕ) : (φ n : ℝ × ℝ → V) ∈ testSection V U :=
    mem_testSection_iff.2 ⟨(φ n).contDiff.of_le (by simp), (φ n).hasCompactSupport,
      (φ n).tsupport_subset⟩
  -- The orthonormal jets of the mollifications converge to `f`.
  have h₁ := (memW1pLoc_iff.2 ⟨hfl, _, isWeakJet_iff.1 hf, hDfl⟩
    ).tendsto_eLpNorm_normed_convolution_sub hpt hη (hLcl.symm ▸ hLc) (hLcl.symm ▸ hLU)
  have h₂ := HasWeakFDerivOn.tendsto_eLpNorm_fderiv_normed_convolution_sub (isWeakJet_iff.1 hf)
    hDfl hpt hη (hLcl.symm ▸ hLc) (hLcl.symm ▸ hLU)
  simp_rw [← hφ] at h₁ h₂
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop) (f := fun n : ℕ ↦ jetLp p hρ ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n ↦ jetLp_mem_W1p p hρ _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h₃ := ENNReal.Tendsto.const_mul (h₁.add h₂) (.inr hc)
  rw [add_zero, mul_zero] at h₃
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ ↦ zero_le)
    fun n ↦ hle hfp (hmem n) (fun z hz ↦ hfK z fun h ↦ hz (.inl h))
      ((hφs n).1.trans subset_union_right)).congr fun n ↦
        eLpNorm_congr_ae (((coeFn_jetLp p hρ ⟨_, hmem n⟩).sub hfp.coeFn_toLp).symm)

/-- **Weak jets in `Lᵖ` lie in `W^{1,p}_0` of an exhausted domain.** Let `ρ` be a weight on the open
set `U` and `χ n` smooth cutoffs with values in `[0, 1]`, compactly supported in `U`, each equal to
`1` near every point of `U` for all large `n`, with gradients in the metric bounded uniformly:
`ρ^(-1/2) ‖dχ_n‖ ≤ B` on `U`. For `1 ≤ p < ∞`, the class of a weak jet in `Lᵖ(U, ρ ds dt)` lies in
`W^{1,p}_0(U, V)`. For `C²` maps this is
`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`. -/
theorem IsWeakJet.toLp_mem_W1p_of_exhaustion (hρ : IsWeight U ρ) (hf : IsWeakJet hρ.isOpen ρ f)
    (hpt : p ≠ ∞) (hfp : MemLp f p (areaMeasure U ρ)) {χ : ℕ → ℝ × ℝ → ℝ}
    (hχ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχU : ∀ n, tsupport (χ n) ⊆ U) (hχ01 : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) {B : ℝ}
    (hχB : ∀ n, ∀ z ∈ U, ‖fderiv ℝ (χ n) z‖ ≤ B * √(ρ z)) :
    hfp.toLp f ∈ W1p V U ρ p := by
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  set B' := max 1 B
  have hbound (n : ℕ) : ∀ z ∈ U, ‖ConformalSobolev.cutoffCoeff V ρ (χ n) z‖ ≤ 3 * B' :=
    fun z hz ↦ norm_cutoffCoeff_le
      ((abs_le.2 ⟨by linarith [(hχ01 n z).1], (hχ01 n z).2⟩).trans (le_max_left _ _))
      ((hχB n z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  -- The cut-off jets lie in `Lᵖ`, hence in `W^{1,p}_0`.
  have hm (n : ℕ) : AEStronglyMeasurable (ConformalSobolev.cutoffCoeff V ρ (χ n))
      (areaMeasure U ρ) :=
    ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos (hχ n).continuous.continuousOn
      ((hχ n).continuous_fderiv (by simp)).continuousOn).aestronglyMeasurable
        hρ.isOpen.measurableSet).mono_ac areaMeasure_absolutelyContinuous
  have hmf (n : ℕ) : AEStronglyMeasurable (fun z ↦ ConformalSobolev.cutoffCoeff V ρ (χ n) z (f z))
      (areaMeasure U ρ) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hm n).prodMk hfp.aestronglyMeasurable)
  have hmem (n : ℕ) : MemLp (fun z ↦ ConformalSobolev.cutoffCoeff V ρ (χ n) z (f z)) p
      (areaMeasure U ρ) :=
    hfp.of_le_mul (c := 3 * B') (hmf n) (hU.mono fun z hz ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound n z hz) (norm_nonneg _))))
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop) (f := fun n : ℕ ↦ (hmem n).toLp _) ?_
    (Eventually.of_forall fun n ↦ (hf.cutoffCoeff hρ (hχ n).contDiffOn).toLp_mem_W1p_of_isCompact
      hρ hpt (hmem n) (hχc n) (hχU n) fun z hz ↦ by
        rw [cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)]
        simp)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt (Eventually.of_forall hmf)
    (hfp.norm.const_mul (3 * B' + 1)) (Eventually.of_forall fun n ↦ hU.mono fun z hz ↦ ?_)
    (hU.mono fun z hz ↦ ?_)).congr fun n ↦
      eLpNorm_congr_ae (((hmem n).coeFn_toLp.sub hfp.coeFn_toLp).symm)
  · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (by positivity), add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound n z hz) (norm_nonneg _))) _)
  · refine tendsto_const_nhds.congr' ((hχ1 z hz).mono fun n hn ↦ ?_)
    dsimp only
    rw [cutoffCoeff_of_eventuallyEq hn]
    simp

end Approximation

end TauCeti.ConformalSobolev
