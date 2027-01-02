/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Seminorm
public import TauCeti.MeasureTheory.Group.Height
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
import TauCeti.Geometry.Lie.SchwartzFunction.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# Weighted integrability of adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and a measure `μ` for which some negative power of `H`
is integrable (`TauCeti.GroupHeight.HasIntegrableInvPow`), and let `Gf` be a topological group
with a measure `m` that is finite on compact sets. Then every invariant derivative of an
adelic Schwartz function `Φ` in the archimedean variable is integrable on `G × Gf` against every
power of the height, for the product measure `μ × m`. The weight may be the height `H` of the
archimedean variable or a height `K` on `G × Gf` that restricts to `H` on `G`.

For functions of a fixed compact support `C` in the finite variable and a fixed open level, the
weighted integral of a derivative is at most a seminorm of the function times
`m C * ∫ H ^ (-N) ∂μ`.

## Main results

* `TauCeti.AdelicSchwartzFunction.integrable_pow_smul_invariantDeriv`: weighted integrability of the
  derivatives, with the weight `H g ^ r`.
* `TauCeti.AdelicSchwartzFunction.integrable_pow_mul_invariantDeriv`: the same for the norms of the
  derivatives.
* `TauCeti.AdelicSchwartzFunction.integrable_height_prod_pow_mul_invariantDeriv`: the same for
  the norms, with the weight `K (g, h) ^ r`.
* `TauCeti.AdelicSchwartzFunction.integrable_pow_mul_norm`: the function `K ^ k * ‖Φ‖` is
  integrable.
* `TauCeti.AdelicSchwartzFunction.integrable`: adelic Schwartz functions are integrable.
* `TauCeti.AdelicSchwartzFunction.integrable_mul_inv_mul`: the convolution integrand
  `q ↦ Φ q * Ψ (q⁻¹ * p)` is integrable.
* `TauCeti.adelicSchwartzStage.integral_pow_mul_invariantDeriv_le`: the bound by a seminorm.
* `TauCeti.AdelicSchwartzFunction.continuous_integralSeminorm`: the weighted `L¹` seminorms
  `Φ ↦ ∫ K ^ k * ‖Φ‖` are continuous, if `m` is s-finite.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} {H : GroupHeight G}
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [MeasurableSpace Gf] [OpensMeasurableSpace Gf] {m : Measure Gf} [IsFiniteMeasureOnCompacts m]

namespace AdelicSchwartzFunction

/-- **Weighted integrability of derivatives.** If some negative power of the height `H` is
integrable, every invariant derivative of an adelic Schwartz function in the archimedean variable,
multiplied by a power of `H`, is integrable on `G × Gf`. -/
theorem integrable_pow_smul_invariantDeriv (hH : H.HasIntegrableInvPow μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (Φ : AdelicSchwartzFunction I H Gf) :
    Integrable (fun p ↦ H p.1 ^ r • invariantDeriv w v (fun g ↦ Φ (g, p.2)) p.1)
      (μ.prod m) := by
  classical
  simp only [← coe_slice]
  -- The slices of `Φ` take finitely many values `a`, and the nonzero ones on compact open sets.
  have hF := mem_compactlySupported.1 (compactlySupportedEquiv I H Gf Φ).property
  have hfin := finite_range_of_hasCompactSupport hF
  have hi (a : LieSchwartzFunction I H) :
      Integrable (fun p : G × Gf ↦ (H p.1 ^ r : ℝ) • invariantDeriv w v a p.1 *
        if slice I H p.2 Φ = a then 1 else 0) (μ.prod m) := by
    rcases eq_or_ne a 0 with rfl | h0
    · simp [FunLike.coe_zero, invariantDeriv_zero]
    have ha : Integrable (fun g ↦ (H g ^ r : ℝ) • invariantDeriv w v a g) μ := by
      refine (integrable_norm_iff ((H.continuous.pow r).smul
        (a.contMDiff.invariantDeriv w v).continuous).aestronglyMeasurable).1 ?_
      simpa [norm_smul, abs_of_nonneg (H.nonneg _)] using
        LieSchwartzFunction.integrable_pow_mul_invariantDeriv hH r w v a
    let f : compactlySupported ℂ Gf ℂ :=
      ⟨(compactlySupportedEquiv I H Gf Φ).val.map fun b ↦ if b = a then 1 else 0,
        mem_compactlySupported.2 <| hF.comp_left (g := fun b ↦ if b = a then 1 else 0) <| by
          simp [h0.symm]⟩
    exact (ha.mul_prod (compactlySupported.integrable m f)).congr (.of_forall fun p ↦ by simp [f])
  refine (integrable_finsetSum hfin.toFinset fun a _ ↦ hi a).congr (.of_forall fun p ↦ ?_)
  have hp : slice I H p.2 Φ ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨p.2, compactlySupportedEquiv_apply Φ p.2⟩
  simp [Finset.sum_ite_eq, hp, -coe_slice, -Finite.mem_toFinset]

/-- **Weighted integrability of the norms of derivatives.** If some negative power of the height `H`
is integrable, the norm of every invariant derivative of an adelic Schwartz function in the
archimedean variable is integrable on `G × Gf` against every power of `H`. -/
theorem integrable_pow_mul_invariantDeriv (hH : H.HasIntegrableInvPow μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (Φ : AdelicSchwartzFunction I H Gf) :
    Integrable (fun p ↦ H p.1 ^ r * ‖invariantDeriv w v (fun g ↦ Φ (g, p.2)) p.1‖)
      (μ.prod m) :=
  (integrable_pow_smul_invariantDeriv hH r w v Φ).norm.congr <| .of_forall fun p ↦ by
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (H.nonneg p.1) r)]

/-- **Adelic Schwartz functions are integrable** on `G × Gf` if some negative power of the height is
integrable on `G`. -/
protected theorem integrable (hH : H.HasIntegrableInvPow μ) (Φ : AdelicSchwartzFunction I H Gf) :
    Integrable Φ (μ.prod m) := by
  simpa using integrable_pow_smul_invariantDeriv hH 0 [] [] Φ (m := m)

/-- **Weighted integrability with a height on the product.** Let `K` be a height on `G × Gf`. If
some negative power of `K (·, 1)` is integrable, every invariant derivative of an adelic Schwartz
function in the archimedean variable is integrable on `G × Gf` against every power of `K`. -/
theorem integrable_height_prod_pow_mul_invariantDeriv [SecondCountableTopologyEither G Gf]
    {K : GroupHeight (G × Gf)}
    (hK : K.restrictFst.HasIntegrableInvPow μ) (r : ℕ) (w v : List (GroupLieAlgebra I G))
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) :
    Integrable (fun p ↦ K p ^ r * ‖invariantDeriv w v (fun g ↦ Φ (g, p.2)) p.1‖)
      (μ.prod m) := by
  obtain ⟨C, hC⟩ := Φ.exists_compacts_forall_eq_zero
  obtain ⟨c, -, hle⟩ := K.exists_forall_mem_le_restrictFst C.isCompact
  have hm := (integrable_pow_smul_invariantDeriv hK 0 w v Φ (m := m)).aestronglyMeasurable
  simp only [pow_zero, one_smul] at hm
  refine ((integrable_pow_mul_invariantDeriv hK r w v Φ).const_mul (c ^ r)).mono'
    ((K.continuous.pow r).aestronglyMeasurable.mul hm.norm) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (K.nonneg p) r) (norm_nonneg _))]
  by_cases hp : p.2 ∈ C
  · rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (K.nonneg p) (hle p.1 p.2 hp).1 r)
      (norm_nonneg _)
  · have h0 : (fun g ↦ Φ (g, p.2)) = 0 := funext fun g ↦ hC g p.2 hp
    simp [h0]

/-- **Integrability against powers of a height on the product.** If some negative power of
`K (·, 1)` is integrable, then `K ^ k * ‖Φ‖` is integrable for every natural number `k`. -/
theorem integrable_pow_mul_norm [SecondCountableTopologyEither G Gf] {K : GroupHeight (G × Gf)}
    (hK : K.restrictFst.HasIntegrableInvPow μ) (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    (k : ℕ) : Integrable (fun p ↦ K p ^ k * ‖Φ p‖) (μ.prod m) := by
  simpa using integrable_height_prod_pow_mul_invariantDeriv hK k [] [] Φ (m := m)

/-- **The convolution integrand** `q ↦ Φ q * Ψ (q⁻¹ * p)` of two adelic Schwartz functions is
integrable on `G × Gf`. -/
theorem integrable_mul_inv_mul [CompleteSpace E] (hH : H.HasIntegrableInvPow μ)
    (Φ Ψ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    Integrable (fun q ↦ Φ q * Ψ (q⁻¹ * p)) (μ.prod m) := by
  let Ψ' := inversion (rightTranslate p Ψ)
  have hΨ (q : G × Gf) : Ψ' q = Ψ (q⁻¹ * p) := by simp [Ψ']
  obtain ⟨C, hC⟩ : ∃ C, ∀ q, ‖Ψ q‖ ≤ C := by
    obtain ⟨C, hC⟩ := Ψ.exists_forall_le 0 [] []
    exact ⟨C, fun q ↦ by simpa using hC q.1 q.2⟩
  simp only [← hΨ]
  exact (Φ.integrable hH).mul_bdd (Ψ'.integrable hH).aestronglyMeasurable
    (.of_forall fun q ↦ (hΨ q).symm ▸ hC _)

end AdelicSchwartzFunction

omit [OpensMeasurableSpace G] [OpensMeasurableSpace Gf] in
/-- **The weighted integrals of the derivatives are bounded by a seminorm**, for functions of a
compact support `C` in the finite variable and an open level: the `L¹` norm of `H ^ r * L_w R_v Φ`
is at most `p_{r + N, w, v} Φ * ∫ H ^ (-N) ∂μ * m C`. -/
theorem adelicSchwartzStage.integral_pow_mul_invariantDeriv_le [SFinite m] {N : ℕ}
    (hN : Integrable (fun g ↦ (H g ^ N)⁻¹) μ) {C : Set Gf} {J : Subgroup Gf} (hC : IsCompact C)
    (hJ : IsOpen (J : Set Gf)) (r : ℕ) (w v : List (GroupLieAlgebra I G))
    (φ : adelicSchwartzStage I H C J) :
    ∫ p, H p.1 ^ r * ‖invariantDeriv w v (φ.val p.2) p.1‖ ∂μ.prod m ≤
      seminorm (r + N) w v φ * (∫ g, (H g ^ N)⁻¹ ∂μ) * m.real C := by
  have := (GroupHeight.hasIntegrableInvPow_def.2 ⟨N, hN⟩).sigmaFinite
  -- `C` need not be measurable if `Gf` is not Hausdorff, so a measurable hull `S` replaces it.
  let S := toMeasurable m C
  have hS : MeasurableSet S := measurableSet_toMeasurable m C
  have hi : Integrable (S.indicator (1 : Gf → ℝ)) m :=
    (integrable_indicator_iff hS).2 <| integrableOn_const <| by
      simpa [S, measure_toMeasurable] using hC.measure_lt_top.ne
  have h := integral_prod_mul (μ := μ) (ν := m)
    (fun g ↦ seminorm (r + N) w v φ * (H g ^ N)⁻¹) (S.indicator (1 : Gf → ℝ))
  rw [integral_const_mul, integral_indicator_one hS, measureReal_def, measure_toMeasurable,
    ← measureReal_def] at h
  rw [← h]
  refine integral_mono_of_nonneg (.of_forall fun p ↦ mul_nonneg (pow_nonneg (H.nonneg p.1) r)
    (norm_nonneg _)) ((hN.const_mul _).mul_prod hi) (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ∈ S
  · simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (H.pos p.1) N), mul_right_comm, ← pow_add]
    exact le_seminorm hC hJ (r + N) w v φ p.1 p.2
  · simp [Set.indicator_of_notMem hp, (mem_biInvariantSupportedIn.1 φ.property).1 p.2
      fun h ↦ hp (subset_toMeasurable m C h)]

namespace AdelicSchwartzFunction

variable [SecondCountableTopologyEither G Gf] {K : GroupHeight (G × Gf)}
  (hK : K.restrictFst.HasIntegrableInvPow μ)

variable (I m) in
/-- **The weighted `L¹` seminorm** `Φ ↦ ∫ K ^ k * ‖Φ‖` on adelic Schwartz functions, for a height
`K` on `G × Gf` such that some negative power of `K (·, 1)` is integrable. -/
noncomputable def integralSeminorm (k : ℕ) :
    Seminorm ℂ (AdelicSchwartzFunction I K.restrictFst Gf) :=
  .of (fun Φ ↦ ∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m)
    (fun Φ Ψ ↦ by
      rw [← integral_add (integrable_pow_mul_norm hK Φ k) (integrable_pow_mul_norm hK Ψ k)]
      refine integral_mono (integrable_pow_mul_norm hK (Φ + Ψ) k)
        ((integrable_pow_mul_norm hK Φ k).add (integrable_pow_mul_norm hK Ψ k)) fun p ↦ ?_
      rw [add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (K.nonneg p) k))
    fun c Φ ↦ by simp only [smul_apply, norm_smul, mul_left_comm _ ‖c‖, integral_const_mul]

variable (m) in
@[simp]
theorem integralSeminorm_apply (k : ℕ) (Φ : AdelicSchwartzFunction I K.restrictFst Gf) :
    integralSeminorm I m hK k Φ = ∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m :=
  (rfl)

variable (I m) in
/-- **The weighted `L¹` seminorms are continuous** on the space of adelic Schwartz functions,
if `m` is s-finite. -/
theorem continuous_integralSeminorm [SFinite m] (k : ℕ) :
    Continuous (integralSeminorm I m hK k) := by
  refine (FinalLocallyConvexTopology.continuous_seminorm_iff (stageFamily I K.restrictFst Gf) _).2
    fun ⟨C, J⟩ ↦ ?_
  obtain ⟨N, hN⟩ := GroupHeight.hasIntegrableInvPow_def.1 hK
  obtain ⟨c, hc₀, hc⟩ := K.exists_forall_mem_le_restrictFst C.isCompact
  have hI : 0 ≤ ∫ g, (K.restrictFst g ^ N)⁻¹ ∂μ :=
    integral_nonneg fun g ↦ inv_nonneg.2 (pow_nonneg (K.restrictFst.nonneg g) N)
  obtain ⟨b, hb⟩ : ∃ b : NNReal, (b : ℝ) = c ^ k * ((∫ g, (K.restrictFst g ^ N)⁻¹ ∂μ) * m.real C) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  rw [coe_stageFamily, ← Seminorm.coe_comp]
  refine Seminorm.continuous_of_le (p := (integralSeminorm I m hK k).comp (ofStage C J))
    (q := b • adelicSchwartzStage.seminorm (k + N) [] [])
    ((adelicSchwartzStage.continuous_seminorm C.isCompact J.isOpen (k + N) [] []).const_smul b)
    (Seminorm.le_def.2 fun φ ↦ ?_)
  have h := adelicSchwartzStage.integral_pow_mul_invariantDeriv_le (m := m) hN C.isCompact
    J.isOpen k [] [] φ
  have hi := integrable_pow_mul_invariantDeriv hK k [] [] (ofStage C J φ) (m := m)
  simp only [invariantDeriv_nil_nil] at h hi
  calc integralSeminorm I m hK k (ofStage C J φ)
      ≤ ∫ p, c ^ k * (K.restrictFst p.1 ^ k * ‖ofStage C J φ p‖) ∂μ.prod m := by
        refine integral_mono (integrable_pow_mul_norm hK _ k) (hi.const_mul _) fun p ↦ ?_
        by_cases hp : p.2 ∈ C
        · simp only [← mul_assoc, ← mul_pow]
          gcongr
          · exact K.nonneg p
          · exact (hc p.1 p.2 hp).1
        · simp [(mem_biInvariantSupportedIn.1 φ.property).1 p.2 hp]
    _ ≤ c ^ k * (adelicSchwartzStage.seminorm (k + N) [] [] φ *
          (∫ g, (K.restrictFst g ^ N)⁻¹ ∂μ) * m.real C) := by
        rw [integral_const_mul]
        simp only [ofStage_apply]
        gcongr
    _ = (b • adelicSchwartzStage.seminorm (k + N) [] []) φ := by
        rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul, hb]
        ring

end AdelicSchwartzFunction

end TauCeti
