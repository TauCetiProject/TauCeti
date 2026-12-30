/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Seminorm
public import TauCeti.MeasureTheory.Group.Height
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
import TauCeti.Geometry.Lie.SchwartzFunction.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# Weighted integrability of adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and a measure `μ` for which some negative power of `H`
is integrable (`TauCeti.GroupHeight.HasIntegrableInvPow`), and let `Gf` be a Hausdorff topological
group with a measure `m` that is finite on compact sets. Then every invariant derivative of an
adelic Schwartz function `Φ` in the archimedean variable is integrable on `G × Gf` against every
power of the height, for the product measure `μ × m`. The weight may be the height `H` of the
archimedean variable or a height `K` on `G × Gf` that restricts to `H` on `G`.

For functions of a fixed compact support `C` in the finite variable and a fixed open level, the
weighted integral of a derivative is at most a seminorm of the function times
`m C * ∫ H ^ (-N) ∂μ`.

## Main results

* `TauCeti.AdelicSchwartzFunction.integrable_pow_mul_invariantDeriv`: weighted integrability of the
  derivatives, with the weight `H g ^ r`.
* `TauCeti.AdelicSchwartzFunction.integrable_height_prod_pow_mul_invariantDeriv`: the same with the
  weight `K (g, h) ^ r`.
* `TauCeti.AdelicSchwartzFunction.integrable`: adelic Schwartz functions are integrable.
* `TauCeti.adelicSchwartzStage.integral_pow_mul_invariantDeriv_le`: the bound by a seminorm.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} {H : GroupHeight G}
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf] [T2Space Gf]
  [MeasurableSpace Gf] [OpensMeasurableSpace Gf] {m : Measure Gf} [IsFiniteMeasureOnCompacts m]

namespace AdelicSchwartzFunction

/-- The derivatives of an adelic Schwartz function, multiplied by a power of the height, are
integrable. -/
private theorem integrable_pow_smul_invariantDeriv (hH : H.HasIntegrableInvPow μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (Φ : AdelicSchwartzFunction I H Gf) :
    Integrable (fun p ↦ (H p.1 ^ r : ℝ) • invariantDeriv w v (slice I H p.2 Φ) p.1)
      (μ.prod m) := by
  induction Φ using induction_on_tmul with
  | add Φ Ψ hΦ hΨ =>
    refine (hΦ.add hΨ).congr (.of_forall fun p ↦ ?_)
    rw [map_add, FunLike.coe_add, invariantDeriv_add (slice I H p.2 Φ).contMDiff
      (slice I H p.2 Ψ).contMDiff, Pi.add_apply, Pi.add_apply, smul_add]
  | tmul a f =>
    have ha : Integrable (fun g ↦ (H g ^ r : ℝ) • invariantDeriv w v a g) μ := by
      refine (integrable_norm_iff ((H.continuous.pow r).smul
        (a.contMDiff.invariantDeriv w v).continuous).aestronglyMeasurable).1 ?_
      refine (LieSchwartzFunction.integrable_pow_mul_invariantDeriv hH r w v a).congr
        (.of_forall fun g ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (H.nonneg g) r)]
    refine (ha.mul_prod (compactlySupported.integrable m f)).congr (.of_forall fun p ↦ ?_)
    dsimp only
    rw [slice_tensorEquiv_tmul, FunLike.coe_smul, invariantDeriv_const_smul a.contMDiff,
      Pi.smul_apply, smul_eq_mul, smul_mul_assoc, mul_comm (invariantDeriv w v a p.1)]

/-- **Weighted integrability of derivatives.** If some negative power of the height `H` is
integrable, every invariant derivative of an adelic Schwartz function in the archimedean variable is
integrable on `G × Gf` against every power of `H`. -/
theorem integrable_pow_mul_invariantDeriv (hH : H.HasIntegrableInvPow μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (Φ : AdelicSchwartzFunction I H Gf) :
    Integrable (fun p ↦ H p.1 ^ r * ‖invariantDeriv w v (fun g ↦ Φ (g, p.2)) p.1‖)
      (μ.prod m) :=
  (integrable_pow_smul_invariantDeriv hH r w v Φ).norm.congr <| .of_forall fun p ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (H.nonneg p.1) r), coe_slice]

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
  obtain ⟨c, hc, hle⟩ := K.exists_forall_mem_le_restrictFst C.isCompact
  have hm := (integrable_pow_smul_invariantDeriv hK 0 w v Φ (m := m)).aestronglyMeasurable
  simp only [pow_zero, one_smul, coe_slice] at hm
  refine ((integrable_pow_mul_invariantDeriv hK r w v Φ).const_mul (c ^ r)).mono'
    ((K.continuous.pow r).aestronglyMeasurable.mul hm.norm) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (K.nonneg p) r) (norm_nonneg _))]
  by_cases hp : p.2 ∈ C
  · rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (K.nonneg p) (hle p.1 p.2 hp).1 r)
      (norm_nonneg _)
  · have h0 : (fun g ↦ Φ (g, p.2)) = 0 := funext fun g ↦ hC g p.2 hp
    simp [h0]

end AdelicSchwartzFunction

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
  have hCm := hC.isClosed.measurableSet
  have hi : Integrable (C.indicator (1 : Gf → ℝ)) m :=
    (integrable_indicator_iff hCm).2 (integrableOn_const hC.measure_lt_top.ne)
  have h := integral_prod_mul (μ := μ) (ν := m)
    (fun g ↦ seminorm (r + N) w v φ * (H g ^ N)⁻¹) (C.indicator (1 : Gf → ℝ))
  rw [integral_const_mul, integral_indicator_one hCm] at h
  rw [← h]
  refine integral_mono_of_nonneg (.of_forall fun p ↦ mul_nonneg (pow_nonneg (H.nonneg p.1) r)
    (norm_nonneg _)) ((hN.const_mul _).mul_prod hi) (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ∈ C
  · simp only [indicator_of_mem hp, Pi.one_apply, mul_one]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (H.pos p.1) N), mul_right_comm, ← pow_add]
    exact le_seminorm hC hJ (r + N) w v φ p.1 p.2
  · simp [indicator_of_notMem hp, (mem_biInvariantSupportedIn.1 φ.property).1 p.2 hp]

end TauCeti
