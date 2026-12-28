/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ComplexLineCone
public import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
public import TauCeti.Geometry.Manifold.Current.Positive.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Geometry.Manifold.Current.Mass.Compactness
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Approximately positive currents on an almost complex four-manifold

Let `M` be an oriented four-manifold with an almost complex structure `J` and a continuous
Riemannian metric, not assumed compatible with `J`. A two-form `Θ` defines the `2`-current
`ζ ↦ ∫ Θ ∧ ζ = ∫ ⟪ζ, ⋆Θ⟫ d(vol)` (`Manifold.Orientation.formCurrent`), which is positive for `J`
when the two-vector of `⋆Θ` lies in the cone of complex lines of `J` at every point. The
**cone defect** of `Θ` (`TauCeti.RoughForm.coneDefect`) is the distance from `⋆Θ` to this cone; at
a point with a positively oriented unitary frame it is the distance from `Θ` to the cone of
positive `(1,1)`-forms (`TauCeti.RoughForm.coneDefect_eq_infDist_positiveCone`). This file shows
that the integral of the cone defect controls the failure of positivity.

**Weak limits.** If a test two-form `ζ` is nonnegative on complex lines, then `∫ Θ ∧ ζ` is at least
`-sup |ζ|` times the integral of the cone defect of `Θ` over the support of `ζ`
(`Manifold.Orientation.ofReal_neg_formCurrent_apply_le`). So if the integrals of the cone defects
of `Θᵢ` over compact sets tend to zero, every weak cluster point of the currents of `Θᵢ` is
positive (`TauCeti.Current.isPositive_of_mapClusterPt_formCurrent`).

**Mass absorption.** If `M` is closed and `σ` tames `J`, then
`∫ |Θ| ≤ C ((∫ Θ ∧ σ)⁺ + ∫ dist(⋆Θ, cone(J)))`
(`TauCeti.SmoothTwoForm.Tames.exists_lintegral_enorm_le`). So closed two-forms with bounded pairing
with `σ` and with cone defects tending to zero in `L¹` have bounded mass, and by weak compactness
their currents have a closed positive weak cluster point `T`. The mass of `T` is bounded by a
constant times the bound for the pairings
(`TauCeti.SmoothTwoForm.Tames.exists_mapClusterPt_formCurrent_isPositive`).

## Main definitions

* `TauCeti.RoughForm.coneDefect J o Θ`: the distance from the two-vector of `⋆Θ` to the cone of
  complex lines.

## Main results

* `TauCeti.RoughForm.coneDefect_eq_infDist_positiveCone`: the cone defect at a point where the
  metric is compatible with `J`.
* `Manifold.Orientation.formCurrent_apply_eq_integral_inner`: `∫ Θ ∧ ζ = ∫ ⟪ζ, ⋆Θ⟫ d(vol)`.
* `Manifold.Orientation.ofReal_neg_formCurrent_apply_le`: the current of a two-form is positive up
  to the integral of its cone defect.
* `TauCeti.Current.isPositive_of_mapClusterPt_formCurrent`: weak limits are positive when the cone
  defects tend to zero in `L¹` on compact sets.
* `TauCeti.SmoothTwoForm.Tames.exists_lintegral_enorm_le`: the mass is controlled by the pairing
  with a taming form and the cone defect.
* `TauCeti.SmoothTwoForm.Tames.exists_mapClusterPt_formCurrent_isPositive`: existence of closed
  positive weak limits.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter III, §1.
* H. Federer, *Geometric Measure Theory*, §4.1.7.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set exteriorPower
open scoped ContDiff ENNReal NNReal Manifold RealInnerProductSpace Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  {Θ : RoughForm I M ℝ 2}

namespace RoughForm

variable (J o) in
/-- The **cone defect** of a two-form `Θ` on an oriented Riemannian four-manifold with an almost
complex structure `J`: at `x`, the distance from the two-vector of `⋆Θ`, the density of the
current `ζ ↦ ∫ Θ ∧ ζ`, to the cone of complex lines of `J` in `⋀² T_x M`. The metric need not be
compatible with `J`. -/
def coneDefect (Θ : RoughForm I M ℝ 2) (x : M) : ℝ :=
  infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (hodgeStar o rfl Θ x))
    ((J.almostComplexStructureAt x).complexLineCone : Set (⋀[ℝ]^2 (TangentSpace I x)))

/-- The defining formula of the cone defect: the distance from the two-vector of `⋆Θ` to the cone of
complex lines of `J`. -/
theorem coneDefect_def (x : M) : coneDefect J o Θ x =
    infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (hodgeStar o rfl Θ x))
      ((J.almostComplexStructureAt x).complexLineCone : Set (⋀[ℝ]^2 (TangentSpace I x))) :=
  (rfl)

/-- The cone defect is nonnegative. -/
theorem coneDefect_nonneg (x : M) : 0 ≤ coneDefect J o Θ x :=
  infDist_nonneg

/-- **The cone defect for a compatible metric.** At a point where `J` has a positively oriented
unitary frame, the cone defect of `Θ` is the distance from the two-vector of `Θ` itself to the cone
of positive `(1,1)`-forms. -/
theorem coneDefect_eq_infDist_positiveCone {x : M}
    {e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)} (h₀ : J x (e 0) = e 1)
    (h₂ : J x (e 2) = e 3) (he : e.toBasis.orientation = o.orientationAt x) :
    coneDefect J o Θ x = infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x))
      ((J.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) := by
  let _ := o.fact_finrank_tangentSpace x
  rw [← J.almostComplexStructureAt_apply] at h₀ h₂
  rw [coneDefect_def, hodgeStar_apply, Orientation.alternatingFormEquiv_symm_formHodgeStar,
    AlmostComplexStructure.complexLineCone_eq_positiveCone
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂),
    AlmostComplexStructure.infDist_hodgeStar_positiveCone h₀ h₂ _ he]

/-- On an oriented Riemannian four-manifold, `Θ ∧ ζ = ⟪ζ, ⋆Θ⟫ vol`, for the inner product of the
two-vectors representing the forms. -/
theorem wedge_apply_eq_inner_smul_riemannianVolumeForm (o : Manifold.Orientation I M (Fin (2 + 2)))
    (Θ ζ : RoughForm I M ℝ 2) (x : M) :
    Θ.wedge ζ x = ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm (ζ x),
      (alternatingFormEquiv (TangentSpace I x) 2).symm (hodgeStar o rfl Θ x)⟫ •
        riemannianVolumeForm o x := by
  ext v
  have h := wedge_hodgeStar_apply o rfl Θ (hodgeStar o rfl ζ) x v
  rw [hodgeStar_hodgeStar_of_even o even_two, ← alternatingFormInner_hodgeStar_left o even_two,
    alternatingFormInner_apply, real_inner_comm] at h
  rw [wedge_def, wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, h]
  exact (rfl)

end RoughForm

/-! ### The current of a form as an integral of inner products -/

section Pairing

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For continuous two-forms on an oriented four-manifold with a continuous Riemannian metric, the
coefficient `⟪ζ, ⋆Θ⟫` of `Θ ∧ ζ` is continuous. -/
private theorem continuous_inner_hodgeStar (o : Manifold.Orientation I M (Fin (2 + 2)))
    {ζ : RoughForm I M ℝ 2} (hΘ : IsSmoothForm I 0 Θ) (hζ : IsSmoothForm I 0 ζ) :
    Continuous fun x ↦ ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm (ζ x),
      (alternatingFormEquiv (TangentSpace I x) 2).symm (RoughForm.hodgeStar o rfl Θ x)⟫ := by
  obtain ⟨f, hf, hfΘ⟩ := (hΘ.wedge hζ).exists_continuous_eq_smul_riemannianVolumeForm o
  refine hf.congr fun x ↦ ?_
  refine smul_left_injective ℝ (riemannianVolumeForm_apply_ne_zero o x) ?_
  exact (congrFun hfΘ x).symm.trans
    (RoughForm.wedge_apply_eq_inner_smul_riemannianVolumeForm o Θ ζ x)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The current of a two-form as an integral of inner products.** On an oriented four-manifold
with a continuous Riemannian metric, `∫_M Θ ∧ ζ = ∫_M ⟪ζ, ⋆Θ⟫ d(vol_g)`. -/
theorem Manifold.Orientation.formCurrent_apply_eq_integral_inner
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hΘ : IsSmoothForm I 0 Θ) (ζ : TestForm I M 2) :
    o.formCurrent Θ ζ = ∫ x, ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm
      (TestForm.formEquiv ζ x), (alternatingFormEquiv (TangentSpace I x) 2).symm
        (RoughForm.hodgeStar o rfl Θ x)⟫ ∂riemannianVolume I M := by
  have hζ : IsSmoothForm I 0 ⇑(TestForm.formEquiv ζ) := ζ.isSmoothForm_formEquiv.of_le bot_le
  rw [formCurrent_apply o ((isSmoothForm_def 0 Θ).1 hΘ).continuous,
    funext (RoughForm.wedge_apply_eq_inner_smul_riemannianVolumeForm o Θ (TestForm.formEquiv ζ)),
    integralTopForm_smul_riemannianVolumeForm o (continuous_inner_hodgeStar o hΘ hζ)
      (HasCompactSupport.intro ζ.isCompact_tsupport fun x hx ↦ ?_)]
  rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx, map_zero, inner_zero_left]

/-! ### Positivity of weak limits -/

/-- **A current with small cone defect is almost positive.** Let `Θ` be a continuous two-form on
an oriented four-manifold with a continuous Riemannian metric, and let `ζ` be a test two-form that
is nonnegative on the complex lines of `J`, whose two-vectors have norm at most `B`. Then
`∫ Θ ∧ ζ` is at least `-B` times the integral of the cone defect of `Θ` over the support
of `ζ`. -/
theorem Manifold.Orientation.ofReal_neg_formCurrent_apply_le
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hΘ : IsSmoothForm I 0 Θ) {ζ : TestForm I M 2}
    (hζ : ∀ x v, 0 ≤ TestForm.formEquiv ζ x ![v, J x v]) {B : ℝ}
    (hB : ∀ x, ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (TestForm.formEquiv ζ x)‖ ≤ B) :
    ENNReal.ofReal (-o.formCurrent Θ ζ) ≤ ENNReal.ofReal B *
      ∫⁻ x in closure {x | ζ x ≠ 0}, ENNReal.ofReal (RoughForm.coneDefect J o Θ x)
        ∂riemannianVolume I M := by
  set A := closure {x | ζ x ≠ 0}
  set f : M → ℝ := fun x ↦ ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm
    (TestForm.formEquiv ζ x), (alternatingFormEquiv (TangentSpace I x) 2).symm
      (RoughForm.hodgeStar o rfl Θ x)⟫
  -- Pointwise, `-f` is at most `B` times the cone defect on the support of `ζ`, and `f = 0` off it.
  have hpt (x : M) : ENNReal.ofReal (-f x) ≤ A.indicator
      (fun x ↦ ENNReal.ofReal B * ENNReal.ofReal (RoughForm.coneDefect J o Θ x)) x := by
    by_cases hx : x ∈ A
    · have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB x)
      rw [indicator_of_mem hx, ← ENNReal.ofReal_mul hB₀]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (J.almostComplexStructureAt x).neg_mul_infDist_complexLineCone_le_inner
        (Ω := (alternatingFormEquiv (TangentSpace I x) 2).symm (TestForm.formEquiv ζ x))
        (fun v ↦ by
          rw [inner_alternatingFormEquiv_symm_ιMulti, J.almostComplexStructureAt_apply]
          exact hζ x v)
        ((alternatingFormEquiv (TangentSpace I x) 2).symm (RoughForm.hodgeStar o rfl Θ x))
      exact (neg_le.1 h).trans
        (mul_le_mul_of_nonneg_right (hB x) (RoughForm.coneDefect_nonneg x))
    · have hfx : f x = 0 := by
        simp only [f]
        rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx, map_zero, inner_zero_left]
      simp [indicator_of_notMem hx, hfx]
  rw [o.formCurrent_apply_eq_integral_inner hΘ ζ, ← integral_neg]
  calc ENNReal.ofReal (∫ x, -f x ∂riemannianVolume I M)
      ≤ ∫⁻ x, ENNReal.ofReal (-f x) ∂riemannianVolume I M :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ _ := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_indicator isClosed_closure.measurableSet,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Weak limits of currents with vanishing cone defect are positive.** On an oriented
four-manifold with a continuous Riemannian metric and an almost complex structure `J`, not assumed
compatible, let the currents `ζ ↦ ∫ Θᵢ ∧ ζ` of continuous two-forms have the weak cluster point
`T` along `l`. If the integral of the cone defect of `Θᵢ` over every compact set tends to zero,
then `T` is a positive current. -/
theorem Current.isPositive_of_mapClusterPt_formCurrent
    (o : Manifold.Orientation I M (Fin (2 + 2))) {ι : Type*} {l : Filter ι}
    {Θ : ι → RoughForm I M ℝ 2} {T : Current I M 2} (hΘ : ∀ᶠ i in l, IsSmoothForm I 0 (Θ i))
    (hD : ∀ A : Set M, IsCompact A → Tendsto (fun i ↦ ∫⁻ x in A,
      ENNReal.ofReal (RoughForm.coneDefect J o (Θ i) x) ∂riemannianVolume I M) l (𝓝 0))
    (hT : MapClusterPt (⇑T) l fun i ↦ ⇑(o.formCurrent (Θ i))) : IsPositive J T := by
  refine isPositive_iff.2 fun ζ hζ ↦ ?_
  -- The two-vectors representing `ζ` are bounded by some `B`.
  have hζ₀ : IsSmoothForm I 0 ⇑(TestForm.formEquiv ζ) := ζ.isSmoothForm_formEquiv.of_le bot_le
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x,
      ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (TestForm.formEquiv ζ x)‖ ≤ B := by
    obtain ⟨b, hb⟩ := ζ.isCompact_tsupport.bddAbove_image
      hζ₀.continuous_norm_alternatingFormEquiv_symm_sq.continuousOn
    refine ⟨√(max b 0), fun x ↦ Real.le_sqrt_of_sq_le ?_⟩
    by_cases hx : x ∈ closure {x | ζ x ≠ 0}
    · exact (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]
      simp
  have hDB := ENNReal.Tendsto.const_mul (hD _ ζ.isCompact_tsupport) (a := ENNReal.ofReal B)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hDB
  -- So `∫ Θᵢ ∧ ζ ≥ -ε` eventually, for every `ε > 0`, and this closed condition passes to `T`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ i in l, -ε ≤ o.formCurrent (Θ i) ζ := by
    filter_upwards [hΘ, hDB.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi hlt
    have := (ENNReal.ofReal_lt_ofReal_iff hε).1
      ((o.ofReal_neg_formCurrent_apply_le hi hζ hB).trans_lt hlt)
    linarith
  have hclosed : IsClosed {t : TestForm I M 2 → ℝ | -ε ≤ t ζ} :=
    isClosed_le continuous_const (continuous_apply ζ)
  have hmem : -ε ≤ T ζ := hclosed.mem_of_mapClusterPt hT hev
  linarith

/-! ### Mass absorption and closed positive weak limits -/

variable [CompactSpace M] {σ : SmoothTwoForm I M}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The pointwise mass control: if `σ` tames `J` at `x` with constant `c₀`, `|J v| ≤ K |v|` and the
two-vector of `σ` has norm at most `B`, then
`c₀ |Θ| - K ⟪σ, ⋆Θ⟫ ≤ (K B + c₀) dist(⋆Θ, cone(J))` at `x`. -/
private theorem mul_norm_sub_mul_inner_le_mul_coneDefect
    (o : Manifold.Orientation I M (Fin (2 + 2))) {x : M} {c₀ K B : ℝ} (hc₀ : 0 ≤ c₀)
    (hσ : ∀ v : TangentSpace I x, c₀ * ‖v‖ ^ 2 ≤ σ.val x ![v, J x v])
    (hK : ∀ v : TangentSpace I x, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (σ.val x)‖ ≤ B) :
    c₀ * ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖ -
        K * ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm (σ.val x),
          (alternatingFormEquiv (TangentSpace I x) 2).symm (RoughForm.hodgeStar o rfl Θ x)⟫ ≤
      (K * B + c₀) * RoughForm.coneDefect J o Θ x := by
  have h := (J.almostComplexStructureAt x).mul_norm_le_mul_inner_add_mul_infDist_complexLineCone
    (Ω := (alternatingFormEquiv (TangentSpace I x) 2).symm (σ.val x)) hc₀
    (fun v ↦ by
      rw [inner_alternatingFormEquiv_symm_ιMulti, J.almostComplexStructureAt_apply]
      exact hσ v)
    (fun v ↦ by
      rw [J.almostComplexStructureAt_apply]
      exact hK v) hB
    ((alternatingFormEquiv (TangentSpace I x) 2).symm (RoughForm.hodgeStar o rfl Θ x))
  have hstar : ‖(alternatingFormEquiv (TangentSpace I x) 2).symm
      (RoughForm.hodgeStar o rfl Θ x)‖ =
        ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖ := by
    let _ := o.fact_finrank_tangentSpace x
    rw [RoughForm.hodgeStar_apply, Orientation.alternatingFormEquiv_symm_formHodgeStar,
      Orientation.norm_hodgeStar]
  rw [hstar] at h
  exact sub_le_iff_le_add'.2 h

omit [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- On a compact manifold the two-vectors representing a continuous two-form are bounded. -/
private theorem exists_norm_alternatingFormEquiv_symm_le (hΘ : IsSmoothForm I 0 Θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖ ≤ B := by
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image
    hΘ.continuous_norm_alternatingFormEquiv_symm_sq.continuousOn
  exact ⟨√b, Real.sqrt_nonneg _, fun x ↦
    Real.le_sqrt_of_sq_le (hb (mem_image_of_mem _ (mem_univ x)))⟩

omit [I.Boundaryless] [T2Space M] in
/-- On a compact manifold the norm of the two-vectors representing a continuous two-form is
integrable. -/
private theorem integrable_norm_alternatingFormEquiv_symm (hΘ : IsSmoothForm I 0 Θ) :
    Integrable (fun x ↦ ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖)
      (riemannianVolume I M) := by
  have h : Continuous fun x ↦ ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖ :=
    hΘ.continuous_norm_alternatingFormEquiv_symm_sq.sqrt.congr fun x ↦ Real.sqrt_sq (norm_nonneg _)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of the pointwise mass control `mul_norm_sub_mul_inner_le_mul_coneDefect` over a
closed four-manifold. -/
private theorem ofReal_mul_integral_norm_le (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hΘ : IsSmoothForm I 0 Θ) {c₀ K B : ℝ} (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hB₀ : 0 ≤ B)
    (hσ : ∀ x, ∀ v : TangentSpace I x, c₀ * ‖v‖ ^ 2 ≤ σ.val x ![v, J x v])
    (hJK : ∀ x, ∀ v : TangentSpace I x, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ x, ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (σ.val x)‖ ≤ B) :
    ENNReal.ofReal (c₀ * ∫ x, ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖
        ∂riemannianVolume I M) ≤ ENNReal.ofReal (K + (K * B + c₀)) *
      (ENNReal.ofReal (o.formCurrent Θ (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact)) +
        ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect J o Θ x) ∂riemannianVolume I M) := by
  have hA : 0 ≤ K * B + c₀ := by positivity
  rw [o.formCurrent_apply_eq_integral_inner hΘ, TestForm.coe_formEquiv_ofSmoothForm]
  set f : M → ℝ := fun x ↦ ⟪(alternatingFormEquiv (TangentSpace I x) 2).symm (σ.val x),
    (alternatingFormEquiv (TangentSpace I x) 2).symm (RoughForm.hodgeStar o rfl Θ x)⟫
  set N : M → ℝ := fun x ↦ ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖
  set D := ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect J o Θ x) ∂riemannianVolume I M
  have hf : Integrable f (riemannianVolume I M) :=
    (continuous_inner_hodgeStar o hΘ ((SmoothForm.isSmoothForm σ).of_le
      bot_le)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hN : Integrable N (riemannianVolume I M) := integrable_norm_alternatingFormEquiv_symm hΘ
  have hsub : ENNReal.ofReal (c₀ * ∫ x, N x ∂riemannianVolume I M -
      K * ∫ x, f x ∂riemannianVolume I M) ≤ ENNReal.ofReal (K * B + c₀) * D := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hN.const_mul c₀) (hf.const_mul K),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (lintegral_mono fun x ↦ ?_)
    rw [← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal
      (mul_norm_sub_mul_inner_le_mul_coneDefect o hc₀ (hσ x) (hJK x) (hB x))
  calc ENNReal.ofReal (c₀ * ∫ x, N x ∂riemannianVolume I M)
      = ENNReal.ofReal (K * ∫ x, f x ∂riemannianVolume I M +
          (c₀ * ∫ x, N x ∂riemannianVolume I M - K * ∫ x, f x ∂riemannianVolume I M)) := by
        rw [add_sub_cancel]
    _ ≤ ENNReal.ofReal (K * ∫ x, f x ∂riemannianVolume I M) +
          ENNReal.ofReal (K * B + c₀) * D :=
        ENNReal.ofReal_add_le.trans (add_le_add le_rfl hsub)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hK, mul_add]
        exact add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hA)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK)) le_rfl)

/-- **Mass control by a taming form and the cone defect.** On a closed oriented four-manifold with
a continuous Riemannian metric, let `σ` tame `J`. There is a constant `C` such that every
continuous two-form `Θ` satisfies `∫ ‖Θ‖ ≤ C ((∫ Θ ∧ σ)⁺ + ∫ dist(⋆Θ, cone(J)))`, where `⁺`
denotes the positive part. -/
theorem SmoothTwoForm.Tames.exists_lintegral_enorm_le (hσ : σ.Tames J)
    (o : Manifold.Orientation I M (Fin (2 + 2))) :
    ∃ C : ℝ≥0, ∀ Θ : RoughForm I M ℝ 2, IsSmoothForm I 0 Θ →
      ∫⁻ x, ‖Θ x‖ₑ ∂riemannianVolume I M ≤ C * (ENNReal.ofReal
          (o.formCurrent Θ (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact)) +
        ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect J o Θ x) ∂riemannianVolume I M) := by
  obtain ⟨c₀, hc₀, K, hK, hJK⟩ := hσ.exists_mul_norm_sq_le_and_norm_le isCompact_univ
  obtain ⟨B, hB₀, hB⟩ := exists_norm_alternatingFormEquiv_symm_le
    ((SmoothForm.isSmoothForm σ).of_le bot_le)
  refine ⟨((K + (K * B + c₀)) / c₀).toNNReal, fun Θ hΘ ↦ ?_⟩
  have hint := ofReal_mul_integral_norm_le (J := J) o hΘ hc₀.le hK hB₀
    (fun x v ↦ (hJK x (mem_univ x) v).1.trans_eq (SmoothBundleForm.eval₂_apply σ x v (J x v)))
    (fun x v ↦ (hJK x (mem_univ x) v).2) hB
  -- The comass is at most the norm of the two-vector; divide by `c₀`.
  calc ∫⁻ x, ‖Θ x‖ₑ ∂riemannianVolume I M
      ≤ ∫⁻ x, ENNReal.ofReal ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖
          ∂riemannianVolume I M := by
        refine lintegral_mono fun x ↦ ?_
        have h := norm_alternatingFormEquiv_le
          ((alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x))
        rw [LinearEquiv.apply_symm_apply] at h
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (c₀⁻¹ * (c₀ * ∫ x, ‖(alternatingFormEquiv (TangentSpace I x) 2).symm (Θ x)‖
          ∂riemannianVolume I M)) := by
        rw [inv_mul_cancel_left₀ hc₀.ne', ofReal_integral_eq_lintegral_ofReal
          (integrable_norm_alternatingFormEquiv_symm hΘ)
          (Eventually.of_forall fun x ↦ norm_nonneg _)]
    _ ≤ ENNReal.ofReal (c₀⁻¹) * (ENNReal.ofReal (K + (K * B + c₀)) * _) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le)]
        exact mul_le_mul' le_rfl hint
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le), ← div_eq_inv_mul]
        rfl

/-- **Closed positive weak limits of approximately positive closed currents.** On a closed oriented
four-manifold with a continuous Riemannian metric, let `σ` tame `J`. There is a constant `C` with
the following property. Let `Θᵢ` be two-forms, indexed along a nontrivial filter, which are
eventually `C¹` and closed, whose pairings `∫ Θᵢ ∧ σ` are eventually at most `P`, and whose
integrated cone defects tend to zero. Then the currents `ζ ↦ ∫ Θᵢ ∧ ζ` have a weak cluster point
which is a closed current, positive for `J`, of mass at most `C P`. -/
theorem SmoothTwoForm.Tames.exists_mapClusterPt_formCurrent_isPositive (hσ : σ.Tames J)
    (o : Manifold.Orientation I M (Fin (2 + 2))) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {Θ : ι → RoughForm I M ℝ 2} {P : ℝ},
      (∀ᶠ i in l, IsSmoothForm I 1 (Θ i)) → (∀ᶠ i in l, mextDeriv (Θ i) = 0) →
      (∀ᶠ i in l, o.formCurrent (Θ i)
        (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact) ≤ P) →
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect J o (Θ i) x)
        ∂riemannianVolume I M) l (𝓝 0) →
      ∃ T : Current I M 2, MapClusterPt (⇑T) l (fun i ↦ ⇑(o.formCurrent (Θ i))) ∧
        Current.boundaryCLM T = 0 ∧ Current.IsPositive J T ∧
        Current.mass T ≤ C * ENNReal.ofReal P := by
  obtain ⟨C, hC⟩ := hσ.exists_mass_le
  obtain ⟨C', hC'⟩ := hσ.exists_lintegral_enorm_le o
  refine ⟨C, fun {ι l} _ {Θ P} hΘ hdΘ hP hD ↦ ?_⟩
  set σ' := TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact
  -- The masses are eventually bounded, since the cone defects are eventually at most one.
  let B : ℝ≥0 := (2 + 2).choose 2 * (C' * (P.toNNReal + 1))
  have hmass : ∀ᶠ i in l, Current.mass (o.formCurrent (Θ i)) ≤ B := by
    filter_upwards [hΘ, hP, hD.eventually (ge_mem_nhds one_pos)] with i hi hPi hDi
    calc Current.mass (o.formCurrent (Θ i))
        ≤ (2 + 2).choose 2 * ∫⁻ x, ‖Θ i x‖ₑ ∂riemannianVolume I M :=
          o.mass_formCurrent_le (hi.of_le zero_le_one)
      _ ≤ (2 + 2).choose 2 * (C' * (ENNReal.ofReal P + 1)) := by
          gcongr
          refine (hC' (Θ i) (hi.of_le zero_le_one)).trans ?_
          gcongr
      _ = B := by
          simp only [B, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_add, ENNReal.coe_one]
          rfl
  -- So the currents have a closed weak cluster point.
  obtain ⟨_, ⟨T, ⟨-, hdT⟩, rfl⟩, hT⟩ :=
    (Current.isCompact_image_coe_mass_le_boundaryCLM_eq_zero (I := I) (M := M) (k := 1)
      B).exists_mapClusterPt (f := l) (u := fun i ↦ ⇑(o.formCurrent (Θ i)))
      (tendsto_principal.2 (by
        filter_upwards [hΘ, hdΘ, hmass] with i hi hdi hmi
        exact ⟨o.formCurrent (Θ i),
          ⟨hmi, o.boundaryCLM_formCurrent_of_mextDeriv_eq_zero hi hdi⟩, rfl⟩))
  have hpos : Current.IsPositive J T := Current.isPositive_of_mapClusterPt_formCurrent o
    (hΘ.mono fun _ hi ↦ hi.of_le zero_le_one) (fun A _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hD (fun _ ↦ zero_le) fun _ ↦ setLIntegral_le_lintegral _ _) hT
  -- The pairing of the cluster point with `σ` is at most `P`.
  have hclosed : IsClosed {t : TestForm I M 2 → ℝ | t σ' ≤ P} :=
    isClosed_le (continuous_apply σ') continuous_const
  have hTP : T σ' ≤ P := hclosed.mem_of_mapClusterPt hT hP
  exact ⟨T, hT, hdT, hpos, (hC T hpos).trans (by gcongr)⟩

end Pairing

end TauCeti
