/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Cutting maps on the capped surface off at the capped point

The capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`) is the pair of pants
`S = ℂ ∖ {0, 1}` with the puncture `0` filled in, and off the disc `‖w‖ ≤ 1/2` its cylindrical
weight `ρ_c` (`TauCeti.Floer.cappedCylindricalWeight`) is the cylindrical weight `ρ` of the pair of
pants (`TauCeti.Floer.cappedCylindricalWeight_eq_cylindricalWeight`). So a statement about maps on
the pair of pants converging at their ends transfers to the capped surface, off that disc, once the
maps are cut off near the capped point: multiplied by a smooth function vanishing near `0` and
equal to `1` off the disc. Read in the end chart of the end at `0`, the cut-off maps vanish far
out, so they converge there to the constant loop `0`.

This file sets up that cutoff and the two facts that make the transfer work for `Lᵖ` norms of
orthonormal jets.

## Main definitions and results

* `TauCeti.Floer.cappedCutoff`: the smooth function `β(8 ‖w‖² - 1)`, which vanishes on the disc
  `‖w‖ < 1/4` and is `1` off the disc `‖w‖ < 1/2`.
* `TauCeti.Floer.cappedDisc`: the closed disc `‖w‖ ≤ 1/2`, a compact subset of the capped surface.
* `TauCeti.Floer.norm_cappedCutoff_smul_comp_sub`: read in a chart off the disc `‖w‖ < 1/2`, a
  cut-off map is as close in `C¹` to a stationary cylinder as the map.
* `TauCeti.Floer.norm_cappedCutoff_smul_comp_positiveEndChart_sub_le`: a map converging
  exponentially along the input end at `1` or the output end, cut off at the capped point,
  converges exponentially along that end and to the constant loop `0` along the end at `0`.
* `TauCeti.Floer.tendstoLocallyUniformlyOn_cappedCutoff_smul`: cutting off preserves locally
  uniform convergence in `C¹` on the pair of pants.
* `TauCeti.Floer.eLpNorm_indicator_compl_cappedDisc_orthonormalJet_le`: off the disc, the
  `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` norm of the orthonormal jet of a map is at most the `Lᵖ(S, ρ ds dt)` norm
  of that of any map agreeing with it near every point off the disc.
* `TauCeti.Floer.eLpNorm_le_indicator_cappedDisc_add_indicator_compl`: the `Lᵖ` norm on the capped
  surface splits into the parts on the disc and off it.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The cutoff -/

/-- A smooth cutoff `β(8 ‖w‖² - 1)` at the capped point `0` of the capped surface, for the smooth
transition function `β`: it vanishes on the disc `‖w‖ < 1/4` and is `1` off the disc `‖w‖ < 1/2`. -/
noncomputable def cappedCutoff (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (8 * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 - 1)

/-- The cutoff at the capped point is smooth. -/
theorem contDiff_cappedCutoff {n : ℕ∞} : ContDiff ℝ n cappedCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp Complex.equivRealProdCLM.symm.contDiff)).sub contDiff_const)

/-- The cutoff at the capped point is `1` off the open disc `‖w‖ < 1/2`. -/
theorem cappedCutoff_eq_one_of_half_le_norm {z : ℝ × ℝ}
    (hz : 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm z‖) : cappedCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The cutoff at the capped point vanishes on the open disc `‖w‖ < 1/4`. -/
theorem cappedCutoff_eq_zero_of_norm_lt_quarter {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < 1 / 4) : cappedCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (by nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm z)])

/-- Near a point off the closed disc `‖w‖ ≤ 1/2`, a map cut off at the capped point agrees with the
map. -/
theorem cappedCutoff_smul_eventuallyEq (f : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : 1 / 2 < ‖Complex.equivRealProdCLM.symm z‖) :
    (fun z ↦ cappedCutoff z • f z) =ᶠ[𝓝 z] f := by
  filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp
    Complex.equivRealProdCLM.symm.continuous)).mem_nhds hz] with z' hz'
  rw [cappedCutoff_eq_one_of_half_le_norm (le_of_lt hz'), one_smul]

/-- Read in a chart `g` mapping a neighbourhood of `ζ` off the open disc `‖w‖ < 1/2`, a map cut off
at the capped point agrees with the map near `ζ`. Typical charts are the positive end chart of the
input end at `1` or of the output end, and that of the output end recentred at `c`, `|c| ≤ 1`,
beyond the height `0` (`TauCeti.Floer.half_le_norm_positiveEndChart`,
`TauCeti.Floer.half_le_norm_positiveEndChart_inf_add`). -/
theorem cappedCutoff_smul_comp_eventuallyEq (f : ℝ × ℝ → V) {g : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    (hg : ∀ᶠ ζ' in 𝓝 ζ, 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (g ζ')‖) :
    (fun z ↦ cappedCutoff z • f z) ∘ g =ᶠ[𝓝 ζ] f ∘ g := by
  filter_upwards [hg] with ζ' hζ'
  simp only [comp_apply, cappedCutoff_eq_one_of_half_le_norm hζ', one_smul]

/-- Read in the positive end chart of the end at `0`, a map cut off at the capped point vanishes
near every point beyond the height `1`. -/
theorem cappedCutoff_smul_comp_positiveEndChart_zero_eventuallyEq (f : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    (fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart zero =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  have h : ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ')‖ < 1 / 4 :=
    norm_lt_of_one_lt_fst_positiveEndCoord_zero (by
      rw [fst_positiveEndCoord_positiveEndChart]
      exact hζ')
  simp only [comp_apply, cappedCutoff_eq_zero_of_norm_lt_quarter h, zero_smul]

/-- Read in a chart `g` mapping a neighbourhood of `(s, t)` off the open disc `‖w‖ < 1/2`, the
distance in `C¹` at `(s, t)` of a map cut off at the capped point to a stationary cylinder is that
of the map. -/
theorem norm_cappedCutoff_smul_comp_sub (f : ℝ × ℝ → V) (y : ℝ → V) {g : ℝ × ℝ → ℝ × ℝ}
    {s t : ℝ} (hg : ∀ᶠ ζ' in 𝓝 (s, t), 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (g ζ')‖) :
    ‖((fun z ↦ cappedCutoff z • f z) ∘ g) (s, t) - y t‖ +
        ‖fderiv ℝ ((fun z ↦ cappedCutoff z • f z) ∘ g) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ =
      ‖(f ∘ g) (s, t) - y t‖ +
        ‖fderiv ℝ (f ∘ g) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ := by
  have h := cappedCutoff_smul_comp_eventuallyEq f hg
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- Beyond the height `1` of the end at `0`, the reading of a map cut off at the capped point is
the stationary cylinder over the constant loop `0`. -/
theorem norm_cappedCutoff_smul_comp_positiveEndChart_zero (f : ℝ × ℝ → V) {s : ℝ}
    (hs : 1 < s) (t : ℝ) :
    ‖((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart zero) (s, t) - (fun _ ↦ (0 : V)) t‖ +
        ‖fderiv ℝ ((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart zero) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (fun _ ↦ (0 : V)) t)‖ = 0 := by
  have h := cappedCutoff_smul_comp_positiveEndChart_zero_eventuallyEq f (ζ := (s, t)) hs
  rw [h.eq_of_nhds, h.fderiv_eq]
  simp

/-- The loops at the ends of the pair of pants of a configuration cut off at the capped point: the
constant loop `0` at the end at `0`, `x` at the input end at `1` and `y` at the output end. -/
@[expose] def cappedEndLoop (x y : ℝ → V) : Puncture → ℝ → V
  | Puncture.zero => fun _ ↦ 0
  | Puncture.one => x
  | Puncture.inf => y

/-- **The ends of a cut-off map.** Let `L` be loops at the ends of the pair of pants, the constant
loop `0` at the end at `0` (for instance `TauCeti.Floer.cappedEndLoop x y`), and let `q` be the
input end at `1` or the output end. If, read in `φ'_q`, a map `f` is within `C e^{-κ s}` of the
stationary cylinder over `L q` for `s ≥ T`, then on the end at `0` and on the end `q` the cut-off
map is within `max C 0 e^{-κ s}` of the stationary cylinder over the loop `L r` for
`s ≥ max T 2`. -/
theorem norm_cappedCutoff_smul_comp_positiveEndChart_sub_le {L : Puncture → ℝ → V}
    (hL : L zero = fun _ ↦ 0) {q : Puncture} (hq : q ≠ zero) {f : ℝ × ℝ → V} {C κ T : ℝ}
    (hf : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖(f ∘ positiveEndChart q) (s, t) - L q t‖ +
      ‖fderiv ℝ (f ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (L q) t)‖ ≤
        C * exp (-(κ * s)))
    (r : Puncture) (hr : r = zero ∨ r = q) : ∀ s, max T 2 ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart r) (s, t) - L r t‖ +
        ‖fderiv ℝ ((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (L r) t)‖ ≤ max C 0 * exp (-(κ * s)) := by
  intro s hs t ht
  have hT := le_max_left T 2
  have h2 := le_max_right T 2
  rcases hr with rfl | rfl
  · rw [hL, norm_cappedCutoff_smul_comp_positiveEndChart_zero f (by linarith) t]
    exact mul_nonneg (le_max_right _ _) (exp_pos _).le
  · rw [norm_cappedCutoff_smul_comp_sub f (L r) ?_]
    · exact (hf s (hT.trans hs) t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < (s, t).1 by simp only; linarith)] with ζ' hζ'
    exact half_le_norm_positiveEndChart hq hζ'

/-- Cutting off at the capped point preserves locally uniform convergence in `C¹` on the pair of
pants. -/
theorem tendstoLocallyUniformlyOn_cappedCutoff_smul {ι : Type*} {l : Filter ι}
    {u : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    TendstoLocallyUniformlyOn (fun k z ↦ cappedCutoff z • w k z) (fun z ↦ cappedCutoff z • u z) l
        thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ fun z ↦ cappedCutoff z • w k z)
        (fderiv ℝ fun z ↦ cappedCutoff z • u z) l thricePuncturedSphereReal := by
  have hS := isOpen_thricePuncturedSphereReal
  have hχ : ContDiff ℝ 1 cappedCutoff := contDiff_cappedCutoff
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) {z : ℝ × ℝ}
      (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  refine ⟨(tendstoLocallyUniformly_const cappedCutoff).tendstoLocallyUniformlyOn.smul₀ hwu
    hχ.continuous.continuousOn hu.continuousOn, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS] at hwu hdwu ⊢
  intro K hKS hK
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    hK.exists_bound_of_continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn
  exact (hwu K hKS hK).fderiv_smul (hdwu K hKS hK) (fun z _ ↦ hχ.differentiable one_ne_zero z)
    (fun z hz ↦ hd hu (hKS hz)) (.of_forall fun k z hz ↦ hd (hw k) (hKS hz)) (B := max B₀ B₁)
    fun z hz ↦ ⟨(hB₀ z hz).trans (le_max_left _ _), (hB₁ z hz).trans (le_max_right _ _)⟩

/-! ### The disc around the capped point -/

/-- The closed disc `‖w‖ ≤ 1/2` around the capped point `0` of the capped surface, off which the
cut-off maps are the maps themselves and the weight of the capped surface is that of the pair of
pants. -/
def cappedDisc : Set (ℝ × ℝ) := {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 / 2}

@[simp]
theorem mem_cappedDisc {z : ℝ × ℝ} : z ∈ cappedDisc ↔ ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 / 2 :=
  Iff.rfl

theorem mem_compl_cappedDisc {z : ℝ × ℝ} :
    z ∈ cappedDiscᶜ ↔ 1 / 2 < ‖Complex.equivRealProdCLM.symm z‖ := by
  rw [mem_compl_iff, mem_cappedDisc, not_le]

/-- The disc around the capped point is compact. -/
theorem isCompact_cappedDisc : IsCompact cappedDisc := by
  have h := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall (0 : ℂ) (1 / 2))
  convert h using 1
  ext z
  simp [mem_cappedDisc]

/-- The disc around the capped point lies in the capped surface: it misses the puncture `1`. -/
theorem cappedDisc_subset_cappedDomain : cappedDisc ⊆ cappedDomain := fun z hz ↦
  mem_cappedDomain.2 fun h1 ↦ by
    have hz' := mem_cappedDisc.1 hz
    rw [h1, norm_one] at hz'
    norm_num at hz'

/-- **Off the disc around the capped point, `Lᵖ` norms on the capped surface are those on the pair
of pants.** If `f'` agrees with `f` near every point of the capped surface off the disc
`‖w‖ ≤ 1/2`, then the `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` norm off the disc of the orthonormal jet of `f` is at
most the `Lᵖ(S, ρ ds dt)` norm of that of `f'`: off the disc the weight of the capped surface is the
cylindrical weight of the pair of pants. Typically `f'` is `f` cut off at the capped point. -/
theorem eLpNorm_indicator_compl_cappedDisc_orthonormalJet_le {f f' : ℝ × ℝ → V} (p : ℝ≥0∞)
    (h : ∀ z ∈ cappedDiscᶜ ∩ cappedDomain, f' =ᶠ[𝓝 z] f) :
    eLpNorm ((cappedDiscᶜ ∩ cappedDomain).indicator (orthonormalJet cappedCylindricalWeight f)) p
        (areaMeasure cappedDomain cappedCylindricalWeight) ≤
      eLpNorm (orthonormalJet cylindricalWeight f') p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hEm : MeasurableSet (cappedDiscᶜ ∩ cappedDomain) :=
    isCompact_cappedDisc.isClosed.measurableSet.compl.inter isOpen_cappedDomain.measurableSet
  have hDc {z : ℝ × ℝ} (hz : z ∈ cappedDiscᶜ) : 1 / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    mem_compl_cappedDisc.1 hz
  have hjet : EqOn (orthonormalJet cappedCylindricalWeight f) (orthonormalJet cylindricalWeight f')
      (cappedDiscᶜ ∩ cappedDomain) := fun z hz ↦ by
    rw [orthonormalJet_apply, orthonormalJet_apply, (h z hz).eq_of_nhds, (h z hz).fderiv_eq,
      cappedCylindricalWeight_eq_cylindricalWeight (hDc hz.1).le]
  -- Off the disc the area measures of the two weights agree.
  have hμ : (areaMeasure cappedDomain cappedCylindricalWeight).restrict
      (cappedDiscᶜ ∩ cappedDomain) =
      (areaMeasure thricePuncturedSphereReal cylindricalWeight).restrict
        (cappedDiscᶜ ∩ cappedDomain) :=
    ConformalSobolev.restrict_areaMeasure_congr hEm
      (ae_restrict_of_forall_mem hEm fun z hz ↦ hz.2)
      (ae_restrict_of_ae ae_mem_thricePuncturedSphereReal)
      fun z hz ↦ cappedCylindricalWeight_eq_cylindricalWeight (hDc hz.1).le
  rw [indicator_congr hjet, eLpNorm_indicator_eq_eLpNorm_restrict hEm.nullMeasurableSet, hμ]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` norm of a function is at most the sum of its norms on the disc
`‖w‖ ≤ 1/2` around the capped point and on the rest of the capped surface. -/
theorem eLpNorm_le_indicator_cappedDisc_add_indicator_compl {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × ℝ → E) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    eLpNorm F p (areaMeasure cappedDomain cappedCylindricalWeight) ≤
      eLpNorm (cappedDisc.indicator F) p (areaMeasure cappedDomain cappedCylindricalWeight) +
        eLpNorm ((cappedDiscᶜ ∩ cappedDomain).indicator F) p
          (areaMeasure cappedDomain cappedCylindricalWeight) := by
  have hae : F =ᵐ[areaMeasure cappedDomain cappedCylindricalWeight]
      cappedDisc.indicator F + (cappedDiscᶜ ∩ cappedDomain).indicator F := by
    filter_upwards [ConformalSobolev.ae_areaMeasure_mem isOpen_cappedDomain.measurableSet]
      with z hz
    by_cases hzD : z ∈ cappedDisc
    · rw [Pi.add_apply, indicator_of_mem hzD,
        indicator_of_notMem fun h : z ∈ cappedDiscᶜ ∩ cappedDomain ↦ h.1 hzD, add_zero]
    · rw [Pi.add_apply, indicator_of_notMem hzD,
        indicator_of_mem (⟨hzD, hz⟩ : z ∈ cappedDiscᶜ ∩ cappedDomain), zero_add]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_add_le Fact.out

end TauCeti.Floer
