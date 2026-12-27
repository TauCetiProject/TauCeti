/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Convex.Segment.Union
import TauCeti.Analysis.Distribution.Flat.Pushforward
import TauCeti.Analysis.Distribution.Mass.Compactness
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# The homotopy between two Lipschitz pushforwards

Let `T` be a normal current on an open subset of a finite-dimensional real normed space, with
compact support in it, and let `f` and `g` be Lipschitz near the support. Then the two pushforwards
`f_# T` and `g_# T` (`Distribution.lipschitzPushforward`) differ by

`g_# T - f_# T = R + ∂ S`,

with `R` and `S` normal currents supported in the union of the segments from `f x` to `g x` over
`x ∈ spt T`, and with

`M(R) ≤ ∫ ‖g - f‖ ρ ^ (k - 1) d‖∂ T‖`, `M(S) ≤ ∫ ‖g - f‖ ρ ^ k d‖T‖`

for a `k`-current `T`, where `ρ(x)` bounds the Lipschitz constants of `f` and `g` near `x`
(`Distribution.exists_lipschitzPushforward_sub_eq_add_comp_extDerivCLM`). In degree zero there is no
`R` (`Distribution.exists_lipschitzPushforward_sub_finZero_eq_comp_extDerivCLM`).

The currents `R` and `S` are limits of the homotopy currents of the straight-line homotopies between
smooth approximations of `f` and `g`. The bounds weigh the local Lipschitz constants by the mass
measures of `T` and `∂ T`, instead of using one global constant: the deformation theorem needs this,
since the retraction onto the skeleton of a grid has no global Lipschitz constant.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.9 (the homotopy formula and its estimate) and
  §4.1.14 (Lipschitz maps).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2 (the homotopy formula).
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'} {k : ℕ} {f g : E → E'} {K : Set E} {ρ : E → ℝ≥0}

/-- Smooth approximations of a map with local Lipschitz constants `ρ` on a compact set, at distance
at most one from it and with uniformly bounded derivatives. -/
private theorem exists_seq_contDiff_of_local_lipschitz (hK : IsCompact K)
    (hf : ∀ x ∈ K, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V) :
    ContinuousOn f K ∧ ∃ (M : ℝ≥0) (fs : ℕ → E → E'), (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fs j)) ∧
      TendstoUniformlyOn fs f atTop K ∧ (∀ j, ∀ x ∈ K, ‖fderiv ℝ (fs j) x‖ ≤ M) ∧
      (∀ j, ∀ x ∈ K, ‖fs j x - f x‖ ≤ 1) ∧
      ∀ x ∈ K, ∀ L : ℝ≥0, ρ x < L → ∀ᶠ j in atTop, ‖fderiv ℝ (fs j) x‖ ≤ L := by
  obtain ⟨M, U, hU, hfU⟩ := hK.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  obtain ⟨fs, hfs, hfsf, hfsM, hfsρ⟩ := hfU.exists_seq_contDiff_tendstoUniformlyOn hK hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hfsf 1 one_pos)
  refine ⟨hfU.continuousOn.mono (subset_of_mem_nhdsSet hU), M, fun j ↦ fs (j + N),
    fun j ↦ hfs _, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.1 hfsf ε hε),
    fun j ↦ hfsM _, fun j x hx ↦ ?_, fun x hx L hL ↦ ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    exact (hN _ (Nat.le_add_left N j) x hx).le
  · obtain ⟨V, hV, hfV⟩ := hf x hx L hL
    exact (tendsto_add_atTop_nat N).eventually (hfsρ x hx L V hV hfV)

omit [FiniteDimensional ℝ E] in
/-- The integral bounds for the homotopy currents of smooth approximations of `f` and `g` are
uniform, and pass to the limit. -/
private theorem exists_lintegral_le_and_limsup_lintegral_le [MeasurableSpace E] [BorelSpace E]
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hT : mass T ≠ ⊤) (hK : IsCompact K)
    (hTK : dsupport T ⊆ K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K) {M M' : ℝ≥0}
    {fs gs : ℕ → E → E'} (hfs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fs j))
    (hgs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (gs j)) (hfsf : TendstoUniformlyOn fs f atTop K)
    (hgsg : TendstoUniformlyOn gs g atTop K) (hfsM : ∀ j, ∀ x ∈ K, ‖fderiv ℝ (fs j) x‖ ≤ M)
    (hgsM : ∀ j, ∀ x ∈ K, ‖fderiv ℝ (gs j) x‖ ≤ M') (hfs1 : ∀ j, ∀ x ∈ K, ‖fs j x - f x‖ ≤ 1)
    (hgs1 : ∀ j, ∀ x ∈ K, ‖gs j x - g x‖ ≤ 1)
    (hfsρ : ∀ x ∈ K, ∀ L : ℝ≥0, ρ x < L → ∀ᶠ j in atTop, ‖fderiv ℝ (fs j) x‖ ≤ L)
    (hgsρ : ∀ x ∈ K, ∀ L : ℝ≥0, ρ x < L → ∀ᶠ j in atTop, ‖fderiv ℝ (gs j) x‖ ≤ L) (m : ℕ) :
    ∃ C ≠ ⊤, (∀ j, ∫⁻ x, ‖gs j x - fs j x‖ₑ * max ‖fderiv ℝ (fs j) x‖ₑ ‖fderiv ℝ (gs j) x‖ₑ ^ m
        ∂massMeasure T ≤ C) ∧
      limsup (fun j ↦ ∫⁻ x, ‖gs j x - fs j x‖ₑ *
          max ‖fderiv ℝ (fs j) x‖ₑ ‖fderiv ℝ (gs j) x‖ₑ ^ m ∂massMeasure T) atTop ≤
        ∫⁻ x, ‖g x - f x‖ₑ * (ρ x : ℝ≥0∞) ^ m ∂massMeasure T := by
  have hTf := hasLocallyFiniteMass_of_mass_ne_top T hT
  borelize E'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hgc.sub hfc)
  set D : ℝ≥0 := (B + 2).toNNReal
  have hD (j : ℕ) (x : E) (hx : x ∈ K) : ‖gs j x - fs j x‖ₑ ≤ D := by
    have h : gs j x - fs j x = (gs j x - g x) - (fs j x - f x) + (g x - f x) := by abel
    have hb : ‖g x - f x‖ ≤ B := hB x hx
    rw [← ofReal_norm, h]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [norm_add_le ((gs j x - g x) - (fs j x - f x)) (g x - f x),
      norm_sub_le (gs j x - g x) (fs j x - f x), hb, hfs1 j x hx, hgs1 j x hx]
  have hbound (j : ℕ) : (fun x : Ω ↦ ‖gs j x - fs j x‖ₑ *
      max ‖fderiv ℝ (fs j) x‖ₑ ‖fderiv ℝ (gs j) x‖ₑ ^ m) ≤ᵐ[massMeasure T]
        fun _ ↦ (D : ℝ≥0∞) * (max M M' : ℝ≥0) ^ m := by
    filter_upwards [ae_mem_dsupport_massMeasure hTf] with x hx
    gcongr
    · exact hD j x (hTK hx)
    · exact max_le (eNorm_le_coe.2 ((hfsM j x (hTK hx)).trans (mod_cast le_max_left _ _)))
        (eNorm_le_coe.2 ((hgsM j x (hTK hx)).trans (mod_cast le_max_right _ _)))
  have hfin : ∫⁻ _, (D : ℝ≥0∞) * (max M M' : ℝ≥0) ^ m ∂massMeasure T ≠ ⊤ := by
    rw [lintegral_const, massMeasure_univ hTf]
    finiteness
  refine ⟨_, hfin, fun j ↦ lintegral_mono_ae (hbound j), ?_⟩
  refine (limsup_lintegral_le _ (fun j ↦ ?_) hbound hfin).trans (lintegral_mono_ae ?_)
  · exact ((((hgs j).continuous.sub (hfs j).continuous).measurable.eNorm).mul
      (((measurable_fderiv ℝ (fs j)).eNorm.max (measurable_fderiv ℝ (gs j)).eNorm).pow_const
        m)).comp measurable_subtypeVal
  filter_upwards [ae_mem_dsupport_massMeasure hTf] with x hx
  have hx := hTK hx
  have hlim : Tendsto (fun j ↦ ‖gs j x - fs j x‖ₑ) atTop (𝓝 ‖g x - f x‖ₑ) :=
    ((hgsg.tendsto_at hx).sub (hfsf.tendsto_at hx)).eNorm
  -- Bound the derivatives by `L > ρ x`, and let `L → ρ x`.
  refine ge_of_tendsto (((ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow m).comp
    ENNReal.continuous_coe).tendsto (ρ x)) (Or.inr eNorm_ne_top)).mono_left
      nhdsWithin_le_nhds : Tendsto _ (𝓝[>] ρ x) _)) ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  refine (limsup_le_limsup ?_).trans_eq
    (ENNReal.Tendsto.mul_const hlim (Or.inr (by simp : (L : ℝ≥0∞) ^ m ≠ ⊤))).limsup_eq
  filter_upwards [hfsρ x hx L hL, hgsρ x hx L hL] with j h1 h2
  gcongr
  exact max_le (eNorm_le_coe.2 h1) (eNorm_le_coe.2 h2)

variable [CompleteSpace F]

/-- The difference of the pushforwards along two locally Lipschitz maps is normal. -/
private theorem isNormal_lipschitzPushforward_sub {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsNormal T) (hKc : IsCompact (dsupport T)) (hKΩ : dsupport T ⊆ Ω)
    (hf : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hg : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L g V) :
    IsNormal (lipschitzPushforward T g - lipschitzPushforward T f :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) := by
  obtain ⟨Lf, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hf
  obtain ⟨Lg, V, hV, hgV⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hg
  exact (isNormal_lipschitzPushforward hT hKc hKΩ hgV hV).sub
    (isNormal_lipschitzPushforward hT hKc hKΩ hfU hU)

/-- **The homotopy decomposition of Lipschitz pushforwards**: let `T` be a `(k + 1)`-current, and
let `ρ` be such that, for every `x` in the support, every `L > ρ x` is a Lipschitz constant of `f`
and of `g` near `x`. Then `g_# T - f_# T = R + ∂ S` for normal currents `R` and `S` with supports in
the union of the segments from `f x` to `g x` over `x ∈ spt T`, `M(R) ≤ ∫ ‖g - f‖ ρ ^ k d‖∂ T‖` and
`M(S) ≤ ∫ ‖g - f‖ ρ ^ (k + 1) d‖T‖`. No measurability of `ρ` is assumed. The pushforwards are zero,
and the statement is trivial, unless `T` is normal with compact support in `Ω`. -/
theorem exists_lipschitzPushforward_sub_eq_add_comp_extDerivCLM [MeasurableSpace E] [BorelSpace E]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hg : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L g V) :
    ∃ (R : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓(Ω', E' [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ),
      IsNormal R ∧ IsNormal S ∧
        dsupport R ⊆ ⋃ x ∈ dsupport T, segment ℝ (f x) (g x) ∧
        dsupport S ⊆ ⋃ x ∈ dsupport T, segment ℝ (f x) (g x) ∧
        lipschitzPushforward T g - lipschitzPushforward T f = R + S ∘L extDerivCLM ∧
        mass R ≤ ∫⁻ x, ‖g x - f x‖ₑ * (ρ x : ℝ≥0∞) ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
        mass S ≤ ∫⁻ x, ‖g x - f x‖ₑ * (ρ x : ℝ≥0∞) ^ (k + 1) ∂massMeasure T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, 0, isNormal_zero, isNormal_zero, by simp [dsupport_zero], by simp [dsupport_zero],
      by simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK], by simp, by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  obtain ⟨hfc, M, fs, hfs, hfsf, hfsM, hfs1, hfsρ⟩ := exists_seq_contDiff_of_local_lipschitz hKc hf
  obtain ⟨hgc, M', gs, hgs, hgsg, hgsM, hgs1, hgsρ⟩ :=
    exists_seq_contDiff_of_local_lipschitz hKc hg
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hKc hKΩ
  obtain ⟨C, hC, hRC, hRlim⟩ := exists_lintegral_le_and_limsup_lintegral_le
    hT.comp_extDerivCLM.mass_ne_top hKc (dsupport_comp_extDerivCLM_subset T) hfc hgc hfs hgs hfsf
    hgsg hfsM hgsM hfs1 hgs1 hfsρ hgsρ k
  obtain ⟨C', hC', hSC, hSlim⟩ := exists_lintegral_le_and_limsup_lintegral_le
    hT.mass_ne_top hKc subset_rfl hfc hgc hfs hgs hfsf hgsg hfsM hgsM hfs1 hgs1 hfsρ hgsρ (k + 1)
  -- The homotopy currents of the approximations, and their limits along an ultrafilter.
  choose R S _ _ hRs hSs heq hR hS using fun j ↦
    ContinuousLinearMap.exists_comp_cutoffPullbackCLM_sub_eq_add_comp_extDerivCLM_lintegral
      (Ω' := Ω') (hf := (hfs j).contDiffOn) (hg := (hgs j).contDiffOn) T hT hχ
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  replace hRC (j : ℕ) := (hR j).trans (hRC j)
  replace hSC (j : ℕ) := (hS j).trans (hSC j)
  obtain ⟨R', hR'⟩ := exists_tendsto_ultrafilter_of_mass_le l hC (.of_forall hRC)
  obtain ⟨S', hS'⟩ := exists_tendsto_ultrafilter_of_mass_le l hC' (.of_forall hSC)
  have hZ := hKc.biUnion_segment_of_continuousOn (𝕜 := ℝ) hfc hgc
  have hmR : mass R' ≤ liminf (fun j ↦ mass (R j)) l := mass_le_liminf (fs := fun j ↦ ⇑(R j)) hR'
  have hmS : mass S' ≤ liminf (fun j ↦ mass (S j)) l := mass_le_liminf (fs := fun j ↦ ⇑(S j)) hS'
  have heq' : (lipschitzPushforward T g - lipschitzPushforward T f :
      𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) = R' + S' ∘L extDerivCLM := by
    ext ω
    refine tendsto_nhds_unique (((tendsto_lipschitzPushforward hT hχ
      (fun j ↦ (hgs j).contDiffOn) hgsg hgsM ω).sub (tendsto_lipschitzPushforward hT hχ
        (fun j ↦ (hfs j).contDiffOn) hfsf hfsM ω)).mono_left hl)
      (((hR' ω).add (hS' (extDerivCLM ω))).congr fun j ↦ ?_)
    simpa using congr($(heq j) ω).symm
  obtain ⟨hR'n, hS'n⟩ := (isNormal_lipschitzPushforward_sub (Ω' := Ω') hT hKc hKΩ
    (fun x hx ↦ ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩)
    fun x hx ↦ ⟨ρ x + 1, hg x hx _ (lt_add_one _)⟩).isNormal_and_isNormal_of_eq_add_comp_extDerivCLM
    (ne_top_of_le_ne_top hC (hmR.trans (liminf_le_of_frequently_le' (.of_forall hRC))))
    (ne_top_of_le_ne_top hC' (hmS.trans (liminf_le_of_frequently_le' (.of_forall hSC)))) heq'
  refine ⟨R', S', hR'n, hS'n, dsupport_subset_of_tendsto hR' hZ fun δ hδ ↦ ?_,
    dsupport_subset_of_tendsto hS' hZ fun δ hδ ↦ ?_, heq', hmR.trans ?_, hmS.trans ?_⟩
  · exact ((hfsf.eventually_biUnion_segment_subset_thickening hgsg hδ).filter_mono hl).mono
      fun j hj ↦ (hRs j).trans hj
  · exact ((hfsf.eventually_biUnion_segment_subset_thickening hgsg hδ).filter_mono hl).mono
      fun j hj ↦ (hSs j).trans hj
  · exact (liminf_le_liminf (.of_forall hR)).trans
      (le_trans liminf_le_limsup ((limsup_le_limsup_of_le hl).trans hRlim))
  · exact (liminf_le_liminf (.of_forall hS)).trans
      (le_trans liminf_le_limsup ((limsup_le_limsup_of_le hl).trans hSlim))

/-- **The homotopy decomposition of Lipschitz pushforwards of `0`-currents**: let `T` be a
`0`-current, and let `f` and `g` be Lipschitz near every point of the support. Then `g_# T - f_# T =
∂ S` for a normal current `S` with support in the union of the segments from `f x` to `g x` over `x
∈ spt T` and `M(S) ≤ ∫ ‖g - f‖ d‖T‖`. The Lipschitz constants do not enter the bound. The
pushforwards are zero, and the statement is trivial, unless `T` is normal with compact support in
`Ω`. -/
theorem exists_lipschitzPushforward_sub_finZero_eq_comp_extDerivCLM [MeasurableSpace E]
    [BorelSpace E] {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ}
    (hf : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hg : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L g V) :
    ∃ S : 𝓓(Ω', E' [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ,
      IsNormal S ∧ dsupport S ⊆ ⋃ x ∈ dsupport T, segment ℝ (f x) (g x) ∧
        lipschitzPushforward T g - lipschitzPushforward T f = S ∘L extDerivCLM ∧
        mass S ≤ ∫⁻ x, ‖g x - f x‖ₑ ∂massMeasure T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, isNormal_zero, by simp [dsupport_zero],
      by simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK], by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  -- One Lipschitz constant serves near the whole support.
  obtain ⟨Lf, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hf
  obtain ⟨Lg, V, hV, hgV⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hg
  obtain ⟨hfc, M, fs, hfs, hfsf, hfsM, hfs1, hfsρ⟩ := exists_seq_contDiff_of_local_lipschitz
    (ρ := fun _ ↦ max Lf Lg) hKc fun x hx L hL ↦ ⟨U, mem_nhdsSet_iff_forall.1 hU x hx,
      hfU.weaken ((le_max_left _ _).trans hL.le)⟩
  obtain ⟨hgc, M', gs, hgs, hgsg, hgsM, hgs1, hgsρ⟩ := exists_seq_contDiff_of_local_lipschitz
    (ρ := fun _ ↦ max Lf Lg) hKc fun x hx L hL ↦ ⟨V, mem_nhdsSet_iff_forall.1 hV x hx,
      hgV.weaken ((le_max_right _ _).trans hL.le)⟩
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hKc hKΩ
  obtain ⟨C, hC, hSC, hSlim⟩ := exists_lintegral_le_and_limsup_lintegral_le
    hT.mass_ne_top hKc subset_rfl hfc hgc hfs hgs hfsf hgsg hfsM hgsM hfs1 hgs1 hfsρ hgsρ 0
  simp only [pow_zero, mul_one] at hSC hSlim
  choose S _ hSs heq hS using fun j ↦
    ContinuousLinearMap.exists_comp_cutoffPullbackCLM_sub_finZero_eq_comp_extDerivCLM_lintegral
      (Ω' := Ω') (hf := (hfs j).contDiffOn) (hg := (hgs j).contDiffOn) T hT hχ
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨S', hS'⟩ := exists_tendsto_ultrafilter_of_mass_le l hC
    (Eventually.of_forall fun j ↦ (hS j).trans (hSC j))
  have hmS : mass S' ≤ liminf (fun j ↦ mass (S j)) l := mass_le_liminf (fs := fun j ↦ ⇑(S j)) hS'
  have heq' : (lipschitzPushforward T g - lipschitzPushforward T f :
      𝓓(Ω', E' [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ) = S' ∘L extDerivCLM := by
    ext ω
    refine tendsto_nhds_unique (((tendsto_lipschitzPushforward hT hχ
      (fun j ↦ (hgs j).contDiffOn) hgsg hgsM ω).sub (tendsto_lipschitzPushforward hT hχ
        (fun j ↦ (hfs j).contDiffOn) hfsf hfsM ω)).mono_left hl)
      ((hS' (extDerivCLM ω)).congr fun j ↦ ?_)
    simpa using congr($(heq j) ω).symm
  refine ⟨S', isNormal_succ_iff.2 ⟨?_, ?_⟩, dsupport_subset_of_tendsto hS'
    (hKc.biUnion_segment_of_continuousOn (𝕜 := ℝ) hfc hgc) fun δ hδ ↦ ?_, heq', hmS.trans ?_⟩
  · exact ne_top_of_le_ne_top hC (hmS.trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun j ↦ (hS j).trans (hSC j))))
  · rw [← heq']
    exact (isNormal_lipschitzPushforward_sub hT hKc hKΩ hf hg).mass_ne_top
  · exact ((hfsf.eventually_biUnion_segment_subset_thickening hgsg hδ).filter_mono hl).mono
      fun j hj ↦ (hSs j).trans hj
  · exact (liminf_le_liminf (.of_forall hS)).trans
      (le_trans liminf_le_limsup ((limsup_le_limsup_of_le hl).trans hSlim))

end Distribution
