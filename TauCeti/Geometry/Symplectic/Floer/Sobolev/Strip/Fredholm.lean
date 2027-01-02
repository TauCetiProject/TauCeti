/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev.Fredholm
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The linearized operator of a holomorphic strip is Fredholm

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `u : ℝ × [0, 1] → V` be a map
of the strip that converges to points `x₋` and `x₊` as `s → ∓∞`, with `∂t u → 0`, uniformly in `t`,
such as a holomorphic strip of finite energy between two transverse intersection points of
Lagrangian submanifolds. Let `J` be a `C¹` family of almost complex structures which may depend on
the point `(s, t)` of the strip and on the point of `V`, but is independent of `(s, t)` for `|s|`
large. This file proves that the linearized operator without Hamiltonian perturbation,

`D_u ξ = ∂s ξ + J(s, t, u) ∂t ξ + (dJ(s, t, u) ξ) ∂t u`,

is Fredholm from `W^{1,p}_L(ℝ × [0, 1], V)` to `Lᵖ(ℝ × [0, 1], V)` for `2 ≤ p < ∞`, on the sections
with boundary values in transverse Lagrangian subspaces `L₀` and `L₁`, when `J` is tamed by `ω`
along `u` and compatible with it at `x₋` and `x₊`
(`TauCeti.SymplecticForm.isFredholm_floerStripSobolevOperator_of_tendsto`). These are the
linearized boundary conditions of maps with boundary on two transverse affine Lagrangian subspaces.

For `p > 2`, when `J` and its derivative are bounded, the derivative is uniformly equicontinuous,
and `∂t u` is bounded, this operator is the derivative of the nonlinear Floer section at `u`
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero_floerStripSobolevOperator`). For a
constant strip at a point where `J` is compatible with `ω`, it is an isomorphism
(`TauCeti.SymplecticForm.isInvertible_floerStripSobolevOperator_const`).

The analysis is in
`TauCeti.StripSobolev.isFredholm_jetOperator_firstOrderJetCoeff_comp_subtypeL_of_tames`. What is
checked here is that the coefficients `J(s, t, u)` and `(dJ(s, t, u) ·) ∂t u` are bounded on the
strip and converge at its ends to `J(x±)` and to `0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C (the linearized operator and its Fredholm property with totally real boundary
  conditions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the Fredholm property of the linearized operator in `Lᵖ`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure ae_mem_openStrip)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- **The coefficients at an end.** If `J` is a fixed `C¹` structure `Je` near an end of the strip,
where `u` converges to `x` and `∂t u` to zero, then `J(u)` converges to `Je x` and the zeroth-order
term to zero. -/
private theorem tendstoUniformlyOn_coeff {J : ℝ × ℝ → V → V →L[ℝ] V} {Je : V → V →L[ℝ] V}
    (hJe : ContDiff ℝ 1 Je) {l : Filter ℝ} (hJ : ∀ᶠ s in l, ∀ t, J (s, t) = Je) {u : ℝ × ℝ → V}
    {x : V} (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ x) l (Icc 0 1))
    (hdu : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (0, 1)) (fun _ ↦ 0) l (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ J (s, t) (u (s, t))) (fun _ ↦ Je x) l (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ ω.floerLinearizationCoeff J 0 0 u (s, t)) (fun _ ↦ 0) l
        (Icc 0 1) := by
  constructor
  · exact (isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous
      (P := fun q : ℝ × V ↦ Je q.2) (hJe.continuous.comp continuous_snd) continuousOn_const
        hu).congr (hJ.mono fun s hs t _ ↦ by simp only [hs t])
  · have hg : Continuous fun q : ℝ × V × V ↦ (fderiv ℝ Je q.2.1).flip q.2.2 :=
      ((ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp
        ((hJe.continuous_fderiv one_ne_zero).comp continuous_snd.fst)).clm_apply continuous_snd.snd
    have h := isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hg continuousOn_const
      (hu.prodMk_same hdu)
    simp only [map_zero] at h
    exact h.congr (hJ.mono fun s hs t _ ↦ by simp only [floerLinearizationCoeff_zero_zero, hs t])

/-- **The linearized operator of a strip is Fredholm on `W^{1,p}`.** Let `J` be a `C¹` family of
almost complex structures on `V`, depending on the point of the strip, that is equal to `Jneg` for
`s ≤ -R` and to `Jpos` for `s ≥ R`. Let `u` be a `C¹` map with `u(s, t) → x±` and `∂t u(s, t) → 0`
as `s → ±∞`, uniformly for `t ∈ [0, 1]`. Suppose that `ω` tames `J` along `u` and is compatible with
`Jneg` at `x₋` and with `Jpos` at `x₊`. Then for transverse Lagrangian subspaces `L₀` and `L₁` and
`2 ≤ p < ∞`, the linearized Floer operator without Hamiltonian perturbation along `u` is Fredholm on
the `W^{1,p}` sections of the strip with boundary values in `L₀` and `L₁`. -/
theorem isFredholm_floerStripSobolevOperator_of_tendsto
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jneg Jpos : V → AlmostComplexStructure V} {R : ℝ}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJneg : ∀ s ≤ -R, ∀ t, J (s, t) = Jneg) (hJpos : ∀ s, R ≤ s → ∀ t, J (s, t) = Jpos)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {xneg xpos : V}
    (huneg : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xneg) atBot (Icc 0 1))
    (hupos : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xpos) atTop (Icc 0 1))
    (hduneg : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (0, 1)) (fun _ ↦ 0) atBot (Icc 0 1))
    (hdupos : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (0, 1)) (fun _ ↦ 0) atTop (Icc 0 1))
    (htame : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ω.Tames (J z (u z)))
    (hcneg : ω.Compatible (Jneg xneg)) (hcpos : ω.Compatible (Jpos xpos))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerStripSobolevOperator p L₀ L₁ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      0 0 u).IsFredholm := by
  let A : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  let C : ℝ × ℝ → V →L[ℝ] V := ω.floerLinearizationCoeff A 0 0 u
  have hslice (z : ℝ × ℝ) : ContDiff ℝ 1 (A z) := hJ.comp (contDiff_const.prodMk contDiff_id)
  have hJneg' : ContDiff ℝ 1 fun y ↦ (Jneg y).toLinearMap.toContinuousLinearMap := by
    simpa only [A, hJneg (-R) le_rfl] using hslice (-R, 0)
  have hJpos' : ContDiff ℝ 1 fun y ↦ (Jpos y).toLinearMap.toContinuousLinearMap := by
    simpa only [A, hJpos R le_rfl] using hslice (R, 0)
  obtain ⟨hAneg, hCneg⟩ := tendstoUniformlyOn_coeff (ω := ω) (J := A) hJneg'
    ((eventually_le_atBot (-R)).mono fun s hs t ↦ by simp only [A, hJneg s hs t]) huneg hduneg
  obtain ⟨hApos, hCpos⟩ := tendstoUniformlyOn_coeff (ω := ω) (J := A) hJpos'
    ((eventually_ge_atTop R).mono fun s hs t ↦ by simp only [A, hJpos s hs t]) hupos hdupos
  have hCc : Continuous C := continuousOn_univ.1 <| ω.continuousOn_floerLinearizationCoeff
    (fun z _ ↦ hJ.contDiffAt) (fun z _ ↦ contDiffAt_const) (fun z _ ↦ contDiffAt_const)
      fun z _ ↦ hu.contDiffAt
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc hCc.continuousOn
    hCneg hCpos
  have hstrip : ∀ᵐ z ∂stripMeasure, z.2 ∈ Icc (0 : ℝ) 1 :=
    ae_mem_openStrip.mono fun z hz ↦ Ioo_subset_Icc_self hz.2
  rw [floerStripSobolevOperator_def, funext (ω.floerJetCoeff_def _ 0 0 u)]
  refine StripSobolev.isFredholm_jetOperator_firstOrderJetCoeff_comp_subtypeL_of_tames
    (J := fun z ↦ J z (u z)) hL₀ hL₁ hL hp hpt
    (hJ.continuous.comp (continuous_id.prodMk hu.continuous)).continuousOn htame hcneg hcpos
    hAneg hApos
    (memLp_top_of_bound hCc.aestronglyMeasurable B (hstrip.mono fun z hz ↦ hB z.1 z.2 hz))
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · obtain ⟨S, hS⟩ := hCneg.exists_forall_dist_lt_atBot hε
    exact ⟨S, hstrip.mono fun z hz hzS ↦ by simpa using (hS z.1 hzS z.2 hz).le⟩
  · obtain ⟨S, hS⟩ := hCpos.exists_forall_dist_lt_atTop hε
    exact ⟨S, hstrip.mono fun z hz hzS ↦ by simpa using (hS z.1 hzS z.2 hz).le⟩

end TauCeti.SymplecticForm
