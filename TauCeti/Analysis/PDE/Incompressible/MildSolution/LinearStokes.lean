/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Adjoint
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Duhamel's formula for the linear Stokes system with a divergence force

Let `E` be a finite-dimensional real inner product space with Lebesgue measure and let `ν > 0`. A
weak solution `u` of the linear Stokes system

`∂ₜu - νΔu + ∇p = f + div F`, `div u = 0` on `(a, b) × E`

(`TauCeti.IsLinearStokesSolution`), with `f ∈ L¹(a, b; L²(E; E))` and a matrix field
`F ∈ L²(a, b; L²)`, is given by Duhamel's formula

`u(t) = S_ν(t - a) u(a) + ∫ₐᵗ S_ν(t - s) ℙf(s) ds + ∫ₐᵗ S_ν(t - s) ℙ div F(s) ds`,

where `S_ν` is the Stokes semigroup and `S_ν(τ) ℙ div = e^{ντΔ} ℙ div` is convolution with the
Oseen kernel `O_{ντ}` (`TauCeti.oseenConvolutionL`). For `F = 0` this is
`TauCeti.IsLinearStokesSolution.eqOn_stokesSemigroup_add_setIntegral`; this file adds the term
`div F`. This is the form in which the nonlinear term `div (u ⊗ u)` of the Navier–Stokes equations
enters the comparison of weak and mild solutions.

The operator `O_τ ⋆ ·` has norm of order `τ^{-1/2}` on `L²`, which is not square integrable near
`τ = 0`, so for `F ∈ L²(a, b; L²)` the last integral need not converge as a Bochner integral in
`L²`. It converges in the weak sense: against `φ ∈ L²_σ(E)`,
`⟪O_{ν(t-s)} ⋆ F(s), φ⟫ = -∫ ⟪F(s), ∇S_ν(t - s) φ⟫_HS`
(`TauCeti.inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner`), and the energy identity
`∫₀^∞ ‖∇S_ν(τ) φ‖₂² dτ = ‖φ‖₂² / (2ν)` of the Stokes semigroup makes the scalar integral absolutely
convergent.

## Main results

* `TauCeti.IsLinearStokesSolution.inner_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`:
  Duhamel's formula tested against every `φ ∈ L²_σ(E)`.
* `TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`:
  Duhamel's formula in `L²`, when the Oseen term is Bochner integrable.

## The argument

Tested against `φ`, both sides depend continuously on `F ∈ L²(a, b; L²)`: the solution by the
energy estimate `TauCeti.IsLinearStokesSolution.norm_add_sqrt_le` for the difference of two
solutions, and the Oseen term by the energy identity above. Forces that are simple in time with
`C¹` compactly supported values are dense. For such a force, `div F = g` is an integrable function
of time with values in `L²`, so the solution is also the weak solution with the force `f + g` and no
matrix forcing, Duhamel's formula for `F = 0` applies, and `S_ν(τ) ℙ g = O_{ντ} ⋆ F`
(`TauCeti.oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff`).

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787, §2.1
  (the Oseen kernel and Duhamel's formula for the Stokes system).
* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018, Exercise 27
  (the energy estimate for the heat equation with a forcing `div F`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The pointwise bound for the Oseen term.** For `τ > 0`, a matrix field `G ∈ L²`, a solenoidal
`φ ∈ L²_σ` and a weak derivative `D ∈ L²` of `e^{τΔ} φ`, `|⟪O_τ ⋆ G, φ⟫| ≤ d ‖G‖₂ ‖D‖₂`, with
pointwise operator norms for `G` and Hilbert–Schmidt norms for `D`, where `d` is the dimension of
`E`. -/
private theorem enorm_inner_oseenConvolutionL_le {τ : ℝ≥0} (hτ : τ ≠ 0)
    (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) {φ : Lp E 2 (volume : Measure E)}
    (hφ : φ ∈ solenoidalLp E 2 volume) {D : E → E →L[ℝ] E} (hD : MemLp D 2 volume)
    (hφD : HasWeakFDerivOn volume ⊤ (heatSemigroup ENNReal.ofNat_ne_top τ φ) D) :
    ‖⟪oseenConvolutionL le_rfl (τ : ℝ) G, φ⟫_ℝ‖ₑ ≤
      (Module.finrank ℝ E : ℝ≥0∞) *
        (‖G‖ₑ * eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume) := by
  -- `|⟪A, A'⟫_HS| ≤ d ‖A‖ ‖A'‖` for the operator norms.
  have hHS (A A' : E →L[ℝ] E) :
      ‖A.hilbertSchmidtInner A'‖ₑ ≤ (Module.finrank ℝ E : ℝ≥0∞) * ‖A‖ₑ * ‖A'‖ₑ := by
    set b := stdOrthonormalBasis ℝ E
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hilbertSchmidtInner_eq_sum _ _ b, mul_assoc]
    calc ‖∑ i, ⟪A (b i), A' (b i)⟫_ℝ‖ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖A‖ * ‖A'‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_inner_le_norm _ _).trans ?_
          calc ‖A (b i)‖ * ‖A' (b i)‖ ≤ (‖A‖ * ‖b i‖) * (‖A'‖ * ‖b i‖) := by
                gcongr <;> exact le_opNorm _ _
            _ = ‖A‖ * ‖A'‖ := by rw [b.orthonormal.1 i]; ring
      _ = _ := by simp
  have hHSc : Continuous fun A : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ A.1.hilbertSchmidtInner A.2 := by
    simp_rw [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ E)]
    fun_prop
  have hDN : eLpNorm D 2 volume ≤ eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume := by
    refine eLpNorm_mono_real hD.aestronglyMeasurable fun x ↦ ?_
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
    exact norm_le_hilbertSchmidtNorm _ b (hilbertSchmidtEnergy_ne_top _ b)
  rw [inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner hτ G hφ hD hφD, eNorm_neg,
    ← mul_assoc, Lp.eNorm_def]
  calc ‖∫ x, (G x).hilbertSchmidtInner (D x)‖ₑ
      ≤ eLpNorm (fun x ↦ (G x).hilbertSchmidtInner (D x)) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hHSc.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).prodMk hD.aestronglyMeasurable))]
        exact MeasureTheory.eNorm_integral_le_lintegral_eNorm _
    _ ≤ (Module.finrank ℝ E : ℝ≥0∞) * eLpNorm G 2 volume * eLpNorm D 2 volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun A A' : E →L[ℝ] E ↦ A.hilbertSchmidtInner A')
          _ (fun hf hg ↦ hHSc.comp_aestronglyMeasurable (hf.prodMk hg))
          (Lp.aestronglyMeasurable _) hD.aestronglyMeasurable (.of_forall fun x ↦ hHS _ _)
    _ ≤ _ := mul_le_mul_right hDN _

/-- **The energy bound for the Oseen term of Duhamel's formula.** For `ν > 0`, a solenoidal
`φ ∈ L²_σ`, a family `H` of matrix fields in `L²` and a set `s₀ ⊆ (-∞, t)`,
`∫_{s₀} |⟪O_{ν(t-s)} ⋆ H(s), φ⟫| ds ≤ d (k ∫_{s₀} ‖H‖² + k⁻¹ ‖φ‖² / (2ν))` for every
`0 < k < ∞`, where `d` is the dimension of `E`. The second term is the energy identity
`∫₀^∞ ‖∇S_ν(τ) φ‖₂² dτ = ‖φ‖₂² / (2ν)` of the Stokes semigroup. -/
private theorem lintegral_enorm_inner_oseenConvolutionL_le [Nontrivial E] {ν : ℝ≥0} (hν : ν ≠ 0)
    (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) (t : ℝ)
    {H : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {s₀ : Set ℝ} (hs₀ : s₀ ⊆ Iio t)
    (hH : AEStronglyMeasurable H (volume.restrict s₀)) {k : ℝ≥0∞} (hk : k ≠ 0) (hk' : k ≠ ⊤) :
    ∫⁻ s in s₀, ‖⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ‖ₑ ≤
      (Module.finrank ℝ E : ℝ≥0∞) *
        (k * (∫⁻ s in s₀, ‖H s‖ₑ ^ 2) + k⁻¹ * (ENNReal.ofReal (2 * ν)⁻¹ * ‖φ‖ₑ ^ 2)) := by
  -- Weak derivatives `D τ` of the Stokes flow `S_ν(τ) φ = e^{ντΔ} φ`, `τ > 0`.
  have hex (τ : ℝ) : ∃ D : E → E →L[ℝ] E, 0 < τ → MemLp D 2 volume ∧
      HasWeakFDerivOn volume ⊤
        (heatSemigroup ENNReal.ofNat_ne_top (ν * τ.toNNReal) (φ : Lp E 2 volume)) D := by
    by_cases hτ : 0 < τ
    · obtain ⟨D, hD, hD'⟩ := exists_hasWeakFDerivOn_stokesSemigroup ENNReal.ofNat_ne_top hν
        (Real.toNNReal_pos.2 hτ).ne' φ
      rw [coe_stokesSemigroup_apply] at hD'
      exact ⟨D, fun _ ↦ ⟨hD, hD'⟩⟩
    · exact ⟨0, fun h ↦ (hτ h).elim⟩
  choose D hD using hex
  set N : ℝ → ℝ≥0∞ := fun τ ↦ eLpNorm (fun x ↦ (D τ x).hilbertSchmidtNorm) 2 volume
  have hN : ∫⁻ τ in Ioi 0, N τ ^ 2 = ENNReal.ofReal (2 * ν)⁻¹ * ‖φ‖ₑ ^ 2 := by
    refine lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_stokesSemigroup hν
      fun τ hτ ↦ ?_
    rw [coe_realOperator_stokesSemigroup_apply,
      Semigroups.StronglyContinuousSemigroup.realOperator_def,
      Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      Real.toNNReal_mul ν.coe_nonneg, Real.toNNReal_coe]
    exact (hD τ hτ).2
  -- The pointwise bound `|⟪O_{ν(t-s)} ⋆ H(s), φ⟫| ≤ d ‖H(s)‖ ‖∇ S_ν(t - s) φ‖`.
  have hpt (s : ℝ) : ‖⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ‖ₑ ≤
      (Module.finrank ℝ E : ℝ≥0∞) * (‖H s‖ₑ * N (t - s)) := by
    rcases le_or_gt (t - s) 0 with hτ | hτ
    · rw [oseenConvolutionL_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos ν.coe_nonneg hτ)]
      simp
    have h := enorm_inner_oseenConvolutionL_le (mul_ne_zero hν (Real.toNNReal_pos.2 hτ).ne')
      (H s) φ.property (hD (t - s) hτ).1 (hD (t - s) hτ).2
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ hτ.le] at h
  -- Integrate the pointwise bound after `xy ≤ k x² + k⁻¹ y²`.
  have hshift : ∫⁻ s in s₀, N (t - s) ^ 2 ≤ ENNReal.ofReal (2 * ν)⁻¹ * ‖φ‖ₑ ^ 2 := by
    have hpre : (fun s ↦ t - s) ⁻¹' Ioi 0 = Iio t := by
      ext s
      simp
    calc ∫⁻ s in s₀, N (t - s) ^ 2 ≤ ∫⁻ s in Iio t, N (t - s) ^ 2 := lintegral_mono_set hs₀
      _ = ∫⁻ τ in Ioi 0, N τ ^ 2 := by
          rw [← hpre]
          exact (Measure.measurePreserving_sub_left volume t).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.subLeft t).measurableEmbedding (fun τ ↦ N τ ^ 2) (Ioi 0)
      _ = _ := hN
  calc ∫⁻ s in s₀, ‖⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ‖ₑ
      ≤ ∫⁻ s in s₀, (Module.finrank ℝ E : ℝ≥0∞) * (k * ‖H s‖ₑ ^ 2 + k⁻¹ * N (t - s) ^ 2) :=
        lintegral_mono fun s ↦
          (hpt s).trans (mul_le_mul_right (ENNReal.mul_le_mul_sq_add_inv_mul_sq hk hk' _ _) _)
    _ = (Module.finrank ℝ E : ℝ≥0∞) *
          (k * (∫⁻ s in s₀, ‖H s‖ₑ ^ 2) + k⁻¹ * ∫⁻ s in s₀, N (t - s) ^ 2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
          lintegral_add_left' ((hH.eNorm.pow_const 2).const_mul k),
          lintegral_const_mul' _ _ hk', lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hk)]
    _ ≤ _ := by gcongr

/-- The Oseen term `s ↦ ⟪O_{ν(t-s)} ⋆ H(s), φ⟫` of Duhamel's formula is integrable on `(a, t]` for
`H ∈ L²(a, t; L²)`. -/
private theorem integrableOn_inner_oseenConvolutionL [Nontrivial E] {ν : ℝ≥0} (hν : ν ≠ 0)
    (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) {a t : ℝ}
    {H : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hH : MemLp H 2 (volume.restrict (Ioo a t))) :
    IntegrableOn
      (fun s ↦ ⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ)
      (Ioc a t) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hT : ContinuousOn
      (fun s : ℝ ↦ oseenConvolutionL (E := E) (p := 2) (q := 2) le_rfl (ν * (t - s))) (Ioo a t) :=
    (continuousOn_oseenConvolutionL (p := 2) (q := 2) le_rfl ENNReal.ofNat_ne_top).comp
      (by fun_prop)
      fun s hs ↦ mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hν)) (sub_pos.2 hs.2)
  -- Instance search does not find the normed structure of this space of operators on `Lp` spaces.
  let _ : NormedAddCommGroup
      (Lp (E →L[ℝ] E) 2 (volume : Measure E) →L[ℝ] Lp E 2 (volume : Measure E)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hm : AEStronglyMeasurable
      (fun s ↦ ⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ)
      (volume.restrict (Ioo a t)) :=
    ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hT.aestronglyMeasurable measurableSet_Ioo).prodMk hH.aestronglyMeasurable)).inner
        aestronglyMeasurable_const)
  refine ⟨hm, ?_⟩
  have hb := lintegral_enorm_inner_oseenConvolutionL_le hν φ t (s₀ := Ioo a t)
    (fun s hs ↦ hs.2) hH.aestronglyMeasurable one_ne_zero ENNReal.one_ne_top
  rw [← eLpNorm_two_sq_eq_lintegral hH.aestronglyMeasurable] at hb
  refine hb.trans_lt ?_
  have := hH.eLpNorm_lt_top.ne
  have : ‖φ‖ₑ ≠ ⊤ := eNorm_ne_top
  finiteness

/-- **Approximation by smooth forces.** A matrix field `F ∈ L²(a, b; L²)` is the limit of fields
`F'` that are simple in time with values `C¹` and compactly supported in space, so that the
divergence `g = div F'` is an integrable function of time with values in `L²`. -/
private theorem exists_eLpNorm_sub_le_of_contDiff {a b : ℝ}
    {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (F' : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)) (g : ℝ → Lp E 2 (volume : Measure E)),
      MemLp F' 2 (volume.restrict (Ioo a b)) ∧ IntegrableOn g (Ioo a b) ∧
      eLpNorm (F - F') 2 (volume.restrict (Ioo a b)) ≤ δ ∧
      ∀ s, ∃ G : E → E →L[ℝ] E, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ F' s =ᵐ[volume] G ∧
        g s =ᵐ[volume] fun x ↦ ∑ i, fderiv ℝ G x (stdOrthonormalBasis ℝ E i)
          (stdOrthonormalBasis ℝ E i) := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  set b' := stdOrthonormalBasis ℝ E
  obtain ⟨sf, hsf, -⟩ := hF.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ENNReal.half_pos hδ).ne'
  obtain ⟨η, hη, hηδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top μ univ) :
      μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤) (ENNReal.half_pos hδ).ne'
  -- Approximate every value of `sf` uniformly by a smooth compactly supported field.
  have happrox (c : Lp (E →L[ℝ] E) 2 (volume : Measure E)) : ∃ G : E → E →L[ℝ] E,
      ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ eLpNorm (⇑c - G) 2 volume ≤ ENNReal.ofReal η := by
    obtain ⟨G, hGc, hG, hGη⟩ := (Lp.memLp c).exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two
      (NNReal.coe_pos.2 hη)
    exact ⟨G, hG.of_le (by simp), hGc, hGη⟩
  choose G hG hGc hGη using happrox
  have hGm (c) : MemLp (G c) 2 volume := (hG c).continuous.memLp_of_hasCompactSupport (hGc c)
  have hdm (c) : MemLp (fun x ↦ ∑ i, fderiv ℝ (G c) x (b' i) (b' i)) 2 volume := by
    refine (continuous_finsetSum _ fun i _ ↦ (((hG c).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const).memLp_of_hasCompactSupport ?_
    exact ((hGc c).fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E →L[ℝ] E ↦ ∑ i, A (b' i) (b' i))
      (by simp)
  set F'ₛ := sf.map fun c ↦ (hGm c).toLp (G c)
  set gₛ := sf.map fun c ↦ (hdm c).toLp _
  refine ⟨F'ₛ, gₛ, F'ₛ.memLp_of_isFiniteMeasure 2 μ, gₛ.integrable_of_isFiniteMeasure, ?_,
    fun s ↦ ⟨G (sf s), hG _, hGc _, by simpa [F'ₛ] using (hGm _).coeFn_toLp,
      by simpa [gₛ] using (hdm _).coeFn_toLp⟩⟩
  -- The error is that of `sf` plus the uniform error `η` of the smooth values.
  have hbound : eLpNorm (⇑sf - ⇑F'ₛ) 2 μ ≤ δ / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := η)
      (sf.aestronglyMeasurable.sub F'ₛ.aestronglyMeasurable) (.of_forall fun s ↦ ?_)).trans ?_
    · rw [Pi.sub_apply, ← dist_eq_norm, Lp.dist_def]
      refine ENNReal.toReal_le_of_le_ofReal η.coe_nonneg ?_
      rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp (hGm (sf s))).mono fun x hx ↦ by
        simp only [Pi.sub_apply, F'ₛ, SimpleFunc.map_apply]
        exact congrArg (sf s x - ·) hx)]
      exact hGη _
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hηδ.le
  calc eLpNorm (F - ⇑F'ₛ) 2 μ = eLpNorm ((F - ⇑sf) + (⇑sf - ⇑F'ₛ)) 2 μ := by
        rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (F - ⇑sf) 2 μ + eLpNorm (⇑sf - ⇑F'ₛ) 2 μ := eLpNorm_add_le one_le_two
    _ ≤ δ / 2 + δ / 2 := add_le_add hsf.le hbound
    _ = δ := ENNReal.add_halves δ

/-- For a `C¹` compactly supported matrix field `G`, with `L²` classes `Gₗ` of `G` and `g` of its
divergence, the functional `div Gₗ` on `H¹_σ(E)` is `v ↦ ⟪g, v⟫`. -/
private theorem divergenceL_apply_eq_inner {G : E → E →L[ℝ] E} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) {Gₗ : Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hGₗ : Gₗ =ᵐ[volume] G) {g : Lp E 2 (volume : Measure E)}
    (hg : g =ᵐ[volume] fun x ↦ ∑ i, fderiv ℝ G x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i))
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    SolenoidalW1p.divergenceL volume Gₗ v =
      ⟪g, (SolenoidalW1p.toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ := by
  have hG' : ∫ x, (Gₗ x).hilbertSchmidtInner (SolenoidalW1p.weakFDerivL E 2 volume v x) =
      ∫ x, (G x).hilbertSchmidtInner (SolenoidalW1p.weakFDerivL E 2 volume v x) :=
    integral_congr_ae (hGₗ.mono fun x hx ↦ by simp only [hx])
  rw [SolenoidalW1p.divergenceL_apply_apply, L2.inner_def, hG',
    (SolenoidalW1p.hasWeakFDerivOn v).integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv
      hG hGc (by simp) (stdOrthonormalBasis ℝ E), neg_neg]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- **Duhamel's formula for a smooth divergence force.** Let `F` take `C¹` compactly supported
values whose divergences form `g ∈ L¹(a, b; L²)`. The continuous representative `w` of a weak
solution of the linear Stokes system with force `f + g` and no matrix forcing then satisfies the
Duhamel formula with the Oseen term `∫ ⟪O_{ν(t-s)} ⋆ F(s), φ⟫ ds` in place of
`∫ S(t - s) ℙ g(s) ds`, tested against every `φ ∈ L²_σ`. -/
private theorem inner_eq_of_contDiff {ν : ℝ≥0} (hν : ν ≠ 0) {a b t : ℝ} (ht : t ∈ Icc a b)
    {f g : ℝ → Lp E 2 (volume : Measure E)} {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b))
    (hFg : ∀ s, ∃ G : E → E →L[ℝ] E, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ F s =ᵐ[volume] G ∧
      g s =ᵐ[volume] fun x ↦ ∑ i, fderiv ℝ G x (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i))
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : IsLinearStokesSolution ν (f + g) 0 a b u) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ⟪w t, φ⟫_ℝ =
      ⟪(stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
          ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
            (solenoidalProjection volume (f s)), φ⟫_ℝ +
        ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (F s), (φ : Lp E 2 volume)⟫_ℝ := by
  set S := (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).toStronglyContinuousSemigroup
  have hIoc {k : ℝ → Lp E 2 (volume : Measure E)} (hk : IntegrableOn k (Ioo a b)) :
      IntegrableOn (fun s ↦ S.realOperator (t - s) (solenoidalProjection volume (k s)))
        (Ioc a t) := by
    have hk' : IntegrableOn k (Ioc a b) := by rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hPk := IntegrableOn.mono_set ((solenoidalProjection (E := E) volume).integrable_comp hk')
      (Ioc_subset_Ioc_right ht.2)
    obtain ⟨C, -, hC⟩ := S.exists_norm_realOperator_le (t - a)
    refine Integrable.mono' (hPk.norm.const_mul C)
      (S.continuous_realOperator_uncurry.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hPk.aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_))
    exact (le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (by linarith [hs.1])) (norm_nonneg _))
  have hD := h.eqOn_stokesSemigroup_add_setIntegral
    ((solenoidalProjection (E := E) volume).integrable_comp (hf.add hg)) hw hae ht
  simp only [Pi.add_apply, map_add] at hD
  rw [hD, integral_add (hIoc hf) (hIoc hg), ← add_assoc, inner_add_left]
  congr 1
  rw [real_inner_comm, ← integral_inner (hIoc hg), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  obtain ⟨G, hG, -, hFG, hgG⟩ := hFg s
  have hτ : 0 ≤ (ν : ℝ) * (t - s) := mul_nonneg ν.coe_nonneg (sub_nonneg.2 hs.2.le)
  have hτ' : ((ν : ℝ) * (t - s)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hν))
      (sub_pos.2 hs.2))).ne'
  rw [real_inner_comm, Submodule.coe_inner, coe_realOperator_stokesSemigroup_apply,
    Semigroups.StronglyContinuousSemigroup.realOperator_def,
    Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply, coe_solenoidalProjection,
    ← lerayProjection_heatSemigroup,
    ← oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff hτ' hG _ hFG hgG,
    Real.coe_toNNReal _ hτ]

/-- `∫ₐᵗ ∫ ‖H(r)‖²_HS ≤ d ‖H‖²_{L²(a, b; L²)}` for `t ∈ [a, b]`, where `d` is the dimension of `E`
and the norm on the right uses pointwise operator norms. -/
private theorem intervalIntegral_integral_sq_hilbertSchmidtNorm_le {a b t : ℝ} (ht : t ∈ Icc a b)
    {H : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hH : MemLp H 2 (volume.restrict (Ioo a b))) :
    ∫ r in a..t, ∫ x, (H r x).hilbertSchmidtNorm ^ 2 ≤
      Module.finrank ℝ E * (eLpNorm H 2 (volume.restrict (Ioo a b))).toReal ^ 2 := by
  have hpt (A : E →L[ℝ] E) : A.hilbertSchmidtNorm ^ 2 ≤ Module.finrank ℝ E * ‖A‖ ^ 2 := by
    have h := hilbertSchmidtNorm_comp_le_left_of_finiteDimensional A (ContinuousLinearMap.id ℝ E)
    rw [comp_id, hilbertSchmidtNorm_id] at h
    calc A.hilbertSchmidtNorm ^ 2 ≤ (‖A‖ * √(Module.finrank ℝ E)) ^ 2 :=
          pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hint : IntegrableOn (fun r ↦ Module.finrank ℝ E * ‖H r‖ ^ 2) (Ioo a b) :=
    (hH.integrable_norm_pow two_ne_zero).const_mul _
  have hintb : IntegrableOn (fun r ↦ Module.finrank ℝ E * ‖H r‖ ^ 2) (Ioc a b) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint' := hintb.mono_set (Ioc_subset_Ioc_right ht.2)
  rw [intervalIntegral.integral_of_le ht.1]
  calc ∫ r in Ioc a t, ∫ x, (H r x).hilbertSchmidtNorm ^ 2
      ≤ ∫ r in Ioc a t, Module.finrank ℝ E * ‖H r‖ ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun r ↦ integral_nonneg fun x ↦ by positivity)
          hint' (.of_forall fun r ↦ ?_)
        dsimp only
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
        exact integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
          (((Lp.memLp (H r)).integrable_norm_pow two_ne_zero).const_mul _)
          (.of_forall fun x ↦ hpt _)
    _ ≤ ∫ r in Ioc a b, Module.finrank ℝ E * ‖H r‖ ^ 2 :=
        setIntegral_mono_set hintb (.of_forall fun r ↦ by positivity)
          (.of_forall (Ioc_subset_Ioc_right ht.2))
    _ = _ := by
        rw [integral_Ioc_eq_integral_Ioo, integral_const_mul,
          hH.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [(by norm_num : (2 : ℝ)⁻¹ = 1 / 2), ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (integral_nonneg fun r ↦ by positivity)]

/-- Weak solutions of the linear Stokes system for the forces `(f, F)` and `(f, F')` whose
continuous representatives agree at `a` differ at every `t ∈ [a, b]` by at most
`3 √(d / ν) ‖F - F'‖_{L²(a, b; L²)}`, where `d` is the dimension of `E`. -/
private theorem norm_sub_le_of_isLinearStokesSolution {ν : ℝ} (hν : 0 < ν) {a b t : ℝ}
    (ht : t ∈ Icc a b) {f : ℝ → Lp E 2 (volume : Measure E)}
    {F F' : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    {u u' : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w w' : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : IsLinearStokesSolution ν f F a b u) (h' : IsLinearStokesSolution ν f F' a b u')
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hF' : MemLp F' 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hw' : ContinuousOn w' (Icc a b))
    (hae' : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u' t)) =ᵐ[volume.restrict (Ioo a b)] w')
    (h₀ : w a = w' a) :
    ‖w t - w' t‖ ≤ 3 * √(ν⁻¹ * (Module.finrank ℝ E *
      (eLpNorm (F - F') 2 (volume.restrict (Ioo a b))).toReal ^ 2)) := by
  have hae'' : (fun t ↦ SolenoidalW1p.toLpL E 2 volume ((u - u') t)) =ᵐ[volume.restrict (Ioo a b)]
      (w - w') := by
    filter_upwards [hae, hae'] with r h₁ h₂
    simp [h₁, h₂]
  have hd := (h.sub h').norm_add_sqrt_le hν (hf.sub hf) (hF.sub hF') (hw.sub hw') hae'' ht
  have hI := intervalIntegral_integral_sq_hilbertSchmidtNorm_le ht (hF.sub hF')
  simp only [Pi.sub_apply, h₀, sub_self, norm_zero, intervalIntegral.integral_zero,
    zero_add] at hd hI
  have hs := Real.sqrt_nonneg (ν * ∫ r in a..t,
    SolenoidalW1p.gradientForm volume (u r - u' r) (u r - u' r))
  calc ‖w t - w' t‖
      ≤ 3 * √(ν⁻¹ * ∫ r in a..t,
          ∫ x, ((F r - F' r : Lp (E →L[ℝ] E) 2 volume) x).hilbertSchmidtNorm ^ 2) := by
        linarith
    _ ≤ _ := by gcongr

/-- The Oseen term is small for small forces: `|∫ₐᵗ ⟪O_{ν(t-s)} ⋆ H(s), φ⟫ ds| ≤
d δ (1 + ‖φ‖² / (2ν))` when `‖H‖_{L²(a, b; L²)} ≤ δ`, where `d` is the dimension of `E`. -/
private theorem abs_integral_inner_oseenConvolutionL_le [Nontrivial E] {ν : ℝ≥0} (hν : ν ≠ 0)
    (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) {a b t : ℝ} (ht : t ∈ Icc a b)
    {H : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hH : MemLp H 2 (volume.restrict (Ioo a b)))
    {δ : ℝ} (hδ : 0 < δ) (hHδ : eLpNorm H 2 (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal δ) :
    |∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (H s), (φ : Lp E 2 volume)⟫_ℝ| ≤
      Module.finrank ℝ E * δ * (1 + (2 * (ν : ℝ))⁻¹ * ‖φ‖ ^ 2) := by
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hHt : MemLp H 2 (volume.restrict (Ioo a t)) :=
    hH.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hb := lintegral_enorm_inner_oseenConvolutionL_le hν φ t (s₀ := Ioo a t) (fun s hs ↦ hs.2)
    hHt.aestronglyMeasurable (k := ENNReal.ofReal δ⁻¹) (ENNReal.ofReal_pos.2 (inv_pos.2 hδ)).ne'
    ENNReal.ofReal_ne_top
  have hA : ∫⁻ s in Ioo a t, ‖H s‖ₑ ^ 2 ≤ ENNReal.ofReal δ ^ 2 := by
    rw [← eLpNorm_two_sq_eq_lintegral hHt.aestronglyMeasurable]
    exact pow_le_pow_left₀ (by simp)
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hHδ) 2
  rw [integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  simp_rw [ofReal_norm]
  refine hb.trans (le_of_le_of_eq (b := (Module.finrank ℝ E : ℝ≥0∞) *
    (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ ^ 2 +
      (ENNReal.ofReal δ⁻¹)⁻¹ * (ENNReal.ofReal (2 * ν)⁻¹ * ‖φ‖ₑ ^ 2))) (by gcongr) ?_)
  rw [ENNReal.ofReal_inv_of_pos hδ, inv_inv, ← ofReal_norm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hν' : (ν : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hν
  field_simp

/-- **The error of a smooth approximation.** Under the hypotheses of
`TauCeti.IsLinearStokesSolution.inner_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`, the
difference of the two sides of Duhamel's formula is at most `δ K` for every `δ > 0`, with `K`
independent of `δ`: approximate `F` within `δ` by a smooth force `F'`, for which the formula holds,
and bound the changes of both sides. -/
private theorem abs_inner_sub_inner_sub_integral_le [Nontrivial E] {ν : ℝ≥0} (hν : ν ≠ 0)
    {a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
    {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : IsLinearStokesSolution ν f F a b u) (hf : IntegrableOn f (Ioo a b))
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule)
    {δ : ℝ} (hδ : 0 < δ) :
    |⟪w t, φ⟫_ℝ -
      ⟪(stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
          ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
            (solenoidalProjection volume (f s)), φ⟫_ℝ -
        ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (F s), (φ : Lp E 2 volume)⟫_ℝ| ≤
      δ * (3 * √((ν : ℝ)⁻¹ * Module.finrank ℝ E) * ‖φ‖ +
        Module.finrank ℝ E * (1 + (2 * (ν : ℝ))⁻¹ * ‖φ‖ ^ 2)) := by
  set M := (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
    ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
      (solenoidalProjection volume (f s))
  set I : (ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)) → ℝ := fun G ↦
    ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (G s), (φ : Lp E 2 volume)⟫_ℝ
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hν' : (0 : ℝ) < ν := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hν)
  have hint {G : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
      (hG : MemLp G 2 (volume.restrict (Ioo a b))) :
      IntegrableOn (fun s ↦ ⟪oseenConvolutionL le_rfl (ν * (t - s)) (G s),
        (φ : Lp E 2 volume)⟫_ℝ) (Ioc a t) :=
    integrableOn_inner_oseenConvolutionL hν φ
      (hG.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  -- The smooth approximation `F'` and the solution `u'` it drives from the same initial value.
  obtain ⟨F', g, hF', hg, hFF', hrep⟩ :=
    exists_eLpNorm_sub_le_of_contDiff hF (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨u', w', h', hw', hae', hw'a⟩ := exists_isLinearStokesSolution hν' (ht.1.trans ht.2)
    (hf.add hg) (MemLp.zero' (ε := Lp (E →L[ℝ] E) 2 (volume : Measure E))) (w a)
  have h'' : IsLinearStokesSolution ν f F' a b u' :=
    ⟨h'.memLp, fun v ↦ (h'.hasWeakLineDerivOn v).congr_ae_deriv (.of_forall fun s ↦ by
      obtain ⟨G, hG, hGc, hFG, hgG⟩ := hrep s
      simp only [Pi.add_apply, inner_add_left, map_zero, zero_apply,
        divergenceL_apply_eq_inner hG hGc hFG hgG v]
      ring)⟩
  have hA : ⟪w' t, φ⟫_ℝ = ⟪M, φ⟫_ℝ + I F' := by
    have := inner_eq_of_contDiff hν ht hf hg hrep h' hw' hae' φ
    rwa [hw'a] at this
  have hB := norm_sub_le_of_isLinearStokesSolution hν' ht h h'' hf hF hF' hw hae hw' hae'
    hw'a.symm
  have hC := abs_integral_inner_oseenConvolutionL_le hν φ ht (hF.sub hF') hδ hFF'
  have hIF : I F - I F' = I (F - F') := by
    simp only [I]
    rw [← integral_sub (hint hF) (hint hF')]
    simp only [Pi.sub_apply, map_sub, inner_sub_left]
  have hδ' : (eLpNorm (F - F') 2 (volume.restrict (Ioo a b))).toReal ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ.le hFF'
  have hsq : √((ν : ℝ)⁻¹ * (d * (eLpNorm (F - F') 2 (volume.restrict (Ioo a b))).toReal ^ 2)) ≤
      √((ν : ℝ)⁻¹ * d) * δ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq ENNReal.toReal_nonneg]
    gcongr
  calc |⟪w t, φ⟫_ℝ - ⟪M, φ⟫_ℝ - I F| = |⟪w t - w' t, φ⟫_ℝ - I (F - F')| := by
        rw [← hIF, inner_sub_left]
        congr 1
        linarith
    _ ≤ ‖w t - w' t‖ * ‖φ‖ + |I (F - F')| :=
        (abs_sub _ _).trans (add_le_add_left (abs_real_inner_le_norm _ _) _)
    _ ≤ 3 * (√((ν : ℝ)⁻¹ * d) * δ) * ‖φ‖ + d * δ * (1 + (2 * (ν : ℝ))⁻¹ * ‖φ‖ ^ 2) := by
        gcongr
        exact hB.trans (by gcongr)
    _ = _ := by ring

/-- **Duhamel's formula for the linear Stokes system with a divergence force.** Let `ν > 0`,
`f ∈ L¹(a, b; L²(E; E))` and `F ∈ L²(a, b; L²)` a matrix field. The continuous representative `w`
of a weak solution of `∂ₜu - νΔu + ∇p = f + div F`, `div u = 0` on `(a, b)` satisfies, for every
`t ∈ [a, b]` and every solenoidal `φ ∈ L²_σ(E)`,

`⟪w t, φ⟫ = ⟪S_ν(t - a) (w a) + ∫_{(a,t]} S_ν(t - s) ℙf(s) ds, φ⟫ +
  ∫_{(a,t]} ⟪O_{ν(t-s)} ⋆ F(s), φ⟫ ds`,

where `S_ν` is the Stokes semigroup and `O_τ ⋆ ·` (`TauCeti.oseenConvolutionL`) is the operator
`e^{τΔ} ℙ div`. So the solution is given by Duhamel's formula
`u(t) = S_ν(t - a) u(a) + ∫ₐᵗ S_ν(t - s) ℙ(f + div F)(s) ds`, with the contribution of `div F`
taken in the weak sense: the scalar integral converges absolutely, while the operators
`O_{ν(t-s)} ⋆ ·` have norms of order `(t - s)^{-1/2}`, which are not square integrable, so
`∫ O_{ν(t-s)} ⋆ F(s) ds` need not converge as a Bochner integral in `L²`. -/
theorem IsLinearStokesSolution.inner_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL {ν : ℝ≥0}
    (hν : ν ≠ 0) {a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
    {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : IsLinearStokesSolution ν f F a b u) (hf : IntegrableOn f (Ioo a b))
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) (φ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ⟪w t, φ⟫_ℝ =
      ⟪(stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
          ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
            (solenoidalProjection volume (f s)), φ⟫_ℝ +
        ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (F s), (φ : Lp E 2 volume)⟫_ℝ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every field vanishes.
    have hφ : φ = 0 := Subtype.ext (Lp.ext (.of_forall fun x ↦ Subsingleton.elim _ _))
    simp [hφ]
  -- The difference `X` of the two sides is at most `δ K` for every `δ > 0`, so it vanishes.
  have hX := fun δ (hδ : 0 < δ) ↦ abs_inner_sub_inner_sub_integral_le hν h hf hF hw hae ht φ hδ
  set X := ⟪w t, φ⟫_ℝ -
      ⟪(stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
          ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
            (solenoidalProjection volume (f s)), φ⟫_ℝ -
        ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (F s), (φ : Lp E 2 volume)⟫_ℝ
  set K := 3 * √((ν : ℝ)⁻¹ * Module.finrank ℝ E) * ‖φ‖ +
    Module.finrank ℝ E * (1 + (2 * (ν : ℝ))⁻¹ * ‖φ‖ ^ 2)
  have hK : 0 ≤ K := by positivity
  suffices hzero : X = 0 by linarith
  by_contra hne
  have h1 := hX (|X| / (K + 1)) (div_pos (abs_pos.2 hne) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [abs_pos.2 hne, hK]

/-- **Duhamel's formula in `L²`.** Under the hypotheses of
`TauCeti.IsLinearStokesSolution.inner_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`, if
the Oseen term `s ↦ O_{ν(t-s)} ⋆ F(s)` is integrable on `(a, t]` as an `L²`-valued function, then

`w t = S_ν(t - a) (w a) + ∫_{(a,t]} S_ν(t - s) ℙf(s) ds + ∫_{(a,t]} O_{ν(t-s)} ⋆ F(s) ds`

in `L²`, where `S_ν` is the Stokes semigroup and `O_τ ⋆ ·` is the operator `e^{τΔ} ℙ div`. -/
theorem IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL
    {ν : ℝ≥0} (hν : ν ≠ 0) {a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
    {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : IsLinearStokesSolution ν f F a b u) (hf : IntegrableOn f (Ioo a b))
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ SolenoidalW1p.toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hO : IntegrableOn (fun s ↦ oseenConvolutionL le_rfl (ν * (t - s)) (F s)) (Ioc a t)) :
    (w t : Lp E 2 (volume : Measure E)) =
      ((stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
          ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
            (solenoidalProjection volume (f s)) :
          (solenoidalLp E 2 (volume : Measure E)).toSubmodule) +
        ∫ s in Ioc a t, oseenConvolutionL le_rfl (ν * (t - s)) (F s) := by
  set M : (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
      ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
        (solenoidalProjection volume (f s))
  set J := ∫ s in Ioc a t, oseenConvolutionL le_rfl (ν * (t - s)) (F s)
  -- The Oseen term is solenoidal, so the difference of the two sides lies in `L²_σ`.
  have hmem (s : ℝ) :
      oseenConvolutionL le_rfl (ν * (t - s)) (F s) ∈ solenoidalLp E 2 (volume : Measure E) := by
    rcases le_or_gt ((ν : ℝ) * (t - s)) 0 with hτ | hτ
    · rw [oseenConvolutionL_of_nonpos le_rfl hτ]
      exact zero_mem _
    · exact mem_solenoidalLp_iff.2 ((isSolenoidalOn_oseenKernel_convolution hτ one_le_two
        (Lp.memLp (F s))).congr_ae (ae_restrict_of_ae (coeFn_oseenConvolutionL le_rfl hτ _).symm))
  have hJ : J ∈ solenoidalLp E 2 (volume : Measure E) :=
    integral_mem_of_isClosed (K := (solenoidalLp E 2 (volume : Measure E)).toSubmodule)
      (solenoidalLp E 2 (volume : Measure E)).isClosed hO (.of_forall hmem)
  set x : (solenoidalLp E 2 (volume : Measure E)).toSubmodule := w t - M - ⟨J, hJ⟩
  have key := h.inner_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν hf hF hw hae ht x
  have hJx : ∫ s in Ioc a t, ⟪oseenConvolutionL le_rfl (ν * (t - s)) (F s),
      (x : Lp E 2 (volume : Measure E))⟫_ℝ =
        ⟪(⟨J, hJ⟩ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule), x⟫_ℝ := by
    simp_rw [real_inner_comm (x : Lp E 2 (volume : Measure E))]
    rw [integral_inner hO, real_inner_comm, Submodule.coe_inner]
  rw [hJx] at key
  have hx : x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [x, inner_sub_left]
    linarith
  have hx' : ((w t : Lp E 2 (volume : Measure E)) - M) = J :=
    congrArg Subtype.val (sub_eq_zero.1 hx)
  rw [← hx', add_sub_cancel]

end TauCeti
