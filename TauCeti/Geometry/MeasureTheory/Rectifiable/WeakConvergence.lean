/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialFDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.LipschitzWeakConvergence
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Rademacher
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.Topology.UniformSpace.Equicontinuity.CountablyGenerated

/-!
# Weak convergence of tangential derivatives on rectifiable sets

Let `E` be a `μHE[k]`-null-measurable, countably `k`-rectifiable subset of a Euclidean space `V`
whose `k`-dimensional Hausdorff measure is locally finite. If real functions `gᵢ` on `V` are
uniformly Lipschitz and converge pointwise to `g₀`, then their approximate tangential derivatives
along `E` converge weakly-* in `L^∞`:

`∫_E D^E gᵢ(x) (v x) dμHE[k] → ∫_E D^E g₀(x) (v x) dμHE[k]`

for every vector field `v` integrable on `E`. This allows a Lipschitz function to be replaced by
smooth functions in integrals of tangential derivatives, although the derivatives of the smooth
functions need not converge at almost every point of `E`.

On a bi-Lipschitz patch `f '' B`, the tangential derivative is `D(gᵢ ∘ f) ∘ R`, where `R` is the
tangential derivative of a Lipschitz left inverse of `f`. The area formula turns the integral over
the patch into an integral of `D(gᵢ ∘ f)` along an integrable vector field on `ℝᵏ`, where
`LipschitzWith.tendsto_integral_fderiv_apply` applies. The patches are summed by dominated
convergence.

## Main declarations

* `LipschitzWith.tendsto_integral_tangentialFDeriv_apply`: the weak convergence.
* `LipschitzWith.tendsto_integral_mul_tangentialFDeriv_apply`: the same with a weight `c(gᵢ)`.
-/

public section

open Filter Function MeasureTheory Measure Module Set Topology
open scoped ENNReal NNReal

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ} {E : Set V}

section Patch

variable {B : Set Euc[k]} {f : Euc[k] → V} {K_f L_f K : ℝ≥0}

/-- On a bi-Lipschitz patch, the tangential derivative of a Lipschitz function `g` factors through
the tangential derivative of a Lipschitz left inverse `G` of the parametrization. -/
private theorem ae_tangentialFDeriv_apply_patch (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] (hBm : MeasurableSet B) (hf : LipschitzWith K_f f)
    (hanti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E) {G : V → Euc[k]}
    (hG : ∀ u ∈ B, G (f u) = u) {g : V → ℝ} (hg : LipschitzWith K g) :
    ∀ᵐ u ∂volume, u ∈ B → ∀ v : V, tangentialFDeriv k E g (f u) v =
      fderiv ℝ (g ∘ f) u (tangentialFDeriv k E G (f u) v) := by
  filter_upwards [ae_hasFDerivWithinAt_comp_and_density_on_patch hEm hg (eqOn_refl g _) hBm hf
    hanti] with u hu huB v
  obtain ⟨hfd, hinj, hgf, hdens, hdiff⟩ := hu huB
  have hfw := hfd.hasFDerivAt.hasFDerivWithinAt (s := B)
  have hGf : HasFDerivWithinAt (G ∘ f) (ContinuousLinearMap.id ℝ Euc[k]) B u :=
    (hasFDerivWithinAt_id u B).congr hG (hG u huB)
  have h1 := (hfw.hasTangentialFDerivAt_of_comp hinj hanti huB hsub hdens hdiff
    hgf).tangentialFDeriv_eq
  have h2 := (hfw.hasTangentialFDerivAt_of_comp hinj hanti huB hsub hdens hdiff
    hGf).tangentialFDeriv_eq
  rw [finrank_euclideanSpace_fin] at h1 h2
  rw [h1, h2]
  simp

/-- The weak convergence of tangential derivatives on one bi-Lipschitz patch. -/
private theorem tendsto_integral_tangentialFDeriv_apply_patch {ι : Type*} {l : Filter ι}
    (hE : CountablyRectifiable k E) (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] (hBm : MeasurableSet B) (hf : LipschitzWith K_f f)
    (hanti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E) {g : ι → V → ℝ}
    {g₀ : V → ℝ} (hg : ∀ i, LipschitzWith K (g i)) (hg₀ : LipschitzWith K g₀)
    (hlim : ∀ x, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x))) {v : V → V} (hv : IntegrableOn v E μHE[k]) :
    Tendsto (fun i ↦ ∫ x in f '' B, tangentialFDeriv k E (g i) x (v x) ∂μHE[k]) l
      (𝓝 (∫ x in f '' B, tangentialFDeriv k E g₀ x (v x) ∂μHE[k])) := by
  have hinj : InjOn f B := injOn_iff_injective.2 hanti.injective
  -- A Lipschitz left inverse `G` of `f` on `B`.
  obtain ⟨G, hGL, hGeq⟩ :=
    (show LipschitzOnWith L_f (invFunOn f B) (f '' B) from by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb]
      exact hanti ⟨a, ha⟩ ⟨b, hb⟩).extend_finite_dimension
  have hG (u) (hu : u ∈ B) : G (f u) = u :=
    (hGeq (mem_image_of_mem f hu)).symm.trans (hinj.leftInvOn_invFunOn hu)
  -- The vector field `R v`, where `R` is the tangential derivative of `G`, is integrable on `E`.
  have hR : IntegrableOn (fun x ↦ tangentialFDeriv k E G x (v x)) E μHE[k] :=
    hGL.lipschitzOnWith.integrableOn_tangentialFDeriv_apply hE hEm hv
  -- Its pullback `w` to the parameter domain, with the Jacobian of `f`.
  set w : Euc[k] → Euc[k] := B.indicator fun u ↦
    (fderiv ℝ f u).normDet • tangentialFDeriv k E G (f u) (v (f u)) with hw_def
  have hw : Integrable w := by
    refine (integrable_indicator_iff hBm).2 ?_
    have h := hf.integrableOn_image_iff_integrableOn_normDet_fderiv_smul hBm hinj
      fun x ↦ tangentialFDeriv k E G x (v x)
    rw [finrank_euclideanSpace_fin] at h
    exact h.1 (hR.mono_set hsub)
  -- The integral over the patch in terms of `w`.
  have hpatch {φ : V → ℝ} (hφ : LipschitzWith K φ) :
      ∫ x in f '' B, tangentialFDeriv k E φ x (v x) ∂μHE[k] = ∫ u, fderiv ℝ (φ ∘ f) u (w u) := by
    have h := hf.integral_image_eq_integral_normDet_fderiv_smul hBm hinj
      fun x ↦ tangentialFDeriv k E φ x (v x)
    rw [finrank_euclideanSpace_fin] at h
    rw [h, ← integral_indicator hBm]
    refine integral_congr_ae ?_
    filter_upwards [ae_tangentialFDeriv_apply_patch hEm hBm hf hanti hsub hG hφ] with u hu
    by_cases huB : u ∈ B
    · simp [hw_def, huB, hu huB]
    · simp [hw_def, huB]
  simp_rw [fun i ↦ hpatch (hg i), hpatch hg₀]
  exact LipschitzWith.tendsto_integral_fderiv_apply (fun i ↦ (hg i).comp hf)
    (fun u ↦ hlim (f u)) hw

end Patch

/-- **Weak-* convergence of tangential derivatives.** Let `E` be a null-measurable, countably
`k`-rectifiable set of locally finite measure. If the `K`-Lipschitz functions `gᵢ` converge
pointwise to `g₀`, then `∫_E D^E gᵢ(x) (v x) → ∫_E D^E g₀(x) (v x)` for every vector field `v`
integrable on `E`. -/
theorem _root_.LipschitzWith.tendsto_integral_tangentialFDeriv_apply {ι : Type*} {l : Filter ι}
    {K : ℝ≥0} {g : ι → V → ℝ} {g₀ : V → ℝ}
    (hg : ∀ i, LipschitzWith K (g i)) (hlim : ∀ x, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x)))
    (hE : CountablyRectifiable k E) (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] {v : V → V} (hv : IntegrableOn v E μHE[k]) :
    Tendsto (fun i ↦ ∫ x in E, tangentialFDeriv k E (g i) x (v x) ∂μHE[k]) l
      (𝓝 (∫ x in E, tangentialFDeriv k E g₀ x (v x) ∂μHE[k])) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg₀ : LipschitzWith K g₀ :=
    (isClosed_setOfPred_lipschitzWith K).mem_of_tendsto (tendsto_pi_nhds.2 hlim) (.of_forall hg)
  obtain ⟨B, f, -, _, _, _, hBm, hTm, hbi, -, hdisj, hsub, hcover⟩ :=
    (hg₀.locallyLipschitz.locallyLipschitzOn (s := E))
      |>.exists_disjoint_measurable_bilipschitz_extension_cover hE hEm
  -- The integrands are dominated by `K ‖v‖`.
  have hbound {φ : V → ℝ} (hφ : LipschitzWith K φ) :=
    hφ.lipschitzOnWith.ae_norm_tangentialFDeriv_apply_le hE hEm v
  have hint {φ : V → ℝ} (hφ : LipschitzWith K φ) :=
    hφ.lipschitzOnWith.integrableOn_tangentialFDeriv_apply hE hEm hv
  -- Split the integrals over the patches.
  have hsum {φ : V → ℝ} (hφ : IntegrableOn φ E μHE[k]) :
      HasSum (fun n ↦ ∫ x in f n '' B n, φ x ∂μHE[k]) (∫ x in E, φ x ∂μHE[k]) := by
    rw [← setIntegral_congr_set hcover]
    exact hasSum_integral_iUnion hTm hdisj (hφ.mono_set (iUnion_subset hsub))
  simp_rw [fun i ↦ (hsum (hint (hg i))).tsum_eq.symm, (hsum (hint hg₀)).tsum_eq.symm]
  refine tendsto_tsum_of_dominated_convergence (hsum (hv.norm.const_mul (K : ℝ))).summable
    (fun n ↦ tendsto_integral_tangentialFDeriv_apply_patch hE hEm (hBm n) (hbi n).1 (hbi n).2
      (hsub n) hg hg₀ hlim hv) (.of_forall fun i n ↦ ?_)
  exact norm_integral_le_of_norm_le (IntegrableOn.mono_set (hv.norm.const_mul _) (hsub n))
    (ae_restrict_of_ae_restrict_of_subset (hsub n) (hbound (hg i)))

/-- **Weak-* convergence of tangential derivatives with converging weights.** In the situation of
`LipschitzWith.tendsto_integral_tangentialFDeriv_apply`, for a bounded continuous function `c` of
the value, `∫_E c(gᵢ x) D^E gᵢ(x) (v x) → ∫_E c(g₀ x) D^E g₀(x) (v x)`. -/
theorem _root_.LipschitzWith.tendsto_integral_mul_tangentialFDeriv_apply {ι : Type*} {l : Filter ι}
    {K : ℝ≥0} {g : ι → V → ℝ} {g₀ : V → ℝ}
    (hg : ∀ i, LipschitzWith K (g i)) (hlim : ∀ x, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x)))
    (hE : CountablyRectifiable k E) (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] {v : V → V} (hv : IntegrableOn v E μHE[k])
    {c : ℝ → ℝ} (hc : Continuous c) {M : ℝ} (hM : ∀ s, ‖c s‖ ≤ M) :
    Tendsto (fun i ↦ ∫ x in E, c (g i x) * tangentialFDeriv k E (g i) x (v x) ∂μHE[k]) l
      (𝓝 (∫ x in E, c (g₀ x) * tangentialFDeriv k E g₀ x (v x) ∂μHE[k])) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg₀ : LipschitzWith K g₀ :=
    (isClosed_setOfPred_lipschitzWith K).mem_of_tendsto (tendsto_pi_nhds.2 hlim) (.of_forall hg)
  have hbound (i : ι) := (hg i).lipschitzOnWith.ae_norm_tangentialFDeriv_apply_le hE hEm v
  have hint (i : ι) := (hg i).lipschitzOnWith.integrableOn_tangentialFDeriv_apply hE hEm hv
  have hcm {φ : V → ℝ} (hφ : Continuous φ) :
      AEStronglyMeasurable (fun x ↦ c (φ x)) (μHE[k].restrict E) :=
    (hc.comp hφ).aestronglyMeasurable
  -- Replace the weight `c ∘ gᵢ` by its limit; the error tends to zero.
  have h1 := LipschitzWith.tendsto_integral_tangentialFDeriv_apply hg hlim hE hEm
    (v := fun x ↦ c (g₀ x) • v x) (hv.bdd_smul M (hcm hg₀.continuous) (.of_forall fun _ ↦ hM _))
  -- Dominated convergence needs a countably generated filter.
  obtain ⟨l', _, hl, hlim'⟩ := (LipschitzWith.uniformEquicontinuous g K
    hg).equicontinuous.exists_isCountablyGenerated_forall_tendsto hg₀.continuous hlim
  have h2 : Tendsto (fun i ↦ ∫ x in E, (c (g i x) - c (g₀ x)) *
      tangentialFDeriv k E (g i) x (v x) ∂μHE[k]) l (𝓝 0) := by
    refine Tendsto.mono_left ?_ hl
    refine squeeze_zero_norm (a := fun i ↦ ∫ x in E, ‖c (g i x) - c (g₀ x)‖ * (K * ‖v x‖) ∂μHE[k])
      (fun i ↦ norm_integral_le_of_norm_le ?_ ?_) ?_
    · refine (hv.norm.const_mul _).bdd_mul (c := M + M)
        ((hcm (hg i).continuous).sub (hcm hg₀.continuous)).norm (.of_forall fun x ↦ ?_)
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    · filter_upwards [hbound i] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    · rw [← integral_zero V ℝ (μ := μHE[k].restrict E)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (M + M) * (K * ‖v x‖))
        (.of_forall fun i ↦ ((hcm (hg i).continuous).sub (hcm hg₀.continuous)).norm.mul
          (hv.norm.const_mul _).aestronglyMeasurable) (.of_forall fun i ↦ .of_forall fun x ↦ ?_)
        ((hv.norm.const_mul _).const_mul _) (.of_forall fun x ↦ ?_)
      · rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ K * ‖v x‖)]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
      · have h := (((hc.tendsto _).comp (hlim' x)).sub_const (c (g₀ x))).norm.mul_const (K * ‖v x‖)
        simpa using h
  refine ((h1.add h2).congr fun i ↦ ?_).trans_eq ?_
  · rw [← integral_add]
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [map_smul, smul_eq_mul]
      ring
    · simpa using (hint i).bdd_mul (c := M) (hcm hg₀.continuous) (.of_forall fun _ ↦ hM _)
    · exact (hint i).bdd_mul (c := M + M) ((hcm (hg i).continuous).sub (hcm hg₀.continuous))
        (.of_forall fun _ ↦ (norm_sub_le _ _).trans (add_le_add (hM _) (hM _)))
  · simp

end TauCeti
