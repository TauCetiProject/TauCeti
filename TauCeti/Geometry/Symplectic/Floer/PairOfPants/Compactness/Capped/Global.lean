/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compactness of the capped comparison family on the whole plane chart

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`.
Gromov–Floer compactness for this family in a closed manifold `M` is known on one compact window
of the plane chart `ℂ ≅ ℝ × ℝ` at a time
(`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison` in
the namespace `TauCeti.SmoothTwoForm.Compatible`), and separately near the pole `∞`, in the chart
`y ↦ y⁻¹`
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), each with its own subsequence and its own
bubbling set. This file combines them into one statement on the whole plane chart: a sequence of
solutions for parameters in a compact window `C ⊆ [0, ∞)`, of symplectic area at most `A`, has a
subsequence whose parameters converge in `C` and which converges on all of `ℝ × ℝ` off a finite set
`Z` of bubbling points, with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` for a threshold `δ > 0` that depends
only on the data. The poles `0` and `1` are ordinary points of the plane chart.

The plane is the union of two windows.

* **A disc.** On the open disc `|z| < r + 1`, inside a compact window of the plane, the compactness
  theorem of the family on compact windows applies.
* **A neighbourhood of `∞`.** Over the compact window `C` the neck lengths are bounded, so beyond
  some radius the datum `K_R` vanishes and `J_R` is the base structure `J₀`
  (`TauCeti.Floer.cappedPerturbation_eq_zero_of_lt_norm`,
  `TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex_eq_base_of_notMem_truncation`). On the
  exterior `|z| > r` of a larger disc, the solutions are read through the inversion
  `ι = TauCeti.Complex.realChart (·⁻¹)`, which carries the exterior onto the punctured disc
  `0 < |y| < r⁻¹` of the chart at `∞`, and the compactness theorem in that chart applies. Its
  threshold does not depend on the radius: the energy of a holomorphic map is conformally
  invariant. The conclusions are carried back along `ι`: the area density of `u ∘ ι` at `y` is
  the Jacobian determinant of `ι` at `y` times the area density of `u` at `ι y`
  (`TauCeti.SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine`), so the area of `u ∘ ι` over a
  region is the area of `u` over its image (`TauCeti.integral_image_realChart_inv`), and densities
  bounded near `ι y` stay bounded near `y`, the Jacobian of `ι` being bounded on the exterior.

The diagonal argument over the two windows
(`TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`) runs
for the Floer energy densities, whose integrals over the plane are at most
`A + 2 (B₀ + B₁ + B_∞)` by the energy identity of the family
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm`).

The pole `∞` itself is not a point of the plane chart. Near it the compactness theorem in the chart
at `∞` applies to the expressions `y ↦ uₖ(y⁻¹)` once these are `C³` at `y = 0`, which is the
removal of the singularity of `uₖ` at `∞`, not proved here for manifold targets. The bubbles at the
points of `Z` and the regularity of the limit are not treated here either.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ`, in the namespace
  `TauCeti.SmoothTwoForm.Compatible`: compactness off finitely many bubbling points on the whole
  plane chart of the three-pole sphere for the capped comparison family in a closed manifold.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 2.2
  (the energy depends only on the conformal structure of the domain) and Section 4.6 (bubbling
  off finitely many points on a noncompact domain).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Bundle Floer
open TauCeti.Complex (realChart)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- Over a compact window of parameters, the data of the comparison family are standard outside
a disc: the perturbation vanishes and the structure is the base structure `J₀`. -/
private theorem exists_pos_forall_cappedComparison_eq_of_lt_norm (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    {C : Set ℝ} (hC : IsCompact C) :
    ∃ T > 0, ∀ R ∈ C, ∀ w : ℂ, T < ‖w‖ →
      (∀ x, cappedComparisonPerturbation H R w x = 0) ∧
        h₀.cappedComparisonAlmostComplex J hJ R w = J₀ := by
  obtain ⟨L₀, hL₀⟩ := hC.exists_bound_of_continuousOn
    (contDiff_comparisonNeckLength (n := 0)).continuous.continuousOn
  refine ⟨2 * Real.exp (2 * Real.pi * (L₀ + 3)), by positivity, fun R hR w hw ↦ ?_⟩
  have hL : comparisonNeckLength R ≤ L₀ := (le_abs_self _).trans (by simpa using hL₀ R hR)
  rw [cappedComparisonPerturbation_def, h₀.cappedComparisonAlmostComplex_def J hJ R]
  exact ⟨cappedPerturbation_eq_zero_of_lt_norm hL hw,
    h₀.cappedAlmostComplex_eq_base_of_notMem_truncation J hJ _
      (notMem_truncation_of_lt_norm (by linarith) hw)⟩

omit [I.Boundaryless] in
/-- Over a compact window of parameters and a compact part of the plane chart, the pushforwards
through `e` of the Hamiltonian vector fields of the two components of the comparison family are
bounded. -/
private theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le
    (hω : σ.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) {C : Set ℝ}
    {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hD : IsCompact D) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ L, ∀ R ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L := by
  have hL (w : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact
    (hC.prod hD) he (f := fun (p : ℝ × (ℝ × ℝ)) y ↦
      cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y w)
    fun p _ x ↦ (((contMDiff_cappedComparisonPerturbation (n := 1) hH
      fun q ↦ (hHs q).of_le (by norm_num)).comp
      (((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
        ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))).clm_apply
      contMDiff_const).contMDiffAt
  obtain ⟨Ls, hLs⟩ := hL 1
  obtain ⟨Lt, hLt⟩ := hL Complex.I
  exact ⟨max Ls Lt, fun R hR z hz x ↦ ⟨(hLs (R, z) ⟨hR, hz⟩ x).trans (le_max_left _ _),
    (hLt (R, z) ⟨hR, hz⟩ x).trans (le_max_right _ _)⟩⟩

/-- The exterior `|z| > r` and the punctured disc `0 < |y| < r⁻¹` are open, the complex coordinate
does not vanish on either, and the inversion `ι = realChart (·⁻¹)` exchanges them. -/
private theorem realChart_inv_mapsTo_compl_closedBall {r : ℝ} (hr : 0 < r) :
    IsOpen (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ) ∧
    IsOpen (equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0})) ∧
    (∀ y ∈ equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}), equivRealProdCLM.symm y ≠ 0) ∧
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ, equivRealProdCLM.symm z ≠ 0) ∧
    MapsTo (realChart (·⁻¹)) (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ)
      (equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0})) ∧
    MapsTo (realChart (·⁻¹)) (equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}))
      (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ) := by
  have hU {z : ℝ × ℝ} (hz : z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ) :
      r < ‖equivRealProdCLM.symm z‖ := by
    simpa using hz
  have hΩ {y : ℝ × ℝ} (hy : y ∈ equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0})) :
      ‖equivRealProdCLM.symm y‖ < r⁻¹ ∧ equivRealProdCLM.symm y ≠ 0 := by
    simpa using hy
  refine ⟨isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous,
    (isOpen_ball.sdiff isClosed_singleton).preimage equivRealProdCLM.symm.continuous,
    fun y hy ↦ (hΩ hy).2, fun z hz ↦ norm_pos_iff.1 (hr.trans (hU hz)), fun z hz ↦ ?_,
    fun y hy ↦ ?_⟩
  · simp only [mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
    rw [TauCeti.Complex.norm_equivRealProdCLM_symm_realChart_inv,
      TauCeti.Complex.equivRealProdCLM_symm_realChart]
    exact ⟨inv_strictAnti₀ hr (hU hz), inv_ne_zero (norm_pos_iff.1 (hr.trans (hU hz)))⟩
  · simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le]
    rw [TauCeti.Complex.norm_equivRealProdCLM_symm_realChart_inv]
    exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 (hΩ hy).2) (hΩ hy).1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **Bubbling data in the chart at `∞`, read in the plane chart.** Let `r > 0`, let
`ι = realChart (·⁻¹)` be the inversion, which exchanges the exterior `U = {|z| > r}` and the
punctured disc `Ω = {0 < |y| < r⁻¹}`, and let `uₖ` be `C¹` maps of the plane chart, with
expressions `uₖ ∘ ι` in the chart at `∞`. Let `gₖ ≥ 0` be integrable densities which on `U` are
the symplectic area densities of the `uₖ`. Suppose that along the sequence the area of the
`uₖ ∘ ι` concentrates, at least `δ`, at each point of a finite set `Z ⊆ Ω`, that their area
densities are bounded on every compact subset of `Ω \ Z`, and that the `uₖ ∘ ι`, read through `e`,
converge locally uniformly on `Ω \ Z` to `f`. Then the `gₖ` concentrate, at least `δ` within `U`,
at each point of `ι '' Z`, they are eventually bounded near every point of `U \ ι '' Z`, and the
`uₖ`, read through `e`, converge locally uniformly on `U \ ι '' Z` to `f ∘ ι`. -/
private theorem bubbling_compl_closedBall_of_comp_realChart_inv {r δ : ℝ} (hr : 0 < r)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) {g : ℕ → ℝ × ℝ → ℝ}
    (hg0 : ∀ k z, 0 ≤ g k z) (hint : ∀ k, Integrable (g k))
    (hg : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ, g k z =
      SmoothBundleForm.eval₂ σ (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag))
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}))
    (hconc : ∀ y ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤
      ∫ w in ball y ε ∩ equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}),
        SmoothBundleForm.eval₂ σ ((u k ∘ realChart (·⁻¹)) w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ realChart (·⁻¹)) w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ realChart (·⁻¹)) w stdComplexLineImag))
    (hbd : ∀ L, IsCompact L → L ⊆ equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}) \ ↑Z →
      ∃ A, ∀ k, ∀ y ∈ L, SmoothBundleForm.eval₂ σ ((u k ∘ realChart (·⁻¹)) y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ realChart (·⁻¹)) y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ realChart (·⁻¹)) y stdComplexLineImag) ≤ A)
    {f : ℝ × ℝ → F} (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ (u k ∘ realChart (·⁻¹))) f
      atTop (equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}) \ ↑Z)) :
    (∀ z ∈ realChart (·⁻¹) '' ↑Z, ∀ ε > 0, ∀ᶠ k in atTop,
      δ ≤ ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ, g k y) ∧
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ \ realChart (·⁻¹) '' ↑Z,
      ∃ N ∈ 𝓝 z, ∃ A, ∀ᶠ k in atTop, ∀ x ∈ N, g k x ≤ A) ∧
    TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (f ∘ realChart (·⁻¹)) atTop
      (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ \ realChart (·⁻¹) '' ↑Z) := by
  set ι : ℝ × ℝ → ℝ × ℝ := realChart (·⁻¹)
  set U : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ
  set Ω : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0})
  obtain ⟨hU, hΩ, hΩ0, hU0, hιU, hιΩ⟩ := realChart_inv_mapsTo_compl_closedBall hr
  have hιι : ι ∘ ι = id := TauCeti.Complex.realChart_inv_involutive.comp_self
  have hι {z : ℝ × ℝ} (hz : equivRealProdCLM.symm z ≠ 0) : ContDiffAt ℝ 1 ι z :=
    TauCeti.Complex.contDiffAt_realChart_inv hz
  have hmaps : MapsTo ι (U \ ι '' ↑Z) (Ω \ ↑Z) := fun z hz ↦
    ⟨hιU hz.1, fun h ↦ hz.2 ⟨ι z, h, congrFun hιι z⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- The area of `u ∘ ι` over a small disc about `y` is the area of `u` over its image, which
    -- lies in the disc of radius `ε` about `ι y`.
    rintro _ ⟨y, hy, rfl⟩ ε hε
    obtain ⟨ε', hε', hε'ι⟩ := Metric.mem_nhds_iff.1
      ((hι (hΩ0 _ (hZ hy))).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε))
    have hs : MeasurableSet (ball y ε' ∩ Ω) := measurableSet_ball.inter hΩ.measurableSet
    filter_upwards [hconc y hy ε' hε'] with k hk
    refine hk.trans ?_
    rw [← setIntegral_congr_fun hs fun w hw ↦ by
      rw [eval₂_mfderiv_comp_stdComplexLine σ ((hι (hΩ0 _ hw.2)).differentiableAt one_ne_zero)
        ((hu k).mdifferentiableAt one_ne_zero), ← hg k _ (hιΩ hw.2), ← smul_eq_mul],
      ← integral_image_realChart_inv hs fun w hw ↦ hΩ0 _ hw.2]
    exact setIntegral_mono_set (hint k).integrableOn (ae_of_all _ fun z ↦ hg0 k z)
      (Eventually.of_forall (image_subset_iff.2 fun w hw ↦ ⟨hε'ι hw.1, hιΩ hw.2⟩))
  · -- Near `z`, the area density of `u = (u ∘ ι) ∘ ι` is that of `u ∘ ι` at `ι z` times the
    -- Jacobian of `ι`, which is at most `r⁻⁴` on the exterior.
    intro z hz
    obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.1 (hΩ.sdiff Z.finite_toSet.isClosed) _ (hmaps hz)
    obtain ⟨A, hA⟩ := hbd (closedBall (ι z) (ε / 2)) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hε)).trans hεZ)
    refine ⟨U ∩ ι ⁻¹' ball (ι z) (ε / 2), inter_mem (hU.mem_nhds hz.1)
      ((hι (hU0 _ hz.1)).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))),
      r⁻¹ ^ 4 * max A 0, .of_forall fun k x hx ↦ ?_⟩
    have hxr : r < ‖equivRealProdCLM.symm x‖ := by simpa [U] using hx.1
    have hdet : 0 ≤ (fderiv ℝ ι x).det ∧ (fderiv ℝ ι x).det ≤ r⁻¹ ^ 4 := by
      rw [TauCeti.Complex.det_fderiv_realChart_inv (hU0 _ hx.1),
        TauCeti.Complex.norm_equivRealProdCLM_symm_realChart_inv]
      exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (inv_strictAnti₀ hr hxr).le 4⟩
    have hux : u k = (u k ∘ ι) ∘ ι := by rw [comp_assoc, hιι, comp_id]
    rw [hg k x hx.1, hux, eval₂_mfderiv_comp_stdComplexLine σ
      ((hι (hU0 _ hx.1)).differentiableAt one_ne_zero)
      (((hu k).mdifferentiableAt one_ne_zero).comp _
        ((hι (hΩ0 _ (hιU hx.1))).differentiableAt one_ne_zero).mdifferentiableAt)]
    exact (mul_le_mul_of_nonneg_left ((hA k _ (ball_subset_closedBall hx.2)).trans
      (le_max_left _ _)) hdet.1).trans (mul_le_mul_of_nonneg_right hdet.2 (le_max_right _ _))
  · -- Since `ι` is an involution, `e ∘ u = (e ∘ (u ∘ ι)) ∘ ι`.
    have h := hconv.comp ι hmaps fun z hz ↦ (hι (hU0 _ hz.1)).continuousAt.continuousWithinAt
    simp only [comp_assoc, hιι, comp_id] at h
    exact h

omit [I.Boundaryless] [CompactSpace M] in
/-- If the structures of the comparison family over a nonempty window of parameters are uniformly
tame with respect to `e`, so is the base structure `J₀`, which they equal outside a disc. -/
private theorem uniformly_tame_base_of_cappedComparison (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    {C : Set ℝ} (hC : IsCompact C) {R₁ : ℝ} (hR₁ : R₁ ∈ C) {c : ℝ}
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) (x : M)
    (v : TangentSpace I x) :
    c * ‖mvfderiv I e x v‖ ^ 2 ≤
      h₀.isNondegenerate.symplecticFormAt x v (J₀.almostComplexStructureAt x v) := by
  obtain ⟨T, hT, hstd⟩ := exists_pos_forall_cappedComparison_eq_of_lt_norm (H := fun _ _ _ ↦ 0)
    h₀ J hJ hC
  have hw : T < ‖((T + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h := hJc R₁ hR₁ ((T + 1 : ℝ) : ℂ) x v
  rw [(hstd R₁ hR₁ _ hw).2] at h
  simpa only [IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using h

/-- **The disc window.** On the open disc `|z| < r + 1` of the plane chart, every sequence of
solutions of the comparison family has a subsequence converging off a set of bubbling points, at
each of which at least `δ` of energy concentrates, with locally bounded energy densities off it. -/
private theorem exists_pos_forall_subseq_ball_cappedComparison (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) (r : ℝ) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (r + 1), σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (r + 1) \ Z,
          ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) w ≤ A') ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (r + 1) \ Z) := by
  have hD : IsCompact (equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) (r + 1)) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  obtain ⟨L, hL⟩ := exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le
    h₀.isNondegenerate hH hHs hC hD he
  obtain ⟨δ, hδ, hdisc⟩ :=
    exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison h₀
      J hJ hJp hJs hH hHs hB (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hC hC₀ hD hc
      (fun R hR z _ x v ↦ hJc R hR _ x v) (fun R hR z hz x ↦ (hL R hR z hz x).1)
      fun R hR z hz x ↦ (hL R hR z hz x).2
  refine ⟨δ, hδ, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  have hU : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (r + 1)) :=
    isOpen_ball.preimage equivRealProdCLM.symm.continuous
  obtain ⟨φ, hφ, -, -, -, Z, -, -, hconc, hbd, v, -, hconv, -⟩ :=
    hdisc hU (preimage_mono ball_subset_closedBall) hRC hu hfl hint hcurv harea
  -- Bounds on compact sets off the bubbling points are local bounds.
  exact ⟨φ, hφ, Z, hconc, forall_exists_mem_nhds_eventually_forall_le_of_isCompact
    (hU.sdiff Z.finite_toSet.isClosed) fun K hK hKZ ↦ (hbd K hK hKZ).imp fun _ hA ↦ .of_forall hA,
    _, hconv⟩

open IsNondegenerate in
/-- **The window at `∞`.** There is a radius `r` such that on the exterior `|z| > r` of the
plane chart, every sequence of solutions of the comparison family has a subsequence converging off
a set of bubbling points, at each of which at least `δ` of energy concentrates, with locally
bounded energy densities off it. The solutions are read in the chart at `∞`. -/
private theorem exists_pos_forall_subseq_compl_closedBall_cappedComparison (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) :
    ∃ r, ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ \ Z,
          ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) w ≤ A') ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v atTop
          (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ \ Z) := by
  -- An empty window of parameters carries no sequence.
  rcases C.eq_empty_or_nonempty with rfl | ⟨R₁, hR₁⟩
  · exact ⟨1, 1, one_pos, fun R _ _ hRC ↦ absurd (hRC 0) (notMem_empty _)⟩
  -- The threshold in the chart at `∞`, on discs of radius at most `ρ`.
  obtain ⟨ρ, hρ, δ, hδ, hinf⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv
      h₀.isNondegenerate h₀ hJ hH hHs hB (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hc
      (uniformly_tame_base_of_cappedComparison h₀ J hJ hC hR₁ hJc) hC hC₀
  -- Beyond the radius `T` the perturbation vanishes; the exterior `|z| > r` lies beyond both.
  obtain ⟨T, -, hstd⟩ := exists_pos_forall_cappedComparison_eq_of_lt_norm (H := H) h₀ J hJ hC
  set r : ℝ := max ρ⁻¹ T
  have hr : 0 < r := lt_max_of_lt_left (inv_pos.2 hρ)
  obtain ⟨-, hΩ, hΩ0, -, -, -⟩ := realChart_inv_mapsTo_compl_closedBall hr
  have hΩρ : equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0}) ⊆
      equivRealProdCLM.symm ⁻¹' ball 0 ρ := fun y hy ↦ by
    have hy' : ‖equivRealProdCLM.symm y‖ < r⁻¹ ∧ equivRealProdCLM.symm y ≠ 0 := by simpa using hy
    rw [mem_preimage, mem_ball_zero_iff]
    exact hy'.1.trans_le (inv_le_of_inv_le₀ hρ (le_max_left _ _))
  -- On the exterior the perturbation vanishes, so the Floer energy density is the area density.
  have hdens {R' : ℝ} (hR' : R' ∈ C) (u' : ℝ × ℝ → M) {z : ℝ × ℝ}
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ) :
      σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R' (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R' (equivRealProdCLM.symm z) x Complex.I) u' z =
        SmoothBundleForm.eval₂ σ (u' z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u' z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u' z stdComplexLineImag) := by
    have hz' : r < ‖equivRealProdCLM.symm z‖ := by simpa using hz
    have h0 := (hstd R' hR' _ ((le_max_right _ _).trans_lt hz')).1
    rw [σ.floerEnergyDensity_congr_perturbation u' (Ks' := fun _ _ ↦ 0) (Kt' := fun _ _ ↦ 0)
      (funext fun x ↦ by simp [h0 x]) (funext fun x ↦ by simp [h0 x]), floerEnergyDensity_zero]
  refine ⟨r, δ, hδ, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  -- Read the solutions through the inversion `ι`, then carry the conclusions back.
  obtain ⟨φ, hφ, Z, hZ, -, hconc, hbd, v, -, hconv, -⟩ :=
    hinf hΩ hΩρ hRC (fun k ↦ (hu k).of_le (by norm_num)) hfl hint hcurv harea
      (w := fun k ↦ u k ∘ realChart (·⁻¹))
      (fun k ↦ (hu k).comp_contMDiffOn fun y hy ↦
        (TauCeti.Complex.contDiffAt_realChart_inv (hΩ0 y hy)).contMDiffAt.contMDiffWithinAt)
      fun k y _ _ ↦ rfl
  obtain ⟨hconc', hbd', hconv'⟩ := bubbling_compl_closedBall_of_comp_realChart_inv hr
    (u := fun k ↦ u (φ k)) (fun k ↦ (hu _).of_le (by norm_num))
    (g := fun k ↦ σ.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R (φ k)) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R (φ k)) (equivRealProdCLM.symm z) x Complex.I)
      (u (φ k)))
    (fun k z ↦ floerEnergyDensity_nonneg h₀.isNondegenerate
      (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl _ z))
    (fun k ↦ hint _) (fun k z hz ↦ hdens (hRC _) _ hz) hZ hconc hbd hconv
  exact ⟨φ, hφ, _, hconc', hbd', _, hconv'⟩

/-- **Solutions of the capped comparison family in a closed manifold converge off finitely many
bubbling points on the whole plane chart.** Let `σ` be a two-form on a closed manifold `M`
compatible with a smooth almost complex structure `J₀`, let the end structures `J q t` be tamed by
`σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped
comparison family. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding, fix a compact window `C ⊆ [0, ∞)` of parameters, and let the structures `J_R`,
`R ∈ C`, be uniformly tame with respect to `e`, `c ‖d e v‖² ≤ σ(v, J_R v)` with `c > 0`. There is
a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps of the plane chart
`ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable energy
density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then there are a subsequence `φ`,
a limit `R₀ ∈ C` of the parameters `R_{φ n}`, a finite set `Z` with
`#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v`, continuous off `Z`, such that along `φ` every disc
about a point of `Z` eventually carries Floer energy at least `δ`, the energy densities are
eventually bounded near every point off `Z`, and the solutions converge to `v` off `Z`, locally
uniformly after applying `e` and pointwise in `M`. The poles `0` and `1` are treated like any other
point; the pole `∞` is not a point of the plane chart. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ y ∉ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) w ≤ A') ∧
        ContinuousOn v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        ∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  -- The thresholds of the two windows: the exterior `|z| > r` and the disc `|z| < r + 1`.
  obtain ⟨r, δ₂, hδ₂, hext⟩ := exists_pos_forall_subseq_compl_closedBall_cappedComparison h₀
    J hJ hH (fun q ↦ (hHs q).of_le (by norm_num)) hB he he_inj hC hC₀ hc hJc
  obtain ⟨δ₁, hδ₁, hdisc⟩ := exists_pos_forall_subseq_ball_cappedComparison h₀ J hJ hJp hJs hH
    hHs hB he he_inj hC hC₀ hc hJc r
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  have hcover : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (r + 1) ∪
      equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) r)ᶜ = univ := eq_univ_of_forall fun z ↦ by
    simp only [mem_union, mem_preimage, mem_ball_zero_iff, mem_compl_iff,
      mem_closedBall_zero_iff, not_le]
    exact (le_or_gt _ r).imp (fun h ↦ by linarith) id
  -- The Floer energy over the plane is at most `A + 2 (B₀ + B₁ + B_∞)`.
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num))
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl k)
    (hint k) (hcurv k) (harea k) univ
  -- First make the parameters converge, then run the diagonal argument over the two windows.
  obtain ⟨R₀, hR₀, ψ, hψ, hRψ⟩ := hC.tendsto_subseq hRC
  obtain ⟨φ, hφ, Z, v, -, hcard, hconc, hbd, hvc, hlim, hpt⟩ :=
    exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le
      (Bool.forall_bool.2 ⟨isClosed_closedBall.isOpen_compl.preimage
        equivRealProdCLM.symm.continuous, isOpen_ball.preimage equivRealProdCLM.symm.continuous⟩)
      (union_eq_iUnion ▸ hcover)
      (u := fun k ↦ u (ψ k)) he.continuous he_inj (fun k ↦ (hu _).continuous.continuousOn)
      (g := fun k ↦ σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (ψ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (ψ k)) (equivRealProdCLM.symm z) x
          Complex.I) (u (ψ k))) (lt_min hδ₁ hδ₂)
      (fun k z _ ↦ floerEnergyDensity_nonneg hω
        (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl _ z))
      (fun k ↦ (hint _).integrableOn) (fun k ↦ hE _) fun b ψ' _ ↦ by
        cases b
        · obtain ⟨φ, hφ, Z, hconc, hbd, v, hconv⟩ := hext (R := fun k ↦ R (ψ (ψ' k)))
            (u := fun k ↦ u (ψ (ψ' k))) (fun k ↦ hRC _) (fun k ↦ hu _) (fun k ↦ hfl _)
            (fun k ↦ hint _) (fun k ↦ hcurv _) fun k ↦ harea _
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_right _ _).trans hn, hbd, v, hconv⟩
        · obtain ⟨φ, hφ, Z, hconc, hbd, v, hconv⟩ := hdisc (R := fun k ↦ R (ψ (ψ' k)))
            (u := fun k ↦ u (ψ (ψ' k))) (fun k ↦ hRC _) (fun k ↦ hu _) (fun k ↦ hfl _)
            (fun k ↦ hint _) (fun k ↦ hcurv _) fun k ↦ harea _
          exact ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
            (min_le_left _ _).trans hn, hbd, v, hconv⟩
  rw [← compl_eq_univ_sdiff] at hbd hvc hlim hpt
  simp only [inter_univ] at hconc
  exact ⟨fun n ↦ ψ (φ n), hψ.comp hφ, R₀, hR₀, hRψ.comp hφ.tendsto_atTop, Z, v, hcard, hconc,
    hbd, hvc, hlim, hpt⟩

end TauCeti.SmoothTwoForm.Compatible
