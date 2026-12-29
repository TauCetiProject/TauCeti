/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport.Tendsto
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Bubble
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Pole
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.MetricSpace.SeparatedBalls
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Gromov compactness for the Floer spheres of the comparison family

The comparison between the pair-of-pants product and the quantum product counts the Floer spheres
`u` of a one-parameter family of data on the sphere with three poles `0`, `1` and `∞`
(`TauCeti.SmoothTwoForm.Compatible.IsComparisonSphere`). In a closed manifold `M` with a closed
compatible two-form `ω`, this file proves Gromov compactness for them on the whole sphere, for
parameters `R` in a compact set
(`TauCeti.SmoothTwoForm.Compatible.exists_subseq_tendsto_isComparisonSphere_off_finset`): if the
areas of the `u n` converge to `A`, a subsequence converges to a comparison sphere `v` off a finite
set `Z` of points of the sphere, every point of `Z` carries a pseudoholomorphic sphere of positive
area, and the areas of `v` and of these spheres add up to at most `A`.

The compactness theorems in the plane chart and in the chart `y ↦ y⁻¹` at the pole `∞` each bound
the *energy* of the limit and of the bubbles, by `A` plus a constant which depends on the
Hamiltonians. The area inequality has no such error term. It follows from three facts.

* The energy is lower semicontinuous, with the masses of the bubbles, over the discs of the plane.
* The area of a bubble at `∞` remains, in the limit, in the energies outside every large disc.
* The energy is the area minus the integrated curvature of the data, which involves no derivative of
  the maps, so it converges although energy concentrates at the points of `Z`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_integral_hamiltonianCurvature_of_isCompact`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6, 5.3 and 8.1.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Complex Filter Function HomotopyGroup MeasureTheory
  Metric OnePoint Set Topology
open scoped Manifold TauCeti.ComplexManifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {h₀ : ω.Compatible J₀}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
  {H : Puncture → ℝ → M → ℝ} {C : Set ℝ} {R : ℕ → ℝ} {R₀ : ℝ} {u : ℕ → OnePoint ℂ → M}
  {v : OnePoint ℂ → M}

/-- The energy density of a map of the plane for the member `R` of the comparison family. -/
private noncomputable abbrev density (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ) (R : ℝ)
    (f : ℝ × ℝ → M) : ℝ × ℝ → ℝ :=
  ω.floerEnergyDensity
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) f

/-- The area density of a map of the plane. -/
private noncomputable abbrev areaDensity (ω : SmoothTwoForm I M) (f : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ :=
  SmoothBundleForm.eval₂ ω (f z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z stdComplexLineImag)

/-- The restriction of a map of the sphere to the plane, in real coordinates. -/
private noncomputable abbrev plane (f : OnePoint ℂ → M) (z : ℝ × ℝ) : M :=
  f (equivRealProdCLM.symm z : ℂ)

omit [I.Boundaryless] in
/-- The integrated curvature converges when the parameters and the maps do, off a null set. -/
private theorem tendsto_integral_hamiltonianCurvature_cappedComparison
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hC : IsCompact C) (hRC : ∀ n, R n ∈ C) (hR : Tendsto R atTop (𝓝 R₀))
    {f : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → M} (hf : ∀ n, Continuous (f n))
    (hlim : ∀ᵐ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x Complex.I) z
        (f n z)) atTop
      (𝓝 (∫ z, ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) z
        (g z))) := by
  obtain ⟨T, -, hT⟩ := h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm J hJ (H := H) hC
  have hsm (w : ℂ) : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (ℝ × (ℝ × ℝ)) × M ↦
        cappedComparisonPerturbation H q.1.1 (equivRealProdCLM.symm q.1.2) q.2 w) := by
    have h := contMDiff_cappedComparisonPerturbation_apply (n := 1) hH hHs w
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hsupp (w : ℂ) (p : ℝ) (hp : p ∈ C) (z : ℝ × ℝ)
      (hz : z ∉ equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) T) :
      (fun x ↦ cappedComparisonPerturbation H p (equivRealProdCLM.symm z) x w) = 0 :=
    funext fun x ↦ by simp [(hT p hp _ (by simpa using hz)).1 x]
  exact h₀.isNondegenerate.tendsto_integral_hamiltonianCurvature_of_isCompact
    (Ks := fun p z x ↦ cappedComparisonPerturbation H p (equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ cappedComparisonPerturbation H p (equivRealProdCLM.symm z) x Complex.I)
    (hsm 1) (hsm Complex.I) hC
    (equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall _ _)) (hsupp 1) (hsupp Complex.I) hRC hR hf hlim

/-- Lower semicontinuity of the energy over the disc of radius `T`, with the masses of the
bubbles. -/
private theorem eventually_lt_setIntegral_density [T2Space M]
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hC : IsCompact C) (hRC : ∀ n, R n ∈ C) (hR : Tendsto R atTop (𝓝 R₀))
    (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n))
    {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {g : ℝ × ℝ → M}
    (hlim : ∀ y ∉ Z, Tendsto (fun n ↦ plane (u n) y) atTop (𝓝 (g y)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, density ω H (R n)
      (plane (u n)) y) atTop (𝓝 (m z + ∫ y in ball z ε, density ω H R₀ g y)))
    {T : ℝ} (hZT : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T) {b : ℝ}
    (hb : b < (∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T, density ω H R₀ g y) +
      ∑ z ∈ Z, m z) :
    ∀ᶠ n in atTop, b < ∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T,
      density ω H (R n) (plane (u n)) y := by
  obtain ⟨k, e, he, he_emb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hω := h₀.isNondegenerate
  have hHs' (q : Puncture) := (hHs q).of_le (m := 3) (by simp)
  exact hω.eventually_lt_setIntegral_floerEnergyDensity
    (Ks := fun p z x ↦ cappedComparisonPerturbation H p (equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ cappedComparisonPerturbation H p (equivRealProdCLM.symm z) x Complex.I)
    (J := fun p z ↦ (h₀.cappedComparisonAlmostComplex J hJ p
      (equivRealProdCLM.symm z)).almostComplexStructureAt)
    isOpen_univ hC (equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall (0 : ℂ) T)) (subset_univ _)
    (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp fun q ↦
      (hJs q).of_le (by simp))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs' 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs' Complex.I)
    (fun _ _ _ _ ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _)
    (he.of_le (by simp)) he_emb.injective (isOpen_ball.preimage equivRealProdCLM.symm.continuous)
    (preimage_mono ball_subset_closedBall) hRC hR (fun n ↦ (hu n).contMDiff_plane.contMDiffOn)
    (fun n y _ ↦ (hu n).isComplexLinearMap y)
    (fun n ↦ ((hu n).integrable_floerEnergyDensity hH fun q ↦
      (hHs q).of_le (by simp)).integrableOn) hZT
    (fun y hy ↦ (he.continuous.tendsto _).comp (hlim y hy.2)) (fun z hz ↦ (hm z hz).frequently) hb

/-- **The area lost in the limit is at least the masses of the bubbles.** If `u n → v` off a finite
set `Z` of the plane, whose points carry masses `m z`, and the energies of the `u n` outside large
discs are asymptotically at least `μ`, then the area of `v` and all the masses together are at most
the limit `A` of the areas. -/
private theorem integral_areaDensity_add_sum_add_le [T2Space M]
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hC : IsCompact C) (hRC : ∀ n, R n ∈ C) (hR : Tendsto R atTop (𝓝 R₀))
    (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n)) (hv : h₀.IsComparisonSphere J hJ H R₀ v)
    {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∉ Z, Tendsto (fun n ↦ plane (u n) y) atTop (𝓝 (plane v y)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, density ω H (R n)
      (plane (u n)) y) atTop (𝓝 (m z + ∫ y in ball z ε, density ω H R₀ (plane v) y)))
    {μ : ℝ} (hμ : ∀ᶠ T : ℝ in atTop, ∀ b < μ, ∀ᶠ n in atTop,
      b < ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ,
        density ω H (R n) (plane (u n)) z)
    {A : ℝ} (hA : Tendsto (fun n ↦ ∫ z, areaDensity ω (plane (u n)) z) atTop (𝓝 A)) :
    (∫ z, areaDensity ω (plane v) z) + ∑ z ∈ Z, m z + μ ≤ A := by
  have hHs₁ (q : Puncture) := (hHs q).of_le (m := 1) (by simp)
  have hcont : Continuous (equivRealProdCLM.symm : ℝ × ℝ → ℂ) := equivRealProdCLM.symm.continuous
  have hEn := hA.sub (tendsto_integral_hamiltonianCurvature_cappedComparison h₀ hJ hH hHs₁ hC hRC
    hR (fun n ↦ (hu n).contMDiff_plane.continuous)
    ((Z.finite_toSet.countable.ae_notMem volume).mono hlim))
  simp only [← (hu _).integral_floerEnergyDensity_eq_integral_eval₂_sub hH hHs₁] at hEn
  have hvE := hv.integral_floerEnergyDensity_eq_integral_eval₂_sub hH hHs₁
  -- The energy of `v` over discs exhausts its energy.
  have hexh : Tendsto (fun T : ℝ ↦ ∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T,
      density ω H R₀ (plane v) y) atTop (𝓝 (∫ y, density ω H R₀ (plane v) y)) := by
    have hU : ⋃ T : ℝ, (equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) T = univ :=
      eq_univ_of_forall fun z ↦ mem_iUnion.2 ⟨‖equivRealProdCLM.symm z‖ + 1, by simp⟩
    simpa only [hU, setIntegral_univ] using tendsto_setIntegral_of_monotone
      (s := fun T : ℝ ↦ (equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) T)
      (fun T : ℝ ↦ (isOpen_ball.preimage hcont).measurableSet)
      (fun _ _ h ↦ preimage_mono (ball_subset_ball h))
      (hv.integrable_floerEnergyDensity hH hHs₁).integrableOn
  suffices h : (∫ y, density ω H R₀ (plane v) y) + ∑ z ∈ Z, m z + μ ≤ A - ∫ z,
      ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) z
        (plane v z) by linarith
  have hZT : ∀ᶠ T : ℝ in atTop, ↑Z ⊆ (equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) T :=
    (Z.eventually_all.2 fun z _ ↦ eventually_gt_atTop ‖equivRealProdCLM.symm z‖).mono
      fun T hT z hz ↦ by simpa using hT z hz
  refine le_of_tendsto ((hexh.add_const _).add_const _) ?_
  filter_upwards [hμ, hZT] with T hμT hT
  -- Over the disc and its exterior, up to `ε` the energies of the `u n` exceed their bounds.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h₁ := eventually_lt_setIntegral_density hJp hJs hH hHs hC hRC hR hu hlim hm hT
    (sub_lt_self _ (half_pos hε))
  refine sub_le_iff_le_add.1 (ge_of_tendsto hEn ?_)
  filter_upwards [h₁, hμT _ (sub_lt_self _ (half_pos hε))] with n h₁ h₂
  have hint := (hu n).integrable_floerEnergyDensity hH hHs₁
  have hdisj : Disjoint ((equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) T)
      (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    (disjoint_compl_right.mono_left ball_subset_closedBall).preimage _
  have h₃ := setIntegral_union hdisj (isClosed_closedBall.isOpen_compl.preimage hcont).measurableSet
    hint.integrableOn hint.integrableOn
  have h₄ := setIntegral_le_integral (s := (equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) T ∪
    equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) hint
    (.of_forall (hu n).floerEnergyDensity_nonneg)
  linarith

omit [I.Boundaryless] [CompactSpace M] in
/-- **The mass at the pole is energy outside large discs.** If the areas of the expressions
`w n y = u n (y⁻¹)` over small discs about the pole `0` converge to limits at least `μ`, then the
energies of the `u n` outside every large disc are asymptotically at least `μ`. -/
private theorem eventually_forall_lt_eventually_lt_setIntegral_density (hC : IsCompact C)
    (hRC : ∀ n, R n ∈ C) (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n))
    {w : ℕ → ℝ × ℝ → M} (hw : ∀ n, ∀ y ≠ 0, w n y = plane (u n) (realChart (fun ζ ↦ ζ⁻¹) y))
    {μ : ℝ} (hμ : ∀ᶠ ε in 𝓝[>] 0, ∃ L ≥ μ,
      Tendsto (fun n ↦ ∫ y in ball (0 : ℝ × ℝ) ε, areaDensity ω (w n) y) atTop (𝓝 L)) :
    ∀ᶠ T : ℝ in atTop, ∀ b < μ, ∀ᶠ n in atTop,
      b < ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ,
        density ω H (R n) (plane (u n)) z := by
  obtain ⟨T₀, hT₀, hstd⟩ := h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm J hJ (H := H) hC
  filter_upwards [eventually_ge_atTop T₀] with T hT b hb
  have hstdT (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    hstd _ (hRC n) (equivRealProdCLM.symm z) (hT.trans_lt (by simpa using hz))
  -- A disc about the pole which the inversion carries outside the disc of radius `T`.
  have hsub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ball (0 : ℝ × ℝ) ε ⊆
      equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T⁻¹ := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1
      (isOpen_ball.preimage equivRealProdCLM.symm.continuous) (0 : ℝ × ℝ)
      (by simpa using hT₀.trans_le hT : (0 : ℝ × ℝ) ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) T⁻¹)
    filter_upwards [Ioc_mem_nhdsGT hr] with ε hε using (ball_subset_ball hε.2).trans h
  obtain ⟨ε, ⟨L, hL, hlim⟩, hε⟩ := (hμ.and hsub).exists
  filter_upwards [hlim.eventually_const_lt (hb.trans_le hL)] with n hn
  -- Outside that disc the datum vanishes, so the energy is the area.
  have hdens : EqOn (density ω H (R n) (plane (u n))) (areaDensity ω (plane (u n)))
      (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) := fun z hz ↦
    ω.floerEnergyDensity_of_eq_zero _ (funext fun x ↦ by simp [(hstdT n z hz).1 x])
      (funext fun x ↦ by simp [(hstdT n z hz).1 x])
  have hmeas : MeasurableSet (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    (isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous).measurableSet
  rw [setIntegral_congr_fun hmeas hdens]
  exact hn.trans_le (h₀.isNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv
    (fun x ↦ (h₀.compatibleAt x).tames) isOpen_ball hε
    (fun z _ ↦ (hu n).contMDiff_plane.mdifferentiableAt (by simp))
    (fun z hz ↦ h₀.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq J hJ
      (hstdT n z hz) ((hu n).isComplexLinearMap z))
    (hu n).integrable_eval₂.integrableOn fun y _ hy ↦ hw n y hy).2

omit [CompactSpace M] in
/-- Convergence of the expressions in the chart at `∞` is convergence of the maps of the sphere at
`∞`. -/
private theorem tendsto_infty_of_tendsto_update_inv {q : ℕ → M} {x : M}
    (hq : ∀ n, u n ∞ = q n)
    (h : Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
      update (fun y ↦ plane (u p.1) (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q p.1) p.2)
      (atTop ×ˢ 𝓝 0) (𝓝 x)) :
    Tendsto (fun p : ℕ × OnePoint ℂ ↦ u p.1 p.2) (atTop ×ˢ 𝓝 ∞) (𝓝 x) := by
  have hc : Tendsto (fun z : OnePoint ℂ ↦ equivRealProdCLM (OnePoint.invChart z)) (𝓝 ∞) (𝓝 0) := by
    have h₁ := (OnePoint.invChart (𝕜 := ℂ)).continuousAt (x := ∞) (by simp)
    have h₂ := (equivRealProdCLM.continuous.tendsto _).comp h₁.tendsto
    rwa [invChart_infty, map_zero] at h₂
  refine (h.comp (tendsto_id.prodMap hc)).congr' ?_
  filter_upwards [tendsto_snd.eventually ((OnePoint.invChart (𝕜 := ℂ)).open_source.mem_nhds
    (show (∞ : OnePoint ℂ) ∈ OnePoint.invChart.source by simp))] with ⟨n, z⟩ hz
  induction z using OnePoint.rec with
  | infty => simp only [comp_apply, Prod.map_apply, id, invChart_infty, map_zero, update_self, hq]
  | coe z =>
    have hz0 : z ≠ 0 := by simpa using hz
    simp only [comp_apply, Prod.map_apply, id, invChart_coe]
    rw [update_of_ne fun h ↦ hz0 (inv_eq_zero.1 (equivRealProdCLM.map_eq_zero_iff.1 h)), plane,
      TauCeti.Complex.realChart_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply, inv_inv]

section Limits

variable [T2Space M]
  (hσ : ω.IsClosed) (hJp : ∀ q, Periodic (J q) 1)
  (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J q p.1).toEndomorphism p.2)))
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hRC : ∀ n, R n ∈ C)
  (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n))

include hJp hJs hH hHs in
/-- A `C¹` solution of finite energy on the plane off a finite set is, off that set, a comparison
sphere, to which the sequence converges in the same way. -/
private theorem exists_isComparisonSphere_of_finset {F : Type*} [UniformSpace F] {e : M → F}
    {Z : Finset (ℝ × ℝ)} {g : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 g (↑Z)ᶜ)
    (hfl : ∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R₀
        (equivRealProdCLM.symm y)).almostComplexStructureAt (g y))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
        g y).toLinearMap)
    (hint : IntegrableOn (density ω H R₀ g) (↑Z)ᶜ)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ plane (u n)) (e ∘ g) atTop (↑Z)ᶜ)
    (hpt : ∀ z ∉ Z, Tendsto (fun n ↦ plane (u n) z) atTop (𝓝 (g z)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, density ω H (R n)
      (plane (u n)) y) atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, density ω H R₀ g y))) :
    ∃ v, h₀.IsComparisonSphere J hJ H R₀ v ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ plane (u n)) (e ∘ plane v) atTop (↑Z)ᶜ ∧
      ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, density ω H (R n)
        (plane (u n)) y) atTop (𝓝 (m z + ∫ y in ball z ε, density ω H R₀ (plane v) y)) := by
  have hω := h₀.isNondegenerate
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤) (U := univ)
    (K := fun (z : ℝ × ℝ) x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x w)
    (fun _ _ _ ↦ ((contMDiff_cappedComparisonPerturbation_apply (n := ⊤) hH hHs w).comp
      ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  have hJc (α : M) := contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := ⊤)
    (U := univ) (J := fun z : ℝ × ℝ ↦
      h₀.cappedComparisonAlmostComplex J hJ R₀ (equivRealProdCLM.symm z))
    (fun _ _ _ ↦ (h₀.contMDiff_cappedComparisonAlmostComplex J hJ hJp hJs contMDiff_const
      ((equivRealProdCLM.symm.contDiff.contMDiff).comp contMDiff_fst)
      contMDiff_snd).contMDiffAt) α
  rw [compl_eq_univ_sdiff] at hg hint hconv ⊢
  obtain ⟨w, -, hw, hconvw, -, hwfl, hwint, hmw, -⟩ :=
    hω.exists_contMDiffOn_limit_of_finite_energy_of_finite (ℓ := ⊤) le_top isOpen_univ hJc
      (hX 1) (hX Complex.I)
      (fun _ _ ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _)
      (subset_univ _) hg (fun y hy ↦ hfl y hy.2) hint hconv (fun z hz ↦ hpt z hz.2) hm le_rfl
  rw [contMDiffOn_univ] at hw
  obtain ⟨v, hv, hvw, -⟩ := h₀.exists_isComparisonSphere (J := J) (hJ := hJ) (H := H) (R := R₀) hw
    (fun z ↦ hwfl z (mem_univ z))
    ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
      (fun q ↦ (hHs q).of_le (by simp)) R₀ (hw.of_le (by simp))).1 (integrableOn_univ.1 hwint))
  obtain rfl : plane v = w := funext hvw
  exact ⟨v, hv, hconvw, hmw⟩

include hσ hJp hJs hH hHs hC hC₀ hRC hu in
/-- **Convergence on the plane.** Comparison spheres of bounded area subconverge on the plane, off a
finite set, to a comparison sphere, and every exceptional point carries a mass and a bubble of
smaller area. -/
private theorem exists_subseq_tendsto_plane {A : ℝ}
    (harea : ∀ n, ∫ z, areaDensity ω (plane (u n)) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
      ∃ v, h₀.IsComparisonSphere J hJ H R₀ v ∧ ∃ (Z : Finset (ℝ × ℝ)) (m : ℝ × ℝ → ℝ),
        (∀ y ∉ Z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ plane (u (φ p.1)) p.2) (atTop ×ˢ 𝓝 y)
          (𝓝 (plane v y))) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, density ω H (R (φ n))
          (plane (u (φ n))) y) atTop (𝓝 (m z + ∫ y in ball z ε, density ω H R₀ (plane v) y))) ∧
        ∀ z ∈ Z, ∃ b : C(OnePoint ℂ, M), ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (h₀.cappedComparisonAlmostComplex J hJ R₀ (equivRealProdCLM.symm z)) b ∧
          sphereIntegral ω.val (b ∞) (HomotopyGroup.map b rfl ⟦riemannSphereSquare⟧) ∈
            Ioc 0 (m z) := by
  obtain ⟨k, e, he, he_emb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHs q).continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_cappedComparison_univ h₀ hσ J hJ hJp
      (fun q ↦ (hJs q).of_le (by simp)) hH (fun q ↦ (hHs q).of_le (by simp)) hB
      (he.of_le (by simp)) he_emb.injective hC hC₀
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, g, m, -, hg, hconv, hpt, -, hfl, hint, -, hm, -, hbub⟩ :=
    hcomp hRC (fun n ↦ (hu n).contMDiff_plane) (fun n ↦ (hu n).isComplexLinearMap)
      (fun n ↦ (hu n).integrable_eval₂) harea
  obtain ⟨v, hv, hconvv, hmv⟩ := exists_isComparisonSphere_of_finset (u := fun n ↦ u (φ n))
    (R := fun n ↦ R (φ n)) hJp hJs hH hHs hg hfl hint hconv hpt hm
  refine ⟨φ, hφ, R₀, hR₀, hRφ, v, hv, Z, m, fun y hy ↦ ?_, hmv, fun z hz ↦ ?_⟩
  · rw [he_emb.isInducing.tendsto_nhds_iff]
    exact (Z.finite_toSet.isClosed.isOpen_compl
      |>.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (he.continuous.comp hv.contMDiff_plane.continuous).continuousOn).1 hconvv y hy
  · obtain ⟨-, -, -, b, -, -, -, -, -, hb, hbhol, hbS⟩ := hbub z hz
    exact ⟨⟨b, hb.continuous⟩, hb, hbhol, (hκ _).trans_le hbS.1, hbS.2⟩

include hσ hH hHs hC hC₀ hRC hu in
/-- **Convergence at the pole `∞`.** Along a subsequence, comparison spheres of bounded area either
converge near `∞`, or a bubble forms there, and then at least its area remains in the energies
outside every large disc. -/
private theorem exists_subseq_tendsto_infty {A : ℝ}
    (harea : ∀ n, ∫ z, areaDensity ω (plane (u n)) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ℝ,
      (∀ᶠ T : ℝ in atTop, ∀ b < μ, ∀ᶠ n in atTop,
        b < ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ,
          density ω H (R (φ n)) (plane (u (φ n))) z) ∧
      ((μ = 0 ∧ ∃ x, Tendsto (fun p : ℕ × OnePoint ℂ ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 ∞) (𝓝 x)) ∨
        ∃ b : C(OnePoint ℂ, M), ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            J₀ b ∧
          sphereIntegral ω.val (b ∞) (HomotopyGroup.map b rfl ⟦riemannSphereSquare⟧) ∈
            Ioc 0 μ) := by
  obtain ⟨k, e, he, he_emb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHs q).continuous
  have hJ₀ (x : M) := (h₀.compatibleAt x).tames
  obtain ⟨ρ, hρ, _, -, κ, hκ, hcomp⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv
      h₀ J hJ hH (fun q ↦ (hHs q).of_le (by simp)) hB (he.of_le (by simp)) he_emb.injective hC hC₀
  have hDo : IsOpen ((equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball 0 ρ) :=
    isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hD0 : (0 : ℝ × ℝ) ∈ (equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹' ball 0 ρ := by simp [hρ]
  obtain ⟨q, w, hq, hw, -, -, φ, Z, g, m, hφ, -, -, hg, hconv, -, -, hhol, -, -, hm, -, hbub⟩ :=
    hcomp hDo subset_rfl hRC (fun n ↦ (hu n).contMDiff_plane.of_le (by simp))
      (fun n ↦ (hu n).isComplexLinearMap) (fun n ↦ (hu n).integrable_eval₂) harea
  refine ⟨φ, hφ, ?_⟩
  by_cases h0 : (0 : ℝ × ℝ) ∈ Z
  · -- The pole is a bubbling point.
    refine ⟨m 0, eventually_forall_lt_eventually_lt_setIntegral_density hC (fun n ↦ hRC (φ n))
      (fun n ↦ hu (φ n)) (w := fun n ↦ w (φ n)) (fun n y hy ↦ by rw [hw, update_of_ne hy]) ?_,
      .inr ?_⟩
    · obtain ⟨r, hr, -, hrZ⟩ :=
        exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hDo Z.finite_toSet hD0
      filter_upwards [hm 0 h0, Ioc_mem_nhdsGT hr] with ε hε hεr
      refine ⟨_, le_add_of_nonneg_right ?_, hε⟩
      refine setIntegral_nonneg (measurableSet_ball.diff (measurableSet_singleton _)) fun y hy ↦ ?_
      rw [← ω.floerEnergyDensity_zero]
      exact SmoothTwoForm.floerEnergyDensity_nonneg h₀.isNondegenerate (hJ₀ _)
        (hhol y (hrZ (sdiff_subset_sdiff_left (ball_subset_ball hεr.2) hy)))
    · obtain ⟨-, -, -, b, -, -, -, -, -, hb, hbhol, hbS⟩ :=
        h₀.isNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_forall_eq hσ hJ₀
          (SmoothAlmostComplexStructure.almostComplexStructureAt_apply J₀) (hκ 0)
          (u := fun n ↦ w (φ n)) (k := (⊤ : ℕ∞)) (by simp) (hbub 0 h0)
      exact ⟨⟨b, hb.continuous⟩, hb, hbhol, (hκ _).trans_le hbS.1, hbS.2⟩
  · -- The expressions at the pole converge near it.
    refine ⟨0, .of_forall fun T b hb ↦ .of_forall fun n ↦ hb.trans_le
      (setIntegral_nonneg_of_ae (.of_forall (hu (φ n)).floerEnergyDensity_nonneg)), .inl ⟨rfl, g 0,
        tendsto_infty_of_tendsto_update_inv (u := fun n ↦ u (φ n)) (q := fun n ↦ q (φ n))
          (fun n ↦ tendsto_nhds_unique (hu (φ n)).tendsto_cocompact (hq (φ n))) ?_⟩⟩
    obtain rfl : w = _ := funext hw
    exact he_emb.isInducing.tendsto_nhds_iff.2
      ((hDo.sdiff Z.finite_toSet.isClosed
        |>.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
          (he.continuous.comp_continuousOn hg.continuousOn)).1 hconv 0 ⟨hD0, h0⟩)

omit [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- A limit of the maps near `∞` is the value at `∞` of the limit off finitely many points. -/
private theorem eq_of_tendsto_infty (hv : Continuous v) {Z : Finset (ℝ × ℝ)}
    (hlim : ∀ y ∉ Z, Tendsto (fun n ↦ plane (u n) y) atTop (𝓝 (plane v y))) {x : M}
    (hx : Tendsto (fun p : ℕ × OnePoint ℂ ↦ u p.1 p.2) (atTop ×ˢ 𝓝 ∞) (𝓝 x)) : x = v ∞ := by
  have hZ : ∀ᶠ z in 𝓝[≠] (∞ : OnePoint ℂ), Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)) := by
    have h : ∀ᶠ z in 𝓝 (∞ : OnePoint ℂ), ∀ y ∈ Z,
        z ≠ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) :=
      Z.eventually_all.2 fun y _ ↦ isOpen_ne.mem_nhds (infty_ne_coe _)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hz'
    have h := hlim (equivRealProdCLM z) fun h ↦ hz _ h (by
      rw [ContinuousLinearEquiv.symm_apply_apply])
    rwa [plane, ContinuousLinearEquiv.symm_apply_apply] at h
  refine tendsto_nhds_unique ((closed_nhds_basis x).tendsto_right_iff.2 fun K hK ↦ ?_)
    ((hv.tendsto ∞).mono_left (nhdsWithin_le_nhds (s := {(∞ : OnePoint ℂ)}ᶜ)))
  have h := (hx.comp (tendsto_snd.prodMk tendsto_fst)).eventually_mem hK.1
  filter_upwards [hZ, h.curry.filter_mono nhdsWithin_le_nhds] with z hz hzK
  exact hK.2.mem_of_tendsto hz hzK

omit [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] in
/-- Joint convergence on the plane is joint convergence at the finite points of the sphere. -/
private theorem tendsto_coe_of_tendsto_plane {w : ℂ} {x : M}
    (h : Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ plane (u p.1) p.2) (atTop ×ˢ 𝓝 (equivRealProdCLM w))
      (𝓝 x)) :
    Tendsto (fun p : ℕ × OnePoint ℂ ↦ u p.1 p.2) (atTop ×ˢ 𝓝 (w : OnePoint ℂ)) (𝓝 x) := by
  rw [OnePoint.nhds_coe_eq, ← map_id (f := (atTop : Filter ℕ)), prod_map_map_eq, tendsto_map'_iff]
  refine (h.comp (tendsto_id.prodMap (equivRealProdCLM.continuous.tendsto w))).congr fun p ↦ ?_
  simp only [comp_apply, Prod.map_fst, Prod.map_snd, id, plane,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The total mass of the bubbles, over the points of the plane and the pole `∞`. -/
private theorem exists_finset_sum_elim_eq {P : OnePoint ℂ → ℝ → Prop} {Z : Finset (ℝ × ℝ)}
    {m : ℝ × ℝ → ℝ} {μ : ℝ} {Q : Prop} (hP : ∀ y ∈ Z, P (equivRealProdCLM.symm y : ℂ) (m y))
    (hμ : (μ = 0 ∧ Q) ∨ P ∞ μ) :
    ∃ (W : Finset (OnePoint ℂ)) (t : OnePoint ℂ → ℝ), (∀ z ∈ W, P z (t z)) ∧
      ∑ z ∈ W, t z = (∑ y ∈ Z, m y) + μ ∧ (∞ ∉ W → Q) ∧
      ∀ y, ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) ∉ W → y ∉ Z := by
  classical
  set i : ℝ × ℝ ↪ OnePoint ℂ :=
    ⟨fun y ↦ (equivRealProdCLM.symm y : ℂ), coe_injective.comp equivRealProdCLM.symm.injective⟩
  have hi : ∞ ∉ Z.map i := by simp [i]
  set t : OnePoint ℂ → ℝ := fun z ↦ z.elim μ (m ∘ equivRealProdCLM)
  have ht (y : ℝ × ℝ) : t (i y) = m y := by
    simp only [t, i, Embedding.coeFn_mk, elim_some, comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hsum : ∑ z ∈ Z.map i, t z = ∑ y ∈ Z, m y := by simp only [Finset.sum_map, ht]
  have hZ : ∀ z ∈ Z.map i, P z (t z) :=
    Finset.forall_mem_map.2 fun y hy ↦ (ht y).symm ▸ hP y hy
  rcases hμ with ⟨rfl, hQ⟩ | hμ
  · exact ⟨Z.map i, t, hZ, by rw [hsum, add_zero], fun _ ↦ hQ,
      fun y hy h ↦ hy (Finset.mem_map_of_mem i h)⟩
  · refine ⟨insert ∞ (Z.map i), t, (Finset.forall_mem_insert _ _ _).2 ⟨hμ, hZ⟩, ?_,
      fun h ↦ (h (Finset.mem_insert_self _ _)).elim,
      fun y hy h ↦ hy (Finset.mem_insert_of_mem (Finset.mem_map_of_mem i h))⟩
    rw [Finset.sum_insert hi, hsum, add_comm]
    simp only [t, OnePoint.elim_infty]

include hσ hJp hJs hH hHs hC hC₀ hRC in
/-- **Gromov compactness of the comparison family on the sphere, with its areas.** Let `M` be a
closed manifold with a closed two-form `ω` compatible with `J₀`, and take smooth data of period one.
Let `u n` be comparison spheres for parameters `R n` in a compact set `C ⊆ [0, ∞)` whose symplectic
areas converge to `A`. Then there are a subsequence `φ`, a parameter `R₀ ∈ C`, a comparison sphere
`v` for it and a finite set `Z` of points of the Riemann sphere such that

* `R (φ n) → R₀`, and `u (φ n) → v` off `Z`: at every `z ∉ Z` the maps converge jointly, that is,
  `u (φ n) z' → v z` as `n → ∞` and `z' → z`, the pole `∞` included;
* every `z ∈ Z` carries a smooth sphere `b z` of positive area, pseudoholomorphic for the structure
  of the member `R₀` frozen at `z`, which is `J₀` at the pole `∞`;
* the areas of `v` and of all the `b z` together are at most `A`.

Bubbles may form at the three poles `0`, `1` and `∞`. -/
theorem exists_subseq_tendsto_isComparisonSphere_off_finset
    (hu : ∀ n, h₀.IsComparisonSphere J hJ H (R n) (u n)) {A : ℝ}
    (hA : Tendsto (fun n ↦ sphereIntegral ω.val (u n ∞) (HomotopyGroup.map
      ⟨u n, (hu n).contMDiff.continuous⟩ rfl ⟦riemannSphereSquare⟧)) atTop (𝓝 A)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
      ∃ (v : OnePoint ℂ → M) (hv : h₀.IsComparisonSphere J hJ H R₀ v) (Z : Finset (OnePoint ℂ))
        (b : OnePoint ℂ → C(OnePoint ℂ, M)),
        (∀ z ∉ Z, Tendsto (fun p : ℕ × OnePoint ℂ ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        (∀ z ∈ Z, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (b z) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (z.elim J₀ (h₀.cappedComparisonAlmostComplex J hJ R₀)) (b z) ∧
          0 < sphereIntegral ω.val (b z ∞) (HomotopyGroup.map (b z) rfl ⟦riemannSphereSquare⟧)) ∧
        sphereIntegral ω.val (v ∞) (HomotopyGroup.map ⟨v, hv.contMDiff.continuous⟩ rfl
            ⟦riemannSphereSquare⟧) +
          ∑ z ∈ Z, sphereIntegral ω.val (b z ∞)
            (HomotopyGroup.map (b z) rfl ⟦riemannSphereSquare⟧) ≤ A := by
  replace hA := hA.congr fun n ↦ (hu n).sphereIntegral_eq_integral_eval₂ hσ
  obtain ⟨A', hA'⟩ := hA.bddAbove_range
  -- First the pole `∞`, then the plane along a further subsequence.
  obtain ⟨φ, hφ, μ, hμ, hpole⟩ := exists_subseq_tendsto_infty hσ hH hHs hC hC₀ hRC hu
    fun n ↦ hA' (mem_range_self n)
  obtain ⟨ψ, hψ, R₀, hR₀, hRψ, v, hv, Z, m, hlim, hm, hbub⟩ := exists_subseq_tendsto_plane hσ hJp
    hJs hH hHs hC hC₀ (fun n ↦ hRC (φ n)) (fun n ↦ hu (φ n)) fun n ↦ hA' (mem_range_self (φ n))
  have hpt (y : ℝ × ℝ) (hy : y ∉ Z) :
      Tendsto (fun n ↦ plane (u (φ (ψ n))) y) atTop (𝓝 (plane v y)) :=
    (hlim y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hle := integral_areaDensity_add_sum_add_le hJp hJs hH hHs hC (fun n ↦ hRC (φ (ψ n))) hRψ
    (fun n ↦ hu (φ (ψ n))) hv hpt hm
    (hμ.mono fun T hT b hb ↦ hψ.tendsto_atTop.eventually (hT b hb))
    (hA.comp (hφ.comp hψ).tendsto_atTop)
  -- Collect the bubbles on the plane and the one at the pole, if any.
  obtain ⟨W, t, hW, ht, hWinf, hWZ⟩ := exists_finset_sum_elim_eq
    (P := fun z s ↦ ∃ b : C(OnePoint ℂ, M), ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (z.elim J₀ (h₀.cappedComparisonAlmostComplex J hJ R₀)) b ∧
      sphereIntegral ω.val (b ∞) (HomotopyGroup.map b rfl ⟦riemannSphereSquare⟧) ∈ Ioc 0 s)
    hbub hpole
  have : Nonempty C(OnePoint ℂ, M) := ⟨⟨v, hv.contMDiff.continuous⟩⟩
  choose! b hb using hW
  refine ⟨φ ∘ ψ, hφ.comp hψ, R₀, hR₀, hRψ, v, hv, W, b, fun z hz ↦ ?_,
    fun z hz ↦ ⟨(hb z hz).1, (hb z hz).2.1, (hb z hz).2.2.1⟩, ?_⟩
  · induction z using OnePoint.rec with
    | infty =>
      obtain ⟨x, hx⟩ := hWinf hz
      have hx' := hx.comp (hψ.tendsto_atTop.prodMap tendsto_id)
      exact eq_of_tendsto_infty hv.contMDiff.continuous hpt hx' ▸ hx'
    | coe z =>
      refine tendsto_coe_of_tendsto_plane (u := fun n ↦ u (φ (ψ n))) ?_
      have h := hlim (equivRealProdCLM z) (hWZ _ (by
        rwa [ContinuousLinearEquiv.symm_apply_apply]))
      rwa [plane, ContinuousLinearEquiv.symm_apply_apply] at h
  · rw [hv.sphereIntegral_eq_integral_eval₂ hσ]
    linarith [Finset.sum_le_sum fun z hz ↦ (hb z hz).2.2.2]

end Limits

end TauCeti.SmoothTwoForm.Compatible
