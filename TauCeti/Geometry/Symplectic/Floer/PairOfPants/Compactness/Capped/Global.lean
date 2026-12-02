/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Tameness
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
bubbling set. Over a compact window of parameters, the structures `J_R` are uniformly tame with
respect to an embedding of `M` on the whole plane chart: they are tamed everywhere, continuous in
the charts of `M` jointly in `(R, z)`, and equal to `J₀` outside a disc
(`exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison`, from
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`). This file
combines the two windows into one statement on the whole plane chart: a sequence of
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
  bounded near `ι y` stay bounded near `y`, the Jacobian of `ι` being bounded on the exterior
  (`concentration_and_tendstoLocallyUniformlyOn_compl_closedBall_of_comp_realChart_inv`,
  in the namespace `TauCeti.SmoothTwoForm`).

The diagonal argument over the two windows
(`TauCeti.exists_tendstoLocallyUniformlyOn_comp_subseq_off_finset_iUnion_of_setIntegral_le`) runs
for the Floer energy densities, whose integrals over the plane are at most
`A + 2 (B₀ + B₁ + B_∞)` by the energy identity of the family
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm`).

The pole `∞` itself is not a point of the plane chart. Near it the compactness theorem in the chart
at `∞` applies to the expressions `y ↦ uₖ(y⁻¹)` filled at `y = 0` with the limits of the `uₖ` at
`∞`, which are `C³` there by the removal of the singularity at infinity
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The bubbles at the points of `Z` and
the regularity of the limit are not treated here.

## Main results

* `exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact` and
  `exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison`, in the namespace
  `TauCeti.SmoothTwoForm.Compatible`: the structures of the family are uniformly tame over every
  compact set of pairs `(R, z)`, and over a compact window of parameters on the whole plane chart.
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

omit [I.Boundaryless] in
/-- Over a compact set `D` of pairs `(R, z)` of a parameter and a point of the plane chart, the
pushforwards through `e` of the Hamiltonian vector fields of the two components of the comparison
family are bounded. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le
    (hω : σ.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ L, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ cappedComparisonPerturbation H q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ cappedComparisonPerturbation H q.1 (equivRealProdCLM.symm q.2) y Complex.I)
          x)‖ ≤ L := by
  have hL (w : ℂ) := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact
    hD he (f := fun (p : ℝ × (ℝ × ℝ)) y ↦
      cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y w)
    fun _ _ _ ↦ (contMDiff_cappedComparisonPerturbation_apply (n := 1) hH
      (fun q ↦ (hHs q).of_le (by norm_num)) w).contMDiffAt
  obtain ⟨Ls, hLs⟩ := hL 1
  obtain ⟨Lt, hLt⟩ := hL Complex.I
  exact ⟨max Ls Lt, fun q hq x ↦ ⟨(hLs q hq x).trans (le_max_left _ _),
    (hLt q hq x).trans (le_max_right _ _)⟩⟩

omit [I.Boundaryless] in
/-- **Uniform tameness of the capped comparison family on compact sets of pairs.** For end
structures `J q t` tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and a `C¹` map
`e : M → F` into a normed space, the structures `J_R(z, ·)` of the capped comparison family are
uniformly tame with respect to `e` over every compact set `D` of pairs `(R, z)` of a parameter and
a point of the plane chart: there is `c > 0` with `c ‖d e v‖² ≤ σ(v, J_R(z, x) v)` for
`(R, z) ∈ D`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ q ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      h₀.isNondegenerate.symplecticFormAt x v ((h₀.cappedComparisonAlmostComplex J hJ q.1
        (equivRealProdCLM.symm q.2)).almostComplexStructureAt x v) := by
  -- The structures are `C²`, hence continuous, in every chart of `M` jointly in `(R, z)`.
  obtain ⟨c, hc, h⟩ := h₀.isNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le hD
    isCompact_univ (fun α _ ↦ (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀
      J hJ hJp hJs α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ x _ ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ x) he
  exact ⟨c, hc, fun q hq x v ↦ h q hq x (mem_univ x) v⟩

omit [I.Boundaryless] in
/-- **Uniform tameness of the capped comparison family on the plane.** Under the hypotheses of
`exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact`, over a compact window
`C` of parameters the structures `J_R`, `R ∈ C`, are uniformly tame with respect to `e` on the whole
plane: there is `c > 0` with `c ‖d e v‖² ≤ σ(v, J_R(w, x) v)` for every `R ∈ C` and `w ∈ ℂ`. This is
the uniform tameness that the compactness theorem on the whole plane chart,
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ`, needs. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    {C : Set ℝ} (hC : IsCompact C) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v) := by
  -- Beyond some radius `T` every structure `J_R`, `R ∈ C`, is `J₀`, so one constant on the disc of
  -- radius `T + 1` serves the whole plane.
  obtain ⟨T, hT, hstd⟩ :=
    h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm (H := fun _ _ _ ↦ 0) J hJ hC
  obtain ⟨c, hc, h⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact h₀
    J hJ hJp hJs (hC.prod (isCompact_setOf_norm_equivRealProdCLM_symm_le (T + 1))) he
  refine ⟨c, hc, fun R hR w x v ↦ ?_⟩
  obtain ⟨w', hw', hJw⟩ : ∃ w' : ℂ, ‖w'‖ ≤ T + 1 ∧
      h₀.cappedComparisonAlmostComplex J hJ R w = h₀.cappedComparisonAlmostComplex J hJ R w' := by
    by_cases hw : ‖w‖ ≤ T + 1
    · exact ⟨w, hw, rfl⟩
    · have hT1 : ‖((T + 1 : ℝ) : ℂ)‖ = T + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨(T + 1 : ℝ), hT1.le, by
        rw [(hstd R hR w (by linarith [not_le.1 hw])).2, (hstd R hR _ (by linarith)).2]⟩
  have hD : (R, equivRealProdCLM w') ∈ C ×ˢ {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ T + 1} :=
    ⟨hR, by rwa [mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]⟩
  simpa only [hJw, ContinuousLinearEquiv.symm_apply_apply, IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using h _ hD x v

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
  obtain ⟨T, hT, hstd⟩ := h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm
    (H := fun _ _ _ ↦ 0) J hJ hC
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
    h₀.isNondegenerate hH hHs (hC.prod hD) he
  obtain ⟨δ, hδ, hdisc⟩ :=
    exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison h₀
      J hJ hJp hJs hH hHs hB (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hC hC₀ hD hc
      (fun R hR z _ x v ↦ hJc R hR _ x v) (fun R hR z hz x ↦ (hL (R, z) ⟨hR, hz⟩ x).1)
      fun R hR z hz x ↦ (hL (R, z) ⟨hR, hz⟩ x).2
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
  obtain ⟨T, -, hstd⟩ := h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm (H := H) J hJ hC
  set r : ℝ := max ρ⁻¹ T
  have hr : 0 < r := lt_max_of_lt_left (inv_pos.2 hρ)
  have hΩ : IsOpen (equivRealProdCLM.symm ⁻¹' (ball (0 : ℂ) r⁻¹ \ {0})) :=
    (isOpen_ball.sdiff isClosed_singleton).preimage equivRealProdCLM.symm.continuous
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
        (TauCeti.Complex.contDiffAt_realChart_inv hy.2).contMDiffAt.contMDiffWithinAt)
      fun k y _ _ ↦ rfl
  obtain ⟨hconc', hbd', hconv'⟩ :=
    concentration_and_tendstoLocallyUniformlyOn_compl_closedBall_of_comp_realChart_inv hr
      (u := fun k ↦ u (φ k)) (fun k ↦ ((hu _).of_le (by norm_num)).contMDiffOn)
      (g := fun k ↦ σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ k)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ k)))
      (fun k z _ ↦ floerEnergyDensity_nonneg h₀.isNondegenerate
        (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl _ z))
      (fun k ↦ (hint _).integrableOn) (fun k z hz ↦ hdens (hRC _) _ hz) hZ hconc hbd hconv
  exact ⟨φ, hφ, _, hconc', hbd', _, hconv'⟩

/-- **Solutions of the capped comparison family in a closed manifold converge off finitely many
bubbling points on the whole plane chart.** Let `σ` be a two-form on a closed manifold `M`
compatible with a smooth almost complex structure `J₀`, let the end structures `J q t` be tamed by
`σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped
comparison family. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding, and fix a compact window `C ⊆ [0, ∞)` of parameters. The structures `J_R`,
`R ∈ C`, are then uniformly tame with respect to `e`
(`exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison`). There is a threshold `δ > 0` with
the following property. Let `uₖ` be `C³` maps of the plane chart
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
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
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
  obtain ⟨c, hc, hJc⟩ :=
    exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison h₀ J hJ hJp hJs hC he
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
