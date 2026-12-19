/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness on a recentered end of a Floer pair of pants

For solutions into a closed manifold, compactness on a cylindrical end window passes to the
image of the window under the end chart translated by a convergent sequence of offsets.
Energy concentration and local energy density bounds pass to the limiting translated window.
The compactness threshold works for every natural-number translate along the cylinder.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Energy concentration under converging translations.** Let `oₙ → o`. If every neighbourhood
of `y` eventually carries energy at least `d` for the energy measures on `(· + oₙ)⁻¹' S` of the
translates `w ↦ uₙ (w + oₙ)`, for the translated perturbations, then every neighbourhood of `y + o`
eventually carries energy at least `d` for the energy measures of the `uₙ` on `S`. -/
private theorem eventually_le_withDensity_of_tendsto_add {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {u : ℕ → ℝ × ℝ → M} {o : ℕ → ℝ × ℝ} {o₀ : ℝ × ℝ} (ho : Tendsto o atTop (𝓝 o₀))
    {S : Set (ℝ × ℝ)} {y : ℝ × ℝ} {d : ENNReal}
    (h : ∀ N ∈ 𝓝 y, ∀ᶠ n in atTop, d ≤ (volume.restrict ((· + o n) ⁻¹' S)).withDensity
      (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K n (equivRealProdCLM.symm z + equivRealProdCLM.symm (o n)) x 1)
        (fun z x ↦ K n (equivRealProdCLM.symm z + equivRealProdCLM.symm (o n)) x Complex.I)
        (fun w ↦ u n (w + o n)) z)) N) :
    ∀ N ∈ 𝓝 (y + o₀), ∀ᶠ n in atTop, d ≤ (volume.restrict S).withDensity
      (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) z)) N := by
  intro N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  filter_upwards [h _ (ball_mem_nhds y (half_pos hε)),
    ho.eventually (ball_mem_nhds o₀ (half_pos hε))] with n hn hon
  -- The translate of the half disc about `y` lies in the disc about `y + o` inside `N`.
  have hsub : (· + o n) '' ball y (ε / 2) ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    refine hεN (mem_ball.2 ?_)
    calc dist (z + o n) (y + o₀) ≤ dist z y + dist (o n) o₀ := dist_add_add_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.1 hz) (mem_ball.1 hon)
      _ = ε := add_halves ε
  have hmeas : MeasurableSet ((· + o n) '' ball y (ε / 2)) :=
    (measurableEmbedding_addRight _).measurableSet_image' measurableSet_ball
  refine hn.trans (Eq.trans_le ?_ (measure_mono hsub))
  have htr := ω.lintegral_floerEnergyDensity_comp_add_right
    (fun w x ↦ K n (equivRealProdCLM.symm w) x 1)
    (fun w x ↦ K n (equivRealProdCLM.symm w) x Complex.I) (u n) (o n)
    (((· + o n) '' ball y (ε / 2)) ∩ S)
  simp only [map_add] at htr
  rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ hmeas,
    Measure.restrict_restrict measurableSet_ball, Measure.restrict_restrict hmeas,
    ← htr, preimage_inter,
    preimage_image_eq _ (add_left_injective _)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Bounds on the energy densities under converging translations.** Let `oₙ → o`. If the
energy densities of the translates `w ↦ uₙ (w + oₙ)`, for the translated perturbations, are
eventually bounded on a neighbourhood of `y`, then the energy densities of the `uₙ` are
eventually bounded on a neighbourhood of `y + o`. -/
private theorem exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_add
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {u : ℕ → ℝ × ℝ → M} {o : ℕ → ℝ × ℝ} {o₀ : ℝ × ℝ}
    (ho : Tendsto o atTop (𝓝 o₀)) {y : ℝ × ℝ}
    (h : ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
      (fun z x ↦ K n (equivRealProdCLM.symm z + equivRealProdCLM.symm (o n)) x 1)
      (fun z x ↦ K n (equivRealProdCLM.symm z + equivRealProdCLM.symm (o n)) x Complex.I)
      (fun w ↦ u n (w + o n)) x ≤ A) :
    ∃ N ∈ 𝓝 (y + o₀), ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
      (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) x ≤ A := by
  obtain ⟨N, hN, A, hA⟩ := h
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ball (y + o₀) (ε / 2), ball_mem_nhds _ (half_pos hε), A, ?_⟩
  filter_upwards [hA, ho.eventually (ball_mem_nhds o₀ (half_pos hε))] with n hn hon x hx
  -- The point `x - oₙ` lies in the disc about `y` inside `N`.
  have hxN : x - o n ∈ N := by
    refine hεN (mem_ball.2 ?_)
    calc dist (x - o n) y = dist (x - o n) (y + o₀ - o₀) := by rw [add_sub_cancel_right]
      _ ≤ dist x (y + o₀) + dist (o n) o₀ := dist_sub_sub_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.1 hx) (mem_ball.1 hon)
      _ = ε := add_halves ε
  have heq := ω.floerEnergyDensity_comp_add_right (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) (o n) (x - o n)
  simp only [map_add, sub_add_cancel] at heq
  exact heq ▸ hn _ hxN

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **An end window of a family, read on `S`.** Let `oₖ` be offsets, with `o_{φ n} → o`, and let
`Kₖ` be perturbations such that `w ↦ Kₖ(w + oₖ)` is `H_q(t) dt` beyond `T₀` on the end `q`. Let
`g(y) = φ'_q(y + (m, 0))` be the translated positive end chart, `T ≥ T₀` with `0 < T + 1`, and let
the moved charts `ζ ↦ φ'_q(ζ) + oₖ` map the part `s > max T 0` of the cylinder into `S`. If along
`φ` the end readings `y ↦ uₖ(g(y) + oₖ)`, read through `e`, converge locally uniformly on the end
window off a finite set `Z`, at each point of which the energy `δ` of the end readings
concentrates, and their energy densities are uniformly bounded on every compact subset of the end
window off `Z`, then the solutions read through `e` converge locally uniformly on the window
`g(endWindow) + o` of `S` off `g(Z) + o`, every neighbourhood of a point of `g(Z) + o` eventually
carries energy at least `δ` for the energy measure of `uₖ` on `S`, and the energy densities of the
`uₖ` are eventually bounded near every point of the window off `g(Z) + o`. -/
private theorem concentration_and_tendstoLocallyUniformlyOn_window_some
    {Y : Type*} [UniformSpace Y] {e : M → Y}
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture} {o : ℕ → ℝ × ℝ} {o₀ : ℝ × ℝ}
    {φ : ℕ → ℕ} (ho : Tendsto (fun n ↦ o (φ n)) atTop (𝓝 o₀))
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k (w + equivRealProdCLM.symm (o k)) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) thricePuncturedSphereReal)
    (he : Continuous e) {T : ℝ} (hT₀ : T₀ ≤ T) (hT : 0 < T + 1)
    (hTo : ∀ k (ζ : ℝ × ℝ), max T 0 < ζ.1 → positiveEndChart q ζ + o k ∈ thricePuncturedSphereReal)
    (m : ℕ) (b : Bool) {δ : ℝ} {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ endWindow T b)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ endWindow T b,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)) + o (φ n))) y)
    (hbd : ∀ C, IsCompact C → C ⊆ endWindow T b \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)) + o (φ n))) y ≤ A)
    {v : ℝ × ℝ → Y}
    (hv : TendstoLocallyUniformlyOn
      (fun n z ↦ e (u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)) + o (φ n)))) v atTop
      (endWindow T b \ ↑Z)) :
    (∀ z ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' ↑Z, ∀ N ∈ 𝓝 z,
      ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ (volume.restrict thricePuncturedSphereReal).withDensity
        (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) N) ∧
      (∀ y ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' endWindow T b \
          (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' ↑Z,
        ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) x ≤ A) ∧
      ∃ v' : ℝ × ℝ → Y, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v' atTop
        ((fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' endWindow T b \
          (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' ↑Z) := by
  set g : ℝ × ℝ → ℝ × ℝ := fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))
  -- The translates `ûₖ = uₖ(· + oₖ)` are defined on `Uₖ = S - oₖ`, which contains the end.
  set U : ℕ → Set (ℝ × ℝ) := fun k ↦ (· + o k) ⁻¹' thricePuncturedSphereReal
  have hU (k : ℕ) : IsOpen (U k) :=
    isOpen_thricePuncturedSphereReal.preimage (continuous_id.add continuous_const)
  have hΩT (y : ℝ × ℝ) (hy : y ∈ endWindow T b) :=
    let h := endWindow_add_mem_Ioi_prod_Ioo (T' := T) le_rfl (Nat.cast_nonneg m) hy
    have hs := (mem_endWindow_iff.mp hy).1
    have hpos : 0 < (y + ((m : ℝ), 0)).1 :=
      lt_add_of_lt_of_nonneg (hT.trans hs) (Nat.cast_nonneg m)
    And.intro (max_lt h.1 hpos) h.2
  have hû (k : ℕ) : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u k (w + o k)) (U k) :=
    (hu k).comp ((contMDiff_id.add contMDiff_const).mdifferentiable one_ne_zero).mdifferentiableOn
      fun _ hw ↦ hw
  -- The translates converge on `g(endWindow) \ g(Z)`, to a continuous limit.
  obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (isOpen_endWindow T b) hΩT hZ (f := fun n ↦ e ∘ fun w ↦ u (φ n) (w + o (φ n))) hv
  have hsub (n : ℕ) : g '' endWindow T b \ g '' ↑Z ⊆ U (φ n) := by
    rintro _ ⟨⟨y, hy, rfl⟩, -⟩
    exact hTo _ _ (hΩT y hy).1
  have hcont := hv'.continuousOn (Eventually.of_forall fun n ↦
    he.comp_continuousOn ((hû (φ n)).continuousOn.mono (hsub n))).frequently
  have hopen : IsOpen (g '' endWindow T b \ g '' ↑Z) :=
    (((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight _).isOpenMap) _
      (isOpen_endWindow T b)).sdiff (Z.finite_toSet.image g).isClosed
  have hset : (· + o₀) '' (g '' endWindow T b \ g '' ↑Z) =
      (fun y ↦ g y + o₀) '' endWindow T b \ (fun y ↦ g y + o₀) '' ↑Z := by
    rw [image_sdiff (add_left_injective o₀), image_image, image_image]
  refine ⟨?_, ?_, fun y ↦ v' (y - o₀), ?_⟩
  · -- The concentration of the translates moves to the solutions along the offsets.
    rintro _ ⟨z, hz, rfl⟩ N hN
    have hc := eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (K := fun k w ↦ K k (w + equivRealProdCLM.symm (o k))) (q := q) hKH hH hHd hU hT₀ hTo
      hû (isOpen_endWindow T b) hΩT (φ := φ) hconc
    exact eventually_le_withDensity_of_tendsto_add (K := fun n ↦ K (φ n))
      (u := fun n ↦ u (φ n)) (o := fun n ↦ o (φ n)) ho (hc _ ⟨z, hz, rfl⟩) N hN
  · -- So do the bounds on the energy densities of the translates.
    rw [← hset]
    rintro _ ⟨y, hy, rfl⟩
    exact exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_add (K := fun n ↦ K (φ n))
      (u := fun n ↦ u (φ n)) (o := fun n ↦ o (φ n)) ho
      (exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
        (K := fun k w ↦ K k (w + equivRealProdCLM.symm (o k))) (q := q) hKH hH hHd hU hT₀ hTo
        hû (isOpen_endWindow T b) hΩT (φ := φ) hbd y hy)
  · -- The solutions are the translates moved back by the offsets.
    rw [← hset]
    refine (hv'.comp_sub_of_tendsto hopen hcont ho).congr fun n y _ ↦ ?_
    simp only [comp_apply, sub_add_cancel]

/-- **The moved windows of an end, with one threshold.** Let `H_q` be a period-one `C³`
Hamiltonian and `J_q(t, x)` structures on the tangent spaces of `M`, tame, `C²` read in the chart
at every point of `M` and uniformly tame with respect to an injective differentiable map
`e : M → F`, with bounded pushforwards of the Hamiltonian vector fields of `H'_q`. There is
a threshold `δ > 0` with the following property. Let `oₖ → o` be offsets and `Kₖ`, `Jₖ` data such
that beyond `T` on the end `q`, in the end chart moved by `oₖ`, `w ↦ Kₖ(w + oₖ)` is `H_q(t) dt`
and `Jₖ` is `J_q(t)`, and let the moved chart map the part `s > max T 0` of the cylinder into `S`.
If the closed window starts at positive height `T + 1`, every sequence of `C³` solutions `uₖ` on
`S` of energy at most `E` has, for each `m ∈ ℕ`, a subsequence converging, read through `e`,
locally uniformly on the moved end window `g(endWindow) + o`, for `g(y) = φ'_q(y + (m, 0))`, off a
set at each point of which the energy measure of every neighbourhood is eventually at least `δ`,
and near every other point of the moved end window the energy densities are eventually bounded. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_image_positiveEndChart_add
    (hω : ω.IsNondegenerate) {q : Puncture}
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (he : MDifferentiable I 𝓘(ℝ, F) e) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hL : ∀ t x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L)
    {T : ℝ} (hT : 0 < T + 1) (b : Bool) :
    ∃ δ > 0, ∀ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃o : ℕ → ℝ × ℝ⦄ ⦃o₀ : ℝ × ℝ⦄, Tendsto o atTop (𝓝 o₀) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        K k (w + equivRealProdCLM.symm (o k)) x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s → J k (endChart q (q.endSign * s, t) + o k) x = Jq t x) →
      (∀ k (ζ : ℝ × ℝ), max T 0 < ζ.1 → positiveEndChart q ζ + o k ∈ thricePuncturedSphereReal) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      ∀ m : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) N) ∧
        (∀ y ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' endWindow T b \ Z,
          ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
            (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) x ≤ A) ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v atTop
          ((fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + o₀) '' endWindow T b \ Z) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart
      (T₀ := T) hH hHs hJq hJt he he_inj hc hJc hL
      (D := Icc (T + 1) (T + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
      (t₀ := (bif b then 1 / 2 else 0) - 1 / 2)
      (fun z hz ↦ by
        have hw := endWindow_closed_subset_Ioi_prod_Ioo le_rfl b hz
        exact ⟨max_lt hw.1 (hT.trans_le hz.1.1), hw.2⟩)
  refine ⟨δ, hδ, fun K J u E o o₀ ho hKH hJe hTo hu hfl hE m ↦ ?_⟩
  -- Read the end in its end chart moved by the offsets: the translates `uₖ(· + oₖ)` solve the
  -- Floer equation on `S - oₖ`, which contains the end.
  obtain ⟨φ, hφ, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv
    (K := fun k w ↦ K k (w + equivRealProdCLM.symm (o k))) (J := fun k z ↦ J k (z + o k))
    (Ω := endWindow T b) (U := fun k ↦ (· + o k) ⁻¹' thricePuncturedSphereReal)
    (u := fun k z ↦ u k (z + o k)) (R := fun _ ↦ (m : ℝ)) hKH hJe
    (isOpen_endWindow _ b) (endWindow_subset_Icc_prod_Icc _ b) (fun _ ↦ Nat.cast_nonneg m)
    (fun k ↦ isOpen_thricePuncturedSphereReal.preimage (continuous_id.add continuous_const))
    hTo
    (fun k ↦ (hu k).comp (contMDiff_id.add contMDiff_const).contMDiffOn fun _ hw ↦ hw)
    (fun k z hz ↦ by
      have ht := ω.perturbedMFDeriv_comp_add_right (fun w x ↦ K k (equivRealProdCLM.symm w) x 1)
        (fun w x ↦ K k (equivRealProdCLM.symm w) x Complex.I) (u k) (o k) z
      simp only [map_add] at ht
      rw [ht]
      exact hfl _ _ hz)
    (le_max_right E 0) (fun k ↦ by
      have ht := ω.lintegral_floerEnergyDensity_comp_add_right
        (fun w x ↦ K k (equivRealProdCLM.symm w) x 1)
        (fun w x ↦ K k (equivRealProdCLM.symm w) x Complex.I) (u k) (o k) thricePuncturedSphereReal
      simp only [map_add] at ht
      exact ht.trans_le ((hE k).trans (ENNReal.ofReal_le_ofReal (le_max_left E 0))))
  -- Then move the convergence and the concentration back along the offsets.
  have h := concentration_and_tendstoLocallyUniformlyOn_window_some (K := K) (u := u) (o := o)
    (φ := φ) (δ := δ) (ho.comp hφ.tendsto_atTop) hKH hH
    (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num))
    (fun k ↦ (hu k).mdifferentiableOn (by norm_num)) he.continuous le_rfl hT hTo m b hZΩ
    hconc hbd hv
  exact ⟨φ, hφ, _, h.1, h.2.1, h.2.2⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
