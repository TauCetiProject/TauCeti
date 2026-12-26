/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Soft
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Threshold
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.ClosedBall
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.ShrinkingAffineImage
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer solutions rescaled at a bubbling point, on the whole plane

At a point `z₀` where the energy of Floer solutions `uₙ` concentrates, the next level of the bubble
tree is the limit of the rescaled maps `u'ₙ(w) = uₙ(sₙ + εₙ w)`, for centres `sₙ → z₀` and scales
`εₙ → 0⁺`. The solutions may belong to a family: `uₙ` solves the Floer equation for data `K_p`,
`J_p` at parameters `pₙ → p₀`, as along the one-parameter families of Floer data whose moduli spaces
compactness treats over a parameter window. On each disc `B_R(0)` of the rescaled plane they
converge off finitely many points (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`), but the
subsequence and the energy threshold depend on `R`. This file passes to the whole plane, and, for
the centres and scales of a soft rescaling, extends the limit across infinity.

* **The whole plane** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete`). Along a
  diagonal subsequence (`TauCeti.extraction_forall_of_antitone`) of the subsequences given on the
  discs `B_(j+1)(0)`, the rescaled maps converge in `C¹` on the complement of a set `Z` which meets
  every compact set in finitely many points, at each of which energy concentrates. The limit `v` is
  holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and the bubbling
  point, and its area on the whole
  plane off `Z` is at most the energy bound `A`: on each disc it agrees with the limit of that disc,
  and the areas over the exhausting discs are bounded by `A`.
* **No concentration outside the unit disc** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_pos_forall_exists_pos_eventually_setIntegral_floerEnergyDensity_lt`).
  There is a threshold `δ > 0` such that, if for every `R` the energy of `uₙ` on the annulus
  `B_{εₙ R}(sₙ) \ B_{εₙ}(sₙ)` is eventually less than `δ`, no energy concentrates at a point `w₀`
  of the rescaled plane with `‖w₀‖ > 1`: the energy of `uₙ` over `B_{εₙ r}(sₙ + εₙ w₀)` is
  eventually as small as we like for small `r`. This rests on the uniform threshold of
  `IsNondegenerate.exists_pos_forall_exists_eventually_floerEnergyDensity_rescale_le`, which bounds
  the rescaled energy densities near such a point.
* **The limit across infinity** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric`). For a
  soft rescaling, which keeps the energy of these annuli below that threshold, the set `Z` lies in
  the closed unit disc, so it is finite. When the frozen structure `J_{p₀}(z₀, ·)` is a smooth
  almost complex structure, the limit `v` is then a finite-energy holomorphic plane, and it
  extends across infinity
  (`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`): it has a limit
  `q` at infinity, and its expression in the chart at infinity, filled with `q` at the pole, is
  smooth and holomorphic. So the limit is a finite-area holomorphic map of the Riemann sphere off
  the finitely many bubbling points of `Z`. For data that do not depend on a parameter this is
  `IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq`, the case of the
  one-point parameter space `Unit`, from which the levels of the bubble tree at a bubbling point of
  fixed data are built.

As elsewhere for maps of `ℝ × ℝ`, balls are taken for its sup norm, so the closed unit disc is a
square. The removal of the singularities of the limit at the points of `Z`, and the energy lost in
the neck between the bubble and its attachment point, are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point) and
  the proof of Theorem 5.3.1 (the limit of the softly rescaled curves on the whole plane, and its
  extension to a sphere).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M}

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### Energy concentration at a mass point -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- A point `z` of the rescaled plane at which, for small `r > 0`, the energies of `uₙ` over the
discs `B_{εₙ r}(sₙ + εₙ z)` converge to a mass `m ≥ δ > 0` plus a nonnegative amount is a point
where energy at least `δ / 2` concentrates, at every radius. -/
private theorem eventually_le_setIntegral_floerEnergyDensity_ball (hω : ω.IsNondegenerate)
    {z₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {p : ℕ → P}
    (hJt : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      (hω.symplecticFormAt x).Tames (J (p n) z x))
    {u : ℕ → ℝ × ℝ → M} {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ}
    (hfl : ∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ))
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hs : Tendsto s atTop (𝓝 z₀)) {z : ℝ × ℝ} {m δ : ℝ}
    {a : ℝ → ℝ} (hδ : 0 < δ) (hδm : δ ≤ m)
    (h : ∀ᶠ r in 𝓝[>] 0, 0 ≤ a r ∧ Tendsto (fun n ↦ ∫ y in ball (s n + ε n • z) (ε n * r),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop (𝓝 (m + a r))) :
    ∀ r > 0, ∀ᶠ n in atTop, δ / 2 ≤ ∫ y in ball (s n + ε n • z) (ε n * r),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
  intro r hr
  obtain ⟨r', ⟨ha, hlim⟩, hr'⟩ := (h.and (Ioo_mem_nhdsGT hr)).exists
  -- Eventually the energy over the smaller disc of radius `r'` exceeds `δ / 2`, and the disc of
  -- radius `r` lies in `B_ρ(z₀)`.
  have h1 : ∀ᶠ n in atTop, δ / 2 < ∫ y in ball (s n + ε n • z) (ε n * r'),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := (tendsto_order.1 hlim).1 _ (by linarith)
  have h2 := (isCompact_closedBall z r).eventually_forall_add_smul_mem_of_tendsto hs
    (tendsto_nhds_of_tendsto_nhdsWithin hε) (ball_mem_nhds z₀ hρ)
  filter_upwards [h1, h2, hε self_mem_nhdsWithin, hJt] with n hn hsub (hεn : 0 < ε n) hJn
  have hball : ball (s n + ε n • z) (ε n * r) ⊆ ball z₀ ρ := by
    rw [← image_add_smul_ball hεn]
    exact image_subset_iff.2 fun w hw ↦ hsub w (ball_subset_closedBall hw)
  refine hn.le.trans (setIntegral_mono_set ((hint n).mono_set hball) ?_
    (ball_subset_ball (mul_le_mul_of_nonneg_left hr'.2.le hεn.le)).eventuallySubset)
  exact (ae_restrict_iff' measurableSet_ball).2 <| .of_forall fun y hy ↦
    floerEnergyDensity_nonneg hω (hJn y (ball_subset_closedBall (hball hy)) _) (hfl n y (hball hy))

/-! ### Convergence on a window -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The convergence of the rescaled maps `u'ₙ(w) = uₙ(sₙ + εₙ w)` of solutions for the data at
parameters `pₙ` on the window `B_R(0)` along a filter `l` of indices, off a finite set `Z` at whose
points energy at least `δ` concentrates, to a `C¹` map `v`, holomorphic for `J_{p₀}(z₀, ·)` and of
area at most `A` over `B_R(0) \ Z`. -/
private def IsWindowLimit (ω : SmoothTwoForm I M)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : P → ℝ × ℝ → M → ℝ) (e : M → F) (p : ℕ → P) (p₀ : P) (z₀ : ℝ × ℝ)
    (u : ℕ → ℝ × ℝ → M) (s : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (A δ R : ℝ) (l : Filter ℕ) : Prop :=
  ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
    (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in l, δ ≤ ∫ y in ball (s n + ε n • z) (ε n * r),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball 0 R \ ↑Z) ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u n (s n + ε n • w)) (e ∘ v) l
      (ball 0 R \ ↑Z) ∧
    (∀ y ∈ ball 0 R \ ↑Z, Tendsto (fun n ↦ u n (s n + ε n • y)) l (𝓝 (v y))) ∧
    (∀ α, TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u n (s n + ε n • w)))
      (fderiv ℝ (extChartAt I α ∘ v)) l ((ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
    (∀ y ∈ ball 0 R \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ z₀ (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z) ∧
    ∫ y in ball 0 R \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NormedSpace ℝ F] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Convergence on a window passes to finer filters, such as those of subsequences. -/
private theorem IsWindowLimit.mono {e : M → F} {p : ℕ → P} {p₀ : P} {z₀ : ℝ × ℝ}
    {u : ℕ → ℝ × ℝ → M} {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {A δ R : ℝ} {l l' : Filter ℕ} (hl : l' ≤ l)
    (h : IsWindowLimit ω J Ks Kt e p p₀ z₀ u s ε A δ R l) :
    IsWindowLimit ω J Ks Kt e p p₀ z₀ u s ε A δ R l' := by
  obtain ⟨Z, v, hc, hC, hlim, hpt, hd, hhol, hint, hA⟩ := h
  exact ⟨Z, v, fun z hz r hr ↦ hl (hc z hz r hr), hC, hlim.comp_tendsto (tendsto_id'.2 hl),
    fun y hy ↦ (hpt y hy).mono_left hl, fun α ↦ (hd α).comp_tendsto (tendsto_id'.2 hl), hhol,
    hint, hA⟩

section Compactness

variable [CompactSpace M]

/-- **Convergence of the rescaled maps on a window, along a further subsequence of any
subsequence.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for the window `B_R(0)`, with its threshold `δ`,
every subsequence `ψ` of a sequence of rescaled Floer solutions, for data at parameters
`pₙ → p₀`, has a further subsequence along which they converge on `B_R(0)` off finitely many
points, at each of which energy at least `δ / 2` concentrates. -/
private theorem IsNondegenerate.exists_pos_forall_exists_isWindowLimit (hω : ω.IsNondegenerate)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ R : ℝ} (hW : IsOpen W)
    (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hR : 0 < R) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃A : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) → Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        IsWindowLimit ω J Ks Kt e p p₀ z₀ u s ε A (δ / 2) R (map (ψ ∘ ψ') atTop) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric he
      he_inj hW hC hρ hR hCW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun p u ε s A hu hfl hint hA hp hε hs ψ hψ ↦ ?_⟩
  have hψt := hψ.tendsto_atTop
  obtain ⟨φ, Z, v, m, hφ, hZR, hδm, hvC, hlim, hpt, hd, hhol, hintv, hm, hmE⟩ :=
    h (p := p ∘ ψ) (u := u ∘ ψ) (ε := ε ∘ ψ) (s := s ∘ ψ) (fun n ↦ hu _) (fun n ↦ hfl _)
      (fun n ↦ hint _) (fun n ↦ hA _) (hp.comp hψt) (hε.comp hψt) (hs.comp hψt)
  refine ⟨φ, hφ, Z, v, fun z hz r hr ↦ eventually_map.2 ?_, hvC,
    tendstoLocallyUniformlyOn_map_iff.2 hlim, fun y hy ↦ tendsto_map'_iff.2 (hpt y hy),
    fun α ↦ tendstoLocallyUniformlyOn_map_iff.2 (hd α), hhol, hintv,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun z hz ↦ hδ.le.trans (hδm z hz))).trans hmE⟩
  -- Near `z` the punctured discs avoid the other points of `Z`, so the area of `v` there is
  -- nonnegative.
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.isOpen_iff.1
    (isOpen_ball.sdiff (Z.erase z).finite_toSet.isClosed) z ⟨hZR hz, by simp⟩
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    refine setIntegral_nonneg (measurableSet_ball.diff (measurableSet_singleton z)) fun y hy ↦ ?_
    obtain ⟨hyR, hyZ⟩ := hr₀s (ball_subset_ball hr.2.le hy.1)
    exact floerEnergyDensity_nonneg hω
      (hJt p₀ (mem_of_mem_nhds hC) z₀ (mem_closedBall_self hρ.le) _) (hhol y
      ⟨hyR, fun h ↦ hyZ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by simpa using hy.2, h⟩))⟩)
  have hφt := hψt.comp hφ.tendsto_atTop
  exact eventually_le_setIntegral_floerEnergyDensity_ball hω hρ
    (((hp.comp hφt).eventually hC).mono fun n hn ↦ hJt _ hn)
    (u := fun n ↦ u (ψ (φ n))) (fun n ↦ hfl _) (fun n ↦ hint _) (hε.comp hφt) (hs.comp hφt) hδ
    (hδm z hz) ((hm z hz).and hpos |>.mono fun _ h ↦ ⟨h.2, h.1⟩) r hr

/-! ### The whole plane -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The area of the limit on the whole plane off the bubbling points, from the windows: if `v`
agrees on each window `B_(j+1)(0) \ Zⱼ`, `Zⱼ` finite, with a holomorphic map `vⱼ` of area at most
`A` there, then the area of `v` on the union of these sets is at most `A`. -/
private theorem integrableOn_and_setIntegral_floerEnergyDensity_iUnion_le
    (hω : ω.IsNondegenerate) {J₀ : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀ x)) {Zw : ℕ → Finset (ℝ × ℝ)}
    {vw : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {A : ℝ} (hA0 : 0 ≤ A)
    (hv : ∀ j : ℕ, EqOn v (vw j) (ball 0 ((j : ℝ) + 1) \ ↑(Zw j)))
    (hhol : ∀ j : ℕ, ∀ y ∈ ball 0 ((j : ℝ) + 1) \ ↑(Zw j), IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J₀ (vw j y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j) y).toLinearMap)
    (hint : ∀ j : ℕ, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j))
      (ball 0 ((j : ℝ) + 1) \ ↑(Zw j)))
    (hA : ∀ j : ℕ, ∫ y in ball 0 ((j : ℝ) + 1) \ ↑(Zw j),
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j) y ≤ A) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
        (⋃ j : ℕ, ball 0 ((j : ℝ) + 1) \ ↑(Zw j)) ∧
      ∫ y in ⋃ j : ℕ, ball 0 ((j : ℝ) + 1) \ ↑(Zw j),
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A := by
  set G : ℕ → Set (ℝ × ℝ) := fun j ↦ ball 0 ((j : ℝ) + 1) \ ↑(Zw j)
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  have hGo (j : ℕ) : IsOpen (G j) := isOpen_ball.sdiff (Zw j).finite_toSet.isClosed
  -- On each window the area density of `v` is that of `vⱼ`, which is nonnegative.
  have hf (j : ℕ) : EqOn f (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j)) (G j) :=
    fun y hy ↦ floerEnergyDensity_congr_of_eventuallyEq ω _ _
      (eventuallyEq_of_mem ((hGo j).mem_nhds hy) (hv j))
  have hf0 (j : ℕ) : ∀ y ∈ G j, 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j) y :=
    fun y hy ↦ floerEnergyDensity_nonneg hω (hJ₀ _) (hhol j y hy)
  refine integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le
    (AEStronglyMeasurable.iUnion fun j ↦ (hint j).1.congr
      ((ae_restrict_iff' (hGo j).measurableSet).2 (.of_forall fun y hy ↦ (hf j hy).symm)))
    (fun y hy ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact (hf j hj).trans_ge (hf0 j y hj)) subset_rfl hA0 ?_
  -- The union is exhausted by its parts in the discs `B_(j+1)(0)`, each of which lies in the
  -- window `j` up to the finite set `Zⱼ`.
  have hT : (⋃ j, G j) = ⋃ j : ℕ, ball (0 : ℝ × ℝ) ((j : ℝ) + 1) ∩ ⋃ k, G k := by
    rw [← iUnion_inter, iUnion_ball_nat_succ, univ_inter]
  rw [hT, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij ↦
    inter_subset_inter_left _ (ball_subset_ball (by gcongr)))]
  refine iSup_le fun j ↦ ?_
  calc ∫⁻ y in ball 0 ((j : ℝ) + 1) ∩ ⋃ k, G k, ENNReal.ofReal (f y)
      ≤ ∫⁻ y in G j ∪ ↑(Zw j), ENNReal.ofReal (f y) := lintegral_mono_set fun y hy ↦
        by_cases (fun h : y ∈ (Zw j : Set (ℝ × ℝ)) ↦ Or.inr h) fun h ↦ Or.inl ⟨hy.1, h⟩
    _ ≤ (∫⁻ y in G j, ENNReal.ofReal (f y)) + ∫⁻ y in ↑(Zw j), ENNReal.ofReal (f y) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ y in G j, ENNReal.ofReal
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j) y) := by
        have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
        rw [setLIntegral_measure_zero _ _ ((Zw j).finite_toSet.measure_zero _), add_zero]
        exact setLIntegral_congr_fun (hGo j).measurableSet fun y hy ↦ by rw [hf j hy]
    _ = ENNReal.ofReal (∫ y in G j,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vw j) y) :=
        (ofReal_integral_eq_lintegral_ofReal (hint j)
          ((ae_restrict_iff' (hGo j).measurableSet).2 (.of_forall (hf0 j)))).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (hA j)

/-- **Floer solutions of a family rescaled at a point converge on the whole plane off a discrete
set.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. Let the structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}`
and `K_{t,p}` depend on a parameter `p` of a finite-dimensional normed space `P`, and, read in the
chart at every point, be jointly `C²` on `W × (extChartAt I α).target` for an open set
`W ⊆ P × (ℝ × ℝ)` containing `C × closedBall z₀ ρ`, `ρ > 0`, where `C` is a neighbourhood of `p₀`,
with `J_p(z, x)` tamed by `ω` for `p ∈ C` and `z ∈ closedBall z₀ ρ`. Let `e : M → F` be an injective
differentiable map, such as the Whitney embedding, with the structures uniformly tame with respect
to `e`, `c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, and the pushforwards `d e (X_{K_{s,p}})`,
`d e (X_{K_{t,p}})` at most `B` there.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation `(du - X_{K_{pₙ}})^{0,1} = 0` for
`J_{pₙ}`, with parameters `pₙ → p₀`, integrable energy densities of integral at most `A`, and let
`εₙ → 0⁺` and `sₙ → z₀`. Then there are a subsequence `φ`, a set `Z` of the plane meeting every
compact set in finitely many points and a map `v` such that, for the rescaled maps
`u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* at every point `z ∈ Z` energy concentrates: for some `δ > 0` and every `r > 0`, the energies of
  `u_{φ n}` over the discs `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` are eventually at least `δ`;
* off `Z` the maps `u'ₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise in
  `M`, and with their derivatives in every chart;
* `v` is `C¹` and holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and
  at `z₀`, with no perturbation, off `Z`, and its area density is integrable there, with integral
  at most `A`. -/
theorem IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {ε : ℕ → ℝ} {s : ℕ → ℝ × ℝ} {A : ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ))
    (hfl : ∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ))
    (hA : ∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A)
    (hp : Tendsto p atTop (𝓝 p₀)) (hε : Tendsto ε atTop (𝓝[>] 0)) (hs : Tendsto s atTop (𝓝 z₀)) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      (∀ C, IsCompact C → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball (s (φ n) + ε (φ n) • z)
        (ε (φ n) * r), ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Zᶜ ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
        atTop Zᶜ ∧
      (∀ y ∈ Zᶜ, Tendsto (fun n ↦ u (φ n) (s (φ n) + ε (φ n) • y)) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Zᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Zᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ z₀ (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) Zᶜ ∧
      ∫ y in Zᶜ, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A := by
  -- A diagonal subsequence converging on every window `B_(j+1)(0)`.
  choose δ hδ hwin using fun j : ℕ ↦ hω.exists_pos_forall_exists_isWindowLimit he he_inj hW hC hρ
    (R := (j : ℝ) + 1) (by positivity) hCW hJ hXs hXt hJt hc hJc hBs hBt
  obtain ⟨D, hD, hDP⟩ := extraction_forall_of_antitone
    (P := fun j l ↦ IsWindowLimit ω J Ks Kt e p p₀ z₀ u s ε A (δ j / 2) ((j : ℝ) + 1) l)
    (fun j _ _ hl h ↦ h.mono hl) fun j ψ hψ ↦ hwin j hu hfl hint hA hp hε hs ψ hψ
  choose Zw vw hconc hvwC hlim hpt hd hhol hintv hAv using hDP
  set G : ℕ → Set (ℝ × ℝ) := fun j ↦ ball 0 ((j : ℝ) + 1) \ ↑(Zw j)
  have hGo (j : ℕ) : IsOpen (G j) := isOpen_ball.sdiff (Zw j).finite_toSet.isClosed
  -- `M` is Hausdorff, as `e` is a continuous injection, so the pointwise limit `v` is the limit of
  -- every window on that window.
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  have : Nonempty M := ⟨u 0 0⟩
  set v : ℝ × ℝ → M := fun y ↦ limUnder (map D atTop) fun n ↦ u n (s n + ε n • y)
  have hv (j : ℕ) : EqOn v (vw j) (G j) := fun y hy ↦ (hpt j y hy).limUnder_eq
  have hvG (j : ℕ) {y : ℝ × ℝ} (hy : y ∈ G j) : v =ᶠ[𝓝 y] vw j :=
    eventuallyEq_of_mem ((hGo j).mem_nhds hy) (hv j)
  have hvC (j : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (G j) := (hvwC j).congr (hv j)
  -- The energies are nonnegative once the parameters lie in `C`, so `A ≥ 0`.
  obtain ⟨N, hN⟩ := (hp.eventually hC).exists
  have hA0 : 0 ≤ A := (setIntegral_nonneg measurableSet_ball fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt _ hN y (ball_subset_closedBall hy) _) (hfl N y hy)).trans
      (hA N)
  obtain ⟨hintZ, hAZ⟩ := integrableOn_and_setIntegral_floerEnergyDensity_iUnion_le hω
    (hJt p₀ (mem_of_mem_nhds hC) z₀ (mem_closedBall_self hρ.le)) hA0 hv hhol hintv hAv
  refine ⟨D, (⋃ j, G j)ᶜ, v, ?_⟩
  simp only [compl_compl]
  refine ⟨hD, fun K hK ↦ ?_, fun z hz ↦ ?_, fun y hy ↦ ?_,
    tendstoLocallyUniformlyOn_map_iff.1 (tendstoLocallyUniformlyOn_iUnion hGo fun j ↦
      (hlim j).congr_right fun y hy ↦ congrArg e (hv j hy).symm), fun y hy ↦ ?_,
    fun α ↦ tendstoLocallyUniformlyOn_map_iff.1 (tendstoLocallyUniformlyOn_fderiv_extChartAt_iUnion
      hGo hv (fun j ↦ (hvC j).continuousOn) fun j ↦ hd j α), fun y hy ↦ ?_, hintZ, hAZ⟩
  · -- A compact set lies in some window, so it only meets the bubbling points of that window.
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ × ℝ)
    obtain ⟨j, hj⟩ := exists_nat_ge r
    exact (Zw j).finite_toSet.subset fun y hy ↦ by_contra fun hyZ ↦
      hy.1 (mem_iUnion.2 ⟨j, ball_subset_ball (by linarith) (hr hy.2), hyZ⟩)
  · -- Energy concentrates at a bubbling point within a window containing it.
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    have hzj : z ∈ Zw j := by_contra fun h ↦
      hz (mem_iUnion.2 ⟨j, mem_ball_zero_iff.2 (by linarith), h⟩)
    exact ⟨δ j / 2, half_pos (hδ j), fun r hr ↦ eventually_map.1 (hconc j z hzj r hr)⟩
  -- The remaining statements are local, so they follow from those of a window containing `y`.
  all_goals obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  · exact ((hvC j).contMDiffAt ((hGo j).mem_nhds hj)).contMDiffWithinAt
  · exact hv j hj ▸ tendsto_map'_iff.1 (hpt j y hj)
  · exact isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq ω _ _ (hvG j hj) (hhol j y hj)

/-! ### No concentration outside the unit disc -/

/-- **Softly rescaled Floer solutions of a family concentrate no energy outside the closed unit
disc.** Under the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` there is a
threshold `δ > 0` with the following property. Let `uₙ` be `C³` solutions on `B_ρ(z₀)` of the Floer
equation for the data at parameters `pₙ → p₀`, with integrable energy densities, let `εₙ → 0⁺` and
`sₙ → z₀`, and suppose that for every `R` the energy of `uₙ` on the annulus
`B_{εₙ R}(sₙ) \ B_{εₙ}(sₙ)` is eventually less than `δ`. Then at every point `w₀` of the rescaled
plane with `‖w₀‖ > 1` no energy concentrates: for every `δ' > 0` there is `r > 0` such that
eventually the energy of `uₙ` over the disc `B_{εₙ r}(sₙ + εₙ w₀)` is less than `δ'`.

The soft rescaling provides such centres and scales when the mass at `z₀` minus the part of it kept
in the unit disc is less than `δ`, at a bubbling point of the solutions themselves or of an already
rescaled sequence. -/
theorem IsNondegenerate.exists_pos_forall_exists_pos_eventually_setIntegral_floerEnergyDensity_lt
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      Tendsto p atTop (𝓝 p₀) → Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
      (∀ R, ∀ᶠ n in atTop, ∫ y in ball (s n) (ε n * R) \ ball (s n) (ε n),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y < δ) →
      ∀ w₀ : ℝ × ℝ, 1 < ‖w₀‖ → ∀ δ' > 0, ∃ r > 0, ∀ᶠ n in atTop,
        ∫ y in ball (s n + ε n • w₀) (ε n * r),
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y < δ' := by
  -- The uniform threshold for the rescaled solutions of the family.
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_eventually_floerEnergyDensity_rescale_le he
    he_inj hW hC (closedBall_mem_nhds z₀ hρ) hCW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun p u ε s hu hfl hint hp hε hs hE w₀ hw₀ δ' hδ' ↦ ?_⟩
  -- Near `w₀` the rescaled energy densities are eventually at most `A`.
  obtain ⟨r, hr, A, hA⟩ := h (p := p) (u := u) (z := s) (ε := ε) isOpen_ball
    (mem_ball_self hρ) ball_subset_closedBall hu hfl hint hp hs hε hE w₀ hw₀
  -- Choose a radius `t < r` for which `max A 0 • vol (closedBall w₀ t) < δ'`.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set V := volume.real (ball (0 : ℝ × ℝ) 1)
  have hk : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hcont : Continuous fun t : ℝ ↦ max A 0 * (t ^ 2 * V) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ max A 0 * (t ^ 2 * V)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
  obtain ⟨t, ht, htr⟩ := (((tendsto_order.1 hlim).2 δ' hδ').and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨t, htr.1, ?_⟩
  have hmem := (isCompact_closedBall w₀ r).eventually_forall_add_smul_mem_of_tendsto hs
    (tendsto_nhds_of_tendsto_nhdsWithin hε) (ball_mem_nhds z₀ hρ)
  filter_upwards [hA, hmem, hε self_mem_nhdsWithin, hp.eventually hC] with n hAn hmemn
    (hεn : 0 < ε n) hpn
  -- The energy of `uₙ` over the disc is the rescaled energy over `B_t(w₀)`, bounded pointwise.
  rw [← ω.setIntegral_floerEnergyDensity_rescale_ball hεn w₀ t]
  simp_rw [floerEnergyDensity_rescale]
  have hbd : ∀ v ∈ ball w₀ t,
      ‖ε n ^ 2 * ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (s n + ε n • v)‖ ≤
        max A 0 := fun v hv ↦ by
    have hv' : v ∈ ball w₀ r := ball_subset_ball htr.2.le hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (floerEnergyDensity_nonneg hω
      (hJt _ hpn _ (ball_subset_closedBall (hmemn v (ball_subset_closedBall hv'))) _)
      (hfl n _ (hmemn v (ball_subset_closedBall hv')))))]
    exact (hAn v hv').trans (le_max_left _ _)
  calc ∫ v in ball w₀ t, ε n ^ 2 * ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (s n + ε n • v)
      ≤ max A 0 * volume.real (ball w₀ t) :=
        (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hbd)
    _ ≤ max A 0 * (t ^ 2 * V) := by
        gcongr
        rw [← hk, ← Measure.addHaar_real_closedBall _ w₀ htr.1.le]
        exact measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne
    _ < δ' := ht

/-! ### The limit across infinity -/

/-- **Softly rescaled Floer solutions of a family converge to a holomorphic map extending across
infinity.** Under the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete`, let the
structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and at `z₀` be a smooth almost complex
structure `J₀`. There is a threshold `δ > 0` with the following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`, let `εₙ → 0⁺` and `sₙ → z₀`,
and suppose that for every `R` the energy of `uₙ` on the annulus `B_{εₙ R}(sₙ) \ B_{εₙ}(sₙ)` is
eventually less than `δ`, as for the centres and scales of a soft rescaling at a point where the
mass minus the part of it kept in the unit disc is less than `δ`.
Then there are a subsequence `φ`, a finite set `Z` of the closed unit disc, a map `v` and a point
`q ∈ M` such that, for the rescaled maps `u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* at every point `z ∈ Z` energy concentrates: for some `δ' > 0` and every `r > 0`, the energies of
  `u_{φ n}` over the discs `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` are eventually at least `δ'`;
* off `Z` the maps `u'ₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise in
  `M`, and with their derivatives in every chart;
* `v` is `C¹` and `J₀`-holomorphic off `Z`, and its area density is integrable there, with integral
  at most `A`;
* `v` has the limit `q` at infinity, and its expression `y ↦ v(y⁻¹)` in the chart at infinity, in
  complex coordinates, filled with `q` at `0`, is smooth and `J₀`-holomorphic on the disc
  `‖y‖ < 1 / 2`.

So `v` is a finite-area `J₀`-holomorphic map of the Riemann sphere off the finitely many points of
`Z`, smooth across infinity. -/
theorem IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃A : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) → Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
      (∀ R, ∀ᶠ n in atTop, ∫ y in ball (s n) (ε n * R) \ ball (s n) (ε n),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y < δ) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M), StrictMono φ ∧
        ↑Z ⊆ closedBall (0 : ℝ × ℝ) 1 ∧
        (∀ z ∈ Z, ∃ δ' > 0, ∀ r > 0, ∀ᶠ n in atTop, δ' ≤ ∫ y in ball (s (φ n) + ε (φ n) • z)
          (ε (φ n) * r), ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
          atTop (↑Z)ᶜ ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          Tendsto (fun n ↦ u (φ n) (s (φ n) + ε (φ n) • y)) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (↑Z)ᶜ ∧
        ∫ y in (↑Z : Set (ℝ × ℝ))ᶜ, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A ∧
        Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
          (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
          (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) ∧
        ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap := by
  obtain ⟨δ, hδ, hnc⟩ :=
    hω.exists_pos_forall_exists_pos_eventually_setIntegral_floerEnergyDensity_lt he he_inj hW hC
      hρ hCW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun p u ε s A hu hfl hint hA hp hε hs hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZf, hZc, hvC, hlim, hpt, hd, hhol, hintv, hAv⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete he he_inj hW hC hρ hCW
      hJ hXs hXt hJt hc hJc hBs hBt hu hfl hint hA hp hε hs
  -- No energy concentrates outside the closed unit disc, so the bubbling points lie in it.
  have hZ1 : Z ⊆ closedBall 0 1 := fun z hz ↦ by_contra fun h ↦ by
    obtain ⟨δ', hδ', hconc⟩ := hZc z hz
    obtain ⟨r, hr, hev⟩ := hnc (fun n ↦ (hu n).of_le (by norm_cast)) hfl hint hp hε hs hE z
      (by simpa only [mem_closedBall_zero_iff, not_le] using h) δ' hδ'
    obtain ⟨n, h1, h2⟩ := ((hconc r hr).and (hφ.tendsto_atTop.eventually hev)).exists
    exact h2.not_ge h1
  have hZfin : Z.Finite := by
    simpa only [inter_eq_left.2 hZ1] using hZf _ (isCompact_closedBall 0 1)
  have hholJ₀ (y : ℝ × ℝ) (hy : y ∈ Zᶜ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap := hJ₀ (v y) ▸ hhol y hy
  -- Outside the disc of complex radius `2` the limit is a finite-area `J₀`-holomorphic map, so it
  -- extends across infinity.
  have hext : Complex.equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) 2)ᶜ ⊆ Zᶜ :=
    fun y hy hyZ ↦ hy (mem_closedBall_zero_iff.2 ((norm_equivRealProdCLM_symm_le_two_mul y).trans
      (by linarith [mem_closedBall_zero_iff.1 (hZ1 hyZ)])))
  have hz₀ := mem_closedBall_self (x := z₀) hρ.le
  have hp₀ := mem_of_mem_nhds hC
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨q, hq, hqC, hqhol⟩ := hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀
    (fun x ↦ hJ₀ x ▸ hJt p₀ hp₀ z₀ hz₀ x) (hvC.mono hext) (fun y hy ↦ hholJ₀ y (hext hy))
    (funext (floerEnergyDensity_zero ω v) ▸ hintv.mono_set hext)
  obtain ⟨Zf, rfl⟩ := hZfin.exists_finset_coe
  exact ⟨φ, Zf, v, q, hφ, hZ1, hZc, hvC, hlim, hpt, hd, hholJ₀, hintv, hAv, hq,
    hqC, hqhol⟩

end Compactness

end Parametric

section Fixed

variable [CompactSpace M] {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}

/-- **Softly rescaled Floer solutions converge to a holomorphic map extending across infinity.**
Let the data `J`, `K_s`, `K_t`, the open set `U ⊇ closedBall z₀ ρ` and the map `e : M → F` be as in
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`, and
let the structure `J(z₀, ·)` frozen at `z₀` be a smooth almost complex structure `J₀`. There is a
threshold `δ > 0` such that smooth solutions `uₙ` on `B_ρ(z₀)` of energy at most `A`, rescaled at
centres `sₙ → z₀` by scales `εₙ → 0⁺` with energy less than `δ` on every annulus
`B_{εₙ R}(sₙ) \ B_{εₙ}(sₙ)` eventually, converge along a subsequence, off a finite set `Z` of the
closed unit disc at whose points energy concentrates, to a `J₀`-holomorphic map `v` of area at
most `A` with a limit `q` at infinity, smooth and `J₀`-holomorphic across infinity in the chart
`y ↦ v(y⁻¹)` filled with `q` at `0`.

This is the case of a one-point parameter space of
`IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric`. -/
theorem IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) (hU : IsOpen U) {z₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρU : closedBall z₀ ρ ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃A : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity Ks Kt (u n) y ≤ A) →
      Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
      (∀ R, ∀ᶠ n in atTop, ∫ y in ball (s n) (ε n * R) \ ball (s n) (ε n),
        ω.floerEnergyDensity Ks Kt (u n) y < δ) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M), StrictMono φ ∧
        ↑Z ⊆ closedBall (0 : ℝ × ℝ) 1 ∧
        (∀ z ∈ Z, ∃ δ' > 0, ∀ r > 0, ∀ᶠ n in atTop, δ' ≤ ∫ y in ball (s (φ n) + ε (φ n) • z)
          (ε (φ n) * r), ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
          atTop (↑Z)ᶜ ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          Tendsto (fun n ↦ u (φ n) (s (φ n) + ε (φ n) • y)) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (↑Z)ᶜ ∧
        ∫ y in (↑Z : Set (ℝ × ℝ))ᶜ, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A ∧
        Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
          (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
          (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) ∧
        ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap := by
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric
      (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p₀ := ()) he he_inj
      (isOpen_univ.prod hU) univ_mem hρ (prod_mono subset_rfl hρU)
      (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
      (fun _ _ ↦ hJt) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs) (fun _ _ ↦ hBt) J₀ hJ₀
  exact ⟨δ, hδ, fun u ε s A hu hfl hint hA hε hs hE ↦
    h (p := fun _ ↦ ()) hu hfl hint hA tendsto_const_nhds hε hs hE⟩

end Fixed

end TauCeti.SmoothTwoForm
