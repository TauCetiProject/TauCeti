/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Corners.CornerChart
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.Bochner.Alternating
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Integrability of forms over embedded cells with corners

Let `u : V → M` be a smooth embedding of a `k`-dimensional vector space and `φ` a continuous
`k`-form on `M`. The image of `u` need not be closed, and the integral of `u^* φ` over `V` need not
converge: this depends on how the image of `u` ends in `M`. This file gives a local criterion, for
an image that closes up to a manifold with corners.

Suppose that near a point of the closure, the image of `u` is parametrized by the open orthant
`{s | 0 < s_j}` of a product `ℝ^ι × F`, by a map `G` which is defined and `C¹` in a neighbourhood of
the corner `0`. In the coordinates `s` the form becomes `G^* φ`, whose coefficient is continuous,
hence bounded, near `0`. A bounded open set of parameters `s` therefore contributes a finite
integral. The change of variables is the map `ψ` with `u ∘ ψ = G`, which is `C¹` since `u` is an
embedding. No bound on `ψ` or on its derivative is needed, and usually there is none: the points of
`V` go to infinity as `s` approaches the boundary of the orthant.

A corner chart (`TauCeti.IsCornerChartAt`) of a space `L` with a map `g : L → M` provides such a
`G`. If `L` is compact, finitely many of the resulting neighbourhoods cover it, and `u^* φ` is
integrable. This is how forms are shown to be integrable over the unstable manifolds of a
Morse–Smale pseudo-gradient, which close up to Latour cells
(`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.FiniteVolume`).

## Main results

* `TauCeti.exists_mem_nhds_integrableOn_mpullback_image`: integrability of `u^* φ` over the
  parameters of the points `G s`, for `s` near a point where `G` is `C¹`.
* `TauCeti.IsCornerChartAt.exists_mem_nhds_integrableOn_mpullback`: integrability of `u^* φ` over
  the parameters of the interior points near the centre of a corner chart.
-/

public section

open Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {k : ℕ} {φ : RoughForm I M ℝ k} {u : V → M}

/-- **Change of variables for the pullback of a form to a parametrized submanifold.** Let
`u : V → M` be a `C¹` embedding, `P` a bounded open set, and `ψ : P → V` an injective map such that
`G = u ∘ ψ` is `C¹` on `P` and the coefficient of `G^* φ` is bounded on `P`. Then the coefficient of
`u^* φ` is integrable on `ψ(P)`. -/
private theorem integrableOn_mpullback_image_of_norm_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hφ : IsSmoothForm I 0 φ)
    (hu : IsSmoothEmbedding 𝓘(ℝ, V) I 1 u) (b : Basis (Fin k) ℝ V) (A : V ≃L[ℝ] W) {G : W → M}
    {P : Set W} (hP : IsOpen P) (hPb : Bornology.IsBounded P) (hG : ContMDiffOn 𝓘(ℝ, W) I 1 G P)
    {C : ℝ} (hC : ∀ s ∈ P, ‖mpullback 𝓘(ℝ, W) I G φ s (A ∘ b)‖ ≤ C) {ψ : W → V} (hinj : InjOn ψ P)
    (hψ : ∀ s ∈ P, u (ψ s) = G s) :
    IntegrableOn (fun c ↦ mpullback 𝓘(ℝ, V) I u φ c b) (ψ '' P) b.addHaar := by
  have := b.finiteDimensional_of_finite
  -- `ψ` is `C¹` on `P`, since `u` is an embedding.
  have hψd (s : W) (hs : s ∈ P) : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, V) 1 ψ s := by
    have heq : u ∘ ψ =ᶠ[𝓝 s] G := Filter.eventually_of_mem (hP.mem_nhds hs) hψ
    have hGs := hG.contMDiffAt (hP.mem_nhds hs)
    exact (ContMDiffAt.iff_comp_isImmersionAt (hu.isImmersion.isImmersionAt _)).2
      ⟨hu.isEmbedding.continuousAt_iff.2 (hGs.continuousAt.congr heq.symm),
        hGs.congr_of_eventuallyEq heq⟩
  -- Read the parameters in `V`, through the linear isomorphism `A`.
  set Q : Set V := A ⁻¹' P
  have hQ : IsOpen Q := hP.preimage A.continuous
  have hψA (y : V) (hy : y ∈ Q) : HasFDerivAt (ψ ∘ A) (fderiv ℝ (ψ ∘ A) y) y :=
    ((hψd _ hy).contDiffAt.differentiableAt (by simp)).comp y A.differentiableAt |>.hasFDerivAt
  have himage : ψ '' P = (ψ ∘ A) '' Q := by
    rw [image_comp, image_preimage_eq _ A.surjective]
  rw [himage, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ hQ.measurableSet
    (fun y hy ↦ (hψA y hy).hasFDerivWithinAt)
    (hinj.comp A.injective.injOn (mapsTo_preimage _ _))]
  -- The integrand is, up to sign, the coefficient of `G^* φ`.
  have hval (y : V) (hy : y ∈ Q) : (fderiv ℝ (ψ ∘ A) y).det *
      mpullback 𝓘(ℝ, V) I u φ ((ψ ∘ A) y) b = mpullback 𝓘(ℝ, W) I G φ (A y) (A ∘ b) := by
    have heq : G ∘ A =ᶠ[𝓝 y] u ∘ (ψ ∘ A) :=
      Filter.eventually_of_mem (hQ.mem_nhds hy) fun z hz ↦ (hψ _ hz).symm
    have hGA := mpullback_comp_apply_of_hasFDerivAt A.hasFDerivAt
      ((hG.contMDiffAt (hP.mem_nhds hy)).mdifferentiableAt one_ne_zero) φ
    have huA := mpullback_comp_apply_of_hasFDerivAt (hψA y hy)
      ((hu.isImmersion.isImmersionAt _).contMDiffAt.mdifferentiableAt one_ne_zero) φ
    rw [heq.mpullback_eq, huA] at hGA
    have h := congrArg (fun α : V [⋀^Fin k]→L[ℝ] ℝ ↦ α b) hGA
    exact (ContinuousAlternatingMap.compContinuousLinearMap_apply_basis _ b _).symm.trans h
  have hbound (y : V) (hy : y ∈ Q) :
      ‖|(fderiv ℝ (ψ ∘ A) y).det| • mpullback 𝓘(ℝ, V) I u φ ((ψ ∘ A) y) b‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, ← norm_mul, hval y hy]
    exact hC _ hy
  have hbdd : Bornology.IsBounded Q :=
    ((ContinuousLinearMap.lipschitzWith (A.symm : W →L[ℝ] V)).isBounded_image hPb).subset
      fun y hy ↦ ⟨A y, hy, A.symm_apply_apply y⟩
  have : IsFiniteMeasure (b.addHaar.restrict Q) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  refine Integrable.of_bound ?_ C ((ae_restrict_iff' hQ.measurableSet).2 (.of_forall hbound))
  exact (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_fderiv ℝ (ψ ∘ A)))).aestronglyMeasurable.smul
      (((hφ.continuous_mpullback_apply hu.isImmersion.contMDiff b).comp_continuousOn fun y hy ↦
        (hψA y hy).continuousAt.continuousWithinAt).aestronglyMeasurable hQ.measurableSet)

/-- **Integrability of a pulled back form near a point of a `C¹` parametrization.** Let `u : V → M`
be a `C¹` embedding of a `k`-dimensional space and `φ` a continuous `k`-form on `M`. Let `G : W → M`
be `C¹` at `s₀`, where `dim W = k`, and suppose that on an open set `S`, which need not contain
`s₀`, `G = u ∘ ψ` for an injective map `ψ`. Then, for a neighbourhood `U` of `s₀`, the coefficient
of `u^* φ` is integrable on `ψ(S ∩ U)`. This set of parameters need not be bounded. -/
theorem exists_mem_nhds_integrableOn_mpullback_image {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hφ : IsSmoothForm I 0 φ) (hu : IsSmoothEmbedding 𝓘(ℝ, V) I 1 u)
    (b : Basis (Fin k) ℝ V) (hW : finrank ℝ W = k) {G : W → M} {s₀ : W}
    (hG : ContMDiffAt 𝓘(ℝ, W) I 1 G s₀) {S : Set W} (hS : IsOpen S) {ψ : W → V}
    (hinj : InjOn ψ S) (hψ : ∀ s ∈ S, u (ψ s) = G s) :
    ∃ U ∈ 𝓝 s₀, IntegrableOn (fun c ↦ mpullback 𝓘(ℝ, V) I u φ c b) (ψ '' (S ∩ U)) b.addHaar := by
  have := b.finiteDimensional_of_finite
  have hV : finrank ℝ V = k := by simpa using finrank_eq_card_basis b
  let A : V ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (hV.trans hW.symm)
  -- Near `s₀` the map `G` is `C¹` and the coefficient of `G^* φ` is bounded.
  obtain ⟨U₀, hU₀, hsU₀, hGU₀⟩ : ∃ U₀, IsOpen U₀ ∧ s₀ ∈ U₀ ∧ ContMDiffOn 𝓘(ℝ, W) I 1 G U₀ := by
    obtain ⟨U₀, hU₀, h⟩ := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hG |>.exists_mem
    obtain ⟨U₁, hU₁, hU₁o, hs⟩ := mem_nhds_iff.1 hU₀
    exact ⟨U₁, hU₁o, hs, fun s hs ↦ (h s (hU₁ hs)).contMDiffWithinAt⟩
  have hcont := hφ.continuousOn_mpullback_apply hU₀ hGU₀ (A ∘ b)
  obtain ⟨U, hU, hUo, hsU⟩ := mem_nhds_iff.1 <| Filter.inter_mem (hU₀.mem_nhds hsU₀) <|
    Filter.inter_mem (Metric.ball_mem_nhds s₀ one_pos) <|
      (hcont.continuousAt (hU₀.mem_nhds hsU₀)).norm.preimage_mem_nhds
        (gt_mem_nhds (lt_add_one ‖mpullback 𝓘(ℝ, W) I G φ s₀ (A ∘ b)‖))
  exact ⟨U, hUo.mem_nhds hsU, integrableOn_mpullback_image_of_norm_le hφ hu b A (hS.inter hUo)
    (Metric.isBounded_ball.subset fun s hs ↦ (hU hs.2).2.1)
    (hGU₀.mono fun s hs ↦ (hU hs.2).1) (fun s hs ↦ (hU hs.2).2.2.le)
    (hinj.mono inter_subset_left) fun s hs ↦ hψ s hs.1⟩

/-- **Integrability of a form near a corner.** Let `L` be a space with a map `g : L → M` and `χ` a
corner chart of `L` at `w`, with coordinates in `ℝ^ι × F` of total dimension `k`. Let `N` be a set
of points of `L` which, in the chart, are those with no vanishing corner coordinate, and suppose
that `g` maps `N` injectively into the image of a `C¹` embedding `u` of a `k`-dimensional space.
Then `w` has a neighbourhood `A` such that the pullback along `u` of a continuous `k`-form is
integrable over the parameters of the points of `g(N ∩ A)`. -/
theorem IsCornerChartAt.exists_mem_nhds_integrableOn_mpullback {ι F L : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace L]
    {O : Set L} {δ : ℝ} {χ : O ≃ₜ cornerBall ι F δ} {w : L} {g : L → M} {G : (ι → ℝ) × F → M}
    (hχ : IsCornerChartAt I χ w g G) (hφ : IsSmoothForm I 0 φ)
    (hu : IsSmoothEmbedding 𝓘(ℝ, V) I 1 u) (b : Basis (Fin k) ℝ V)
    (hF : Fintype.card ι + finrank ℝ F = k) {N : Set L} (hinj : InjOn g N)
    (hN : ∀ w' : O, (w' : L) ∈ N ↔ ∀ j, (χ w').val.1 j ≠ 0) (hgN : MapsTo g N (range u)) :
    ∃ A ∈ 𝓝 w, IntegrableOn (fun c ↦ mpullback 𝓘(ℝ, V) I u φ c b)
      (u ⁻¹' (g '' (N ∩ A))) b.addHaar := by
  -- The interior of the corner ball, on which the inverse of the chart takes values in `N`.
  set S : Set ((ι → ℝ) × F) := {s | (∀ j, 0 < s.1 j)} ∩ Metric.ball 0 δ
  have hS : IsOpen S := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((continuous_apply j).comp continuous_fst)
  have hSN (s : (ι → ℝ) × F) (hs : s ∈ S) : ∃ w' : O, (χ w' : (ι → ℝ) × F) = s ∧ (w' : L) ∈ N := by
    have hs' : s ∈ cornerBall ι F δ := by
      have h := mem_ball_zero_iff.1 hs.2
      refine mem_cornerBall.2 ⟨fun j ↦ ⟨(hs.1 j).le, ?_⟩, ?_⟩
      · exact (le_abs_self _).trans_lt
          ((norm_le_pi_norm s.1 j).trans_lt ((norm_fst_le s).trans_lt h))
      · exact (dist_zero_right s.2).trans_lt ((norm_snd_le s).trans_lt h)
    refine ⟨χ.symm ⟨s, hs'⟩, by simp, (hN _).2 fun j ↦ ?_⟩
    simpa using (hs.1 j).ne'
  -- On `S` the extension `G` takes values in the image of `u`.
  have hψ (s : (ι → ℝ) × F) (hs : s ∈ S) : u (invFun u (G s)) = G s := by
    obtain ⟨w', rfl, hw'⟩ := hSN s hs
    exact invFun_eq (hχ.apply_eq w' ▸ hgN hw')
  have hinjψ : InjOn (fun s ↦ invFun u (G s)) S := fun s hs s' hs' h ↦ by
    have h' : G s = G s' := by rw [← hψ s hs, ← hψ s' hs']; exact congrArg u h
    obtain ⟨w₁, rfl, hw₁⟩ := hSN s hs
    obtain ⟨w₂, rfl, hw₂⟩ := hSN s' hs'
    rw [← hχ.apply_eq, ← hχ.apply_eq] at h'
    rw [Subtype.ext (hinj hw₁ hw₂ h')]
  obtain ⟨U, hU, hint⟩ := exists_mem_nhds_integrableOn_mpullback_image hφ hu b
    (by rw [finrank_prod, finrank_fintype_fun_eq_card, hF]) hχ.contMDiffAt hS hinjψ hψ
  -- The points of `O` with coordinates in `U` form a neighbourhood of `w`.
  have hw : (⟨w, hχ.mem⟩ : O) ∈ (fun w' : O ↦ (χ w' : (ι → ℝ) × F)) ⁻¹' interior U ∩
      (fun w' : O ↦ (χ w' : (ι → ℝ) × F)) ⁻¹' Metric.ball 0 δ := by
    simp only [mem_inter_iff, mem_preimage, hχ.apply_self]
    exact ⟨mem_interior_iff_mem_nhds.2 hU, Metric.mem_ball_self hχ.radius_pos⟩
  have hcont : Continuous fun w' : O ↦ (χ w' : (ι → ℝ) × F) :=
    continuous_subtypeVal.comp χ.continuous
  refine ⟨_, (hχ.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ((isOpen_interior.preimage
    hcont).inter (Metric.isOpen_ball.preimage hcont))).mem_nhds (mem_image_of_mem _ hw),
      hint.mono_set ?_⟩
  rintro c ⟨-, ⟨hwN, w', ⟨hwU, hwB⟩, rfl⟩, hc⟩
  refine ⟨χ w', ⟨⟨fun j ↦ ?_, hwB⟩, interior_subset hwU⟩, ?_⟩
  · exact ((mem_cornerBall.1 (χ w').property).1 j).1.lt_of_ne' ((hN w').1 hwN j)
  · simp only [← hχ.apply_eq, hc]
    exact leftInverse_invFun hu.isEmbedding.injective c

end TauCeti
