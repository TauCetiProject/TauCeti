/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.Stable.Existence
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithGradient

/-!
# Density of Morse–Smale metrics

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `g` a smooth Riemannian
metric whose negative gradient field `-grad_g f` is a pseudo-gradient adapted to `f`: it is linear
in a Morse chart near each critical point. This file proves that `g` is a limit, in the `C^∞`
topology, of metrics whose negative gradient fields are Morse–Smale
(`TauCeti.IsMorse.mem_closure_setOf_isMorseSmale`).

The approximation is relative. Let `C` be a finite set of regular values of `f` with one of them
between any two different critical values. Then the metric needs to be changed only at the points
whose value is arbitrarily near `C`
(`TauCeti.IsMorse.exists_mem_isMorseSmale_inner_eq_of_notMem`). So if `S` is a closed set which
is a neighbourhood of every critical point and does not meet the levels in `C`, then the Morse–Smale
metrics are dense among the metrics equal to `g` on `S`
(`TauCeti.IsMorse.dense_setOf_isMorseSmale_fixedOn`). For instance `g` can be
Euclidean in Morse charts on `S`. Those metrics form a Baire space
(`Bundle.ContMDiffRiemannianMetric.baireSpace_fixedOn`), in which generic metrics can be sought.

## The proof

The levels in `C` are treated one at a time. For one level `c` there is a smooth
finite-dimensional family `Y s` of adapted pseudo-gradients, equal to `-grad_g f` for `s = s₀` and
away from the level, which for a dense set of parameters satisfies the Morse–Smale condition across
`c` and does not lose it across other levels
(`TauCeti.IsAdaptedPseudoGradient.exists_contMDiff_family_isMorseSmaleAcross`). Over the regular
points each `Y s` is the negative gradient of `f` for an explicit metric `g s`, which is `g` where
`Y s = -grad_g f` (`Bundle.ContMDiffRiemannianMetric.withGradientOn`). It depends smoothly on `s`,
so `s ↦ g s` is continuous for the `C^∞` topology and `g s₀ = g`. Hence `g s` is as near to `g` as
desired for some `s` in the dense set.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5, for the modification near one level at a time.
-/

public section

open Bundle Bundle.ContMDiffRiemannianMetric Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.MetricCInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace TauCeti

variable {g g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **Adaptedness depends only on the metric near the critical points.** If the negative gradient
of the smooth function `f` for the metric `g₀` is adapted to `f`, and `S` is a neighbourhood of
every critical point, then the negative gradient of `f` is adapted for every metric equal to `g₀`
on `S`. -/
theorem isAdaptedPseudoGradient_neg_mgradient_of_mem_fixedOn (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {S : Set M} (hS : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → S ∈ 𝓝 x)
    (hg₀ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    (hg : g ∈ fixedOn g₀ S) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y := by
  obtain ⟨X₀, hX₀, hinner⟩ : ∃ X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsAdaptedPseudoGradient f X₀ ∧
        ∀ y w, g₀.inner y (X₀ y) w = -mvfderiv 𝓘(ℝ, E) f y w :=
    ⟨_, hg₀, inner_neg_mgradient_apply g₀ f⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := .of_le (n := ∞) (by simp)
  refine .of_eventuallyEq (Manifold.contMDiff_neg_mgradient (n := ∞) hf) (fun x hx ↦ ?_)
    fun x hx ↦ ⟨X₀, hX₀, ?_⟩
  · rw [Manifold.mvfderiv_apply_neg_mgradient, neg_lt_zero]
    refine pow_pos (norm_pos_iff.2 ?_) 2
    rwa [ne_eq, Manifold.mgradient_eq_zero_iff, mvfderiv_eq_zero_iff]
  · filter_upwards [hS x hx] with y hy
    exact g.neg_mgradient_eq_of_inner_eq_neg_mvfderiv fun w ↦ by
      rw [mem_fixedOn.1 hg y hy, hinner]

variable [CompactSpace M] [T2Space M]

/-- **The Morse–Smale condition across one level, for metrics near a given one.** Let `X` be adapted
to `f` and equal to `-grad_g f`. In every neighbourhood of `g` there is a metric, equal to `g` at
the points whose value is not near the regular value `c`, whose negative gradient satisfies the
Morse–Smale condition across `c` and across every level across which `X` does. -/
private theorem IsMorse.exists_mem_isMorseSmaleAcross (hf : IsMorse 𝓘(ℝ, E) f)
    (hX : IsAdaptedPseudoGradient f X) (hgX : ∀ y w, g.inner y (X y) w = -mvfderiv 𝓘(ℝ, E) f y w)
    {c : ℝ} (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) {V : Set ℝ} (hV : V ∈ 𝓝 c)
    {W : Set (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))}
    (hW : W ∈ 𝓝 g) :
    ∃ g' ∈ W, (∀ x, f x ∉ V → g'.inner x = g.inner x) ∧
      ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hY : IsAdaptedPseudoGradient f Y),
        (∀ y w, g'.inner y (Y y) w = -mvfderiv 𝓘(ℝ, E) f y w) ∧ hY.IsMorseSmaleAcross c ∧
        ∀ d, hX.IsMorseSmaleAcross d → hY.IsMorseSmaleAcross d := by
  obtain ⟨δ, hδ, hδV, hδreg⟩ := hf.exists_closedBall_subset_forall_mfderiv_ne_zero hc hV
  obtain ⟨k, Y, s₀, hY₀, hYs, hYX, hY, hYd⟩ :=
    hX.exists_contMDiff_family_isMorseSmaleAcross hf hc (Metric.closedBall_mem_nhds c hδ)
  -- Over the open set `U` of regular points, `Y s` is made the negative gradient.
  have hU : IsOpen {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}ᶜ :=
    hf.finite_setOf_mfderiv_eq_zero.isClosed.isOpen_compl
  have hK : IsClosed (f ⁻¹' Metric.closedBall c δ) :=
    Metric.isClosed_closedBall.preimage hf.contMDiff.continuous
  have hKU : f ⁻¹' Metric.closedBall c δ ⊆ {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}ᶜ :=
    fun x hx ↦ hδreg x hx
  have hα := ((hf.contMDiff.of_le (n := ∞) (m := ∞ + 1)
    (by simp)).contMDiff_totalSpaceMk_mvfderiv.neg_section).contMDiffOn
      (s := {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}ᶜ)
  have hYpos (s) (y : M) (hy : y ∈ {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}ᶜ) :
      0 < (-mvfderiv 𝓘(ℝ, E) f) y (Y s y) := neg_pos.2 ((hY s).mvfderiv_apply_lt_zero y hy)
  have hYg (s) (y : M) (hy : f y ∉ Metric.closedBall c δ) (w : TangentSpace 𝓘(ℝ, E) y) :
      g.inner y (Y s y) w = (-mvfderiv 𝓘(ℝ, E) f) y w := by
    rw [hYX s y hy, hgX, Pi.neg_apply, neg_apply]
  let G (s : Fin k → ℝ) := g.withGradientOn (-mvfderiv 𝓘(ℝ, E) f) (Y s) hU hK hKU hα
    (hY s).contMDiff.contMDiffOn (hYpos s) fun y hy ↦ hYg s y hy.2
  have hG : Continuous G := continuous_chartCInftyTopology_of_contMDiff
    (I' := 𝓘(ℝ, Fin k → ℝ)) (contMDiff_withGradientOn_family hYs.contMDiffOn
      (fun s ↦ (hY s).contMDiff.contMDiffOn) hYpos fun s y hy ↦ hYg s y hy.2)
  have hG₀ : G s₀ = g := by
    ext y v w
    by_cases hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
    · rw [withGradientOn_inner_of_notMem fun h ↦ hKU h hy]
    · rw [withGradientOn_inner_of_mem (b := y) hy, hY₀,
        ContinuousLinearMap.withGradient_eq_self fun z ↦ by
          rw [hgX, Pi.neg_apply, neg_apply]]
  obtain ⟨s, hsd, hsW⟩ := hYd.exists_mem_open (isOpen_interior.preimage hG)
    ⟨s₀, mem_interior_iff_mem_nhds.2 (hG₀ ▸ hW)⟩
  refine ⟨G s, interior_subset hsW, fun x hx ↦ withGradientOn_inner_of_notMem fun h ↦
    hx (hδV h), Y s, hY s, fun y w ↦ ?_, hsd⟩
  by_cases hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · rw [withGradientOn_inner_of_notMem fun h ↦ hKU h hy, hYg s y fun h ↦ hKU h hy,
      Pi.neg_apply, neg_apply]
  · rw [withGradientOn_inner_apply_left_self (b := y) hy, Pi.neg_apply, neg_apply]

/-- **Morse–Smale metrics near a given metric.** Let `f` be a Morse function on a compact manifold,
and `C` a finite set of regular values of `f` separating any two different critical values. Let `g`
be a smooth metric whose negative gradient field is adapted to `f`. Then in every neighbourhood `W`
of `g` for the `C^∞` topology, and for every neighbourhood `V` of `C`, there is a metric which
equals `g` at the points with value outside `V` and whose negative gradient field is a Morse–Smale
pseudo-gradient adapted to `f`. -/
theorem IsMorse.exists_mem_isMorseSmale_inner_eq_of_notMem (hf : IsMorse 𝓘(ℝ, E) f)
    (hg : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    {C V : Set ℝ} (hC : C.Finite) (hreg : ∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
    (hsep : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      (C ∩ Ioo (f b) (f a)).Nonempty) (hV : V ∈ 𝓝ˢ C)
    {W : Set (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))}
    (hW : W ∈ 𝓝 g) :
    ∃ g' ∈ W, (∀ x, f x ∉ V → g'.inner x = g.inner x) ∧
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale := by
  -- Treat the levels one at a time, staying in the interior of `W`.
  obtain ⟨g', hg'W, hg'V, Y, hY, hg'Y, hYC⟩ : ∃ g' ∈ interior W,
      (∀ x, f x ∉ V → g'.inner x = g.inner x) ∧
      ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hY : IsAdaptedPseudoGradient f Y),
        (∀ y w, g'.inner y (Y y) w = -mvfderiv 𝓘(ℝ, E) f y w) ∧
        ∀ c ∈ C, hY.IsMorseSmaleAcross c := by
    clear hsep
    rw [mem_nhdsSet_iff_forall] at hV
    induction C, hC using Set.Finite.induction_on with
    | empty => exact ⟨g, mem_interior_iff_mem_nhds.2 hW, fun _ _ ↦ rfl, _, hg,
        inner_neg_mgradient_apply g f, by simp⟩
    | @insert c D _ _ ih =>
      rw [forall_mem_insert] at hreg hV
      obtain ⟨g₁, hg₁W, hg₁V, Y, hY, hg₁Y, hYD⟩ := ih hreg.2 hV.2
      obtain ⟨g₂, hg₂W, hg₂V, Z, hZ, hg₂Z, hZc, hZd⟩ :=
        hf.exists_mem_isMorseSmaleAcross hY hg₁Y hreg.1 hV.1 (isOpen_interior.mem_nhds hg₁W)
      refine ⟨g₂, hg₂W, fun x hx ↦ (hg₂V x hx).trans (hg₁V x hx), Z, hZ, hg₂Z, ?_⟩
      rintro d (rfl | hd)
      exacts [hZc, hZd d (hYD d hd)]
  refine ⟨g', interior_subset hg'W, hg'V, ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  rw [funext fun y ↦ g'.neg_mgradient_eq_of_inner_eq_neg_mvfderiv (hg'Y y)]
  refine ⟨hY, .of_forall_isMorseSmaleAcross hf fun a b ha hb hab ↦ ?_⟩
  obtain ⟨c, hc, hcab⟩ := hsep a b ha hb hab
  exact ⟨c, hcab, hYC c hc⟩

/-- **Morse–Smale metrics are dense among the metrics fixed near the critical points.** Let `f` be a
Morse function on a compact manifold, and `C` a finite set of regular values of `f` separating any
two different critical values. Let `S` be a closed set which is a neighbourhood of every critical
point and does not meet the levels in `C`, and let `g₀` be a smooth metric whose negative gradient
field is adapted to `f`. Among the smooth metrics equal to `g₀` on `S`, those whose negative
gradient field is a Morse–Smale pseudo-gradient adapted to `f` are dense for the `C^∞` topology. -/
theorem IsMorse.dense_setOf_isMorseSmale_fixedOn (hf : IsMorse 𝓘(ℝ, E) f)
    (hg₀ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    {C : Set ℝ} (hC : C.Finite) (hreg : ∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
    (hsep : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      (C ∩ Ioo (f b) (f a)).Nonempty) {S : Set M} (hSc : IsClosed S)
    (hS : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → S ∈ 𝓝 x) (hSC : ∀ x ∈ S, f x ∉ C) :
    Dense {g : fixedOn g₀ S |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.val.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale} := by
  intro g
  refine mem_closure_iff_nhds.2 fun W hW ↦ ?_
  obtain ⟨W', hW', hW'W⟩ := mem_nhds_subtype _ _ _ |>.1 hW
  -- The values taken on `S` form a closed set disjoint from `C`.
  have hV : (f '' S)ᶜ ∈ 𝓝ˢ C :=
    (hSc.isCompact.image hf.contMDiff.continuous).isClosed.isOpen_compl.mem_nhdsSet.2
      fun c hc ⟨x, hx, hxc⟩ ↦ hSC x hx (hxc ▸ hc)
  obtain ⟨g', hg'W, hg'S, hg'⟩ := hf.exists_mem_isMorseSmale_inner_eq_of_notMem
    (isAdaptedPseudoGradient_neg_mgradient_of_mem_fixedOn hf.contMDiff hS hg₀ g.property)
    hC hreg hsep hV hW'
  exact ⟨⟨g', mem_fixedOn.2 fun x hx ↦ (hg'S x fun h ↦ h (mem_image_of_mem f hx)).trans
    (mem_fixedOn.1 g.property x hx)⟩, hW'W hg'W, hg'⟩

/-- **Every metric with adapted gradient is a limit of Morse–Smale metrics.** Let `f` be a Morse
function on a compact manifold, and `g` a smooth metric whose negative gradient field is adapted to
`f`. Then `g` is in the closure, for the `C^∞` topology, of the set of metrics whose negative
gradient field is a Morse–Smale pseudo-gradient adapted to `f`. -/
theorem IsMorse.mem_closure_setOf_isMorseSmale (hf : IsMorse 𝓘(ℝ, E) f)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y) :
    g ∈ closure {g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
        (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale} := by
  obtain ⟨C, hC, hreg, hsep⟩ := hf.exists_finite_isRegularValue_inter_Ioo_nonempty
  refine mem_closure_iff_nhds.2 fun W hW ↦ ?_
  obtain ⟨g', hg'W, -, hg'⟩ :=
    hf.exists_mem_isMorseSmale_inner_eq_of_notMem hg hC hreg hsep univ_mem hW
  exact ⟨g', hg'W, hg'⟩

end TauCeti
