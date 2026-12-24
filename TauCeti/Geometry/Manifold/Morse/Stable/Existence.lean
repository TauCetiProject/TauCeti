/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.LevelTwist
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Splice
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph

/-!
# Existence of Morse–Smale pseudo-gradients and metrics

Let `f` be a Morse function on a compact boundaryless manifold `M`. This file proves that `f` has a
Morse–Smale pseudo-gradient (`TauCeti.IsMorse.exists_isMorseSmale`), and a smooth Riemannian metric,
Euclidean in Morse charts near the critical points, whose negative gradient field is Morse–Smale
(`TauCeti.IsMorse.exists_contMDiffRiemannianMetric_isMorseSmale`).

The result is relative. Let `X` be any pseudo-gradient adapted to `f`, and `C` a finite set of
regular values of `f` with one of them between any two different critical values. Then `X` can be
made Morse–Smale by changing it only at the points whose value is arbitrarily near `C`
(`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eq_of_notMem`). So the field is prescribed
near the critical points, and correspondingly the metric can be prescribed to be the Euclidean
metric of given Morse charts on given disjoint closed sets, such as closed balls around the critical
points, that do not meet the levels in `C`.

## The proof

The condition splits over the levels. The field `X` is Morse–Smale *across* `c`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleAcross`) if `W^u(a)` and `W^s(b)` are transverse
whenever `f b < c < f a`. Since `f` strictly decreases along trajectories, `X` is Morse–Smale once
it is so across each of a set of levels separating the critical values.

To treat one level `c`, normalize `X` so that `df(X) = -1` near it. By parametric transversality,
almost every level twist `θ` (`TauCeti.IsAdaptedPseudoGradient.levelTwist`), a diffeomorphism
preserving `f`, and preserving `X` near the level, has `W^u(a)` transverse to `θ⁻¹ W^s(b)` at the
points of the level, for all `a` and `b`. The field `Y` equal to `θ^* X` below the level and to `X`
above it is smooth and adapted to `f`. Near the level its unstable manifolds are those of `X`, and
its stable manifolds are those of `θ^* X`, that is the sets `θ⁻¹ W^s(b)`. A trajectory from above to
below the level crosses it, and transversality at one point of a trajectory gives transversality at
all its points, so `Y` is Morse–Smale across `c`. If `X` is Morse–Smale across another level `d`, so
is `Y`: for critical points both above `c` nothing has changed, and for critical points both below
`c` everything has been moved by the diffeomorphism `θ`. So the levels can be treated one after the
other.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleAcross`: the Morse–Smale condition for the pairs of
  critical points separated by a level.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_forall_isMorseSmaleAcross`: it is enough to check
  the Morse–Smale condition across levels separating the critical values.
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleAcross`: making the condition hold across one
  level by a change near that level, without destroying it across the others.
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eq_of_notMem`: every adapted pseudo-gradient
  is Morse–Smale after a change near separating regular levels.
* `TauCeti.IsMorse.exists_isMorseSmale`: every Morse function on a compact manifold has a
  Morse–Smale pseudo-gradient.
* `exists_contMDiffRiemannianMetric_isMorseSmale_inner_eq_euclideanForm`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`, and
  `TauCeti.IsMorse.exists_contMDiffRiemannianMetric_isMorseSmale`: the same for the negative
  gradient fields of smooth metrics, Euclidean on given sets or near the critical points.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5, whose proof changes the field in thin slabs near one level at a time.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, Theorem 5.2
  and Lemma 5.3 (moving the spheres in a level by an isotopy).
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c d : ℝ}

namespace IsAdaptedPseudoGradient

/-- The **Morse–Smale condition across a level** `c`, for a pseudo-gradient `X` adapted to `f`: the
unstable manifold of `a` and the stable manifold of `b` meet transversally at each common point
whenever `f b < c < f a`. -/
def IsMorseSmaleAcross (hX : IsAdaptedPseudoGradient f X) (c : ℝ) : Prop :=
  ∀ ⦃a b y : M⦄, f b < c → c < f a → y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b →
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤

/-- The unfolding of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleAcross`. -/
theorem isMorseSmaleAcross_iff (hX : IsAdaptedPseudoGradient f X) :
    hX.IsMorseSmaleAcross c ↔ ∀ ⦃a b y : M⦄, f b < c → c < f a →
      y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤ :=
  Iff.rfl

/-- A Morse–Smale pseudo-gradient satisfies the Morse–Smale condition across every level. -/
theorem IsMorseSmale.isMorseSmaleAcross {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale)
    (c : ℝ) : hX.IsMorseSmaleAcross c :=
  fun _ _ _ _ _ hy ↦ h.span_mtangentConeAt_sup_eq_top hy

/-- **The Morse–Smale condition is checked across separating levels.** If the values of any two
critical points of the Morse function `f` with different values are separated by a level across
which the adapted pseudo-gradient `X` satisfies the Morse–Smale condition, then `X` is
Morse–Smale. -/
theorem IsMorseSmale.of_forall_isMorseSmaleAcross {hX : IsAdaptedPseudoGradient f X}
    (hf : IsMorse 𝓘(ℝ, E) f)
    (h : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      ∃ c ∈ Ioo (f b) (f a), hX.IsMorseSmaleAcross c) : hX.IsMorseSmale := by
  refine .of_forall fun a b y ha hb hy ↦ ?_
  obtain rfl | hab := eq_or_ne a b
  · obtain rfl := hX.eq_of_mem_unstableSet_inter_stableSet hy
    exact hX.span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_self hf ha
  · have hlt := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hab hy
    obtain ⟨c, hc, hXc⟩ := h a b ha hb (hlt.1.trans hlt.2)
    exact hXc hc.1 hc.2 hy

/-- **Transversality along a trajectory.** The Morse–Smale condition at a point of
`W^u(a) ∩ W^s(b)` holds as soon as it holds at one point of its orbit. -/
theorem span_mtangentConeAt_flow_sup_eq_top_iff (hX : IsAdaptedPseudoGradient f X) (t : ℝ)
    (a b y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) (hX.flow t y)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (hX.flow t y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤ := by
  have h := (hX.flowDiffeomorph t).span_mtangentConeAt_preimage_sup_eq_top_iff (by simp)
    (hX.flow.unstableSet a) (hX.flow.stableSet b) y
  rw [preimage_flowDiffeomorph_unstableSet, preimage_flowDiffeomorph_stableSet,
    flowDiffeomorph_apply] at h
  exact h.symm

/-- **A generic level twist.** Let `df(X) = -1` at the points whose value is near `c`, and let `U`
be a neighbourhood of `c`. There is a diffeomorphism `θ` preserving `f` which preserves `X` near the
level `f⁻¹(c)` and outside `f⁻¹(U)`, such that at the points of the level the unstable manifolds
of `X` are transverse to the images under `θ⁻¹` of the stable manifolds of `X`. -/
private theorem exists_diffeomorph_transverse (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {U : Set ℝ} (hU : U ∈ 𝓝 c)
    (hunit : ∀ᶠ u in 𝓝 c, ∀ x, f x = u → mvfderiv 𝓘(ℝ, E) f x (X x) = -1) :
    ∃ θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, f ∘ θ = f ∧
      (∀ᶠ u in 𝓝 c, ∀ x, f x = u → VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) θ X x = X x) ∧
      (∀ x, f x ∉ U → VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) θ X x = X x) ∧
      ∀ a b y, f y = c → y ∈ hX.flow.unstableSet a → θ y ∈ hX.flow.stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (θ ⁻¹' hX.flow.stableSet b) y) = ⊤ := by
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1 (hunit.and hU)
  let ρ : ContDiffBump c := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hρ : closedBall c ρ.rOut ⊆ ball c δ := closedBall_subset_ball (half_lt_self hδ)
  have hunit' (x : M) (hx : f x ∈ ball c ρ.rOut) : mvfderiv 𝓘(ℝ, E) f x (X x) = -1 :=
    (hball _ (hρ (ball_subset_closedBall hx))).1 x rfl
  obtain ⟨k, V, hV, hVf, hev⟩ :=
    hX.exists_eventually_forall_surjective_mfderiv_flow_levelTwist ρ hf.contMDiff hunit'
  obtain ⟨ε, hε, hsurj⟩ := eventually_nhds_iff_ball.1 hev
  obtain ⟨σ, hσ, hσrange, hσs⟩ :=
    exists_contDiff_range_eq_ball_surjective_fderiv (ι := Fin (k + 1)) hε
  replace hσ : ContDiff ℝ ∞ σ := hσ.of_le le_top
  let θ (s : Fin (k + 1) → ℝ) : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
    hX.levelTwistDiffeomorph ρ hunit' hV hVf hf.contMDiff fun i ↦ σ s i.succ
  let Ψ (s : Fin (k + 1) → ℝ) : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
    (θ s).trans (hX.flowDiffeomorph (σ s 0))
  have hΨ (s : Fin (k + 1) → ℝ) (x : M) :
      Ψ s x = hX.flow (σ s 0) (hX.levelTwist ρ V (fun i ↦ σ s i.succ) x) := by
    simp [Ψ, θ]
  have hG := hX.contMDiff_flow_levelTwist_uncurry ρ hV hf.contMDiff
  have hΦ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, E) ∞
      fun p : M × (Fin (k + 1) → ℝ) ↦ Ψ p.2 p.1 := by
    simp only [hΨ]
    exact hG.comp (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd))
  -- For almost every parameter `s`, the diffeomorphism `Ψ s` carries the unstable manifolds
  -- transversally to the stable manifolds at the points near the level.
  have hnull := isNullSet_setOf_exists_mem_sup_ne_top hX hX hf hf (n := ⊤) hΦ le_top
    (isOpen_ball.preimage (t := ball c ρ.rIn) hf.contMDiff.continuous) fun x hx s ↦ by
      rw [show (fun s ↦ Ψ s x) = fun s ↦ hX.flow (σ s 0)
        (hX.levelTwist ρ V (fun i ↦ σ s i.succ) x) from funext fun s ↦ hΨ s x]
      exact surjective_mfderiv_comp
        (g := fun s ↦ hX.flow (s 0) (hX.levelTwist ρ V (fun i ↦ s i.succ) x))
        ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
        ((hσ.differentiable (by simp)) s).mdifferentiableAt
        (hsurj _ (hσrange.le (mem_range_self s)) x (ball_subset_closedBall hx))
        (by rw [mfderiv_eq_fderiv]; exact hσs s)
  obtain ⟨s, hs⟩ := hnull.dense_compl.nonempty
  refine ⟨θ s, hX.comp_levelTwistDiffeomorph ρ hunit' hV hVf hf.contMDiff _, ?_, fun x hx ↦
    hX.mpullback_levelTwistDiffeomorph_of_notMem_closedBall ρ hunit' hV hVf hf.contMDiff
      (fun h ↦ hx (hball _ (hρ h)).2) X, fun a b y hy hya hyb ↦ ?_⟩
  · filter_upwards [ball_mem_nhds c ρ.rIn_pos] with u hu x hx
    exact hX.mpullback_levelTwistDiffeomorph_of_mem_ball ρ hunit' hV hVf hf.contMDiff (hx ▸ hu)
  · -- The flow preserves the stable manifolds, so it may be dropped from `Ψ s`.
    have hpre : Ψ s ⁻¹' hX.flow.stableSet b = θ s ⁻¹' hX.flow.stableSet b := by
      simp only [Ψ, Diffeomorph.coe_trans, preimage_comp, preimage_flowDiffeomorph_stableSet]
    rw [← hpre]
    refine ((Ψ s).map_span_mtangentConeAt_sup_eq_top_iff (by simp) _ _ y).1 ?_
    by_contra hne
    exact hs ⟨a, b, y, by simp [hy, ρ.rIn_pos], ⟨hya, hpre.ge hyb⟩, hne⟩

/-- The Morse–Smale condition across a level passes to the pullback of the pseudo-gradient by a
diffeomorphism preserving `f`. -/
private theorem IsMorseSmaleAcross.of_mpullback {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmaleAcross c) (θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hfθ : f ∘ θ = f)
    (hY : IsAdaptedPseudoGradient f (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) θ X)) :
    hY.IsMorseSmaleAcross c := by
  intro a b y hb ha hy
  have hθX := θ.mfderiv_apply_mpullback (by simp) X
  rw [← preimage_unstableSet_diffeomorph hY hX hθX, ← preimage_stableSet_diffeomorph hY hX hθX]
    at hy ⊢
  exact (θ.span_mtangentConeAt_preimage_sup_eq_top_iff (by simp) _ _ y).2
    (h (by rwa [← hfθ] at hb) (by rwa [← hfθ] at ha) hy)

section Splice

variable {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} {η : ℝ} (hX : IsAdaptedPseudoGradient f X)
  (hY : IsAdaptedPseudoGradient f Y) (hZ : IsAdaptedPseudoGradient f Z) (hf : IsMorse 𝓘(ℝ, E) f)
  (hη : 0 < η) (hYX : ∀ x, c - η < f x → Y x = X x) (hYZ : ∀ x, f x < c + η → Y x = Z x)

include hf hη hYX hYZ

/-- Let `Y` agree with `X` on `{c - η < f}` and with `Z` on `{f < c + η}`. If at the points of the
level `c` the unstable manifolds of `X` are transverse to the stable manifolds of `Z`, then `Y`
satisfies the Morse–Smale condition across `c`. -/
private theorem isMorseSmaleAcross_of_level
    (h : ∀ a b y, f y = c → y ∈ hX.flow.unstableSet a → y ∈ hZ.flow.stableSet b →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ.flow.stableSet b) y) = ⊤) :
    hY.IsMorseSmaleAcross c := by
  intro a b y hb ha hy
  -- Move `y` along its trajectory to the level `c`.
  obtain ⟨t, ht, -⟩ := hY.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hb ha
  rw [← hY.span_mtangentConeAt_flow_sup_eq_top_iff t]
  have hy' : hY.flow t y ∈ hY.flow.unstableSet a ∩ hY.flow.stableSet b :=
    ⟨(Flow.apply_mem_unstableSet_iff _ t).2 hy.1, (Flow.apply_mem_stableSet_iff _ t).2 hy.2⟩
  generalize hY.flow t y = z at ht hy'
  have h1 : c - η < f z := by linarith
  have h2 : f z < c + η := by linarith
  rw [mtangentConeAt_unstableSet_eq_of_eq_of_gt hY hX hf hYX h1,
    mtangentConeAt_stableSet_eq_of_eq_of_lt hY hZ hYZ h2]
  exact h a b z ht ((mem_unstableSet_iff_of_eq_of_gt hY hX hf hYX h1).1 hy'.1)
    ((mem_stableSet_iff_of_eq_of_lt hY hZ hYZ h2).1 hy'.2)

/-- Let `Y` agree with `X` on `{c - η < f}` and with `Z` on `{f < c + η}`, and satisfy the
Morse–Smale condition across `c`. Then `Y` satisfies it across every level across which `X` and `Z`
do. -/
private theorem IsMorseSmaleAcross.of_splice (hYc : hY.IsMorseSmaleAcross c)
    (hXd : hX.IsMorseSmaleAcross d) (hZd : hZ.IsMorseSmaleAcross d) :
    hY.IsMorseSmaleAcross d := by
  intro a b y hb ha hy
  have hfy := hY.mem_Icc_of_mem_unstableSet_inter_stableSet hy
  by_cases hbc : f b < c
  · by_cases hac : c < f a
    · exact hYc hbc hac hy
    · -- Both critical points lie at or below the level `c`, where `Y` is `Z`.
      have h1 : f y < c + η := by linarith [hfy.2]
      have hau := unstableSet_eq_of_eq_of_lt hY hZ hf hYZ (x := a) (by linarith)
      rw [mtangentConeAt_stableSet_eq_of_eq_of_lt hY hZ hYZ h1, hau]
      exact hZd hb ha ⟨hau ▸ hy.1, (mem_stableSet_iff_of_eq_of_lt hY hZ hYZ h1).1 hy.2⟩
  · -- Both critical points lie at or above the level `c`, where `Y` is `X`.
    have h1 : c - η < f y := by linarith [hfy.1]
    have hbs := stableSet_eq_of_eq_of_gt hY hX hYX (x := b) (by linarith)
    rw [mtangentConeAt_unstableSet_eq_of_eq_of_gt hY hX hf hYX h1, hbs]
    exact hXd hb ha ⟨(mem_unstableSet_iff_of_eq_of_gt hY hX hf hYX h1).1 hy.1, hbs ▸ hy.2⟩

end Splice

/-- **Making the Morse–Smale condition hold across one level.** Let `X` be adapted to the Morse
function `f`, with `df(X) = -1` at the points whose value is near `c`, and let `U` be a
neighbourhood of `c`. There is a pseudo-gradient `Y` adapted to `f`, equal to `X` outside
`f⁻¹(U)`, which satisfies the Morse–Smale condition across `c` and across every level across which
`X` does. -/
theorem exists_isMorseSmaleAcross (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f)
    {U : Set ℝ} (hU : U ∈ 𝓝 c)
    (hunit : ∀ᶠ u in 𝓝 c, ∀ x, f x = u → mvfderiv 𝓘(ℝ, E) f x (X x) = -1) :
    ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hY : IsAdaptedPseudoGradient f Y),
      (∀ x, f x ∉ U → Y x = X x) ∧ hY.IsMorseSmaleAcross c ∧
      ∀ d, hX.IsMorseSmaleAcross d → hY.IsMorseSmaleAcross d := by
  obtain ⟨θ, hfθ, hθc, hθU, hθ⟩ := hX.exists_diffeomorph_transverse hf hU hunit
  -- The field `Z = θ^* X` is adapted to `f`; `Y` is `Z` below the level and `X` above it.
  have hZ : IsAdaptedPseudoGradient f (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) θ X) := by
    simpa only [hfθ] using hX.mpullback θ
  have hY := hX.ite_lt hZ hf.contMDiff.continuous hθc
  set Z := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) θ X
  set Y : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ if f x < c then Z x else X x
  have hZs := preimage_stableSet_diffeomorph hZ hX (θ.mfderiv_apply_mpullback (by simp) X)
  obtain ⟨η, hη, hηc⟩ := eventually_nhds_iff_ball.1 hθc
  -- So `Y = X` on `{c - η < f}`, and `Y = Z` on `{f < c + η}`.
  have hYX (x : M) (hx : c - η < f x) : Y x = X x := by
    by_cases h : f x < c
    · simp only [Y, h, ite_true]
      exact hηc _ (by rw [Real.ball_eq_Ioo]; exact ⟨hx, by linarith⟩) x rfl
    · simp only [Y, h, ite_false]
  have hYZ (x : M) (hx : f x < c + η) : Y x = Z x := by
    by_cases h : f x < c
    · simp only [Y, h, ite_true]
    · simp only [Y, h, ite_false]
      exact (hηc _ (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, hx⟩) x rfl).symm
  have hYc : hY.IsMorseSmaleAcross c :=
    isMorseSmaleAcross_of_level hX hY hZ hf hη hYX hYZ fun a b y hy hya hyb ↦ by
      rw [← hZs b] at hyb ⊢
      exact hθ a (θ b) y hy hya hyb
  refine ⟨Y, hY, fun x hx ↦ by simp only [Y, Z, hθU x hx, ite_self], hYc, fun d hd ↦ ?_⟩
  exact hYc.of_splice hX hY hZ hf hη hYX hYZ hd (hd.of_mpullback θ hfθ hZ)

/-- **Making the Morse–Smale condition hold across finitely many levels.** -/
private theorem exists_forall_isMorseSmaleAcross_of_unit (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {C : Set ℝ} (hC : C.Finite) {V : Set ℝ} (hV : ∀ c ∈ C, V ∈ 𝓝 c)
    (hunit : ∀ c ∈ C, ∀ᶠ u in 𝓝 c, ∀ x, f x = u → mvfderiv 𝓘(ℝ, E) f x (X x) = -1) :
    ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hY : IsAdaptedPseudoGradient f Y),
      (∀ x, f x ∉ V → Y x = X x) ∧ ∀ c ∈ C, hY.IsMorseSmaleAcross c := by
  -- Treat the levels one at a time, changing the field near the current level only.
  obtain ⟨U, hU, hUd⟩ := hC.t2_separation
  suffices h : ∀ D ⊆ C, D.Finite → ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hY : IsAdaptedPseudoGradient f Y), (∀ x, f x ∉ V → Y x = X x) ∧
        (∀ x, f x ∉ ⋃ c ∈ D, U c → Y x = X x) ∧ ∀ c ∈ D, hY.IsMorseSmaleAcross c by
    obtain ⟨Y, hY, hYV, -, h⟩ := h C subset_rfl hC
    exact ⟨Y, hY, hYV, h⟩
  intro D hDC hD
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨X, hX, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩
  | @insert c D hcD _ ih =>
    obtain ⟨Y, hY, hYV, hYU, hYD⟩ := ih ((subset_insert c D).trans hDC)
    have hcC : c ∈ C := hDC (mem_insert c D)
    have hUc : U c ∈ 𝓝 c := (hU c).2.mem_nhds (hU c).1
    -- Near the level `c` the field is still `X`, since the sets `U` are disjoint.
    have hYc : ∀ᶠ u in 𝓝 c, ∀ x, f x = u → mvfderiv 𝓘(ℝ, E) f x (Y x) = -1 := by
      filter_upwards [hunit c hcC, hUc] with u hu huU x hx
      rw [hYU x ?_]
      · exact hu x hx
      · simp only [mem_iUnion, not_exists]
        intro d hd hxd
        exact disjoint_left.1 (hUd (hDC (mem_insert_of_mem c hd)) hcC fun h ↦ hcD (h ▸ hd)) hxd
          (hx ▸ huU)
    obtain ⟨Z, hZ, hZU, hZc, hZd⟩ :=
      hY.exists_isMorseSmaleAcross hf (inter_mem hUc (hV c hcC)) hYc
    refine ⟨Z, hZ, fun x hx ↦ (hZU x fun h ↦ hx h.2).trans (hYV x hx), fun x hx ↦ ?_, ?_⟩
    · rw [biUnion_insert, mem_union, not_or] at hx
      exact (hZU x fun h ↦ hx.1 h.1).trans (hYU x hx.2)
    · rintro d (rfl | hd)
      exacts [hZc, hZd d (hYD d hd)]

/-- **Morse–Smale approximation relative to the complement of thin slabs.** Let `X` be a
pseudo-gradient adapted to the Morse function `f`, and let `C` be a finite set of regular values of
`f` separating any two different critical values. For every neighbourhood `V` of `C` there is a
Morse–Smale pseudo-gradient adapted to `f` which equals `X` outside `f⁻¹(V)`. -/
theorem exists_isMorseSmale_eq_of_notMem (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {C V : Set ℝ} (hC : C.Finite)
    (hreg : ∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
    (hsep : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      (C ∩ Ioo (f b) (f a)).Nonempty) (hV : V ∈ 𝓝ˢ C) :
    ∃ (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hY : IsAdaptedPseudoGradient f Y),
      hY.IsMorseSmale ∧ ∀ x, f x ∉ V → Y x = X x := by
  -- Choose closed neighbourhoods `T` of the levels inside `V`, free of critical values.
  obtain ⟨W, hW, hCW, hWV⟩ := mem_nhdsSet_iff_exists.1 hV
  have hvals : (f '' {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}).Finite :=
    hf.finite_setOf_mfderiv_eq_zero.image f
  obtain ⟨T, hT, hCT, hTW⟩ := normal_exists_closure_subset hC.isClosed
    (hW.inter hvals.isClosed.isOpen_compl) (subset_inter hCW (by
      rintro _ hc ⟨x, hx, rfl⟩
      exact (hreg _ hc).mfderiv_ne_zero rfl hx))
  have hfc : Continuous f := hf.contMDiff.continuous
  -- Normalize the field to unit speed on `f⁻¹(T)`, and then treat the levels in `C`.
  obtain ⟨r, -, -, hrV, hrX, hrT⟩ := hX.exists_mvfderiv_eq_neg_one hf.contMDiff
    (isClosed_closure.preimage hfc) (hW.preimage hfc) (fun x hx ↦ (hTW hx).1)
    fun x hx h ↦ (hTW hx).2 ⟨x, h, rfl⟩
  obtain ⟨Y, hY, hYV, hYC⟩ := hrX.exists_forall_isMorseSmaleAcross_of_unit hf hC
    (fun c hc ↦ mem_of_superset (hW.mem_nhds (hCW hc)) hWV) fun c hc ↦ by
      filter_upwards [hT.mem_nhds (hCT hc)] with u hu x hx
      exact hrT x (subset_closure (hx ▸ hu : f x ∈ T))
  refine ⟨Y, hY, .of_forall_isMorseSmaleAcross hf fun a b ha hb hab ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hc, hcab⟩ := hsep a b ha hb hab
    exact ⟨c, hcab, hYC c hc⟩
  · rw [hYV x hx, hrV x fun h ↦ hx (hWV h), one_smul]

/-- **Morse–Smale metrics equal to given Euclidean models.** Let `X` be a pseudo-gradient adapted to
the Morse function `f`, and let `C` be a finite set of regular values of `f` separating any two
different critical values. Let `A i` be finitely many pairwise disjoint closed sets, each contained
in the source of a Morse chart `φ i` in which `X` is the linear field, and none of them meeting a
level in `C`. Then there is a smooth Riemannian metric `g` whose negative gradient field
`-grad f` is a Morse–Smale pseudo-gradient adapted to `f`, and which on each `A i` is the Euclidean
metric of the coordinates of `φ i`. -/
theorem exists_contMDiffRiemannianMetric_isMorseSmale_inner_eq_euclideanForm
    (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f) {C : Set ℝ} (hC : C.Finite)
    (hreg : ∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
    (hsep : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      (C ∩ Ioo (f b) (f a)).Nonempty) {ι : Type*} [Finite ι] {p : ι → M}
    (φ : ∀ i, MorseChart E f (p i))
    (hφ : ∀ i, ∀ y ∈ (φ i).toChart.source,
      (φ i).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ i).toChart y (X y)) =
        fun j ↦ -((φ i).weight j * (φ i).coord ((φ i).toChart y) j))
    {A : ι → Set M} (hA : ∀ i, IsClosed (A i)) (hAd : Pairwise (Disjoint on A))
    (hAφ : ∀ i, A i ⊆ (φ i).toChart.source) (hAC : ∀ i, ∀ x ∈ A i, f x ∉ C) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale) ∧
      ∀ i, ∀ y ∈ A i, g.inner y = (φ i).euclideanForm y := by
  have hfc : Continuous f := hf.contMDiff.continuous
  -- A neighbourhood `T` of `C` whose closure avoids the values on the `A i` and at the centres.
  have hB : IsClosed (f '' ⋃ i, insert (p i) (A i)) :=
    (isClosed_iUnion_of_finite fun i ↦ (hA i).insert (p i)).isCompact.image hfc |>.isClosed
  obtain ⟨T, hT, hCT, hTB⟩ := normal_exists_closure_subset hC.isClosed hB.isOpen_compl (by
    rintro _ hc ⟨x, hx, rfl⟩
    obtain ⟨i, rfl | hx⟩ := mem_iUnion.1 hx
    exacts [(hreg _ hc).mfderiv_ne_zero rfl (((φ i).mfderiv_eq_zero_iff (φ i).mem_source).2 rfl),
      hAC i x hx hc])
  obtain ⟨Y, hY, hYs, hYX⟩ :=
    hX.exists_isMorseSmale_eq_of_notMem hf hC hreg hsep (hT.mem_nhdsSet.2 hCT)
  -- Off the closure of `f⁻¹(T)` the field is still `X`, so it is linear in the restricted charts.
  have hG : IsOpen (f ⁻¹' (closure T)ᶜ) := isClosed_closure.isOpen_compl.preimage hfc
  have hAG (i : ι) {x : M} (hx : x ∈ insert (p i) (A i)) : x ∈ f ⁻¹' (closure T)ᶜ := fun h ↦
    hTB h ⟨x, mem_iUnion.2 ⟨i, hx⟩, rfl⟩
  obtain ⟨g, hg, hgA⟩ := hY.exists_contMDiffRiemannianMetric_inner_eq_euclideanForm hf.contMDiff
    (fun i ↦ (φ i).restr hG (hAG i (mem_insert _ _))) (fun i y hy ↦ by
      rw [MorseChart.restr_source] at hy
      rw [MorseChart.restr_toChart, OpenPartialHomeomorph.restr_apply, MorseChart.restr_coord,
        MorseChart.restr_weight, hYX y fun h ↦ hy.2 (subset_closure h)]
      exact hφ i y hy.1) hA (locallyFinite_of_finite A) hAd fun i x hx ↦ by
        rw [MorseChart.restr_source]
        exact ⟨hAφ i hx, hAG i (mem_insert_of_mem _ hx)⟩
  refine ⟨g, ?_, fun i y hy ↦ by rw [hgA i y hy, MorseChart.restr_euclideanForm]⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [funext (neg_mgradient_eq_of_inner_eq_neg_mvfderiv g hg)]
  exact ⟨hY, hYs⟩

end IsAdaptedPseudoGradient

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Regular values separating the critical values.** A Morse function on a compact manifold has a
finite set of regular values containing one between any two different critical values. -/
theorem IsMorse.exists_finite_inter_Ioo_nonempty (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ C : Set ℝ, C.Finite ∧ (∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) ∧
      ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
        (C ∩ Ioo (f b) (f a)).Nonempty := by
  have hK := hf.finite_setOf_mfderiv_eq_zero
  -- Choose a regular value for each pair of critical points with different values.
  have hreg (p : M × M) (hp : f p.2 < f p.1) :
      ∃ c ∈ Ioo (f p.2) (f p.1), IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c :=
    hf.exists_isRegularValue_mem_Ioo hp (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  choose! c hc hcreg using hreg
  refine ⟨c '' (({x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0} ×ˢ {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}) ∩
    {p | f p.2 < f p.1}), ((hK.prod hK).inter_of_left _).image c, ?_, fun a b ha hb hab ↦
      ⟨c (a, b), mem_image_of_mem c ⟨⟨ha, hb⟩, hab⟩, hc (a, b) hab⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hcreg p hp.2

/-- **Every Morse function on a compact manifold has a Morse–Smale pseudo-gradient** (Smale). -/
theorem IsMorse.exists_isMorseSmale (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X),
      hX.IsMorseSmale := by
  obtain ⟨g, hg⟩ := hf.exists_contMDiffRiemannianMetric_isAdaptedPseudoGradient_neg_mgradient
  obtain ⟨C, hC, hreg, hsep⟩ := hf.exists_finite_inter_Ioo_nonempty
  obtain ⟨Y, hY, hYs, -⟩ := hg.exists_isMorseSmale_eq_of_notMem hf hC hreg hsep univ_mem
  exact ⟨Y, hY, hYs⟩

/-- **Every Morse function on a compact manifold has a Morse–Smale metric** (Smale), which can be
chosen Euclidean near the critical points. There are a smooth Riemannian metric `g` and, at every
critical point of `f`, a Morse chart on whose source `g` is the Euclidean metric of the coordinates,
such that `-grad f` is a Morse–Smale pseudo-gradient adapted to `f`. -/
theorem IsMorse.exists_contMDiffRiemannianMetric_isMorseSmale (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale) ∧
      ∃ φ : ∀ c : criticalPoints 𝓘(ℝ, E) f, MorseChart E f c,
        ∀ c, ∀ y ∈ (φ c).toChart.source, g.inner y = (φ c).euclideanForm y := by
  obtain ⟨g₀, hX⟩ := hf.exists_contMDiffRiemannianMetric_isAdaptedPseudoGradient_neg_mgradient
  obtain ⟨C, hC, hreg, hsep⟩ := hf.exists_finite_inter_Ioo_nonempty
  have hK : (criticalPoints 𝓘(ℝ, E) f).Finite := hf.finite_criticalPoints
  have : Finite (criticalPoints 𝓘(ℝ, E) f) := hK
  have hcrit (c : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 c.property
  choose φ hφ using fun c : criticalPoints 𝓘(ℝ, E) f ↦ hX.exists_morseChart c (hcrit c)
  -- Take small pairwise disjoint closed neighbourhoods `A c` of the critical points.
  obtain ⟨U, hU, hUd⟩ := hK.t2_separation
  have hN (c : criticalPoints 𝓘(ℝ, E) f) :
      (φ c).toChart.source ∩ U c ∩ f ⁻¹' Cᶜ ∈ 𝓝 (c : M) :=
    inter_mem (inter_mem ((φ c).toChart.open_source.mem_nhds (φ c).mem_source)
      ((hU c).2.mem_nhds (hU c).1))
      ((hC.isClosed.isOpen_compl.preimage hf.contMDiff.continuous).mem_nhds
        fun h ↦ (hreg _ h).mfderiv_ne_zero rfl (hcrit c))
  choose A hAn hAc hAN using fun c ↦ exists_mem_nhds_isClosed_subset (hN c)
  obtain ⟨g, hg, hgA⟩ := hX.exists_contMDiffRiemannianMetric_isMorseSmale_inner_eq_euclideanForm hf
    hC hreg hsep φ hφ hAc (fun c d hcd ↦ (hUd c.property d.property (Subtype.coe_ne_coe.2 hcd)).mono
      (fun _ hx ↦ (hAN c hx).1.2) fun _ hx ↦ (hAN d hx).1.2) (fun c _ hx ↦ (hAN c hx).1.1)
      fun c _ hx ↦ (hAN c hx).2
  refine ⟨g, hg, fun c ↦ (φ c).restr isOpen_interior (mem_interior_iff_mem_nhds.2 (hAn c)),
    fun c y hy ↦ ?_⟩
  rw [MorseChart.restr_source] at hy
  rw [hgA c y (interior_subset hy.2), MorseChart.restr_euclideanForm]

end TauCeti
