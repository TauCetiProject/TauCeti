/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Differentials of time-dependent flows

This file establishes properties of the spatial differential `dφ_{s, t}` of the maximal
time-dependent flow `φ_{s, t} = TauCeti.timeDependentFlowOf X s t` without requiring completeness
of the suspension:

* the chain rule for the two-time composition law
  (`TauCeti.mfderiv_timeDependentFlowOf_trans_of_mem`);
* propagation of short-time invariance of a time-dependent family of tangent subspaces along every
  trajectory (`TauCeti.map_mfderiv_timeDependentFlowOf_le_of_eventually` and
  `TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually`), also when the invariance is only
  known at the times of an interval and at the points of the trajectory
  (`TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem`);
* `C^m` regularity of the linearized flow `(u, v) ↦ dφ_{s, u} v` into the tangent bundle when `X` is
  jointly `C^n` with `m + 1 ≤ n`
  (`TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod` and
  `TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf`).

## Main results

* `TauCeti.mfderiv_timeDependentFlowOf_trans_of_mem`: the chain rule for the two-time composition
  law.
* `TauCeti.map_mfderiv_timeDependentFlowOf_le_of_eventually` and
  `TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually`: a family of subspaces of the tangent
  spaces which the flow carries along over short times is carried along every trajectory.
* `TauCeti.map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem` and
  `TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem`: the same between two times of
  an interval, assuming short-time invariance only from the times of that interval and the points
  of a set containing the trajectory at those times.
* `TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod` and
  `TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf`: along a trajectory, the
  linearized flow `(u, v) ↦ dφ_{s, u} v` and `u ↦ dφ_{s, u} v` are one degree less regular than the
  field.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.48
  (the fundamental theorem on time-dependent flows).
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ} {x : M}

/-- **The chain rule for the two-time composition law.** On a complete normed model space, if the
flow of a `C¹` field is defined from time `s` to time `t` at `x`, and from time `t` to time `u` at
its image, then the differential of the flow map from `s` to `u` at `x` is the composite of the
differentials of the two steps. -/
theorem mfderiv_timeDependentFlowOf_trans_of_mem [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {u : ℝ} (hst : ((s, t), x) ∈ timeDependentFlowDomain X)
    (htu : ((t, u), timeDependentFlowOf X s t x) ∈ timeDependentFlowDomain X) :
    mfderiv I I (timeDependentFlowOf X s u) x =
      (mfderiv I I (timeDependentFlowOf X t u) (timeDependentFlowOf X s t x)).comp
        (mfderiv I I (timeDependentFlowOf X s t) x) := by
  have hdom := isOpen_timeDependentFlowDomain hX
  have hst' := mdifferentiableAt_timeDependentFlowOf hX hst
  -- Near `x`, flowing from `s` to `t` and then from `t` to `u` is flowing from `s` to `u`.
  have h₁ : ∀ᶠ y in 𝓝 x, ((s, t), y) ∈ timeDependentFlowDomain X :=
    (hdom.preimage (by fun_prop)).mem_nhds hst
  have h₂ : ∀ᶠ y in 𝓝 x, ((t, u), timeDependentFlowOf X s t y) ∈ timeDependentFlowDomain X :=
    (continuousAt_const.prodMk hst'.continuousAt).preimage_mem_nhds (hdom.mem_nhds htu)
  have heq : timeDependentFlowOf X t u ∘ timeDependentFlowOf X s t =ᶠ[𝓝 x]
      timeDependentFlowOf X s u := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    exact (timeDependentFlowOf_trans_of_mem hX hy₁ hy₂).2
  rw [(((mdifferentiableAt_timeDependentFlowOf hX htu).hasMFDerivAt.comp x
    hst'.hasMFDerivAt).congr_of_eventuallyEq heq.symm).mfderiv]
  -- The tangent spaces at the two images of `x` are the same model space, and the cast between
  -- them is the identity.
  rfl

/-! ### Families of subspaces carried along by the flow -/

section Subspaces

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {ξ : ℝ → (x : M) → Submodule ℝ (TangentSpace I x)} {J : Set ℝ}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))

section Interval

variable (hJ : J.OrdConnected) {A : Set (ℝ × M)}
  (hloc : ∀ u₀ ∈ J, ∀ y₀, (u₀, y₀) ∈ A → ∀ᶠ u in 𝓝 u₀,
    (∀ v ∈ ξ u₀ y₀, mfderiv I I (timeDependentFlowOf X u₀ u) y₀ v ∈
      ξ u (timeDependentFlowOf X u₀ u y₀)) ∧
    ∀ v ∈ ξ u (timeDependentFlowOf X u₀ u y₀),
      mfderiv I I (timeDependentFlowOf X u u₀) (timeDependentFlowOf X u₀ u y₀) v ∈ ξ u₀ y₀)
include hX hJ hloc

/-- **Short-time invariance of a family of subspaces propagates along trajectories, within an
interval of times.** Let `ξ_t` be a time-dependent family of subspaces of the tangent spaces, and
let `X` be a jointly `C¹` time-dependent vector field whose flow, over short times starting at a
time `u₀` of an order-connected set `J` and a point `y₀` with `(u₀, y₀) ∈ A`, maps the subspace
`ξ_{u₀}` at `y₀` into `ξ_u` and back. Then for times `s` and `t` of `J`, along a trajectory which
stays in `A` at the times of `J`, the differential of the flow from `s` to `t` maps `ξ_s` into
`ξ_t`. Nothing is assumed at times outside `J` or at points outside `A`. -/
theorem map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem (hs : s ∈ J) (ht : t ∈ J)
    (hA : ∀ u ∈ J, ((s, u), x) ∈ timeDependentFlowDomain X →
      (u, timeDependentFlowOf X s u x) ∈ A)
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    (ξ s x).map (mfderiv I I (timeDependentFlowOf X s t) x).toLinearMap ≤
      ξ t (timeDependentFlowOf X s t x) := by
  -- The times of the trajectory in `J` form an interval, and the two-time composition law chains
  -- the short steps.
  refine Submodule.map_le_iff_le_comap.2 fun v hv ↦ ?_
  -- Between two times of the trajectory, the flow is defined along it and follows it.
  have hJ' (a : ℝ) (ha : ((s, a), x) ∈ timeDependentFlowDomain X) (b : ℝ)
      (hb : ((s, b), x) ∈ timeDependentFlowDomain X) :
      ((a, b), timeDependentFlowOf X s a x) ∈ timeDependentFlowDomain X ∧
        timeDependentFlowOf X a b (timeDependentFlowOf X s a x) = timeDependentFlowOf X s b x := by
    obtain ⟨h₁, h₂⟩ := timeDependentFlowOf_symm_of_mem hX ha
    have h₃ : ((s, b), timeDependentFlowOf X a s (timeDependentFlowOf X s a x)) ∈
        timeDependentFlowDomain X := by
      rw [h₂]
      exact hb
    obtain ⟨h₄, h₅⟩ := timeDependentFlowOf_trans_of_mem hX h₁ h₃
    exact ⟨h₄, by rw [← h₅, h₂]⟩
  -- `P a b`: the differential of the flow from `a` to `b` maps `ξ_a` into `ξ_b` at the point of
  -- the trajectory at time `a`.
  let P : ℝ → ℝ → Prop := fun a b ↦ ∀ y, y = timeDependentFlowOf X s a x → ∀ w ∈ ξ a y,
    mfderiv I I (timeDependentFlowOf X a b) y w ∈ ξ b (timeDependentFlowOf X s b x)
  have hP : P s t := by
    refine ((ordConnected_setOf_mem_timeDependentFlowDomain s x).inter hJ).isPreconnected
      |>.induction₂' P (fun u₀ hu₀ ↦ ?_) (fun a b c ha hb hc hab hbc ↦ ?_)
      ⟨mem_timeDependentFlowDomain_self_of_mem h, hs⟩ ⟨h, ht⟩
    · filter_upwards [nhdsWithin_le_nhds (hloc u₀ hu₀.2 (timeDependentFlowOf X s u₀ x)
        (hA u₀ hu₀.2 hu₀.1)), self_mem_nhdsWithin] with u hu huJ
      rw [(hJ' u₀ hu₀.1 u huJ.1).2] at hu
      exact ⟨fun y hy ↦ hy ▸ hu.1, fun y hy ↦ hy ▸ hu.2⟩
    · -- The chain rule for the composition law `φ_{b,c} ∘ φ_{a,b} = φ_{a,c}`.
      rintro y rfl w hw
      have hdom := hJ' b hb.1 c hc.1
      rw [← (hJ' a ha.1 b hb.1).2] at hdom
      have e := mfderiv_timeDependentFlowOf_trans_of_mem hX (hJ' a ha.1 b hb.1).1 hdom.1
      rw [(hJ' a ha.1 b hb.1).2] at e
      rw [e]
      -- The composite of the two differentials, applied to `w`.
      exact hbc _ rfl _ (hab _ rfl w hw)
  exact hP x (timeDependentFlowOf_self X s x).symm v hv

/-- **Short-time invariance of a family of subspaces gives invariance along trajectories, within
an interval of times.** Under the hypotheses of
`TauCeti.map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem`, for times `s` and `t` of `J` the
differential of the flow from `s` to `t` at `x` maps `ξ_s` at `x` onto `ξ_t` at the image of `x`. -/
theorem map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem (hs : s ∈ J) (ht : t ∈ J)
    (hA : ∀ u ∈ J, ((s, u), x) ∈ timeDependentFlowDomain X →
      (u, timeDependentFlowOf X s u x) ∈ A)
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    (ξ s x).map (mfderiv I I (timeDependentFlowOf X s t) x).toLinearMap =
      ξ t (timeDependentFlowOf X s t x) := by
  refine le_antisymm
    (map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem hX hJ hloc hs ht hA h) fun w hw ↦ ?_
  -- Flowing back from `t` to `s` maps `ξ_t` into `ξ_s`, and its differential inverts that of the
  -- flow from `s` to `t`. The trajectory through the image of `x` is the trajectory of `x`.
  obtain ⟨hb, hb'⟩ := timeDependentFlowOf_symm_of_mem hX h
  have hA' (u : ℝ) (hu : u ∈ J)
      (hd : ((t, u), timeDependentFlowOf X s t x) ∈ timeDependentFlowDomain X) :
      (u, timeDependentFlowOf X t u (timeDependentFlowOf X s t x)) ∈ A := by
    obtain ⟨hd', he⟩ := timeDependentFlowOf_trans_of_mem hX h hd
    rw [he]
    exact hA u hu hd'
  have hw' := Submodule.map_le_iff_le_comap.1
    (map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem hX hJ hloc ht hs hA' hb) hw
  rw [Submodule.mem_comap, hb'] at hw'
  have hcomp := mfderiv_timeDependentFlowOf_trans_of_mem hX hb (by rwa [hb'])
  rw [mfderiv_timeDependentFlowOf_self] at hcomp
  have hinv : w = mfderiv I I (timeDependentFlowOf X s t)
      (timeDependentFlowOf X t s (timeDependentFlowOf X s t x))
      (mfderiv I I (timeDependentFlowOf X t s) (timeDependentFlowOf X s t x) w) :=
    congrArg (fun L ↦ L w) hcomp
  rw [hb'] at hinv
  exact Submodule.mem_map.2 ⟨_, hw', hinv.symm⟩

end Interval

variable (hloc : ∀ u₀ y₀, ∀ᶠ u in 𝓝 u₀,
    (∀ v ∈ ξ u₀ y₀, mfderiv I I (timeDependentFlowOf X u₀ u) y₀ v ∈
      ξ u (timeDependentFlowOf X u₀ u y₀)) ∧
    ∀ v ∈ ξ u (timeDependentFlowOf X u₀ u y₀),
      mfderiv I I (timeDependentFlowOf X u u₀) (timeDependentFlowOf X u₀ u y₀) v ∈ ξ u₀ y₀)
include hX hloc

/-- **Short-time invariance of a family of subspaces propagates along trajectories.** Let `ξ_t` be
a time-dependent family of subspaces of the tangent spaces, and let `X` be a jointly `C¹`
time-dependent vector field whose flow, over short times, maps each subspace `ξ_{u₀}` into `ξ_u`
and back. Then along every trajectory the differential of the flow from `s` to `t` maps `ξ_s` into
`ξ_t`. -/
theorem map_mfderiv_timeDependentFlowOf_le_of_eventually
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    (ξ s x).map (mfderiv I I (timeDependentFlowOf X s t) x).toLinearMap ≤
      ξ t (timeDependentFlowOf X s t x) :=
  map_mfderiv_timeDependentFlowOf_le_of_eventually_of_mem hX Set.ordConnected_univ
    (A := Set.univ) (fun u₀ _ y₀ _ ↦ hloc u₀ y₀) trivial trivial (fun _ _ _ ↦ trivial) h

/-- **Short-time invariance of a family of subspaces gives invariance along trajectories.** Under
the hypotheses of `TauCeti.map_mfderiv_timeDependentFlowOf_le_of_eventually`, the differential of
the flow from `s` to `t` at `x` maps `ξ_s` at `x` onto `ξ_t` at the image of `x`. -/
theorem map_mfderiv_timeDependentFlowOf_eq_of_eventually
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    (ξ s x).map (mfderiv I I (timeDependentFlowOf X s t) x).toLinearMap =
      ξ t (timeDependentFlowOf X s t x) :=
  map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem hX Set.ordConnected_univ
    (A := Set.univ) (fun u₀ _ y₀ _ ↦ hloc u₀ y₀) trivial trivial (fun _ _ _ ↦ trivial) h

end Subspaces

/-! ### Regularity of the linearized flow -/

section Regularity

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] [CompleteSpace E]

/-- **The linearized flow is jointly `C^m` in time and in the tangent vector.** Let `X` be
jointly `C^n`, with `m + 1 ≤ n`. At every time `t` at which the flow from `(s, x)` is defined, the
tangent vector `dφ_{s, u} v` at `φ_{s, u}(x)` is a `C^m` function of the pair `(u, v)` into the
tangent bundle. -/
theorem contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod {m n : ℕ∞} (hmn : m + 1 ≤ n)
    [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (v : E) (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent m
      (fun p : ℝ × E ↦ Bundle.TotalSpace.mk' E (timeDependentFlowOf X s p.1 x)
        (mfderiv I I (timeDependentFlowOf X s p.1) x p.2)) (t, v) := by
  have hn : 1 ≤ n := le_add_self.trans hmn
  -- The tangent vector `(0, v)` to `ℝ × M` at `(u, x)` varies smoothly with `(u, v)`. The vector
  -- `v` is an element of the model space `E`, which is what `TangentSpace I x` unfolds to.
  have hlift : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I).tangent m
      (fun p : ℝ × E ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm (⟨p.1, 0⟩, ⟨x, p.2⟩)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).prodMk
        (contMDiff_tangentBundle_mk_constBase (v := fun p : ℝ × E ↦ p.2) contMDiff_snd x))
  -- The differential of the uncurried flow carries this lift to a `C^m` field along the trajectory.
  refine (ContMDiffAt.mfderiv_apply_sectionAlong (contMDiffAt_uncurry_timeDependentFlowOf hn hX h)
    (b := fun p : ℝ × E ↦ (p.1, x)) (s := fun p ↦ ((0, p.2) : ℝ × E)) (hlift (t, v))
    (by exact_mod_cast hmn)).congr_of_eventuallyEq ?_
  filter_upwards [(by fun_prop : Continuous fun p : ℝ × E ↦ ((s, p.1), x)).continuousAt
    |>.preimage_mem_nhds
      ((isOpen_timeDependentFlowDomain (hX.of_le (by exact_mod_cast hn))).mem_nhds h)] with p hp
  -- On the vertical vector `(0, v)`, the differential of the uncurried flow is that of `φ_{s, u}`.
  exact congrArg (Bundle.TotalSpace.mk' E _) (MDifferentiableAt.mfderiv_uncurry_apply_zero_mk
    ((contMDiffAt_uncurry_timeDependentFlowOf hn hX hp).mdifferentiableAt
      (by exact_mod_cast (one_pos.trans_le hn).ne')) p.2).symm

/-- **The linearized flow is `C^m` in time.** Let `X` be jointly `C^n`, with `m + 1 ≤ n`.
At every time `t` at which the flow from `(s, x)` is defined, the tangent vector
`dφ_{s, u} v` at `φ_{s, u}(x)` is a `C^m` function of `u` into the tangent bundle. -/
theorem contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf {m n : ℕ∞} (hmn : m + 1 ≤ n)
    [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (v : TangentSpace I x) (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m (fun u ↦ Bundle.TotalSpace.mk' E (timeDependentFlowOf X s u x)
      (mfderiv I I (timeDependentFlowOf X s u) x v)) t :=
  (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod hmn hX v h).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)

end Regularity

end TauCeti
