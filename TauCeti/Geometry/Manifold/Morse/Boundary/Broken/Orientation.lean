/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Comparison
public import TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# The orientation of the spaces of index-two trajectories near a broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold, `X` a Morse–Smale pseudo-gradient
adapted to `f`, linear in Morse charts `φp`, `φr`, `φq` at critical points `p`, `r`, `q` with
`ind p = ind r + 1 = ind q + 2`, and `op`, `or`, `oq` orientations of their unstable manifolds. The
space of trajectories from `p` to `q` is one-dimensional, oriented at each of its points by
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`, and its arcs end at the trajectories
broken once at a critical point `r` of intermediate index. The integral `∂ ∘ ∂ = 0` compares the
sign of such a broken trajectory, the product `ε(u) ε(v)` of the signs of its two components
(`TauCeti.IsAdaptedPseudoGradient.brokenTrajectorySign`), with the direction in which the
orientation of the arcs points at it. This file computes the orientation of the arcs near the
broken trajectory, through the limit of their comparison maps.

Let `u` be a trajectory from `p` to `r` through `y₀` and `v` one from `r` to `q` through `z₀`, and
let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀`, with times `Tₙ → ∞` such that `Φ_{Tₙ} yₙ → z₀`.

* **The comparison maps converge.** The comparison maps `C_{pq}(yₙ)` tend to
  `G = (id × B₂) ∘ A`, where `A = C_{pr}(y₀) : Vp → ℝ × Vr` is the comparison map of `u` and
  `B = (B₁, B₂) = C_{rq}(z₀) : Vr → ℝ × Vq` that of `v`
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`).
* **The orientation of the limiting kernel.** Under the Morse–Smale condition `A` and `B` are
  isomorphisms (`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`), so `G` is onto
  (`TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison`) with kernel the
  line `A⁻¹ (0 × B⁻¹ (ℝ × 0))`, spanned by the gluing direction `g`, the vector with `A g = (0, w₀)`
  and `B w₀ = (1, 0)`. Orient this kernel from `op` and `[ℝ][oq]` as the spaces of trajectories
  are oriented, subspace first. Then a vector `w` of the kernel is positive exactly when
  `-ε(u) ε(v) (B (A w).2).1 > 0`
  (`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_broken`): the
  limiting kernel is oriented by `-ε(u) ε(v) g`. The linear algebra is
  `Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv`.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `yₙ`,
  a vector of `Vp` close to `w` spanning the tangent line of the space of trajectories, read through
  the unstable frame, is positive for its orientation exactly when `-ε(u) ε(v) (B (A w).2).1 > 0`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken`).

The gluing direction points out of the space of unbroken trajectories at the broken trajectory
(`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction`). Read together, the two facts say
that at every broken trajectory the orientation of the arcs points outward exactly when
`-ε(u) ε(v) = 1`, the same sign rule at every end. This is the comparison through which the
vanishing signed count of the ends of a compact oriented one-manifold
(`TauCeti.ncard_eq_ncard_of_forall_exists_homeomorph_Ico`) is to cancel the signed counts of
broken trajectories in `∂ ∘ ∂`; assembling it into oriented charts of the compactified space is not
done here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `surjective_prodMap_comp_trajectoryComparison`,
  `finrank_ker_prodMap_comp_trajectoryComparison`: the limit of the comparison maps at a broken
  trajectory is onto, with a one-dimensional kernel when `ind p = ind q + 2`.
* `basis_orientation_eq_shortExactLeft_ker_iff_of_broken`: the orientation of that kernel is
  given by minus the product of the signs of the two trajectories.
* `eventually_trajectorySpaceOrientation_eq_iff_of_broken`: so is the orientation of the space of
  index-two trajectories near the broken trajectory.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the
  boundary of the compactified space of index-two trajectories).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (orientations, and the proof that the integral Morse boundary squares to zero).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p r q : M} {φp : MorseChart E f p}
  {φr : MorseChart E f r} {φq : MorseChart E f q}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφr hφq

variable {y₀ z₀ : M}

/-- **The limit at a broken trajectory is onto.** For a Morse–Smale `X` and critical points
`p ≠ r ≠ q`, at points `y₀` of a trajectory from `p` to `r` and `z₀` of a trajectory from `r` to
`q`, the map `(id × B₂) ∘ C_{pr}(y₀)` is onto, where `B₂` is the second component of `C_{rq}(z₀)`:
both comparison maps are onto, whatever the indices
(`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`). -/
theorem surjective_prodMap_comp_trajectoryComparison (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hpr : p ≠ r) (hrq : r ≠ q)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q) :
    Surjective (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)) := by
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_prodMap']
  refine (Surjective.prodMap surjective_id fun w ↦ ?_).comp
    (surjective_trajectoryComparison hφp hφr hMS hf hpr hy₀)
  obtain ⟨v, hv⟩ := surjective_trajectoryComparison hφr hφq hMS hf hrq hz₀ (0, w)
  exact ⟨v, by simpa using congrArg Prod.snd hv⟩

omit hφp hφr hφq in
/-- **The kernel of the limit is a line.** Where `(id × B₂) ∘ C_{pr}(y₀)` is onto, as at a broken
trajectory (`TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison`), its
kernel is one-dimensional when `ind p = ind q + 2`. -/
theorem finrank_ker_prodMap_comp_trajectoryComparison
    (hG : Surjective (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2) :
    finrank ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap) = 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
    ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
      (hX.trajectoryComparison φp φr y₀)).toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_prod_negativeWeight_fun,
    φp.finrank_negativeWeight_fun] at hrk
  omega

/-- **The orientation at a broken trajectory.** Let `X` be Morse–Smale and `p`, `r`, `q` critical
points with `ind p = ind r + 1 = ind q + 2`, with orientations `op`, `or`, `oq` of their unstable
manifolds. Let `y₀` be a point of a trajectory `u` from `p` to `r` and `z₀` a point of a
trajectory `v` from `r` to `q`. Orient the kernel of the limit `G = (id × B₂) ∘ A` of the
comparison maps (`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`), where
`A = C_{pr}(y₀)` and `B = (B₁, B₂) = C_{rq}(z₀)`, from `op` and `[ℝ][oq]`, subspace first, as
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation` orients the spaces of trajectories.
Then a vector `w` spanning this kernel is positive exactly when `-ε(u) ε(v) (B (A w).2).1 > 0`,
where `ε(u)` and `ε(v)` are the signs of the two trajectories. For the gluing direction `g`, with
`A g = (0, w₀)` and `B w₀ = (1, 0)`, the last factor is `1`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_broken (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
          (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀)
        (finrank_ker_prodMap_comp_trajectoryComparison
          (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
            (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀)
          (by omega))
        φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
          φq.finrank_negativeWeight_fun) ↔
      0 < -(hX.trajectorySign φp φr op or hpr y₀ * hX.trajectorySign φr φq or oq hrq z₀ : ℝ) *
        (hX.trajectoryComparison φr φq z₀ (hX.trajectoryComparison φp φr y₀ (b 0)).2).1 := by
  have hA := bijective_trajectoryComparison hφp hφr hMS hf hpr hy₀
  have hB := bijective_trajectoryComparison hφr hφq hMS hf hrq hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := or) (hpq := hpr) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_trajectorySign_eq_and_map_eq (op := or) (oq := oq) (hpq := hrq) hB
  -- Read the two signs as the units by which the comparison maps of the two trajectories carry
  -- the orientations, with the indices recast to that of `q`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f p =
        1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f r =
            1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) or) (finrank_self ℝ)
          ((LinearEquiv.ofBijective _ hB).finrank_eq.trans
            (by rw [φq.finrank_prod_negativeWeight_fun])) := by
    rw [Orientation.map_reindex, h₁]
    simp [MorseChart.trajectoryTargetOrientation_def, Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f r =
        1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) or) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
          φq.finrank_negativeWeight_fun := by
    rw [Orientation.map_reindex, h₂]
    simp [MorseChart.trajectoryTargetOrientation_def]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv _ _
    (fun _ ↦ by
      -- Both sides apply the same comparison maps. The first component of the left side is the
      -- identity of `ℝ` applied to a vector of `TangentSpace 𝓘(ℝ) (f y₀)`, which is `ℝ` only up to
      -- unfolding, so `simp` cannot use `id_eq` there.
      simp only [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_prodMap,
        ContinuousLinearMap.coe_id, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, comp_apply,
        trajectoryComparison_apply, LinearMap.prodMap_apply, LinearMap.id_coe,
        LinearEquiv.ofBijective_apply]
      exact Prod.ext (id_eq _) rfl)
    _ _ φq.finrank_negativeWeight_fun _ _ _ h₁' h₂', hu₁, hu₂]
  simp [LinearEquiv.ofBijective_apply]

/-- **The orientation of the spaces of index-two trajectories near a broken trajectory.** Let `X`
be Morse–Smale and `p`, `r`, `q` critical points with `ind p = ind r + 1 = ind q + 2`, so that the
space of trajectories from `p` to `q` is one-dimensional, oriented by
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`. Let `y₀` be a point of a trajectory
`u` from `p` to `r` and `z₀` a point of a trajectory `v` from `r` to `q`. Let
`yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀`, with `Φ_{Tₙ} yₙ → z₀` for times `Tₙ → ∞`, and let `wₙ ∈ Vp`
tend to a vector `w₀` spanning the kernel of the limit `(id × B₂) ∘ A` of the comparison maps,
where `A = C_{pr}(y₀)` and `B = (B₁, B₂) = C_{rq}(z₀)`. Then eventually, whenever `wₙ` spans the
tangent line of the space of trajectories at `yₙ`, read through the unstable frame, it is positive
for its orientation exactly when `-ε(u) ε(v) (B (A w₀).2).1 > 0`. -/
theorem eventually_trajectorySpaceOrientation_eq_iff_of_broken (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap))
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyl : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀))
    {w : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hw : Tendsto w l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX.trajectoryComparison φp φq (y n)))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq (y n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = w n i) →
      (hX.trajectorySpaceOrientation φp φq op oq (by omega) (y n) hC = b.orientation ↔
        0 < -(hX.trajectorySign φp φr op or hpr y₀ * hX.trajectorySign φr φq or oq hrq z₀ : ℝ) *
          (hX.trajectoryComparison φr φq z₀ (hX.trajectoryComparison φp φr y₀ (b₀ 0)).2).1) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀` in the chart `φr`.
  obtain ⟨a, ha⟩ := hX.exists_eventually_mem_linearForwardTimes hφr hy₀.2
  obtain ⟨a', ha'⟩ := hX.exists_eventually_mem_linearBackwardTimes hφr hf hz₀.1
  replace ha := ha.self_of_nhds hy₀.2
  replace ha' := ha'.self_of_nhds hz₀.1
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_broken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_trajectoryComparison_of_broken hφp hφr hφq hf hy₀.1 hy₀.2 ha hz₀.1 ha' hz₀.2 hy hyl
      hT hz)
    (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
      (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀) b₀ hw
    φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op)
    ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
      φq.finrank_negativeWeight_fun)] with n hn hC b hb
  rw [eq_comm, trajectorySpaceOrientation_def]
  exact (hn hC (finrank_ker_trajectoryComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_broken hφp hφr hφq hMS hf hpr hrq hy₀ hz₀ op
      or oq b₀)

end IsAdaptedPseudoGradient

end TauCeti
