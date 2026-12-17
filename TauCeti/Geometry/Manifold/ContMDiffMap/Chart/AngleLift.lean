/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.Topology

/-!
# Angle lifts of circle-valued maps in the weak Whitney topology

Let `M` be a simply connected `C^n` manifold, possibly with boundary or corners, and let
`x₀ ∈ M`. Every `C^n` map `g : M → ℝ/Tℤ` has a unique `C^n` **angle lift** relative to `x₀`: a real
function `θ` with `θ x₀ = 0` and `[θ x] = g x - g x₀` for every `x` (`ContMDiffMap.addCircleLift`,
characterized by `ContMDiffMap.eq_addCircleLift_iff`).

For a compact `M` with a locally compact model, for instance a compact finite-dimensional
manifold, the angle lift depends continuously on `g` for the weak Whitney topologies
(`ContMDiffMap.continuous_addCircleLift`). Near a map `g₀`, every `g` stays uniformly close to `g₀`,
so the differences `g x - g₀ x` lie in the source of the chart of the circle at `0`, which is a
local lift to `ℝ`. Reading these differences through that chart gives the angle lift of `g` as the
angle lift of `g₀` plus a superposition of the chart with `g - g₀`, corrected by a constant, and
superposition operators with a `C^n` map on an open set are continuous for a compact source
(`ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq`).

As a consequence, for a nonempty preconnected subset `K` of such an `M`, the
`C^n` maps `M → ℝ/Tℤ` that vanish on a neighbourhood of `K` form a contractible space
(`ContMDiffMap.contractibleSpace_addCircle_nhdsSet_eq_zero`). The angle lift of such a map,
relative to a point of `K`, vanishes near `K` (`ContMDiffMap.addCircleLift_eventually_eq_zero`),
and the maps `[(1 - t) θ]`, `t ∈ [0, 1]`, contract the space to the zero map.

On a rectangle, with `K` its boundary and `T = 2π`, these maps are the angles of the unit vector
fields equal to `∂ₓ` near the boundary. In Smale's proof that the diffeomorphisms of the square
equal to the identity near the boundary form a contractible space, this is the base of the map
sending a diffeomorphism `f` to the direction of `f_* ∂ₓ`.

## Main declarations

* `ContMDiffMap.continuous_addCircleLift`: for a compact source, the angle lift is continuous for
  the weak Whitney topologies.
* `ContMDiffMap.contractibleSpace_addCircle_nhdsSet_eq_zero`: the circle-valued maps vanishing near
  a nonempty preconnected set form a contractible space.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626, proof
  of Theorem B.
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : ℝ} [Fact (0 < T)] {n : ℕ∞ω}

/-! ### Continuity of the angle lift -/

section Continuity

variable [SimplyConnectedSpace M] [IsManifold I n M] [CompactSpace M] [LocallyCompactSpace E]

/-- **The angle lift is continuous.** On a compact simply connected manifold, the angle lift
relative to a base point is continuous for the weak Whitney topologies. -/
theorem continuous_addCircleLift (x₀ : M) :
    Continuous fun g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ ↦ g.addCircleLift x₀ := by
  classical
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  -- The chart of the circle at `0` is a local lift to `ℝ`, `C^n` on its open source `O`.
  let c := chartAt ℝ (0 : AddCircle T)
  let O : Opens (AddCircle T) := ⟨c.source, c.open_source⟩
  let σ : C^n⟮𝓘(ℝ), O; 𝓘(ℝ), ℝ⟯ := ⟨fun y ↦ c y, fun y ↦ contMDiffAt_subtype_iff.2
    ((contMDiffOn_chart (n := n)).contMDiffAt (c.open_source.mem_nhds y.property))⟩
  have hσ (y : O) : (σ y : AddCircle T) = y :=
    AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ _) y.property
  -- The pointwise difference `g - g₀` depends continuously on `g`.
  let sub : C^n⟮𝓘(ℝ).prod 𝓘(ℝ), AddCircle T × AddCircle T; 𝓘(ℝ), AddCircle T⟯ :=
    ⟨fun q ↦ q.1 - q.2, contMDiff_fst.sub contMDiff_snd⟩
  let δ (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) := sub.comp (g.prodMk g₀)
  have hδ : Continuous δ := (continuous_postcomp_manifoldWeakWhitney sub).comp
    (continuous_prodMk_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const))
  have hδ_apply (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (x : M) : δ g x = g x - g₀ x := by
    rw [comp_apply, prodMk_apply, coeFn_mk]
  -- Read the maps with values in `O` through the chart.
  let s (h : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    if hh : ∀ x, h x ∈ O then σ.comp (h.codRestrictOpens O hh) else 0
  have hs_apply (h : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (hh : ∀ x, h x ∈ O) (x : M) :
      s h x = σ ⟨h x, hh x⟩ := by
    simp only [s, hh, implies_true, dite_true, comp_apply]
    exact congrArg σ (Subtype.ext (coe_codRestrictOpens_apply h O hh x))
  have hδ₀ (x : M) : δ g₀ x ∈ O := by
    rw [hδ_apply, sub_self]
    exact mem_chart_source ℝ (0 : AddCircle T)
  have hsδ : ContinuousAt (fun g ↦ s (δ g)) g₀ :=
    (continuousAt_manifoldWeakWhitney_of_apply_eq O σ hs_apply hδ₀).comp hδ.continuousAt
  -- Near `g₀`, the angle lift of `g` is the angle lift of `g₀` plus the chart reading of
  -- `g - g₀`, normalized to vanish at `x₀`.
  let L (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    g₀.addCircleLift x₀ + (s (δ g) - const (s (δ g) x₀))
  have hL : ContinuousAt L g₀ := continuousAt_const.add (hsδ.sub
    (continuous_const_manifoldWeakWhitney.continuousAt.comp
      ((continuous_eval_const_manifoldWeakWhitney x₀).continuousAt.comp hsδ)))
  have hU : {g | ∀ x, δ g x ∈ O} ∈ 𝓝 g₀ :=
    ((isOpen_setOf_forall_mem O).preimage hδ).mem_nhds hδ₀
  refine hL.congr (eventually_of_mem hU fun g hg ↦ ?_)
  refine (eq_addCircleLift_iff g x₀).2 ⟨by simp [L], fun x ↦ ?_⟩
  simp only [L, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, const_apply, AddCircle.coe_add,
    AddCircle.coe_sub, coe_addCircleLift_apply, hs_apply _ hg, hσ, hδ_apply]
  abel

end Continuity

/-! ### Maps vanishing near a preconnected set -/

section Vanishing

variable [SimplyConnectedSpace M] [IsManifold I n M] [CompactSpace M] [LocallyCompactSpace E]
  {K : Set M}

/-- **The circle-valued maps vanishing near a preconnected set form a contractible space.** On a
compact simply connected manifold, for a nonempty preconnected set `K`, the `C^n` maps into
`AddCircle T` that vanish on a neighbourhood of `K` form a contractible space for the weak Whitney
topology. The contraction sends `g` at time `t` to `[(1 - t) θ]`, where `θ` is the angle lift of `g`
relative to a point of `K`. -/
theorem contractibleSpace_addCircle_nhdsSet_eq_zero (hK : IsPreconnected K) (hne : K.Nonempty) :
    ContractibleSpace {g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ // ∀ᶠ x in 𝓝ˢ K, g x = 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  have := (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := I) (M := M) (F := ℝ)
    (n := n)).continuousSMul
  let π : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), AddCircle T⟯ := ⟨(↑), AddCircle.contMDiff_coe T n⟩
  -- The contraction `(t, g) ↦ [(1 - t) θ_g]`, read on the maps vanishing near `K`.
  let F (q : unitInterval × {g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ // ∀ᶠ x in 𝓝ˢ K, g x = 0}) :
      C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ :=
    π.comp ((1 - (q.1 : ℝ)) • q.2.val.addCircleLift x₀)
  have hF_apply (q : unitInterval × {g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ // ∀ᶠ x in 𝓝ˢ K, g x = 0})
      (x : M) : F q x = (((1 - (q.1 : ℝ)) * q.2.val.addCircleLift x₀ x : ℝ) : AddCircle T) := by
    rw [comp_apply, coeFn_mk, coe_smul, Pi.smul_apply, smul_eq_mul]
  have hF : Continuous F := (continuous_postcomp_manifoldWeakWhitney π).comp
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      ((continuous_addCircleLift x₀).comp (continuous_subtypeVal.comp continuous_snd)))
  have hFK (q : unitInterval × {g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ // ∀ᶠ x in 𝓝ˢ K, g x = 0}) :
      ∀ᶠ x in 𝓝ˢ K, F q x = 0 := by
    filter_upwards [addCircleLift_eventually_eq_zero hK hx₀ q.2.property] with x hx
    simp [hF_apply, hx]
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨0, by simp⟩, ⟨{
    toFun := fun q ↦ ⟨F q, hFK q⟩
    continuous_toFun := hF.subtype_mk hFK
    map_zero_left := fun g ↦ Subtype.ext (ContMDiffMap.ext fun x ↦ ?_)
    map_one_left := fun g ↦ Subtype.ext (ContMDiffMap.ext fun x ↦ ?_) }⟩⟩
  · simp [hF_apply, g.property.self_of_nhdsSet x₀ hx₀]
  · simp [hF_apply]

end Vanishing

end ContMDiffMap
