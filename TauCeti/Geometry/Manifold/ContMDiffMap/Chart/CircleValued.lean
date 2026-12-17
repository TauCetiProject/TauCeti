/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Instances.Icc.Boundary
import TauCeti.Geometry.Manifold.Topology

/-!
# Circle-valued maps vanishing near a connected set form a contractible space

Let `M` be a compact, simply connected manifold, possibly with boundary or corners, and let `s` be
a nonempty connected subset of `M`. This file shows that the `C^n` maps `g : M → AddCircle T`
which vanish on a neighbourhood of `s` form a contractible space for the weak Whitney topology
(`ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_addCircle`). These maps form an additive
subgroup of the group of `C^n` maps into the circle (`ContMDiffMap.nhdsZeroAddSubgroup`).

For `M` the square `[0, 1]²` and `s` its boundary, these maps are the angle functions `g` of the
unit vector fields `v = (cos (2π g / T), sin (2π g / T))` on the square equal to `∂ₓ` near the
boundary. In Smale's proof that the diffeomorphisms of the square equal to the identity near the
boundary form a contractible space, the space of such unit vector fields is the base of the map
sending a diffeomorphism `f` to the normalized field `f_* ∂ₓ / |f_* ∂ₓ|`, whose fibre over `∂ₓ`
consists of the diffeomorphisms preserving the horizontal lines; its contractibility is the
statement proved here, read through the angle functions.

**Continuity of the angle lift.** On a simply connected manifold every `C^n` map `g` into the
circle has, for each base point `x₀`, a unique `C^n` angle lift `θ` with `θ x₀ = 0` and
`[θ x] = g x - g x₀` (`ContMDiffMap.addCircleLift`). For a compact `M` with a locally compact
model the angle lift depends continuously on `g` for the weak Whitney topologies
(`ContMDiffMap.continuous_addCircleLift`). Near a map `g₀`, every `g` stays uniformly close to
`g₀`, so the differences `g x - g₀ x` lie in the source of the chart of the circle at `0`, which
is a local lift to `ℝ`. Reading these differences through that chart gives the angle lift of `g`
as the angle lift of `g₀` plus a superposition of the chart with `g - g₀`, corrected by a
constant, and superposition operators with a `C^n` map on an open set are continuous for a
compact source (`ContMDiffMap.continuousAt_manifoldWeakWhitney_of_apply_eq`). The chart is
analytic on its source, so this works for every `n`, including `n = ω`.

**The contraction.** Fix `x₀ ∈ s`. If `g` vanishes near `s`, so does its angle lift `G` relative
to `x₀`, because `s` is connected (`ContMDiffMap.addCircleLift_eventually_eq_zero`). The
contraction is

`(t, g) ↦ [(1 - t) G]`,

which is `g` at `t = 0`, `0` at `t = 1`, and vanishes near `s` at all times. Everything is a
composition of continuous operations of the weak Whitney topology (pairing, postcomposition with a
fixed smooth map, constant maps) and of the angle lift.

Both hypotheses on `s` are needed. For `s` empty all maps are allowed, and their space is homotopy
equivalent to the circle. For `s` two distinct points `a` and `b` of the square, the difference
`G b - G a ∈ T ℤ` of the lifts is locally constant in `g` and takes every value in `T ℤ`, so the
space is disconnected. Simple connectivity of `M` is needed as well: on `M = AddCircle T` with `s`
a point, the degree of a map is locally constant and takes every integer value.

## Main declarations

* `ContMDiffMap.continuous_addCircleLift`: for a compact source, the angle lift is continuous for
  the weak Whitney topologies.
* `ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_addCircle`: the `C^n` circle-valued maps
  vanishing near a nonempty connected subset of a compact simply connected manifold form a
  contractible space.
* `ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod`: the `C^n` circle-valued
  maps on a rectangle vanishing near its boundary form a contractible space.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626, proof of
  Theorem B.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Proposition 1.33 (lifting
  criterion) and Proposition 1.34 (uniqueness of lifts).
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {T : ℝ} [Fact (0 < T)] {s : Set M}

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
  let r (h : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    if hh : ∀ x, h x ∈ O then σ.comp (h.codRestrictOpens O hh) else 0
  have hr_apply (h : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (hh : ∀ x, h x ∈ O) (x : M) :
      r h x = σ ⟨h x, hh x⟩ := by
    simp only [r, hh, implies_true, dite_true, comp_apply]
    exact congrArg σ (Subtype.ext (coe_codRestrictOpens_apply h O hh x))
  have hδ₀ (x : M) : δ g₀ x ∈ O := by
    rw [hδ_apply, sub_self]
    exact mem_chart_source ℝ (0 : AddCircle T)
  have hrδ : ContinuousAt (fun g ↦ r (δ g)) g₀ :=
    (continuousAt_manifoldWeakWhitney_of_apply_eq O σ hr_apply hδ₀).comp hδ.continuousAt
  -- Near `g₀`, the angle lift of `g` is the angle lift of `g₀` plus the chart reading of
  -- `g - g₀`, normalized to vanish at `x₀`.
  let L (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    g₀.addCircleLift x₀ + (r (δ g) - const (r (δ g) x₀))
  have hL : ContinuousAt L g₀ := continuousAt_const.add (hrδ.sub
    (continuous_const_manifoldWeakWhitney.continuousAt.comp
      ((continuous_eval_const_manifoldWeakWhitney x₀).continuousAt.comp hrδ)))
  have hU : {g | ∀ x, δ g x ∈ O} ∈ 𝓝 g₀ :=
    ((isOpen_setOf_forall_mem O).preimage hδ).mem_nhds hδ₀
  refine hL.congr (eventually_of_mem hU fun g hg ↦ ?_)
  refine (eq_addCircleLift_iff g x₀).2 ⟨by simp [L], fun x ↦ ?_⟩
  simp only [L, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, const_apply, AddCircle.coe_add,
    AddCircle.coe_sub, coe_addCircleLift_apply, hr_apply _ hg, hσ, hδ_apply]
  abel

/-- **Circle-valued maps vanishing near a connected set form a contractible space.** Let `M` be a
compact, simply connected manifold, possibly with boundary or corners, and `s` a nonempty
connected subset of `M`. The `C^n` maps `M → AddCircle T` which vanish on a neighbourhood of `s`
form a contractible space for the weak Whitney topology. For the square and its boundary, these
maps are the angle functions of the unit vector fields on the square equal to `∂ₓ` near the
boundary, the base of the fibration in Smale's proof that the diffeomorphisms of the square equal
to the identity near the boundary form a contractible space. -/
theorem contractibleSpace_nhdsZeroAddSubgroup_addCircle (hs : IsConnected s) :
    ContractibleSpace
      (nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s) := by
  obtain ⟨x₀, hx₀⟩ := hs.nonempty
  let q : C^n⟮𝓘(ℝ).prod 𝓘(ℝ), ℝ × ℝ; 𝓘(ℝ), AddCircle T⟯ :=
    ⟨fun p ↦ (((1 - p.1) * p.2 : ℝ) : AddCircle T),
      (AddCircle.contMDiff_coe T n).comp ((contMDiff_const.sub contMDiff_fst).mul contMDiff_snd)⟩
  -- The contraction `(t, g) ↦ [(1 - t) G]` for the angle lift `G` of `g` relative to `x₀`.
  let K : unitInterval × nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s →
      C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ := fun p ↦
    q.comp ((const (p.1 : ℝ)).prodMk ((p.2 : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯).addCircleLift x₀))
  have hKapply (p) (x : M) : K p x = (((1 - p.1) *
      (p.2 : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯).addCircleLift x₀ x : ℝ) : AddCircle T) := by
    simp only [K, comp_apply, prodMk_apply, const_apply]
    simp [q]
  have hKs (p) : K p ∈ nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s :=
    mem_nhdsZeroAddSubgroup_iff.2 <|
      (addCircleLift_eventually_eq_zero hs.isPreconnected hx₀
        (mem_nhdsZeroAddSubgroup_iff.1 p.2.property)).mono fun x hx ↦ by
        rw [hKapply, hx, mul_zero, AddCircle.coe_zero]
  have hK : Continuous K :=
    (continuous_postcomp_manifoldWeakWhitney q).comp
      (continuous_prodMk_manifoldWeakWhitney.comp
        ((continuous_const_manifoldWeakWhitney.comp
          (continuous_subtypeVal.comp continuous_fst)).prodMk
          ((continuous_addCircleLift x₀).comp (continuous_subtypeVal.comp continuous_snd))))
  refine (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨
    { toFun := fun p ↦ ⟨K p, hKs p⟩
      continuous_toFun := hK.subtype_mk hKs
      map_zero_left := fun g ↦ Subtype.ext <| ContMDiffMap.ext fun x ↦ by
        rw [hKapply]
        simp [apply_eq_zero_of_mem_nhdsZeroAddSubgroup g.property hx₀]
      map_one_left := fun g ↦ Subtype.ext <| ContMDiffMap.ext fun x ↦ by
        rw [hKapply]
        simp }⟩⟩

/-- **Angle functions on a rectangle vanishing near its boundary.** The `C^n` maps
`[a, b] × [c, d] → AddCircle T` which vanish on a neighbourhood of the boundary of the rectangle
form a contractible space for the weak Whitney topology. These are the angle functions of the unit
vector fields on the rectangle equal to `∂ₓ` near its boundary. -/
theorem contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod {a b c d : ℝ} [Fact (a < b)]
    [Fact (c < d)] :
    ContractibleSpace (nhdsZeroAddSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ))
      (G := AddCircle T) (n := n) (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) := by
  have : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace (nonempty_Icc.2 (Fact.out : a < b).le)
  have : ContractibleSpace (Icc c d) :=
    (convex_Icc c d).contractibleSpace (nonempty_Icc.2 (Fact.out : c < d).le)
  exact contractibleSpace_nhdsZeroAddSubgroup_addCircle TauCeti.isConnected_boundary_Icc_prod

end ContMDiffMap
