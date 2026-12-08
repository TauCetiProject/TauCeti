/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.TrajectorySpace
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing

/-!
# Symmetries of a Morse–Bott pseudo-gradient acting on trajectory spaces

Let `X` be a pseudo-gradient adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold `M`, and let `C` and `D`
be pieces of the critical set. A *symmetry* of `X` is a differentiable map `σ : M → M` with
`dσ (X y) = X (σ y)`. It commutes with the flow of `X`, so it carries the backward and forward
endpoints of an orbit to those of its image, and, when it maps `C` and `D` into themselves, it
preserves `W^u(C) ∩ W^s(D)` and induces a continuous map `trajectoryMap` of the space `𝓜(C, D)`
of unparametrized trajectories, compatible with the source and target maps. The declarations named
in this docstring are in the namespace `TauCeti.IsBottAdaptedPseudoGradient`.

If moreover `σ` preserves `f` and `C`, `D` are disjoint, then `σ` fixes the class of a trajectory
only if it fixes the trajectory pointwise (`trajectoryMap_mk_eq_mk_iff`): a time translate `Φ_t y`
of `y` with `f (Φ_t y) = f y` is `y` itself, since `f` strictly decreases along the trajectory. So
a symmetry moving a trajectory still moves it after the time translations are divided out.

This is the input for Frankel's situation, a circle action whose fixed points are the critical
points of an invariant Morse–Bott function `f`, such as the moment map of a Hamiltonian circle
action. Let a monoid `G`, preconnected as a topological space and acting continuously on `M`, act
through symmetries of `X` preserving `f`, `C` and `D`, and suppose every point of `M` fixed by all
of `G` is critical. Every point of `W^u(C) ∩ W^s(D)` is regular, hence moved by some element of
`G`, so the orbit of each trajectory is a preconnected subset of `𝓜(C, D)` with more than one
point. Consequently:

* a `G`-invariant totally disconnected subset of `S × 𝓜(C, D)`, for `G` acting on the second
  factor, is empty (`eq_empty_of_isTotallyDisconnected`);
* if `G` fixes `C` pointwise, then for every map `ι : S → M` the fibre product
  `{(a, γ) | ι a = source γ}` of an input `ι` with the source map is empty as soon as it is
  totally disconnected, for instance a manifold of dimension `0`
  (`setOf_apply_eq_trajectorySource_eq_empty`);
* if `G` fixes `C` and `D` pointwise, then in this fibre product the set of points with the same
  input point and the same target as a given point is never totally disconnected
  (`not_isTotallyDisconnected_setOf_fst_eq_and_trajectoryTarget_eq`); in particular, with the
  input point fixed, the target map is not injective on the fibre product;
* if `𝓜(C, D)` is totally disconnected it is empty (`isEmpty_of_totallyDisconnectedSpace`); in
  particular, when `W^u(C)` and `W^s(D)` meet transversally with `ind(-f) = k` on `C`,
  `ind f = l` on `D` and `dim M = k + l + 1`, so that `𝓜(C, D)` is a manifold of dimension `0`,
  there is no trajectory from `C` to `D`
  (`biUnion_unstableSet_inter_biUnion_stableSet_eq_empty`).

## Main definitions

* `trajectoryMap`: the map of `𝓜(C, D)` induced by a symmetry of the pseudo-gradient mapping `C`
  and `D` into themselves.

## Main results

* `apply_flow_of_mfderiv_eq`: a symmetry commutes with the flow.
* `apply_unstableEndpoint_of_mfderiv_eq`, `apply_stableEndpoint_of_mfderiv_eq`: it commutes with
  the endpoint maps.
* `trajectoryMap_mk_eq_mk_iff`: an `f`-invariant symmetry fixes the class of a trajectory exactly
  when it fixes the trajectory.
* `eq_empty_of_isTotallyDisconnected` and its consequences listed above.

## References

* T. Frankel, *Fixed points and torsion on Kähler manifolds*, Ann. of Math. **70** (1959), 1–8
  (the Hamiltonian of a circle action is a Morse–Bott function whose critical set is the fixed
  point set).
* D. M. Austin and P. J. Braam, *Morse–Bott theory and equivariant cohomology*, in *The Floer
  memorial volume*, Progr. Math. 133, Birkhäuser, 1995, Section 3 (trajectory spaces between
  critical submanifolds and their endpoint maps).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C D s t : Set M} {c d : ℝ}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)

/-! ### A single symmetry -/

section Symmetry

variable {σ : M → M} (hσ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) σ)
  (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X (σ y))
include hX hσ hσX

/-- **A symmetry of the pseudo-gradient commutes with its flow**: if `dσ (X y) = X (σ y)` for every
`y`, then `σ (Φ_t y) = Φ_t (σ y)`. -/
theorem apply_flow_of_mfderiv_eq (t : ℝ) (y : M) : σ (hX.flow t y) = hX.flow t (σ y) := by
  rw [hX.flow_apply, hX.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact hσ.apply_flowOf (hX.contMDiff.of_le (by simp)) hσX
    (hX.isCompleteVectorField.mem_flowDomain t y)

/-- **A symmetry of the pseudo-gradient commutes with the backward endpoint map.** -/
theorem apply_unstableEndpoint_of_mfderiv_eq (y : M) :
    σ (hX.unstableEndpoint y) = hX.unstableEndpoint (σ y) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_unstableEndpoint (σ y))
  refine ((hσ.continuous.tendsto _).comp (hX.tendsto_flow_unstableEndpoint y)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow_of_mfderiv_eq hσ hσX]

/-- **A symmetry of the pseudo-gradient commutes with the forward endpoint map.** -/
theorem apply_stableEndpoint_of_mfderiv_eq (y : M) :
    σ (hX.stableEndpoint y) = hX.stableEndpoint (σ y) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_stableEndpoint (σ y))
  refine ((hσ.continuous.tendsto _).comp (hX.tendsto_flow_stableEndpoint y)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow_of_mfderiv_eq hσ hσX]

/-- A symmetry of the pseudo-gradient mapping `s` into `t` maps the unstable set of `s` into that
of `t`. -/
theorem mapsTo_biUnion_unstableSet (hst : MapsTo σ s t) :
    MapsTo σ (⋃ p ∈ s, hX.flow.unstableSet p) (⋃ p ∈ t, hX.flow.unstableSet p) := fun y hy ↦ by
  rw [hX.mem_biUnion_unstableSet_iff] at hy ⊢
  rw [← hX.apply_unstableEndpoint_of_mfderiv_eq hσ hσX]
  exact hst hy

/-- A symmetry of the pseudo-gradient mapping `s` into `t` maps the stable set of `s` into that of
`t`. -/
theorem mapsTo_biUnion_stableSet (hst : MapsTo σ s t) :
    MapsTo σ (⋃ p ∈ s, hX.flow.stableSet p) (⋃ p ∈ t, hX.flow.stableSet p) := fun y hy ↦ by
  rw [hX.mem_biUnion_stableSet_iff] at hy ⊢
  rw [← hX.apply_stableEndpoint_of_mfderiv_eq hσ hσX]
  exact hst hy

variable (hσC : MapsTo σ C C) (hσD : MapsTo σ D D)

/-- **The map of trajectory spaces induced by a symmetry.** A symmetry `σ` of the pseudo-gradient,
`dσ (X y) = X (σ y)`, mapping `C` and `D` into themselves, maps `W^u(C) ∩ W^s(D)` into itself and
commutes with time translation, so it induces a map of the space `𝓜(C, D)` of unparametrized
trajectories from `C` to `D`, sending the class of `y` to that of `σ y`
(`TauCeti.IsBottAdaptedPseudoGradient.trajectoryMap_mk`). -/
noncomputable def trajectoryMap :
    Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) →
    Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :=
  Quotient.map
    (fun y ↦ ⟨σ y, ((hX.mapsTo_biUnion_unstableSet hσ hσX hσC).inter_inter
      (hX.mapsTo_biUnion_stableSet hσ hσX hσD)) y.property⟩)
    fun x y hxy ↦ by
      obtain ⟨t, ht⟩ := (Flow.orbitRelOn_apply x y).1 hxy
      exact (Flow.orbitRelOn_apply _ _).2 ⟨t, by rw [← hX.apply_flow_of_mfderiv_eq hσ hσX, ht]⟩

/-- The symmetry sends the class of the trajectory through `y` to the class of the trajectory
through `σ y`. -/
@[simp]
theorem trajectoryMap_mk
    (y : ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :
    hX.trajectoryMap hσ hσX hσC hσD (Quotient.mk _ y) =
      Quotient.mk _ ⟨σ y, ((hX.mapsTo_biUnion_unstableSet hσ hσX hσC).inter_inter
        (hX.mapsTo_biUnion_stableSet hσ hσX hσD)) y.property⟩ :=
  (rfl)

/-- The source of the image of a trajectory under a symmetry is the image of its source. -/
@[simp]
theorem trajectorySource_trajectoryMap (γ : Quotient (hX.flow.orbitRelOn
    ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) :
    hX.trajectorySource C D (hX.trajectoryMap hσ hσX hσC hσD γ) =
      σ (hX.trajectorySource C D γ) := by
  induction γ using Quotient.inductionOn with
  | h y => simp [hX.apply_unstableEndpoint_of_mfderiv_eq hσ hσX]

/-- The target of the image of a trajectory under a symmetry is the image of its target. -/
@[simp]
theorem trajectoryTarget_trajectoryMap (γ : Quotient (hX.flow.orbitRelOn
    ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) :
    hX.trajectoryTarget C D (hX.trajectoryMap hσ hσX hσC hσD γ) =
      σ (hX.trajectoryTarget C D γ) := by
  induction γ using Quotient.inductionOn with
  | h y => simp [hX.apply_stableEndpoint_of_mfderiv_eq hσ hσX]

/-- The map of trajectory spaces induced by a symmetry is continuous for the quotient
topologies. -/
theorem continuous_trajectoryMap : Continuous (hX.trajectoryMap hσ hσX hσC hσD) :=
  (hσ.continuous.comp continuous_subtypeVal).subtype_mk _ |>.quotient_map' _

/-- **A symmetry preserving `f` fixes only the trajectories it fixes pointwise.** If `σ` preserves
`f` and `C` and `D` are disjoint, then `σ` fixes the class in `𝓜(C, D)` of the trajectory through
`y` exactly when `σ y = y`: a time translate `Φ_t y` with `f (Φ_t y) = f y` is `y` itself, since
`f` strictly decreases along the trajectory. -/
theorem trajectoryMap_mk_eq_mk_iff (hf : ∀ y, f (σ y) = f y) (hCD : Disjoint C D)
    (y : ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :
    hX.trajectoryMap hσ hσX hσC hσD (Quotient.mk _ y) = Quotient.mk _ y ↔ σ y = y := by
  rw [trajectoryMap_mk, Quotient.eq, Flow.orbitRelOn_apply]
  dsimp only
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨0, by rw [Flow.map_zero_apply, h]⟩⟩
  -- `f (Φ_t y) = f (σ y) = f y = f (Φ_0 y)`, and `t ↦ f (Φ_t y)` is injective.
  have ht0 : t = 0 :=
    (hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD
      y.property).injective (by simp only [ht, hf, Flow.map_zero_apply])
  rw [← ht, ht0, Flow.map_zero_apply]

end Symmetry

/-- The identity induces the identity of the trajectory space. -/
@[simp]
theorem trajectoryMap_id :
    hX.trajectoryMap (C := C) (D := D) mdifferentiable_id (fun y ↦ by simp) (mapsTo_id C)
      (mapsTo_id D) = id := by
  funext γ
  induction γ using Quotient.inductionOn with
  | h y => rfl

/-- The map of trajectory spaces induced by a composite of symmetries is the composite of the
induced maps. -/
theorem trajectoryMap_comp {σ τ : M → M} (hσ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) σ)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X (σ y)) (hσC : MapsTo σ C C)
    (hσD : MapsTo σ D D) (hτ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) τ)
    (hτX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) τ y (X y) = X (τ y)) (hτC : MapsTo τ C C)
    (hτD : MapsTo τ D D) :
    hX.trajectoryMap (hσ.comp hτ)
        (fun y ↦ by rw [mfderiv_comp y (hσ (τ y)) (hτ y), ContinuousLinearMap.comp_apply, hτX,
          hσX, comp_apply])
        (hσC.comp hτC) (hσD.comp hτD) =
      hX.trajectoryMap hσ hσX hσC hσD ∘ hX.trajectoryMap hτ hτX hτC hτD := by
  funext γ
  induction γ using Quotient.inductionOn with
  | h y => rfl

/-! ### Connected symmetry groups -/

section Action

variable {G : Type*} [Monoid G] [TopologicalSpace G] [PreconnectedSpace G] [MulAction G M]
  [ContinuousSMul G M]
  (hGd : ∀ g : G, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) fun y : M ↦ g • y)
  (hGX : ∀ (g : G) (y : M), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M ↦ g • y) y (X y) = X (g • y))
  (hGf : ∀ (g : G) (y : M), f (g • y) = f y)
  (hfix : ∀ y : M, (∀ g : G, g • y = y) → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0)
  (hCD : Disjoint C D)

include hGf hfix hCD in
/-- **A connected symmetry group leaves no totally disconnected invariant set of trajectories.**
Let a preconnected monoid `G` act continuously on `M` through symmetries of the pseudo-gradient
that preserve `f` and map `C` and `D` into themselves, and suppose that every point of `M` fixed by
all of `G` is a critical point of `f`, as for the circle action generated by a moment map. Let `G`
act on `S × 𝓜(C, D)` through the second factor. Then every `G`-invariant totally disconnected
subset of `S × 𝓜(C, D)` is empty: the orbit of a trajectory is a preconnected set, which is not a
single point since the points of `W^u(C) ∩ W^s(D)` are regular. -/
theorem eq_empty_of_isTotallyDisconnected (hGC : ∀ g : G, MapsTo (fun y : M ↦ g • y) C C)
    (hGD : ∀ g : G, MapsTo (fun y : M ↦ g • y) D D) {S : Type*} [TopologicalSpace S]
    {P : Set (S × Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)))}
    (hP : ∀ g : G, ∀ x ∈ P, (x.1, hX.trajectoryMap (hGd g) (hGX g) (hGC g) (hGD g) x.2) ∈ P)
    (hPd : IsTotallyDisconnected P) : P = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun ⟨a, γ⟩ hx ↦ ?_
  induction γ using Quotient.inductionOn with
  | h y =>
    -- The orbit of `(a, [y])` is a preconnected subset of `P`, hence a single point.
    let o : G → S × Quotient (hX.flow.orbitRelOn
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :=
      fun g ↦ (a, hX.trajectoryMap (hGd g) (hGX g) (hGC g) (hGD g) (Quotient.mk _ y))
    have ho : Continuous o := continuous_const.prodMk <| continuous_quotient_mk'.comp <|
      (continuous_id.smul continuous_const).subtype_mk _
    have hoP : range o ⊆ P := by
      rintro _ ⟨g, rfl⟩
      exact hP g _ hx
    have ho1 (g : G) : o g = o 1 := hPd _ hoP (isPreconnected_range ho) (mem_range_self g)
      (mem_range_self 1)
    -- So every element of `G` fixes `y`, which is therefore critical: a contradiction.
    refine hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD y.property
      (hfix _ fun g ↦ ?_)
    have hg := congrArg Prod.snd (ho1 g)
    simp only [o, trajectoryMap_mk, one_smul] at hg
    exact (hX.trajectoryMap_mk_eq_mk_iff (hGd g) (hGX g) (hGC g) (hGD g) (hGf g) hCD y).1
      (by simpa only [trajectoryMap_mk] using hg)

include hGd hGX hGf hfix hCD in
/-- **No rigid trajectories with a fixed input.** If the symmetries also fix `C` pointwise, then
for every map `ι : S → M`, the fibre product `{(a, γ) | ι a = source γ}` of `ι` with the source
map of `𝓜(C, D)` is empty as soon as it is totally disconnected, for instance a manifold of
dimension `0`: the symmetries move each trajectory without moving its source. -/
theorem setOf_apply_eq_trajectorySource_eq_empty (hGC : ∀ g : G, ∀ p ∈ C, g • p = p)
    (hGD : ∀ g : G, MapsTo (fun y : M ↦ g • y) D D) {S : Type*} [TopologicalSpace S] (ι : S → M)
    (hPd : IsTotallyDisconnected {x : S × Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) |
        ι x.1 = hX.trajectorySource C D x.2}) :
    {x : S × Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) |
        ι x.1 = hX.trajectorySource C D x.2} = ∅ := by
  have hGC' (g : G) : MapsTo (fun y : M ↦ g • y) C C := fun p hp ↦ by
    simp only [hGC g p hp, hp]
  refine hX.eq_empty_of_isTotallyDisconnected hGd hGX hGf hfix hCD hGC' hGD (fun g x hx ↦ ?_) hPd
  rw [mem_ofPred_eq, trajectorySource_trajectoryMap, hGC g _ (hX.trajectorySource_mem _)]
  exact hx

include hGd hGX hGf hfix hCD in
/-- **The target map drops rank on a fibre product with a fixed input.** If the symmetries fix `C`
and `D` pointwise, then for every map `ι : S → M` and every point `x` of the fibre product
`{(a, γ) | ι a = source γ}`, the set of points of the fibre product with the same input point and
the same target as `x` is not totally disconnected: it contains the orbit of `x`, a preconnected
set with more than one point. -/
theorem not_isTotallyDisconnected_setOf_fst_eq_and_trajectoryTarget_eq
    (hGC : ∀ g : G, ∀ p ∈ C, g • p = p) (hGD : ∀ g : G, ∀ q ∈ D, g • q = q) {S : Type*}
    [TopologicalSpace S] (ι : S → M) {x : S × Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))}
    (hx : ι x.1 = hX.trajectorySource C D x.2) :
    ¬ IsTotallyDisconnected {x' : S × Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) |
        ι x'.1 = hX.trajectorySource C D x'.2 ∧ x'.1 = x.1 ∧
          hX.trajectoryTarget C D x'.2 = hX.trajectoryTarget C D x.2} := fun hPd ↦ by
  have hGC' (g : G) : MapsTo (fun y : M ↦ g • y) C C := fun p hp ↦ by
    simp only [hGC g p hp, hp]
  have hGD' (g : G) : MapsTo (fun y : M ↦ g • y) D D := fun q hq ↦ by
    simp only [hGD g q hq, hq]
  refine (eq_empty_iff_forall_notMem.1 (hX.eq_empty_of_isTotallyDisconnected hGd hGX hGf hfix hCD
    hGC' hGD' ?_ hPd)) x ⟨hx, rfl, rfl⟩
  rintro g x' ⟨hx's, hx'1, hx't⟩
  refine ⟨?_, hx'1, ?_⟩
  · rw [trajectorySource_trajectoryMap, hGC g _ (hX.trajectorySource_mem _)]
    exact hx's
  · rw [trajectoryTarget_trajectoryMap, hGD g _ (hX.trajectoryTarget_mem _)]
    exact hx't

include hGd hGX hGf hfix hCD in
/-- **A totally disconnected space of invariant trajectories is empty.** If a preconnected monoid
acts through symmetries of the pseudo-gradient that preserve `f`, `C` and `D`, with only critical
points fixed by all of it, and the space `𝓜(C, D)` of unparametrized trajectories is totally
disconnected, for instance discrete, then it is empty. -/
theorem isEmpty_of_totallyDisconnectedSpace (hGC : ∀ g : G, MapsTo (fun y : M ↦ g • y) C C)
    (hGD : ∀ g : G, MapsTo (fun y : M ↦ g • y) D D)
    [TotallyDisconnectedSpace (Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)))] :
    IsEmpty (Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) := by
  refine ⟨fun γ ↦ ?_⟩
  have h := hX.eq_empty_of_isTotallyDisconnected (S := Unit) (P := univ) hGd hGX hGf hfix hCD hGC
    hGD (fun _ _ _ ↦ mem_univ _) (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact (eq_empty_iff_forall_notMem.1 h) ((), γ) (mem_univ _)

include hGd hGX hGf hfix hCD in
/-- **No invariant trajectories in dimension zero.** Let `C` and `D` be disjoint pieces of the
critical set on the levels `c` and `d`, each containing every critical point near each of its
points, with the Morse index of `-f` equal to `k` on `C` and that of `f` equal to `l` on `D`, and
suppose that `W^u(C)` and `W^s(D)` meet transversally and `dim M = k + l + 1`, so that the space of
unparametrized trajectories from `C` to `D` is a manifold of dimension `0`. If a preconnected
monoid acts through symmetries of the pseudo-gradient that preserve `f`, `C` and `D`, with only
critical points fixed by all of it, then there is no trajectory from `C` to `D`. -/
theorem biUnion_unstableSet_inter_biUnion_stableSet_eq_empty (hC : ∀ p ∈ C, f p = c)
    (hD : ∀ q ∈ D, f q = d) (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
    (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D) {k l : ℕ}
    (hk : ∀ p ∈ C, manifoldMorseIndex 𝓘(ℝ, E) (-f) p = k)
    (hl : ∀ q ∈ D, manifoldMorseIndex 𝓘(ℝ, E) f q = l)
    (htr : ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hdim : k + l + 1 = Module.finrank ℝ E) (hGC : ∀ g : G, MapsTo (fun y : M ↦ g • y) C C)
    (hGD : ∀ g : G, MapsTo (fun y : M ↦ g • y) D D) :
    (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q = ∅ := by
  -- The space of trajectories is a manifold modelled on the zero subspace, hence discrete.
  obtain ⟨cs, -, -, -⟩ := hX.exists_isManifold_orbitQuotient hC hD hfs hCo hDo hCD hk hl htr
    (L := ⊥) (by rw [finrank_bot, zero_add, hdim])
  have : DiscreteTopology (Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) :=
    ChartedSpace.discreteTopology (⊥ : Submodule ℝ E) _
  have h := hX.isEmpty_of_totallyDisconnectedSpace hGd hGX hGf hfix hCD hGC hGD
  exact eq_empty_iff_forall_notMem.2 fun y hy ↦ h.false (Quotient.mk _ ⟨y, hy⟩)

end Action

end IsBottAdaptedPseudoGradient

end TauCeti
