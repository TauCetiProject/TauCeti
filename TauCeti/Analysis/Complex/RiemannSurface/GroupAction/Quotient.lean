/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.GroupAction.RotationConstant
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Analysis.Complex.RiemannSurface.Descent
import TauCeti.Analysis.Complex.RiemannSurface.Ramification
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.OpenPartialHomeomorph.Quotient

/-!
# The quotient of a Riemann surface by a properly discontinuous group action

Let a group `G` act properly discontinuously by holomorphic maps on a Hausdorff Riemann surface `X`,
for instance let `G` be finite. This file makes the orbit space `X / G` a Riemann surface for which
the orbit projection `π : X → X / G` is holomorphic, including at the orbits of points with
nontrivial stabilizer.

A homeomorphism `c` from an open subset of `X / G` onto an open subset of `ℂ` is a chart of `X / G`
when `c ∘ π` is holomorphic on `π⁻¹(c.source)`, so the atlas depends on no choices. At the orbit of
`x` such a chart is `[z] ↦ e z ^ m`, where `e` is a linearizing coordinate at `x`
(`TauCeti.RiemannSurface.exists_linearizingChart`) and `m` is the number of rotation constants at
`x`: two points near `x` lie in one orbit exactly when their coordinates differ by a rotation
constant, that is, by an `m`-th root of unity. Holomorphy of the transition maps is holomorphic
descent along `c ∘ π`. The descent of `e ^ m` to a chart of `X / G` is
`IsOpenQuotientMap.exists_openPartialHomeomorph_of_forall_iff`, which abstracts the construction of
the charts of the quotient by the coincident-branch relation of a pseudoholomorphic curve in
`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface`.

So `π` has local multiplicity `m` at `x`. If `X` is connected and the action is faithful, `m` is
the order of the stabilizer of `x`. If moreover `G` is finite, `π` has degree the order of `G`, and
if `X` is also compact, only finitely many points of `X` have a nontrivial stabilizer.

The Hausdorff hypothesis cannot be dropped, even for a finite group: glue two copies of `ℂ` along
`ℂ ∖ ℝ` by `z ↦ -z`, with the involution exchanging the copies. In the quotient, which is `ℂ` with
`z` and `-z` identified for `z ∉ ℝ`, no neighbourhood of `0` is Hausdorff.

The atlas `TauCeti.RiemannSurface.orbitRelQuotientChartedSpace` is not a global instance, because
on orbit spaces of particular actions, and for free actions, other atlases are instances already.

## Main definitions

* `TauCeti.RiemannSurface.orbitRelQuotientChartedSpace`: the atlas of `X / G`.
* `TauCeti.RiemannSurface.quotientFiniteHolomorphicMap`: the orbit projection of a finite group as
  a finite holomorphic map.

## Main results

* `TauCeti.RiemannSurface.exists_orbitRelQuotient_chart_eq_pow`: the chart `[z] ↦ e z ^ m`.
* `TauCeti.RiemannSurface.isManifold_orbitRelQuotient`,
  `TauCeti.RiemannSurface.t2Space_orbitRelQuotient`: `X / G` is a Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.mem_maximalAtlas_orbitRelQuotient_iff`: the atlas of `X / G` is maximal.
* `TauCeti.RiemannSurface.mdifferentiable_quotientMk`,
  `TauCeti.RiemannSurface.mdifferentiable_comp_quotientMk_iff`: `π` is holomorphic, and a map on
  `X / G` is holomorphic exactly when its pullback along `π` is.
* `TauCeti.RiemannSurface.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk`: a map
  on `X / G` is holomorphic at the orbit of `x` when its pullback along `π` is holomorphic near `x`.
* `TauCeti.RiemannSurface.localMultiplicity_quotientMk`,
  `TauCeti.RiemannSurface.localMultiplicity_quotientMk_eq_card_stabilizer`: the local multiplicity
  of `π`.
* `TauCeti.RiemannSurface.fiberMultiplicitySum_quotientMk_mul_card_ker`,
  `TauCeti.RiemannSurface.degree_quotientMk_mul_card_ker`,
  `TauCeti.RiemannSurface.degree_quotientMk`: the fibre sums and the degree of `π`, for a finite
  group acting on a connected surface.
* `TauCeti.RiemannSurface.finite_setOf_stabilizer_ne_bot`: a faithful action of a finite group on
  a compact connected surface is free off a finite set.

## References

* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section III.7.
* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS,
  1995, Chapter III, §3.
-/

public section

open Function MulAction TauCeti.MulAction Set Filter Topology IsManifold
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ChartedSpace ℂ X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X]

section Chart

variable {x : X} {W : Set X} {e : OpenPartialHomeomorph X ℂ}

/-- In a clean neighbourhood of `x` with a linearizing coordinate `e`, two points lie in one orbit
exactly when their coordinates have the same `m`-th power, for the number `m` of rotation constants
at `x`. -/
private theorem quotientMk_eq_iff_pow_eq [Finite (stabilizer G x)] (hW : IsGClean G x W)
    (hWe : e.source ⊆ W)
    (he : ∀ g : stabilizer G x, ∀ z ∈ e.source,
      (g : G) • z ∈ e.source ∧ e ((g : G) • z) = rotationConstant x g * e z)
    {z w : X} (hz : z ∈ e.source) (hw : w ∈ e.source) :
    (Quotient.mk (orbitRel G X) z = Quotient.mk (orbitRel G X) w) ↔
      e z ^ Nat.card (rotationConstant (G := G) x).range =
        e w ^ Nat.card (rotationConstant (G := G) x).range := by
  set R := (rotationConstant (G := G) x).range with hR
  have : Finite R := Finite.Set.finite_range (rotationConstant (G := G) x)
  have hroots : R = rootsOfUnity (Nat.card R) ℂ := R.eq_rootsOfUnity_natCard
  rw [quotientMk_eq_quotientMk_iff_exists_smul_eq,
    pow_eq_pow_iff_exists_rootsOfUnity_smul Nat.card_pos.ne']
  constructor
  · rintro ⟨g, rfl⟩
    let g' : stabilizer G x := ⟨g, (hW.smul_mem_iff (hWe hz)).1 (hWe hw)⟩
    exact ⟨⟨rotationConstant x g', hroots ▸ ⟨g', rfl⟩⟩, (he g' z hz).2.symm⟩
  · rintro ⟨⟨ζ, hζ⟩, h⟩
    rw [← hroots, hR] at hζ
    obtain ⟨g, rfl⟩ := hζ
    exact ⟨g, e.injOn (he g z hz).1 hw ((he g z hz).2.trans h)⟩

/-- **The charts of the orbit space.** At the orbit of `x` there is a homeomorphism `c` from an open
subset of `X / G` onto an open subset of `ℂ` whose pullback to `X` is holomorphic, and a holomorphic
chart `e` of `X` centred at `x`, with `c [z] = e z ^ m` for the number `m` of rotation constants at
`x`. The source of `e` is invariant under the stabilizer of `x`, each element of which acts on it as
the rotation by its rotation constant. -/
theorem exists_orbitRelQuotient_chart_eq_pow [ProperlyDiscontinuousSMul G X] [T2Space X]
    [IsManifold 𝓘(ℂ) 1 X] (x : X) :
    ∃ (c : OpenPartialHomeomorph (orbitRel.Quotient G X) ℂ) (e : OpenPartialHomeomorph X ℂ),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
        (Quotient.mk (orbitRel G X) ⁻¹' c.source) ∧
      e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧ e x = 0 ∧
      MapsTo (Quotient.mk (orbitRel G X)) e.source c.source ∧
      (∀ g : stabilizer G x, ∀ z ∈ e.source,
        (g : G) • z ∈ e.source ∧ e ((g : G) • z) = rotationConstant x g * e z) ∧
      ∀ z ∈ e.source, c (Quotient.mk (orbitRel G X) z) =
        e z ^ Nat.card (rotationConstant (G := G) x).range := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have := ChartedSpace.locallyCompactSpace ℂ X
  have : Finite (stabilizer G x) := ProperlyDiscontinuousSMul.finite_stabilizer x
  obtain ⟨W, -, hW⟩ := exists_isGClean_of_properlyDiscontinuousSMul (G := G) x univ univ_mem
  obtain ⟨e, heA, -, -, hxe, hex, hWe, -, he⟩ := exists_linearizingChart (G := G) hW.mem_nhds
  have : Finite (rotationConstant (G := G) x).range :=
    Finite.Set.finite_range (rotationConstant (G := G) x)
  have : Nonempty X := ⟨x⟩
  have : NeZero (Nat.card (rotationConstant (G := G) x).range) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, hcs, hc⟩ :=
    (isOpenQuotientMap_quotientMk (Γ := G) (T := X)).exists_openPartialHomeomorph_of_forall_iff
      e.open_source subset_rfl (continuous_pow _) (Complex.isOpenQuotientMap_pow _).isOpenMap
      fun z hz w hw ↦ quotientMk_eq_iff_pow_eq hW hWe he hz hw
  refine ⟨c, e, ?_, heA, hxe, hex, hcs ▸ mapsTo_image _ e.source, he, hc⟩
  -- `c ∘ π = e ^ m` on `e.source`, and holomorphy spreads along the orbits.
  rintro y hy
  rw [mem_preimage, hcs] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨g, rfl⟩ := quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hzy
  refine (MDifferentiableAt.smul_point_of_apply_smul_eq_self (n := 1)
    (f := c ∘ Quotient.mk (orbitRel G X)) ?_ one_ne_zero
    fun _ ↦ congrArg c orbitRel.Quotient.quotient_smul_eq).mdifferentiableWithinAt
  exact ((mdifferentiableAt_of_mem_maximalAtlas heA hz).pow _).congr_of_eventuallyEq
    (EqOn.eventuallyEq_of_mem hc (e.open_source.mem_nhds hz))

end Chart

section Structure

/-- The orbit projection of a properly discontinuous action on a Riemann surface is constant near no
point. -/
private theorem not_eventuallyConst_nhds_quotientMk [ProperlyDiscontinuousSMul G X] [T2Space X]
    (x : X) : ¬ EventuallyConst (Quotient.mk (orbitRel G X)) (𝓝 x) := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have := ChartedSpace.locallyCompactSpace ℂ X
  have := (chartAt ℂ x).nhdsNE_neBot (mem_chart_source ℂ x)
  exact MulAction.not_eventuallyConst_quotientMk x

variable (G X) [ProperlyDiscontinuousSMul G X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X]

/-- **The atlas of the orbit space** of a group acting properly discontinuously by holomorphic maps
on a Hausdorff Riemann surface: its charts are the homeomorphisms `c` from open subsets of `X / G`
onto open subsets of `ℂ` whose pullback `c ∘ π` along the orbit projection is holomorphic. -/
@[instance_reducible]
noncomputable def orbitRelQuotientChartedSpace : ChartedSpace ℂ (orbitRel.Quotient G X) where
  atlas := {c | MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
    (Quotient.mk (orbitRel G X) ⁻¹' c.source)}
  chartAt q := (exists_orbitRelQuotient_chart_eq_pow q.out).choose
  mem_chart_source q := by
    obtain ⟨e, -, -, hxe, -, hmaps, -, -⟩ :=
      (exists_orbitRelQuotient_chart_eq_pow (G := G) q.out).choose_spec
    simpa only [Quotient.out_eq] using hmaps hxe
  chart_mem_atlas q :=
    (exists_orbitRelQuotient_chart_eq_pow (G := G) q.out).choose_spec.choose_spec.1

attribute [local instance] orbitRelQuotientChartedSpace

variable {G X}

/-- The charts of `X / G` are the homeomorphisms between open subsets of `X / G` and `ℂ` whose
pullback along the orbit projection is holomorphic. -/
@[simp]
theorem mem_atlas_orbitRelQuotient_iff {c : OpenPartialHomeomorph (orbitRel.Quotient G X) ℂ} :
    c ∈ atlas ℂ (orbitRel.Quotient G X) ↔
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
        (Quotient.mk (orbitRel G X) ⁻¹' c.source) :=
  Iff.rfl

variable (G X) in
/-- **The orbit projection is holomorphic.** -/
theorem mdifferentiable_quotientMk :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quotient.mk (orbitRel G X)) := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  intro x
  have hq := mem_chart_source ℂ (Quotient.mk (orbitRel G X) x : orbitRel.Quotient G X)
  rw [mdifferentiableAt_iff_target, extChartAt_coe, modelWithCornersSelf_coe, id_comp]
  refine ⟨continuous_quotient_mk'.continuousAt, ?_⟩
  exact (mem_atlas_orbitRelQuotient_iff.1 (chart_mem_atlas ℂ _)).mdifferentiableAt
    (((chartAt ℂ _).open_source.preimage continuous_quotient_mk').mem_nhds hq)

variable (G X) in
/-- **The orbit space is a Riemann surface**: the transition maps between the charts of `X / G` are
holomorphic. -/
theorem isManifold_orbitRelQuotient (n : ℕ∞ω) : IsManifold 𝓘(ℂ) n (orbitRel.Quotient G X) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) n _ fun c c' hc hc' ↦ ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, id_comp, comp_id]
  exact (OpenPartialHomeomorph.differentiableOn_symm_trans_of_comp continuous_quot_mk
    Quotient.mk_surjective not_eventuallyConst_nhds_quotientMk (mem_atlas_orbitRelQuotient_iff.1 hc)
    (mem_atlas_orbitRelQuotient_iff.1 hc')).contDiffOn (c.symm ≫ₕ c').open_source

/-- **The atlas of `X / G` is maximal**: the charts of its maximal holomorphic atlas are exactly the
homeomorphisms between open subsets of `X / G` and `ℂ` whose pullback along the orbit projection is
holomorphic. -/
@[simp]
theorem mem_maximalAtlas_orbitRelQuotient_iff {n : ℕ∞ω} (hn : n ≠ 0)
    {c : OpenPartialHomeomorph (orbitRel.Quotient G X) ℂ} :
    c ∈ maximalAtlas 𝓘(ℂ) n (orbitRel.Quotient G X) ↔
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
        (Quotient.mk (orbitRel G X) ⁻¹' c.source) := by
  have := isManifold_orbitRelQuotient G X n
  have := isManifold_orbitRelQuotient G X 1
  refine ⟨fun hc x hx ↦ ?_, fun hc ↦ subset_maximalAtlas (mem_atlas_orbitRelQuotient_iff.2 hc)⟩
  rw [IsManifold.maximalAtlas_eq_of_ne_zero hn one_ne_zero] at hc
  exact ((mdifferentiableAt_of_mem_maximalAtlas hc hx).comp x
    (mdifferentiable_quotientMk G X x)).mdifferentiableWithinAt

omit [IsManifold 𝓘(ℂ) 1 X] in
variable (G X) in
/-- The orbit space of a group acting properly discontinuously by holomorphic maps on a Hausdorff
Riemann surface is Hausdorff. -/
theorem t2Space_orbitRelQuotient : T2Space (orbitRel.Quotient G X) := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have := ChartedSpace.locallyCompactSpace ℂ X
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

section Descent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace H' Z] [IsManifold I' 1 Z] {h : orbitRel.Quotient G X → Z}

/-- **Holomorphic descent at an orbit.** A map from `X / G` to a complex manifold is holomorphic at
the orbit of `x` as soon as its pullback along the orbit projection is holomorphic near `x`, also
when `x` has a nontrivial stabilizer. -/
theorem mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk {x : X}
    (hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) I' (h ∘ Quotient.mk (orbitRel G X)) y) :
    MDifferentiableAt 𝓘(ℂ) I' h (Quotient.mk (orbitRel G X) x) := by
  have := isManifold_orbitRelQuotient G X 1
  exact mdifferentiableAt_of_comp_of_not_eventuallyConst
    (.of_forall (mdifferentiable_quotientMk G X)) (not_eventuallyConst_nhds_quotientMk x) hh

/-- **Holomorphic descent to the orbit space.** A map from `X / G` to a complex manifold is
holomorphic exactly when its pullback along the orbit projection is. -/
theorem mdifferentiable_comp_quotientMk_iff :
    MDifferentiable 𝓘(ℂ) I' (h ∘ Quotient.mk (orbitRel G X)) ↔ MDifferentiable 𝓘(ℂ) I' h := by
  have := isManifold_orbitRelQuotient G X 1
  exact mdifferentiable_comp_iff_of_surjective (mdifferentiable_quotientMk G X)
    Quotient.mk_surjective not_eventuallyConst_nhds_quotientMk

end Descent

variable (G) in
/-- **The local multiplicity of the orbit projection** at `x` is the number of rotation constants at
`x`. -/
theorem localMultiplicity_quotientMk (x : X) :
    localMultiplicity (Quotient.mk (orbitRel G X)) x =
      Nat.card (rotationConstant (G := G) x).range := by
  have := isManifold_orbitRelQuotient G X 1
  have : Finite (stabilizer G x) := ProperlyDiscontinuousSMul.finite_stabilizer x
  have : Finite (rotationConstant (G := G) x).range :=
    Finite.Set.finite_range (rotationConstant (G := G) x)
  obtain ⟨c, e, hc, he, hxe, hex, hmaps, -, hpow⟩ :=
    exists_orbitRelQuotient_chart_eq_pow (G := G) x
  have h0 : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hxe
  refine localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero he
    (subset_maximalAtlas (mem_atlas_orbitRelQuotient_iff.2 hc)) hxe (hmaps hxe)
    (.of_forall (mdifferentiable_quotientMk G X)) hex
    (by rw [hpow x hxe, hex, zero_pow Nat.card_pos.ne']) ?_
  filter_upwards [e.open_target.mem_nhds h0] with w hw
  rw [hpow _ (e.map_target hw), e.right_inv hw]

variable (G) in
/-- The local multiplicity of the orbit projection at `x`, times the number of elements acting as
the identity near `x`, is the order of the stabilizer of `x`. -/
theorem localMultiplicity_quotientMk_mul_card_germKernel (x : X) :
    localMultiplicity (Quotient.mk (orbitRel G X)) x * Nat.card (germKernel G x) =
      Nat.card (stabilizer G x) := by
  have : Finite (stabilizer G x) := ProperlyDiscontinuousSMul.finite_stabilizer x
  rw [localMultiplicity_quotientMk, card_range_rotationConstant_mul_card_germKernel]

variable (G) in
/-- **The local multiplicity of the orbit projection** of a faithful action on a connected surface
is the order of the stabilizer. -/
@[simp]
theorem localMultiplicity_quotientMk_eq_card_stabilizer [PreconnectedSpace X] [FaithfulSMul G X]
    (x : X) : localMultiplicity (Quotient.mk (orbitRel G X)) x = Nat.card (stabilizer G x) := by
  have : Finite (stabilizer G x) := ProperlyDiscontinuousSMul.finite_stabilizer x
  rw [localMultiplicity_quotientMk]
  exact Nat.card_range_of_injective (rotationConstant_injective x)

end Structure

/-! ### The degree of the orbit projection of a finite group -/

section Degree

variable (G X) [Finite G] [T2Space X] [IsManifold 𝓘(ℂ) 1 X]

attribute [local instance] orbitRelQuotientChartedSpace

/-- The orbit projection of a finite group acting on a Riemann surface, as a finite holomorphic
map. -/
noncomputable def quotientFiniteHolomorphicMap [Nonempty X] :
    FiniteHolomorphicMap X (orbitRel.Quotient G X) where
  toFun := Quotient.mk (orbitRel G X)
  holomorphic := mdifferentiable_quotientMk G X
  nonconstant := by
    by_contra! h
    let x₀ := Classical.arbitrary X
    have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ x₀⟩
    exact not_eventuallyConst_nhds_quotientMk (G := G) x₀
      (eventuallyConst_iff_exists_eventuallyEq.2 ⟨_, .of_forall fun x ↦ h x x₀⟩)
  finite_fiber := Filter.TendstoCofinite.finite_preimage_singleton (Quotient.mk (orbitRel G X))

@[simp]
theorem coe_quotientFiniteHolomorphicMap [Nonempty X] :
    ⇑(quotientFiniteHolomorphicMap G X) = Quotient.mk (orbitRel G X) :=
  (rfl)

variable {X} in
/-- For a finite group acting on a connected surface, the number of points in a fibre of the orbit
projection, counted with multiplicity, times the number of elements acting trivially, is the order
of the group. -/
theorem fiberMultiplicitySum_quotientMk_mul_card_ker [PreconnectedSpace X]
    (q : orbitRel.Quotient G X) :
    fiberMultiplicitySum (Quotient.mk (orbitRel G X)) q * Nat.card (toPermHom G X).ker =
      Nat.card G := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have hker (y : X) : germKernel G y = (toPermHom G X).ker :=
    germKernel_eq_ker (I := 𝓘(ℂ)) (contMDiff_const_smul ·) (fun _ ↦ isMulTorsion_of_finite) y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hfin := Filter.TendstoCofinite.finite_preimage_singleton (Quotient.mk (orbitRel G X))
    (Quotient.mk (orbitRel G X) x)
  -- Weighted by the order of the kernel, a point of the orbit counts the order of its stabilizer.
  have hmul : ∀ y ∈ hfin.toFinset, localMultiplicity (Quotient.mk (orbitRel G X)) y *
      Nat.card (toPermHom G X).ker = Nat.card (stabilizer G x) := fun y hy ↦ by
    rw [← hker y, localMultiplicity_quotientMk_mul_card_germKernel]
    exact card_stabilizer_of_orbitRel (Quotient.exact (hfin.mem_toFinset.1 hy))
  rw [fiberMultiplicitySum_eq_sum hfin, Finset.sum_mul, Finset.sum_eq_card_nsmul hmul, smul_eq_mul,
    ← Nat.card_eq_card_finite_toFinset hfin, quotientMk_preimage_singleton, ← Nat.card_prod,
    Nat.card_congr (orbitProdStabilizerEquivGroup G x)]

/-- **The degree of the orbit projection** of a finite group acting on a connected surface, times
the number of elements acting trivially, is the order of the group. -/
theorem degree_quotientMk_mul_card_ker [ConnectedSpace X] :
    degree (Quotient.mk (orbitRel G X)) * Nat.card (toPermHom G X).ker = Nat.card G := by
  have hsum := fiberMultiplicitySum_quotientMk_mul_card_ker G (X := X)
  have : Nonempty (orbitRel.Quotient G X) := ‹ConnectedSpace X›.toNonempty.map (Quotient.mk _)
  let q₀ := Classical.arbitrary (orbitRel.Quotient G X)
  rw [degree_def, iSup_congr fun q ↦
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((hsum q).trans (hsum q₀).symm), ciSup_const, hsum]

/-- **The degree of the orbit projection** of a faithful action of a finite group on a connected
surface is the order of the group. -/
@[simp]
theorem degree_quotientMk [ConnectedSpace X] [FaithfulSMul G X] :
    degree (Quotient.mk (orbitRel G X)) = Nat.card G := by
  rw [← degree_quotientMk_mul_card_ker G X, ker_toPermHom_eq_bot, Subgroup.card_bot, mul_one]

/-- **A faithful action of a finite group is free off a finite set**: only finitely many points of a
compact connected Riemann surface have a nontrivial stabilizer. -/
theorem finite_setOf_stabilizer_ne_bot [CompactSpace X] [PreconnectedSpace X] [FaithfulSMul G X] :
    {x : X | stabilizer G x ≠ ⊥}.Finite := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact toFinite _
  have := isManifold_orbitRelQuotient G X 1
  refine (quotientFiniteHolomorphicMap G X).finite_setOf_one_lt_localMultiplicity.subset
    fun x hx ↦ ?_
  rw [mem_ofPred_eq, coe_quotientFiniteHolomorphicMap,
    localMultiplicity_quotientMk_eq_card_stabilizer]
  exact (Subgroup.one_lt_card_iff_ne_bot _).2 hx

end Degree

end TauCeti.RiemannSurface
