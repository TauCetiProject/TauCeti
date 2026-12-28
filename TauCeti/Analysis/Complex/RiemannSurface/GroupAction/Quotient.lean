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
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# The quotient of a Riemann surface by a finite group

Let a finite group `G` act by holomorphic maps on a Hausdorff Riemann surface `X`. This file makes
the orbit space `X / G` a Riemann surface for which the orbit projection `π : X → X / G` is
holomorphic, including at the orbits of points with nontrivial stabilizer.

A homeomorphism `c` from an open subset of `X / G` onto an open subset of `ℂ` is a chart of `X / G`
when `c ∘ π` is holomorphic on `π⁻¹(c.source)`, so the atlas depends on no choices. At the orbit of
`x` such a chart is `[z] ↦ e z ^ m`, where `e` is a linearizing coordinate at `x`
(`TauCeti.RiemannSurface.exists_linearizingChart`) and `m` is the number of rotation constants at
`x`: two points near `x` lie in one orbit exactly when their coordinates differ by a rotation
constant, that is, by an `m`-th root of unity. Holomorphy of the transition maps is holomorphic
descent along `c ∘ π`.

So `π` has local multiplicity `m` at `x`. If `X` is connected and the action is faithful, `m` is
the order of the stabilizer of `x`, and `π` has degree the order of `G`; if moreover `X` is compact,
only finitely many points of `X` have a nontrivial stabilizer.

The Hausdorff hypothesis cannot be dropped: glue two copies of `ℂ` along `ℂ ∖ ℝ` by `z ↦ -z`, with
the involution exchanging the copies. In the quotient, which is `ℂ` with `z` and `-z` identified for
`z ∉ ℝ`, no neighbourhood of `0` is Hausdorff.

The atlas `TauCeti.RiemannSurface.orbitRelQuotientChartedSpace` is not a global instance, because
on orbit spaces of particular actions, and for free actions, other atlases are instances already.

## Main definitions

* `TauCeti.RiemannSurface.orbitRelQuotientChartedSpace`: the atlas of `X / G`.
* `TauCeti.RiemannSurface.quotientFiniteHolomorphicMap`: the orbit projection as a finite
  holomorphic map.

## Main results

* `TauCeti.RiemannSurface.exists_orbitRelQuotient_chart_eq_pow`: the chart `[z] ↦ e z ^ m`.
* `TauCeti.RiemannSurface.isManifold_orbitRelQuotient`,
  `TauCeti.RiemannSurface.t2Space_orbitRelQuotient`: `X / G` is a Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.mdifferentiable_quotientMk`,
  `TauCeti.RiemannSurface.mdifferentiable_comp_quotientMk_iff`: `π` is holomorphic, and a map on
  `X / G` is holomorphic exactly when its pullback along `π` is.
* `TauCeti.RiemannSurface.localMultiplicity_quotientMk`,
  `TauCeti.RiemannSurface.localMultiplicity_quotientMk_eq_card_stabilizer`: the local multiplicity
  of `π`.
* `TauCeti.RiemannSurface.fiberMultiplicitySum_quotientMk_mul_card_ker`,
  `TauCeti.RiemannSurface.degree_quotientMk_mul_card_ker`,
  `TauCeti.RiemannSurface.degree_quotientMk`: the fibre sums and the degree of `π`.
* `TauCeti.RiemannSurface.finite_setOf_stabilizer_ne_bot`: a faithful action on a compact connected
  surface is free off a finite set.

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

/-- A map on the orbit space whose pullback to `X` is holomorphic at `x` has pullback holomorphic at
every point of the orbit of `x`. -/
private theorem mdifferentiableAt_comp_quotientMk_smul {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace ℂ Z] {h : orbitRel.Quotient G X → Z} {x : X} (g : G)
    (hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ Quotient.mk (orbitRel G X)) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ Quotient.mk (orbitRel G X)) (g • x) := by
  have heq : h ∘ Quotient.mk (orbitRel G X) =
      (h ∘ Quotient.mk (orbitRel G X)) ∘ fun y : X ↦ g⁻¹ • y := by
    funext y
    simp only [comp_apply, orbitRel.Quotient.quotient_smul_eq]
  rw [heq]
  refine MDifferentiableAt.comp (g • x) (by rwa [inv_smul_smul])
    (ContMDiffConstSMul.mdifferentiable_const_smul one_ne_zero g⁻¹).mdifferentiableAt

section Chart

variable [Finite G] {x : X} {W : Set X} {e : OpenPartialHomeomorph X ℂ}

/-- In a clean neighbourhood of `x` with a linearizing coordinate `e`, two points lie in one orbit
exactly when their coordinates have the same `m`-th power, for the number `m` of rotation constants
at `x`. -/
private theorem quotientMk_eq_iff_pow_eq (hW : IsGClean G x W) (hWe : e.source ⊆ W)
    (he : ∀ g : stabilizer G x, ∀ z ∈ e.source,
      (g : G) • z ∈ e.source ∧ e ((g : G) • z) = rotationConstant x g * e z)
    {z w : X} (hz : z ∈ e.source) (hw : w ∈ e.source) :
    (Quotient.mk (orbitRel G X) z = Quotient.mk (orbitRel G X) w) ↔
      e z ^ Nat.card (rotationConstant (G := G) x).range =
        e w ^ Nat.card (rotationConstant (G := G) x).range := by
  set R := (rotationConstant (G := G) x).range with hR
  have : Finite R := .of_surjective _ (rotationConstant (G := G) x).rangeRestrict_surjective
  have hroots : R = rootsOfUnity (Nat.card R) ℂ := R.eq_rootsOfUnity_natCard
  rw [eq_comm, Quotient.eq, orbitRel_apply, mem_orbit_iff,
    pow_eq_pow_iff_exists_rootsOfUnity_smul Nat.card_pos.ne']
  constructor
  · rintro ⟨g, rfl⟩
    let g' : stabilizer G x := ⟨g, (hW.smul_mem_iff (hWe hz)).1 (hWe hw)⟩
    exact ⟨⟨rotationConstant x g', hroots ▸ ⟨g', rfl⟩⟩, (he g' z hz).2.symm⟩
  · rintro ⟨⟨ζ, hζ⟩, h⟩
    rw [← hroots, hR] at hζ
    obtain ⟨g, rfl⟩ := hζ
    exact ⟨g, e.injOn (he g z hz).1 hw ((he g z hz).2.trans h)⟩

omit [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] [Finite G] in
/-- If two points of the source of `e` lie in one orbit exactly when their coordinates have the same
`m`-th power, then `[z] ↦ e z ^ m` is a homeomorphism from the image of the source of `e` onto an
open subset of `ℂ`. -/
private theorem exists_chart_quotientMk_eq_pow [ContinuousConstSMul G X] [Nonempty X]
    {m : ℕ} [NeZero m] (hiff : ∀ z ∈ e.source, ∀ w ∈ e.source,
      (Quotient.mk (orbitRel G X) z = Quotient.mk (orbitRel G X) w) ↔ e z ^ m = e w ^ m) :
    ∃ c : OpenPartialHomeomorph (orbitRel.Quotient G X) ℂ,
      c.source = Quotient.mk (orbitRel G X) '' e.source ∧
        ∀ z ∈ e.source, c (Quotient.mk (orbitRel G X) z) = e z ^ m := by
  set π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  have hπ : IsOpenQuotientMap π := isOpenQuotientMap_quotientMk
  -- The function `[z] ↦ e z ^ m` on `π(e.source)`, extended arbitrarily.
  let f : orbitRel.Quotient G X → ℂ := fun q ↦ e (invFunOn π e.source q) ^ m
  have hf : ∀ z ∈ e.source, f (π z) = e z ^ m := fun z hz ↦
    (hiff _ (invFunOn_mem ⟨z, hz, rfl⟩) _ hz).1 (invFunOn_eq ⟨z, hz, rfl⟩)
  have hinj : InjOn f (π '' e.source) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact (hiff z hz w hw).2 (by rwa [← hf z hz, ← hf w hw])
  have hcont : ContinuousOn f (π '' e.source) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hπ.continuousAt_comp_iff.1 (((e.continuousAt hz).pow m).congr
      (by filter_upwards [e.open_source.mem_nhds hz] with w hw using (hf w hw).symm)
      )).continuousWithinAt
  have hopen : IsOpenMap ((π '' e.source).domRestrict f) := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have himage : (π '' e.source).domRestrict f '' (Subtype.val ⁻¹' V) =
        (· ^ m) '' (e '' (e.source ∩ π ⁻¹' V)) := by
      ext w
      constructor
      · rintro ⟨⟨_, z, hz, rfl⟩, hzV, rfl⟩
        exact ⟨e z, ⟨z, ⟨hz, hzV⟩, rfl⟩, (hf z hz).symm⟩
      · rintro ⟨_, ⟨z, ⟨hz, hzV⟩, rfl⟩, rfl⟩
        exact ⟨⟨π z, z, hz, rfl⟩, hzV, hf z hz⟩
    rw [himage]
    exact (Complex.isOpenQuotientMap_pow m).isOpenMap _
      (e.isOpen_image_source_inter (hV.preimage hπ.continuous))
  have : Nonempty (orbitRel.Quotient G X) := ‹Nonempty X›.map π
  exact ⟨.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) hcont hopen
    (hπ.isOpenMap _ e.open_source), rfl, hf⟩

/-- **The charts of the orbit space.** At the orbit of `x` there is a homeomorphism `c` from an open
subset of `X / G` onto an open subset of `ℂ` whose pullback to `X` is holomorphic, and a holomorphic
chart `e` of `X` centred at `x`, with `c [z] = e z ^ m` for the number `m` of rotation constants at
`x`. -/
theorem exists_orbitRelQuotient_chart_eq_pow [T2Space X] [IsManifold 𝓘(ℂ) 1 X] (x : X) :
    ∃ (c : OpenPartialHomeomorph (orbitRel.Quotient G X) ℂ) (e : OpenPartialHomeomorph X ℂ),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
        (Quotient.mk (orbitRel G X) ⁻¹' c.source) ∧
      e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧ e x = 0 ∧
      MapsTo (Quotient.mk (orbitRel G X)) e.source c.source ∧
      ∀ z ∈ e.source, c (Quotient.mk (orbitRel G X) z) =
        e z ^ Nat.card (rotationConstant (G := G) x).range := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  obtain ⟨W, -, hW⟩ := exists_isGClean (G := G) x univ univ_mem
  obtain ⟨e, heA, -, -, hxe, hex, hWe, -, he⟩ := exists_linearizingChart (G := G) hW.mem_nhds
  have : Finite (rotationConstant (G := G) x).range :=
    .of_surjective _ (rotationConstant (G := G) x).rangeRestrict_surjective
  have : Nonempty X := ⟨x⟩
  have : NeZero (Nat.card (rotationConstant (G := G) x).range) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, hcs, hc⟩ := exists_chart_quotientMk_eq_pow
    fun z hz w hw ↦ quotientMk_eq_iff_pow_eq hW hWe he hz hw
  refine ⟨c, e, ?_, heA, hxe, hex, hcs ▸ mapsTo_image _ e.source, hc⟩
  -- `c ∘ π = e ^ m` on `e.source`, and holomorphy spreads along the orbits.
  rintro y hy
  rw [mem_preimage, hcs] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzy.symm))
  refine (mdifferentiableAt_comp_quotientMk_smul g ?_).mdifferentiableWithinAt
  exact ((mdifferentiableAt_of_mem_maximalAtlas heA hz).pow _).congr_of_eventuallyEq
    (EqOn.eventuallyEq_of_mem hc (e.open_source.mem_nhds hz))

end Chart

section Structure

omit [TopologicalSpace X] [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] in
/-- The fibres of the orbit projection are the orbits. -/
private theorem quotientMk_preimage_singleton (x : X) :
    Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x} = orbit G x := by
  ext y
  exact Quotient.eq.trans orbitRel_apply

omit [TopologicalSpace X] [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] in
/-- The fibres of the orbit projection of a finite group are finite. -/
private theorem finite_quotientMk_preimage_singleton [Finite G] (q : orbitRel.Quotient G X) :
    (Quotient.mk (orbitRel G X) ⁻¹' {q}).Finite := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact quotientMk_preimage_singleton (G := G) x ▸ finite_range fun g : G ↦ g • x

omit [ContMDiffConstSMul 𝓘(ℂ) 1 G X] in
/-- The orbit projection of a finite group acting on a Riemann surface is constant near no point:
its fibres are finite. -/
private theorem not_eventuallyConst_quotientMk [Finite G] (x : X) :
    ¬ EventuallyConst (Quotient.mk (orbitRel G X)) (𝓝 x) := by
  intro h
  have := ChartedSpace.t1Space ℂ X
  have := (chartAt ℂ x).nhdsNE_neBot (mem_chart_source ℂ x)
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ x⟩
  obtain ⟨q, hq⟩ := eventuallyConst_iff_exists_eventuallyEq.1 h
  exact infinite_of_mem_nhds x hq (finite_quotientMk_preimage_singleton (G := G) q)

variable (G X) [Finite G] [T2Space X] [IsManifold 𝓘(ℂ) 1 X]

/-- **The atlas of the orbit space** of a finite group acting by holomorphic maps on a Hausdorff
Riemann surface: its charts are the homeomorphisms `c` from open subsets of `X / G` onto open
subsets of `ℂ` whose pullback `c ∘ π` along the orbit projection is holomorphic. -/
@[instance_reducible]
noncomputable def orbitRelQuotientChartedSpace : ChartedSpace ℂ (orbitRel.Quotient G X) where
  atlas := {c | MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ Quotient.mk (orbitRel G X))
    (Quotient.mk (orbitRel G X) ⁻¹' c.source)}
  chartAt q := (exists_orbitRelQuotient_chart_eq_pow q.out).choose
  mem_chart_source q := by
    obtain ⟨e, -, -, hxe, -, hmaps, -⟩ :=
      (exists_orbitRelQuotient_chart_eq_pow (G := G) q.out).choose_spec
    simpa only [Quotient.out_eq] using hmaps hxe
  chart_mem_atlas q :=
    (exists_orbitRelQuotient_chart_eq_pow (G := G) q.out).choose_spec.choose_spec.1

attribute [local instance] orbitRelQuotientChartedSpace

variable {G X}

/-- The charts of `X / G` are the homeomorphisms between open subsets of `X / G` and `ℂ` whose
pullback along the orbit projection is holomorphic. -/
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
  have hπc : Continuous (Quotient.mk (orbitRel G X)) := continuous_quot_mk
  refine isManifold_of_contDiffOn 𝓘(ℂ) n _ fun c c' hc hc' ↦ ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, id_comp, comp_id]
  refine DifferentiableOn.contDiffOn (fun t ht ↦ ?_) (c.symm ≫ₕ c').open_source
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at ht
  obtain ⟨z, hz⟩ := Quotient.mk_surjective (c.symm t)
  have hzc : Quotient.mk (orbitRel G X) z ∈ c.source := hz ▸ c.map_target ht.1
  have hzc' : Quotient.mk (orbitRel G X) z ∈ c'.source := hz ▸ ht.2
  have hN := (c.open_source.preimage hπc).mem_nhds hzc
  have hN' := (c'.open_source.preimage hπc).mem_nhds hzc'
  -- The transition map descends `c' ∘ π` along the holomorphic map `c ∘ π`.
  have key : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c' ∘ c.symm)
      ((c ∘ Quotient.mk (orbitRel G X)) z) := by
    refine mdifferentiableAt_of_comp_of_not_eventuallyConst ?_ (fun h ↦ ?_) ?_
    · filter_upwards [eventually_mem_nhds_iff.2 hN] with y hy using hc.mdifferentiableAt hy
    · refine not_eventuallyConst_quotientMk z ((h.comp c.symm).congr ?_)
      filter_upwards [hN] with y hy using c.left_inv hy
    · filter_upwards [hN, eventually_mem_nhds_iff.2 hN'] with y hy hy'
      refine (hc'.mdifferentiableAt hy').congr_of_eventuallyEq ?_
      filter_upwards [(c.open_source.preimage hπc).mem_nhds hy] with w hw
      simp only [comp_apply, c.left_inv hw]
  rw [comp_apply, hz, c.right_inv ht.1] at key
  exact key.differentiableAt.differentiableWithinAt

omit [IsManifold 𝓘(ℂ) 1 X] in
variable (G X) in
/-- The orbit space of a finite group acting by holomorphic maps on a Hausdorff Riemann surface is
Hausdorff. -/
theorem t2Space_orbitRelQuotient : T2Space (orbitRel.Quotient G X) := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have := ChartedSpace.locallyCompactSpace ℂ X
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- **Holomorphic descent to the orbit space.** A map from `X / G` to a Riemann surface is
holomorphic exactly when its pullback along the orbit projection is. -/
theorem mdifferentiable_comp_quotientMk_iff {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) 1 Z] {h : orbitRel.Quotient G X → Z} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h ∘ Quotient.mk (orbitRel G X)) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  have := isManifold_orbitRelQuotient G X 1
  refine ⟨fun hh q ↦ ?_, fun hh ↦ hh.comp (mdifferentiable_quotientMk G X)⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact mdifferentiableAt_of_comp_of_not_eventuallyConst
    (.of_forall (mdifferentiable_quotientMk G X)) (not_eventuallyConst_quotientMk x) (.of_forall hh)

variable (G) in
/-- **The local multiplicity of the orbit projection** at `x` is the number of rotation constants at
`x`. -/
theorem localMultiplicity_quotientMk (x : X) :
    localMultiplicity (Quotient.mk (orbitRel G X)) x =
      Nat.card (rotationConstant (G := G) x).range := by
  have := isManifold_orbitRelQuotient G X 1
  have : Finite (rotationConstant (G := G) x).range :=
    .of_surjective _ (rotationConstant (G := G) x).rangeRestrict_surjective
  obtain ⟨c, e, hc, he, hxe, hex, hmaps, hpow⟩ :=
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
  rw [localMultiplicity_quotientMk, card_range_rotationConstant_mul_card_germKernel]

variable (G) in
/-- **The local multiplicity of the orbit projection** of a faithful action on a connected surface
is the order of the stabilizer. -/
theorem localMultiplicity_quotientMk_eq_card_stabilizer [PreconnectedSpace X] [FaithfulSMul G X]
    (x : X) : localMultiplicity (Quotient.mk (orbitRel G X)) x = Nat.card (stabilizer G x) := by
  rw [localMultiplicity_quotientMk]
  exact (Nat.card_congr (MonoidHom.ofInjective (rotationConstant_injective x)).toEquiv).symm

variable (G X)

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
    exact not_eventuallyConst_quotientMk (G := G) x₀
      (eventuallyConst_iff_exists_eventuallyEq.2 ⟨_, .of_forall fun x ↦ h x x₀⟩)
  finite_fiber := finite_quotientMk_preimage_singleton

@[simp]
theorem coe_quotientFiniteHolomorphicMap [Nonempty X] :
    ⇑(quotientFiniteHolomorphicMap G X) = Quotient.mk (orbitRel G X) :=
  (rfl)

variable {X} in
/-- The number of points in a fibre of the orbit projection, counted with multiplicity, times the
number of elements acting trivially, is the order of the group. -/
theorem fiberMultiplicitySum_quotientMk_mul_card_ker [PreconnectedSpace X]
    (q : orbitRel.Quotient G X) :
    fiberMultiplicitySum (Quotient.mk (orbitRel G X)) q * Nat.card (toPermHom G X).ker =
      Nat.card G := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  have hker (y : X) : germKernel G y = (toPermHom G X).ker :=
    germKernel_eq_ker (I := 𝓘(ℂ)) (contMDiff_const_smul ·) (fun _ ↦ isMulTorsion_of_finite) y
  have hcard (y : X) : Nat.card (orbit G y) * Nat.card (stabilizer G y) = Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup G y)]
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hfib := quotientMk_preimage_singleton (G := G) x
  -- Weighted by the order of the kernel, a point of the orbit counts the order of its stabilizer.
  rw [fiberMultiplicitySum_eq_sum (finite_quotientMk_preimage_singleton _), Finset.sum_mul,
    Finset.sum_congr rfl (g := fun _ ↦ Nat.card (stabilizer G x)), Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ _, hfib, ← Nat.card_coe_set_eq, hcard]
  intro y hy
  rw [Set.Finite.mem_toFinset, hfib] at hy
  rw [← hker y, localMultiplicity_quotientMk_mul_card_germKernel]
  have : Finite (orbit G x) := (finite_range fun g : G ↦ g • x).to_subtype
  have : Nonempty (orbit G x) := ⟨⟨y, hy⟩⟩
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := orbit G x)) ?_
  rw [hcard x, ← orbit_eq_iff.2 hy, hcard y]

/-- **The degree of the orbit projection**, times the number of elements acting trivially, is the
order of the group. -/
theorem degree_quotientMk_mul_card_ker [ConnectedSpace X] :
    degree (Quotient.mk (orbitRel G X)) * Nat.card (toPermHom G X).ker = Nat.card G := by
  have hsum := fiberMultiplicitySum_quotientMk_mul_card_ker G (X := X)
  have : Nonempty (orbitRel.Quotient G X) := ‹ConnectedSpace X›.toNonempty.map (Quotient.mk _)
  let q₀ := Classical.arbitrary (orbitRel.Quotient G X)
  rw [degree_def, iSup_congr fun q ↦
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((hsum q).trans (hsum q₀).symm), ciSup_const, hsum]

/-- **The degree of the orbit projection** of a faithful action on a connected surface is the order
of the group. -/
theorem degree_quotientMk [ConnectedSpace X] [FaithfulSMul G X] :
    degree (Quotient.mk (orbitRel G X)) = Nat.card G := by
  have hker : (toPermHom G X).ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 toPerm_injective
  rw [← degree_quotientMk_mul_card_ker G X, hker, Subgroup.card_bot, mul_one]

/-- **A faithful action is free off a finite set**: only finitely many points of a compact connected
Riemann surface have a nontrivial stabilizer. -/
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

end Structure

end TauCeti.RiemannSurface
