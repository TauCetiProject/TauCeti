/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.WithTopology
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Local holomorphic factors on a Riemann surface

Given a positive modulus `ρ` on a Riemann surface, a *local holomorphic factor* of `ρ` on an open
set `V` is a holomorphic function `f` on `V` with `‖f x‖ = ρ x`. On a preconnected set two such
factors differ by a constant of modulus one, since their ratio is holomorphic with constant
modulus one and therefore locally constant.

This file develops the local uniqueness theory for such factors and the covering space they form:
the pairs `(x, z)` with `‖z‖ = ρ x`, topologized by the graphs of local factors. Over a
preconnected open set carrying a factor `f`, the sheets are the graphs of the unit multiples
`c * f`. A continuous section of this covering through a point is locally the graph of a local
factor, hence gives a global holomorphic factor of `ρ`.

## References

The covering-space construction adapts TauCeti.PrimitiveSpace and
`TauCeti.PrimitiveSpace.isCoveringMap_proj_of_forall_exists_isPrimitiveOn` from
`TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic`, replacing additive
translates of local primitives by unit multiples of local factors.

## Main declarations

* `TauCeti.RiemannSurface.IsLocalFactor`: a holomorphic factor of `ρ` on an open set.
* `TauCeti.RiemannSurface.eq_const_of_mdifferentiableOn_norm_eq_one`: a holomorphic function of
  constant norm one on a preconnected open set is constant.
* `TauCeti.RiemannSurface.IsLocalFactor.eqOn_const_mul`: uniqueness up to a unit constant on a
  preconnected set.
* `TauCeti.RiemannSurface.IsLocalFactor.eventuallyEq_of_eq`: two local factors agreeing at a
  point agree near it.
* `TauCeti.RiemannSurface.LocalFactorSpace`: the space of points and factor values of modulus
  `ρ`, with its graph topology.
* `TauCeti.RiemannSurface.LocalFactorSpace.isCoveringMap_proj`: its projection to the base is a
  covering map when local factors exist around every point.
-/

public section

noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A **local holomorphic factor** of a modulus `ρ` on an open set `V`: a holomorphic function on
`V` whose pointwise norm is `ρ`. -/
structure IsLocalFactor (ρ : X → ℝ) (f : X → ℂ) (V : Set X) : Prop where
  isOpen : IsOpen V
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V
  norm_eq : ∀ x ∈ V, ‖f x‖ = ρ x

namespace IsLocalFactor

variable {ρ : X → ℝ} {f g : X → ℂ} {V W : Set X}

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem mono (hf : IsLocalFactor ρ f V) (hW : IsOpen W) (hWV : W ⊆ V) :
    IsLocalFactor ρ f W :=
  ⟨hW, hf.mdifferentiableOn.mono hWV, fun x hx => hf.norm_eq x (hWV hx)⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem ne_zero {x : X} (hρx : 0 < ρ x) (hf : IsLocalFactor ρ f V) (hx : x ∈ V) :
    f x ≠ 0 := by
  intro h
  have := hf.norm_eq x hx
  rw [h, norm_zero] at this
  exact hρx.ne' this.symm

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem const_mul (hf : IsLocalFactor ρ f V) {c : ℂ} (hc : ‖c‖ = 1) :
    IsLocalFactor ρ (fun x => c * f x) V := by
  refine ⟨hf.isOpen, ?_, ?_⟩
  · convert (mdifferentiableOn_const (c := c)).mul hf.mdifferentiableOn using 1
  · intro x hx
    rw [norm_mul, hc, one_mul, hf.norm_eq x hx]

section Comp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Pulling back a local factor along a holomorphic map gives a local factor of the pulled-back
modulus. -/
theorem comp {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) {g : Y → X} {W : Set Y}
    (hW : IsOpen W) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W) (hmap : MapsTo g W V) :
    IsLocalFactor (ρ ∘ g) (f ∘ g) W := by
  refine ⟨hW, ?_, fun y hy => hf.norm_eq (g y) (hmap hy)⟩
  simpa [Function.comp_def] using hf.mdifferentiableOn.comp hg hmap

end Comp

end IsLocalFactor

/-- A holomorphic function of constant norm `1` is locally constant. -/
theorem eventually_eq_of_mdifferentiableOn_norm_eq_one {V : Set X} {h : X → ℂ}
    (hVopen : IsOpen V) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V)
    (hnorm : ∀ x ∈ V, ‖h x‖ = 1) {x : X} (hx : x ∈ V) :
    ∀ᶠ y in 𝓝 x, h y = h x := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let C : Set X := connectedComponentIn V x
  have hCopen : IsOpen C := hVopen.connectedComponentIn
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C ⊆ V := connectedComponentIn_subset V x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hhC : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h C := hh.mono hCsub
  have hmax : IsMaxOn (norm ∘ h) C x := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    change ‖h y‖ ≤ ‖h x‖
    rw [hnorm y (hCsub hy), hnorm x hx]
  have hconst := hhC.eqOn_of_isPreconnected_of_isMaxOn_norm hCpre hCopen hxC hmax
  filter_upwards [hCopen.mem_nhds hxC] with y hy
  exact hconst hy

/-- A holomorphic function on a preconnected open set which has constant norm `1` is constant. -/
theorem eq_const_of_mdifferentiableOn_norm_eq_one {V : Set X} {h : X → ℂ}
    (hVopen : IsOpen V) (hVpre : IsPreconnected V)
    (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V) (hnorm : ∀ x ∈ V, ‖h x‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn h (fun _ => c) V := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, norm_one, fun _ hx => hx.elim⟩
  obtain ⟨x0, hx0⟩ := hne
  have hmax : IsMaxOn (norm ∘ h) V x0 := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    change ‖h y‖ ≤ ‖h x0‖
    rw [hnorm y hy, hnorm x0 hx0]
  exact ⟨h x0, hnorm x0 hx0, hh.eqOn_of_isPreconnected_of_isMaxOn_norm hVpre hVopen hx0 hmax⟩

namespace IsLocalFactor

variable {ρ : X → ℝ} {f g : X → ℂ} {V : Set X}

/-- **Uniqueness of local factors up to a unit constant.** On a preconnected open set two local
holomorphic factors of the same positive modulus differ by a constant of modulus one. -/
theorem eqOn_const_mul (hρ : ∀ x ∈ V, 0 < ρ x) (hVpre : IsPreconnected V)
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun x => c * f x) V := by
  classical
  let h : X → ℂ := fun x => g x / f x
  have hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V := by
    change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => g x / f x) V
    convert hg.mdifferentiableOn.div hf.mdifferentiableOn
      (fun x hx => hf.ne_zero (hρ x hx) hx) using 1
  have hnorm : ∀ x ∈ V, ‖h x‖ = 1 := by
    intro x hx
    rw [show h x = g x / f x from rfl, norm_div, hg.norm_eq x hx, hf.norm_eq x hx,
      div_self (hρ x hx).ne']
  obtain ⟨c, hc, hhc⟩ :=
    eq_const_of_mdifferentiableOn_norm_eq_one hf.isOpen hVpre hh hnorm
  refine ⟨c, hc, fun x hx => ?_⟩
  have hhx : g x / f x = c := hhc hx
  have hfx : f x ≠ 0 := hf.ne_zero (hρ x hx) hx
  calc g x = (g x / f x) * f x := by field_simp [hfx]
    _ = c * f x := by rw [hhx]

/-- Two local factors of the same **positive** modulus which agree at a point agree near that
point. -/
theorem eventuallyEq_of_eq (hρ : ∀ x ∈ V ∩ W, 0 < ρ x)
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g W) {x : X}
    (hxV : x ∈ V) (hxW : x ∈ W) (hfg : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  classical
  have hxVW : x ∈ V ∩ W := ⟨hxV, hxW⟩
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let C : Set X := connectedComponentIn (V ∩ W) x
  have hCopen : IsOpen C := (hf.isOpen.inter hg.isOpen).connectedComponentIn
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C ⊆ V ∩ W := connectedComponentIn_subset _ _
  have hxC : x ∈ C := mem_connectedComponentIn hxVW
  have hfC : IsLocalFactor ρ f C := hf.mono hCopen (fun y hy => (hCsub hy).1)
  have hgC : IsLocalFactor ρ g C := hg.mono hCopen (fun y hy => (hCsub hy).2)
  obtain ⟨c, _, hgc⟩ := eqOn_const_mul (fun y hy => hρ y (hCsub hy)) hCpre hfC hgC
  have hcx : c = 1 := by
    have h1 := hgc hxC
    change g x = c * f x at h1
    rw [hfg] at h1
    have hgx : g x ≠ 0 := by
      rw [← hfg]
      exact hf.ne_zero (hρ x hxVW) hxV
    have h2 : c * g x = 1 * g x := by simpa using h1.symm
    exact mul_right_cancel₀ hgx h2
  have hCmem : C ∈ 𝓝 x := hCopen.mem_nhds hxC
  filter_upwards [hCmem] with y hy
  have hgy := hgc hy
  change g y = c * f y at hgy
  rw [hcx, one_mul] at hgy
  exact hgy.symm

end IsLocalFactor

/-! ### The space of local factor values -/

/-- The space of pairs `(x, z)` with `‖z‖ = ρ x`, topologized below by the graphs of local
factors of `ρ`. -/
public def LocalFactorSpace (ρ : X → ℝ) : Type _ := {p : X × ℂ // ‖p.2‖ = ρ p.1}

namespace IsLocalFactor

variable {ρ : X → ℝ} {f : X → ℂ} {V : Set X}

/-- The graph of a local factor on its domain, as a map into `LocalFactorSpace ρ`. -/
public def graph (hf : IsLocalFactor ρ f V) (x : V) : LocalFactorSpace ρ :=
  ⟨(x.val, f x.val), hf.norm_eq x.val x.property⟩

end IsLocalFactor

/-- The topology on `LocalFactorSpace ρ` generated by the graphs of all local factors of `ρ`. -/
instance instTopologicalSpaceLocalFactorSpace (ρ : X → ℝ) :
    TopologicalSpace (LocalFactorSpace ρ) :=
  .generateFrom {S | ∃ (f : X → ℂ) (V : Set X) (hf : IsLocalFactor ρ f V),
    S = hf.graph '' Set.univ}

namespace LocalFactorSpace

variable {ρ : X → ℝ}

/-- The base point of a point of `LocalFactorSpace ρ`. -/
public def proj (e : LocalFactorSpace ρ) : X := e.val.fst

/-- The factor value of a point of `LocalFactorSpace ρ`. -/
public def value (e : LocalFactorSpace ρ) : ℂ := e.val.snd

/-- Construct a point of `LocalFactorSpace ρ` from a base point and a value satisfying the
modulus constraint. -/
public def mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) : LocalFactorSpace ρ := ⟨(x, z), hz⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem proj_mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) : proj (mk x z hz) = x :=
  by simp [mk, proj]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem value_mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) : value (mk x z hz) = z :=
  by simp [mk, value]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem norm_value (e : LocalFactorSpace ρ) : ‖value e‖ = ρ (proj e) :=
  by simpa [proj, value] using e.property

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem proj_graph {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) (x : V) :
    proj (hf.graph x) = x.val :=
  (rfl)

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem value_graph {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) (x : V) :
    value (hf.graph x) = f x.val :=
  (rfl)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
@[ext]
theorem ext {e e' : LocalFactorSpace ρ} (hp : proj e = proj e') (hv : value e = value e') :
    e = e' := by
  rcases e with ⟨⟨x, z⟩, hz⟩
  rcases e' with ⟨⟨x', z'⟩, hz'⟩
  simp only [proj, value] at hp hv
  subst hp
  subst hv
  rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem isOpen_image_graph {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) :
    IsOpen (hf.graph '' Set.univ) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨f, V, hf, rfl⟩

/-- The graph of a local factor of a **positive** modulus is continuous. -/
theorem continuous_graph {f : X → ℂ} {V : Set X} (hρ : ∀ x ∈ V, 0 < ρ x)
    (hf : IsLocalFactor ρ f V) : Continuous hf.graph := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro S ⟨g, W, hg, rfl⟩ ⟨y, _, hxy⟩
  have hyx : y.val = x.val := by
    simpa [proj, IsLocalFactor.graph] using congrArg proj hxy
  have hxW : x.val ∈ W := by
    rw [← hyx]
    exact y.property
  have hfg : f x.val = g x.val := by
    have hv := congrArg value hxy
    simpa [value, IsLocalFactor.graph, hyx] using hv.symm
  have hev : f =ᶠ[𝓝 x.val] g :=
    hf.eventuallyEq_of_eq (fun y hy => hρ y hy.1) hg x.property hxW hfg
  have hevV : ∀ᶠ z : V in 𝓝 x, f z.val = g z.val :=
    hev.comp_tendsto continuous_subtypeVal.continuousAt
  have hWmem : {z : V | z.val ∈ W} ∈ 𝓝 x :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (hg.isOpen.mem_nhds hxW)
  filter_upwards [hevV, hWmem] with z hfgz hzW
  refine ⟨⟨z.val, hzW⟩, mem_univ _, ?_⟩
  apply ext
  · rfl
  · change g z.val = f z.val
    exact hfgz.symm

/-- **The covering space of local factors.** Let `ρ` be a positive modulus on a Riemann surface
and suppose every point has a neighbourhood carrying a local holomorphic factor of `ρ`. Then the
projection `LocalFactorSpace.proj : LocalFactorSpace ρ → X` is a covering map. -/
theorem isCoveringMap_proj (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsLocalFactor ρ f V) :
    IsCoveringMap (proj (ρ := ρ)) := by
  classical
  choose f U hxU hf using hloc
  let unitSphere := Metric.sphere (0 : ℂ) 1
  have : Nonempty unitSphere :=
    ⟨⟨1, by simp [unitSphere]⟩⟩
  have : Nonempty (WithDiscreteTopology unitSphere) :=
    ⟨WithTopology.toTopology (⊥ : TopologicalSpace unitSphere)
      ⟨1, by simp [unitSphere]⟩⟩
  have : Nonempty (X → LocalFactorSpace ρ) :=
    ⟨fun x => (hf x).graph ⟨x, hxU x⟩⟩
  let c (i : WithDiscreteTopology unitSphere) : ℂ :=
    ((WithTopology.ofTopology i : unitSphere) : ℂ)
  have hc (i : WithDiscreteTopology unitSphere) : ‖c i‖ = 1 := by
    simp [c]
  let factor (x : X) (i : WithDiscreteTopology unitSphere) : X → ℂ :=
    fun y => c i * f x y
  have hfactor (x : X) (i : WithDiscreteTopology unitSphere) :
      IsLocalFactor ρ (factor x i) (U x) :=
    (hf x).const_mul (hc i)
  let sheet (x : X) (i : WithDiscreteTopology unitSphere) : Set (LocalFactorSpace ρ) :=
    (hfactor x i).graph '' Set.univ
  refine IsCoveringMap.mk (proj (ρ := ρ)) (fun _ => WithDiscreteTopology unitSphere)
    (fun x => (hf x).isOpen.trivializationDiscrete (sheet x) (U x)
      (fun i W hWU => ⟨fun hW => ?_, fun hW => ?_⟩)
      (fun i => ?_) (fun i y hy => ?_) (fun i j hij => ?_) ?_) hxU
  · -- an open subset of `U x` has open preimage in each sheet
    have hmono : IsLocalFactor ρ (factor x i) W := (hfactor x i).mono hW hWU
    convert isOpen_image_graph hmono using 1
    ext e
    constructor
    · rintro ⟨heW, y, -, rfl⟩
      exact ⟨⟨y.val, heW⟩, mem_univ _, LocalFactorSpace.ext rfl rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.property, ⟨y.val, hWU y.property⟩, mem_univ _,
        LocalFactorSpace.ext rfl rfl⟩
  · -- conversely, an open trace on a sheet comes from an open subset of `U x`
    have hpre : IsOpen ((hfactor x i).graph ⁻¹' (proj ⁻¹' W ∩ sheet x i)) :=
      (continuous_graph (fun y _ => hρ y) (hfactor x i)).isOpen_preimage _ hW
    have hpreEq : (hfactor x i).graph ⁻¹' (proj ⁻¹' W ∩ sheet x i) =
        {y : U x | y.val ∈ W} := by
      ext y
      constructor
      · intro hy
        exact hy.1
      · intro hy
        exact ⟨hy, ⟨y, mem_univ _, rfl⟩⟩
    have hpreOpen : IsOpen {y : U x | y.val ∈ W} := by
      simpa [hpreEq] using hpre
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hpreOpen
    have hWU' : W = O ∩ U x := by
      ext y
      constructor
      · intro hy
        have hy' : y ∈ U x := hWU hy
        have : (⟨y, hy'⟩ : U x) ∈ (Subtype.val ⁻¹' O : Set (U x)) := by
          rw [hOeq]
          exact hy
        exact ⟨this, hy'⟩
      · rintro ⟨hyO, hyUx⟩
        have : (⟨y, hyUx⟩ : U x) ∈ (Subtype.val ⁻¹' O : Set (U x)) := hyO
        rw [hOeq] at this
        exact this
    rw [hWU']
    exact hOopen.inter (hfactor x i).isOpen
  · -- each sheet projects injectively
    refine Set.InjOn.image_of_comp (g := proj) (f := (hfactor x i).graph) (s := Set.univ) ?_
    intro y _ y' _ hxy
    apply Subtype.ext
    simpa [proj, IsLocalFactor.graph] using hxy
  · -- each sheet surjects onto `U x`
    exact ⟨(hfactor x i).graph ⟨y, hy⟩, mem_image_of_mem _ (Set.mem_univ _), rfl⟩
  · -- distinct unit multiples have disjoint sheets
    refine disjoint_left.mpr ?_
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, hxy⟩
    have hyy : y = y' := by
      apply Subtype.ext
      have := congrArg proj hxy
      simpa [proj, IsLocalFactor.graph] using this.symm
    subst hyy
    have hval : c i * f x y.val = c j * f x y.val := by
      have := congrArg value hxy
      simpa [factor, value, IsLocalFactor.graph] using this.symm
    have hfx : f x y.val ≠ 0 := (hf x).ne_zero (hρ y) y.property
    have hcij : c i = c j := mul_right_cancel₀ hfx hval
    have hsub : (WithTopology.ofTopology i : unitSphere) =
        (WithTopology.ofTopology j : unitSphere) := Subtype.ext hcij
    exact hij (WithTopology.ofTopology_injective (⊥ : TopologicalSpace unitSphere) hsub)
  · -- the sheets exhaust the preimage of `U x`
    intro e he
    rcases e with ⟨⟨y, z⟩, hz⟩
    have hfx : f x y ≠ 0 := (hf x).ne_zero (hρ y) he
    have hfxnorm : ‖f x y‖ = ρ y := (hf x).norm_eq y he
    let c0 : ℂ := z / f x y
    have hc0 : ‖c0‖ = 1 := by
      change ‖z / f x y‖ = 1
      rw [norm_div, hz, hfxnorm, div_self (hρ y).ne']
    have hc0mem : c0 ∈ unitSphere := by
      simpa [unitSphere, Metric.mem_sphere, dist_eq_norm] using hc0
    let i : WithDiscreteTopology unitSphere :=
      WithTopology.toTopology (⊥ : TopologicalSpace unitSphere) ⟨c0, hc0mem⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    refine ⟨⟨y, he⟩, mem_univ _, ?_⟩
    apply LocalFactorSpace.ext
    · rfl
    · change c i * f x y = z
      simp only [i, c, c0]
      field_simp [hfx]

end LocalFactorSpace

end TauCeti.RiemannSurface

end

end
