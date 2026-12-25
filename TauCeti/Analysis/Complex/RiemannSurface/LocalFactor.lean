/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.MaximumPrinciple.NormConstancy
public import TauCeti.Topology.Covering.SectionGraphData
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.WithTopology

/-!
# Local holomorphic factors on a complex manifold

Given a positive modulus `ρ` on a complex manifold with model `I`, a *local holomorphic factor* of
`ρ` on an open set `V` is a holomorphic function `f` on `V` with `‖f x‖ = ρ x`. On a preconnected
set two such factors differ by a constant of modulus one, since their ratio is holomorphic with
constant modulus one and therefore locally constant
(`IsHolomorphicFactorOn.exists_eqOn_const_mul`).

This file develops the local uniqueness theory for such factors and the covering space they form:
the pairs `(x, z)` with `‖z‖ = ρ x`, topologized by the graphs of local factors. Over a
preconnected open set carrying a factor `f`, the sheets are the graphs of the unit multiples
`c * f`. The covering construction is the multiplicative instance of the generic section-graph
construction `TauCeti.SectionGraphData`; `TauCeti.PrimitiveSpace` is the additive instance; here
unit multiples of local factors take the place of translates of local primitives, and the circle
`Circle` acts on fibre values by multiplication.

A continuous section of this covering is locally the graph of a local factor, hence gives a global
holomorphic factor of `ρ` (`IsHolomorphicFactorOn.of_continuous_section`). This is the elimination
step used to globalize a local factor.

The theory is stated for a complex manifold with model `I` on the base. The maximum-principle
results assume `[I.Boundaryless] [IsManifold I 1 X]`; a Riemann surface is the case `I = 𝓘(ℂ)`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §4 (branched and unbranched coverings).

## Main declarations

* `TauCeti.RiemannSurface.IsHolomorphicFactorOn`: a holomorphic factor of `ρ` on an open set.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.comp`: pullback along a holomorphic map.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.exists_eqOn_const_mul`: uniqueness up to a unit
  constant on a preconnected set.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.eventuallyEq_of_eq`: two local factors agreeing at
  a point where the modulus is positive agree near it.
* `TauCeti.RiemannSurface.LocalFactorSpace`: the space of points and factor values of modulus
  `ρ`, with its graph topology.
* `TauCeti.RiemannSurface.LocalFactorSpace.sectionGraphData`: the section-graph data of local
  factors, with `sectionGraphData_isSection`, `sectionGraphData_proj`, `sectionGraphData_value` and
  `sectionGraphData_graph` characterizing its fields.
* `TauCeti.RiemannSurface.LocalFactorSpace.topology_eq`: the topology of the space is the graph
  topology of `sectionGraphData`.
* `TauCeti.RiemannSurface.LocalFactorSpace.isOpen_range_graph`,
  `TauCeti.RiemannSurface.LocalFactorSpace.mem_range_graph_iff` and
  `TauCeti.RiemannSurface.LocalFactorSpace.mk_proj_value`: the graph API of the space.
* `TauCeti.RiemannSurface.LocalFactorSpace.exists_value_eq_smul_of_proj_mem`: every point over
  the domain of a local factor is a unit multiple of the factor value there.
* `TauCeti.RiemannSurface.LocalFactorSpace.exists_circle_eventually_value_eq`: a map into the
  space which is continuous at a parameter runs near it along a unit multiple of a given local
  factor.
* `TauCeti.RiemannSurface.LocalFactorSpace.continuous_value_of_forall_exists_isHolomorphicFactorOn`
  and `TauCeti.RiemannSurface.LocalFactorSpace.continuousAt_of_eventually_value_eq`: continuity of
  the value and a continuity criterion along a local graph.
* `TauCeti.RiemannSurface.LocalFactorSpace.isCoveringMap_proj_of_forall_exists_isHolomorphicFactorOn`:
  its projection to the base is a covering map when `ρ` is positive and local factors exist around
  every point.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.of_continuous_section`: a continuous section of the
  covering gives a global factor.
-/

public section

noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- A **local holomorphic factor** of a modulus `ρ` on an open set `V` for the complex manifold
model `I`: a function `f` on `X`, holomorphic on `V` with respect to `I`, whose pointwise norm is
`ρ`. -/
structure IsHolomorphicFactorOn (I : ModelWithCorners ℂ E H) (ρ : X → ℝ) (f : X → ℂ)
    (V : Set X) : Prop where
  isOpen : IsOpen V
  mdifferentiableOn : MDifferentiableOn I 𝓘(ℂ) f V
  norm_eq : ∀ x ∈ V, ‖f x‖ = ρ x

namespace IsHolomorphicFactorOn

variable {ρ : X → ℝ} {f g : X → ℂ} {V W : Set X}

/-- A local holomorphic factor can be restricted to an open subset of its domain. -/
theorem mono (hf : IsHolomorphicFactorOn I ρ f V) (hW : IsOpen W) (hWV : W ⊆ V) :
    IsHolomorphicFactorOn I ρ f W :=
  ⟨hW, hf.mdifferentiableOn.mono hWV, fun x hx => hf.norm_eq x (hWV hx)⟩

/-- A local holomorphic factor can be replaced by a function agreeing with it on its domain. -/
theorem congr (hf : IsHolomorphicFactorOn I ρ f V) (hfg : Set.EqOn f g V) :
    IsHolomorphicFactorOn I ρ g V :=
  ⟨hf.isOpen, hf.mdifferentiableOn.congr fun x hx => (hfg hx).symm,
    fun x hx => by rw [← hfg hx]; exact hf.norm_eq x hx⟩

theorem ne_zero {x : X} (hρx : 0 < ρ x) (hf : IsHolomorphicFactorOn I ρ f V) (hx : x ∈ V) :
    f x ≠ 0 := by
  intro h
  have := hf.norm_eq x hx
  rw [h, norm_zero] at this
  exact hρx.ne' this.symm

theorem const_mul (hf : IsHolomorphicFactorOn I ρ f V) {c : ℂ} (hc : ‖c‖ = 1) :
    IsHolomorphicFactorOn I ρ (fun x => c * f x) V := by
  refine ⟨hf.isOpen, ?_, ?_⟩
  · convert (mdifferentiableOn_const (c := c)).mul hf.mdifferentiableOn using 1
  · intro x hx
    rw [norm_mul, hc, one_mul, hf.norm_eq x hx]

/-- Multiplying a local factor by a unit complex number gives a local factor of the same
modulus. -/
theorem circle_smul (hf : IsHolomorphicFactorOn I ρ f V) (c : Circle) :
    IsHolomorphicFactorOn I ρ (fun x => c • f x) V := by
  have h := hf.const_mul (Circle.norm_coe c)
  convert h using 1
  ext x
  simp [Circle.smul_def, smul_eq_mul]

section Comp

variable {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℂ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Pulling back a local factor along a holomorphic map gives a local factor of the pulled-back
modulus. -/
theorem comp (hf : IsHolomorphicFactorOn I ρ f V) {g : Y → X} {W : Set Y}
    (hW : IsOpen W) (hg : MDifferentiableOn J I g W) (hmap : MapsTo g W V) :
    IsHolomorphicFactorOn J (ρ ∘ g) (f ∘ g) W := by
  refine ⟨hW, ?_, fun y hy => hf.norm_eq (g y) (hmap hy)⟩
  simpa [Function.comp_def] using hf.mdifferentiableOn.comp hg hmap

end Comp

private theorem norm_div_eq_one {f g : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn I ρ f V) (hg : IsHolomorphicFactorOn I ρ g V)
    (hne : ∀ x ∈ V, f x ≠ 0) :
    ∀ x ∈ V, ‖g x / f x‖ = 1 := by
  intro x hx
  have hρx : 0 < ρ x := by
    rw [← hf.norm_eq x hx]
    exact norm_pos_iff.mpr (hne x hx)
  rw [norm_div, hg.norm_eq x hx, hf.norm_eq x hx, div_self hρx.ne']

/-- Two local factors of the same modulus which agree at a point where the modulus is positive
agree near that point; positivity is needed only at that point. -/
theorem eventuallyEq_of_eq [I.Boundaryless] [IsManifold I 1 X] {f g : X → ℂ} {V W : Set X}
    {x : X} (hρ : 0 < ρ x) (hf : IsHolomorphicFactorOn I ρ f V)
    (hg : IsHolomorphicFactorOn I ρ g W) (hxV : x ∈ V) (hxW : x ∈ W) (hfg : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  classical
  have hVW : IsOpen (V ∩ W) := hf.isOpen.inter hg.isOpen
  have hf_cont : ContinuousOn f (V ∩ W) :=
    hf.mdifferentiableOn.continuousOn.mono inter_subset_left
  let U : Set X := (V ∩ W) ∩ f ⁻¹' {0}ᶜ
  have hUopen : IsOpen U :=
    hf_cont.isOpen_inter_preimage hVW isOpen_compl_singleton
  have hfx : f x ≠ 0 := by
    rw [hfg]
    exact hg.ne_zero hρ hxW
  have hxU : x ∈ U := ⟨⟨hxV, hxW⟩, by simpa using hfx⟩
  have hfU : IsHolomorphicFactorOn I ρ f U := hf.mono hUopen (fun y hy => hy.1.1)
  have hgU : IsHolomorphicFactorOn I ρ g U := hg.mono hUopen (fun y hy => hy.1.2)
  have hne : ∀ y ∈ U, f y ≠ 0 := fun y hy => hy.2
  have hratio : MDifferentiableOn I 𝓘(ℂ) (fun y => g y / f y) U :=
    hgU.mdifferentiableOn.div hfU.mdifferentiableOn hne
  have hnorm : ∀ y ∈ U, ‖g y / f y‖ = ‖g x / f x‖ := by
    intro y hy
    rw [norm_div_eq_one hfU hgU hne y hy, norm_div_eq_one hfU hgU hne x hxU]
  have hev := hratio.eventually_eq_of_norm_eq_const hUopen hxU hnorm
  have hxratio : g x / f x = 1 := by
    rw [hfg]
    exact div_self (hg.ne_zero hρ hxW)
  filter_upwards [hUopen.mem_nhds hxU, hev] with y hyU hgy
  have hfy : f y ≠ 0 := hne y hyU
  rw [hxratio] at hgy
  exact ((div_eq_one_iff_eq hfy).mp hgy).symm

/-- **Uniqueness of local factors up to a unit constant.** On a preconnected open set two local
holomorphic factors of the same positive modulus differ by a constant of modulus one. -/
theorem exists_eqOn_const_mul [I.Boundaryless] [IsManifold I 1 X] (hρ : ∀ x ∈ V, 0 < ρ x)
    (hVpre : IsPreconnected V) (hf : IsHolomorphicFactorOn I ρ f V)
    (hg : IsHolomorphicFactorOn I ρ g V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun x => c * f x) V := by
  classical
  have hne : ∀ x ∈ V, f x ≠ 0 := fun x hx => hf.ne_zero (hρ x hx) hx
  have hh : MDifferentiableOn I 𝓘(ℂ) (fun x => g x / f x) V :=
    hg.mdifferentiableOn.div hf.mdifferentiableOn hne
  have hnorm : ∀ x ∈ V, ‖g x / f x‖ = 1 := norm_div_eq_one hf hg hne
  obtain ⟨c, hc, hhc⟩ :=
    MDifferentiableOn.exists_eqOn_const_of_norm_eq_one hh hf.isOpen hVpre hnorm
  refine ⟨c, hc, fun x hx => ?_⟩
  have hhx : g x / f x = c := hhc hx
  have hfx : f x ≠ 0 := hne x hx
  calc g x = (g x / f x) * f x := (div_mul_cancel₀ (g x) hfx).symm
    _ = c * f x := by rw [hhx]

end IsHolomorphicFactorOn

/-! ### The space of local factor values -/

/-- The space of pairs `(x, z)` with `‖z‖ = ρ x` for the model `I`, topologized below by the
graphs of local factors of `ρ`. It is a plain `def` rather than an `abbrev` so that instance search
sees only the graph topology below, not the subtype topology inherited from `X × ℂ`. -/
public def LocalFactorSpace (_I : ModelWithCorners ℂ E H) (ρ : X → ℝ) : Type _ :=
  {p : X × ℂ // ‖p.2‖ = ρ p.1}

namespace IsHolomorphicFactorOn

variable {ρ : X → ℝ} {f : X → ℂ} {V : Set X}

/-- The graph of a local factor on its domain, as a map into `LocalFactorSpace I ρ`. -/
public def graph (hf : IsHolomorphicFactorOn I ρ f V) (x : V) : LocalFactorSpace I ρ :=
  ⟨(x.val, f x.val), hf.norm_eq x.val x.property⟩

end IsHolomorphicFactorOn

namespace LocalFactorSpace

variable {ρ : X → ℝ}

/-- The base point of a point of `LocalFactorSpace I ρ`. -/
public def proj (e : LocalFactorSpace I ρ) : X := e.val.fst

/-- The factor value of a point of `LocalFactorSpace I ρ`. -/
public def value (e : LocalFactorSpace I ρ) : ℂ := e.val.snd

/-- Construct a point of `LocalFactorSpace I ρ` from a base point and a value satisfying the
modulus constraint. -/
public def mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) : LocalFactorSpace I ρ := ⟨(x, z), hz⟩

omit [TopologicalSpace X] [ChartedSpace H X] in
@[simp]
theorem proj_mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) :
    proj (mk (I := I) x z hz) = x := by
  simp [mk, proj]

omit [TopologicalSpace X] [ChartedSpace H X] in
@[simp]
theorem value_mk (x : X) (z : ℂ) (hz : ‖z‖ = ρ x) :
    value (mk (I := I) x z hz) = z := by
  simp [mk, value]

omit [TopologicalSpace X] [ChartedSpace H X] in
@[simp]
theorem norm_value (e : LocalFactorSpace I ρ) : ‖value e‖ = ρ (proj e) := by
  simpa [proj, value] using e.property

@[simp]
theorem proj_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn I ρ f V) (x : V) :
    proj (hf.graph x) = x.val :=
  (rfl)

@[simp]
theorem value_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn I ρ f V) (x : V) :
    value (hf.graph x) = f x.val :=
  (rfl)

omit [TopologicalSpace X] [ChartedSpace H X] in
@[ext]
theorem ext {e e' : LocalFactorSpace I ρ} (hp : proj e = proj e') (hv : value e = value e') :
    e = e' :=
  Subtype.ext (Prod.ext hp hv)

omit [TopologicalSpace X] [ChartedSpace H X] in
/-- A point of `LocalFactorSpace I ρ` is determined by its base point and value. -/
@[simp]
theorem mk_proj_value (e : LocalFactorSpace I ρ) :
    mk (I := I) (proj e) (value e) (norm_value e) = e :=
  ext (proj_mk _ _ _) (value_mk _ _ _)

/-- The section-graph data of local factors: the circle `Circle` acts on values by multiplication
and preserves local factors. -/
def sectionGraphData (I : ModelWithCorners ℂ E H) (ρ : X → ℝ) :
    SectionGraphData X ℂ Circle (LocalFactorSpace I ρ) where
  IsSection := IsHolomorphicFactorOn I ρ
  isOpen := fun hf => hf.isOpen
  mono := fun hf hW hWV => hf.mono hW hWV
  continuousOn := fun hf => hf.mdifferentiableOn.continuousOn
  smul := fun {_f _V} hf g => hf.circle_smul g
  proj := proj (I := I) (ρ := ρ)
  value := value (I := I) (ρ := ρ)
  graph := fun {_f _V} hf x => hf.graph x
  proj_graph := fun hf x => proj_graph hf x
  value_graph := fun hf x => value_graph hf x
  eq_of_proj_eq_of_value_eq := fun hp hv => ext hp hv

@[simp]
theorem sectionGraphData_isSection (ρ : X → ℝ) :
    (sectionGraphData I ρ).IsSection = IsHolomorphicFactorOn I ρ := (rfl)

@[simp]
theorem sectionGraphData_proj (ρ : X → ℝ) :
    (sectionGraphData I ρ).proj = proj (I := I) (ρ := ρ) := (rfl)

@[simp]
theorem sectionGraphData_value (ρ : X → ℝ) :
    (sectionGraphData I ρ).value = value (I := I) (ρ := ρ) := (rfl)

@[simp]
theorem sectionGraphData_graph (ρ : X → ℝ) {f : X → ℂ} {V : Set X}
    (hf : (sectionGraphData I ρ).IsSection f V) :
    (sectionGraphData I ρ).graph (f := f) (V := V) hf =
      (sectionGraphData_isSection (I := I) ρ ▸ hf).graph := (rfl)

end LocalFactorSpace

/-- The graph topology on `LocalFactorSpace I ρ`. -/
instance instTopologicalSpaceLocalFactorSpace (I : ModelWithCorners ℂ E H) (ρ : X → ℝ) :
    TopologicalSpace (LocalFactorSpace I ρ) :=
  (LocalFactorSpace.sectionGraphData I ρ).topology

/-- The topology on `LocalFactorSpace I ρ` is the graph topology of `sectionGraphData I ρ`. -/
theorem LocalFactorSpace.topology_eq {ρ : X → ℝ} :
    (instTopologicalSpaceLocalFactorSpace I ρ : TopologicalSpace (LocalFactorSpace I ρ)) =
      (LocalFactorSpace.sectionGraphData I ρ).topology :=
  (rfl)

/-- The circle acts freely on the values of a local factor of a positive modulus. -/
private theorem localFactorCover_free (hρ : ∀ x, 0 < ρ x) {f : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn I ρ f V) {x : X} (hx : x ∈ V) {g₁ g₂ : Circle}
    (h : g₁ • f x = g₂ • f x) : g₁ = g₂ := by
  have hfx : f x ≠ 0 := hf.ne_zero (hρ x) hx
  have h' : (g₁ : ℂ) * f x = (g₂ : ℂ) * f x := by
    simpa [Circle.smul_def, smul_eq_mul] using h
  exact Circle.ext (mul_right_cancel₀ hfx h')

namespace LocalFactorSpace

variable {ρ : X → ℝ}

/-- Every point of `LocalFactorSpace I ρ` over the domain of a local factor `f` is a unit multiple
of the value of `f` there. -/
theorem exists_value_eq_smul_of_proj_mem {f : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn I ρ f V) {x : X} (hx : x ∈ V) {e : LocalFactorSpace I ρ}
    (he : proj e = x) :
    ∃ c : Circle, value e = c • f x := by
  by_cases hfx : f x = 0
  · refine ⟨1, ?_⟩
    have hxnorm : ρ x = 0 := by
      rw [← hf.norm_eq x hx, hfx, norm_zero]
    have hval : value e = 0 := by
      apply norm_eq_zero.mp
      rw [norm_value, he, hxnorm]
    simp [hval, hfx]
  · have hfx' : f (proj e) ≠ 0 := by rwa [he]
    have hnorm : ‖value e / f (proj e)‖ = 1 := by
      have hval : ‖value e‖ = ρ (proj e) := norm_value e
      have hfval : ‖f (proj e)‖ = ρ (proj e) := hf.norm_eq (proj e) (he ▸ hx)
      have hpos : 0 < ρ (proj e) := by rw [← hfval]; exact norm_pos_iff.mpr hfx'
      rw [norm_div, hval, hfval, div_self hpos.ne']
    let g : Circle := ⟨value e / f (proj e), by
      simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hnorm⟩
    refine ⟨g, ?_⟩
    have hg : (g : ℂ) = value e / f (proj e) := rfl
    rw [Circle.smul_def, smul_eq_mul, hg, ← he]
    exact (div_mul_cancel₀ (value e) hfx').symm

/-- A point of the total space lies on the graph of a local factor on `V` exactly when its base
point lies in `V` and its value is the factor value there. -/
theorem mem_range_graph_iff {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn I ρ f V)
    (e : LocalFactorSpace I ρ) :
    e ∈ Set.range hf.graph ↔ proj e ∈ V ∧ value e = f (proj e) := by
  have hfD : (sectionGraphData I ρ).IsSection f V := by rwa [sectionGraphData_isSection]
  have h := (sectionGraphData I ρ).mem_range_graph_iff hfD e
  rw [sectionGraphData_graph (I := I) ρ hfD] at h
  simpa only [sectionGraphData_proj, sectionGraphData_value] using h

/-- The graph of a local factor is open in `LocalFactorSpace I ρ`. -/
theorem isOpen_range_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn I ρ f V) :
    IsOpen (Set.range hf.graph) := by
  have hfD : (sectionGraphData I ρ).IsSection f V := by rwa [sectionGraphData_isSection]
  have h := (sectionGraphData I ρ).isOpen_range_graph hfD
  rw [sectionGraphData_graph (I := I) ρ hfD] at h
  rwa [← topology_eq] at h

/-- The graph of a local factor of a **positive** modulus is continuous. -/
theorem continuous_graph [I.Boundaryless] [IsManifold I 1 X] {f : X → ℂ} {V : Set X}
    (hρ : ∀ x ∈ V, 0 < ρ x) (hf : IsHolomorphicFactorOn I ρ f V) : Continuous hf.graph := by
  have hfD : (sectionGraphData I ρ).IsSection f V := by rwa [sectionGraphData_isSection]
  have hcont := (sectionGraphData I ρ).continuous_graph (f := f) hfD (by
    intro g W x hg hxV hxW hfg
    rw [sectionGraphData_isSection] at hg
    exact hf.eventuallyEq_of_eq (hρ x hxV) hg hxV hxW hfg)
  rw [sectionGraphData_graph (I := I) ρ hfD] at hcont
  rwa [← topology_eq] at hcont

/-- A map into `LocalFactorSpace I ρ` whose projection is continuous at a parameter and whose value
agrees near it with a local factor at a point where the modulus is positive is continuous there. -/
theorem continuousAt_of_eventually_value_eq [I.Boundaryless] [IsManifold I 1 X] {Y : Type*}
    [TopologicalSpace Y] {Γ : Y → LocalFactorSpace I ρ} {t : Y}
    (hΓ : ContinuousAt (fun s => proj (Γ s)) t) {f : X → ℂ} {V : Set X}
    (hρ : 0 < ρ (proj (Γ t))) (hf : IsHolomorphicFactorOn I ρ f V) (ht : proj (Γ t) ∈ V)
    (hval : ∀ᶠ s in 𝓝 t, value (Γ s) = f (proj (Γ s))) :
    ContinuousAt Γ t := by
  have hΓ' : ContinuousAt (fun s => (sectionGraphData I ρ).proj (Γ s)) t := by
    simpa only [sectionGraphData_proj] using hΓ
  have hval' : ∀ᶠ s in 𝓝 t, (sectionGraphData I ρ).value (Γ s) =
      f ((sectionGraphData I ρ).proj (Γ s)) := by
    simpa only [sectionGraphData_proj, sectionGraphData_value] using hval
  have hcont : @ContinuousAt Y (LocalFactorSpace I ρ) _ (sectionGraphData I ρ).topology Γ t :=
    (sectionGraphData I ρ).continuousAt_of_eventually_value_eq (f := f) hΓ' (by
      intro g W hg hxW hfg
      rw [sectionGraphData_isSection] at hg
      have hxW' : proj (Γ t) ∈ W := by simpa only [sectionGraphData_proj] using hxW
      have hfg' : f (proj (Γ t)) = g (proj (Γ t)) := by
        simpa only [sectionGraphData_proj] using hfg
      simpa only [sectionGraphData_proj] using hf.eventuallyEq_of_eq hρ hg ht hxW' hfg') hval'
  rwa [← topology_eq] at hcont

/-- **Runs along a unit multiple of a local factor.** A map `Γ` into `LocalFactorSpace I ρ` which
is continuous at `t` runs, near `t`, along the graph of a unit multiple of any local factor `f`
whose domain contains the base point of `Γ t`. -/
theorem exists_circle_eventually_value_eq {Y : Type*} [TopologicalSpace Y]
    {Γ : Y → LocalFactorSpace I ρ} {t : Y} (hΓ : ContinuousAt Γ t)
    {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn I ρ f V)
    (ht : proj (Γ t) ∈ V) :
    ∃ c : Circle, ∀ᶠ s in 𝓝 t, proj (Γ s) ∈ V ∧ value (Γ s) = c • f (proj (Γ s)) := by
  obtain ⟨c, hc⟩ := exists_value_eq_smul_of_proj_mem hf ht rfl
  refine ⟨c, ?_⟩
  have hf' : IsHolomorphicFactorOn I ρ (fun y => c • f y) V := hf.circle_smul c
  have hf'D : (sectionGraphData I ρ).IsSection (fun y => c • f y) V := by
    rwa [sectionGraphData_isSection]
  have hval_t : (sectionGraphData I ρ).value (Γ t) =
      (fun y => c • f y) ((sectionGraphData I ρ).proj (Γ t)) := by
    simpa only [sectionGraphData_proj, sectionGraphData_value] using hc
  have ht' : (sectionGraphData I ρ).proj (Γ t) ∈ V := by
    simpa only [sectionGraphData_proj] using ht
  have hΓ' : @ContinuousAt Y (LocalFactorSpace I ρ) _ (sectionGraphData I ρ).topology Γ t := by
    rwa [topology_eq] at hΓ
  have henv := (sectionGraphData I ρ).eventually_value_eq_of_continuousAt (Γ := Γ) (t := t)
    hΓ' hf'D ht' hval_t
  filter_upwards [henv] with s hs
  simpa only [sectionGraphData_proj, sectionGraphData_value] using hs

/-- **The value is continuous.** When every point has a neighbourhood carrying a local holomorphic
factor of `ρ`, the value of a point of `LocalFactorSpace I ρ` depends continuously on it. -/
theorem continuous_value_of_forall_exists_isHolomorphicFactorOn
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn I ρ f V) :
    Continuous (value (I := I) (ρ := ρ)) := by
  have h := (sectionGraphData I ρ).continuous_value
    (by
      intro f V x hf e he
      rw [sectionGraphData_isSection] at hf
      have he' : proj e = x.val := by simpa only [sectionGraphData_proj] using he
      have htrans := exists_value_eq_smul_of_proj_mem hf x.property he'
      simpa only [sectionGraphData_value] using htrans)
    (by simpa only [sectionGraphData_isSection] using hloc)
  rw [topology_eq]
  simpa only [sectionGraphData_value] using h

/-- **The covering space of local factors.** Let `ρ` be a positive modulus on a complex manifold
with model `I` and suppose every point has a neighbourhood carrying a local holomorphic factor of
`ρ`. Then the projection `LocalFactorSpace.proj : LocalFactorSpace I ρ → X` is a covering map.
Over a neighbourhood `V` carrying a factor `f`, the sheets are the graphs of the unit multiples of
`f`. -/
theorem isCoveringMap_proj_of_forall_exists_isHolomorphicFactorOn [I.Boundaryless]
    [IsManifold I 1 X] (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn I ρ f V) :
    IsCoveringMap (proj (I := I) (ρ := ρ)) := by
  have hcov := (sectionGraphData I ρ).isCoveringMap_proj
    (by
      intro f g V W x hf hg hxV hxW hfg
      rw [sectionGraphData_isSection] at hf hg
      exact hf.eventuallyEq_of_eq (hρ x) hg hxV hxW hfg)
    (by
      intro f V hf x hx g₁ g₂ h
      rw [sectionGraphData_isSection] at hf
      exact localFactorCover_free hρ hf hx h)
    (by
      intro f V x hf e he
      rw [sectionGraphData_isSection] at hf
      have he' : proj e = x.val := by simpa only [sectionGraphData_proj] using he
      have htrans := exists_value_eq_smul_of_proj_mem hf x.property he'
      simpa only [sectionGraphData_value] using htrans)
    (by simpa only [sectionGraphData_isSection] using hloc)
  rw [topology_eq]
  simpa only [sectionGraphData_proj] using hcov

end LocalFactorSpace

namespace IsHolomorphicFactorOn

/-- **Sections give global factors.** A continuous section of `LocalFactorSpace I ρ → X` over a
modulus with local factors everywhere is locally the graph of a local factor, hence gives a global
holomorphic factor of `ρ`. -/
theorem of_continuous_section
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn I ρ f V)
    {s : X → LocalFactorSpace I ρ} (hs : Continuous s) (hproj : LocalFactorSpace.proj ∘ s = id) :
    IsHolomorphicFactorOn I ρ (LocalFactorSpace.value ∘ s) univ := by
  refine ⟨isOpen_univ, fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨f, V, hxV, hf⟩ := hloc x
    have hxproj : LocalFactorSpace.proj (s x) = x := by
      simpa [Function.comp_apply] using congrFun hproj x
    have hprojV : LocalFactorSpace.proj (s x) ∈ V := by rw [hxproj]; exact hxV
    obtain ⟨c, hev⟩ := LocalFactorSpace.exists_circle_eventually_value_eq hs.continuousAt hf hprojV
    have hf' : IsHolomorphicFactorOn I ρ (fun y => c • f y) V := hf.circle_smul c
    have hev' : (LocalFactorSpace.value ∘ s) =ᶠ[𝓝 x] fun y => c • f y := by
      filter_upwards [hev] with y hy
      have hyproj : LocalFactorSpace.proj (s y) = y := by
        simpa [Function.comp_apply] using congrFun hproj y
      rw [Function.comp_apply, hy.2, hyproj]
    have hf'_at : MDifferentiableAt I 𝓘(ℂ) (fun y => c • f y) x :=
      (hf'.mdifferentiableOn x hxV).mdifferentiableAt (hf'.isOpen.mem_nhds hxV)
    exact (hf'_at.congr_of_eventuallyEq hev').mdifferentiableWithinAt
  · have hxproj : LocalFactorSpace.proj (s x) = x := by
      simpa [Function.comp_apply] using congrFun hproj x
    rw [Function.comp_apply, LocalFactorSpace.norm_value, hxproj]

end IsHolomorphicFactorOn

end TauCeti.RiemannSurface

end

end
