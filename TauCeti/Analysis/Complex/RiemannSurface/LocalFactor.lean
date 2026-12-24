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
# Local holomorphic factors on a Riemann surface

Given a positive modulus `ρ` on a Riemann surface, a *local holomorphic factor* of `ρ` on an open
set `V` is a holomorphic function `f` on `V` with `‖f x‖ = ρ x`. On a preconnected set two such
factors differ by a constant of modulus one, since their ratio is holomorphic with constant
modulus one and therefore locally constant (`IsHolomorphicFactorOn.exists_eqOn_const_mul`).

This file develops the local uniqueness theory for such factors and the covering space they form:
the pairs `(x, z)` with `‖z‖ = ρ x`, topologized by the graphs of local factors. Over a
preconnected open set carrying a factor `f`, the sheets are the graphs of the unit multiples
`c * f`. The covering construction is the multiplicative instance of the generic section-graph
construction `TauCeti.SectionGraphData`; `TauCeti.PrimitiveSpace` is the additive instance, with
unit multiples of local factors in place of translates of local primitives. Here the circle
`Circle` acts on fibre values by multiplication.

A continuous section of this covering is locally the graph of a local factor, hence gives a global
holomorphic factor of `ρ` (`IsHolomorphicFactorOn.of_continuous_section`). This is the elimination
step used to globalize a local factor.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §4 (branched and unbranched coverings).

## Main declarations

* `TauCeti.RiemannSurface.IsHolomorphicFactorOn`: a holomorphic factor of `ρ` on an open set.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.exists_eqOn_const_mul`: uniqueness up to a unit
  constant on a preconnected set.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.eventuallyEq_of_eq`: two local factors agreeing at
  a point agree near it.
* `TauCeti.RiemannSurface.LocalFactorSpace`: the space of points and factor values of modulus
  `ρ`, with its graph topology.
* `TauCeti.RiemannSurface.LocalFactorSpace.sectionGraphData`: the section-graph data of local
  factors, with `sectionGraphData_P`, `sectionGraphData_proj`, `sectionGraphData_value` and
  `sectionGraphData_graph` characterizing its fields.
* `TauCeti.RiemannSurface.LocalFactorSpace.isOpen_range_graph`,
  `TauCeti.RiemannSurface.LocalFactorSpace.mem_range_graph_iff` and
  `TauCeti.RiemannSurface.LocalFactorSpace.mk_proj_value`: the graph API of the space.
* `TauCeti.RiemannSurface.LocalFactorSpace.exists_value_eq_smul_of_proj_mem`: every point over
  the domain of a local factor is a unit multiple of the factor value there.
* `TauCeti.RiemannSurface.LocalFactorSpace.continuous_value_of_forall_exists_isHolomorphicFactorOn`
  and `TauCeti.RiemannSurface.LocalFactorSpace.continuousAt_of_eventually_value_eq`: continuity of
  the value and a continuity criterion along a local graph.
* `TauCeti.RiemannSurface.LocalFactorSpace.isCoveringMap_proj_of_forall_exists_isHolomorphicFactorOn`:
  its projection to the base is a covering map when local factors exist around every point.
* `TauCeti.RiemannSurface.IsHolomorphicFactorOn.of_continuous_section`: a continuous section of the
  covering gives a global factor.
-/

public section

noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A **local holomorphic factor** of a modulus `ρ` on an open set `V`: a holomorphic function on
`V` whose pointwise norm is `ρ`. -/
structure IsHolomorphicFactorOn (ρ : X → ℝ) (f : X → ℂ) (V : Set X) : Prop where
  isOpen : IsOpen V
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V
  norm_eq : ∀ x ∈ V, ‖f x‖ = ρ x

namespace IsHolomorphicFactorOn

variable {ρ : X → ℝ} {f g : X → ℂ} {V W : Set X}

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem mono (hf : IsHolomorphicFactorOn ρ f V) (hW : IsOpen W) (hWV : W ⊆ V) :
    IsHolomorphicFactorOn ρ f W :=
  ⟨hW, hf.mdifferentiableOn.mono hWV, fun x hx => hf.norm_eq x (hWV hx)⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A local holomorphic factor can be replaced by a function agreeing with it on its domain. -/
theorem congr (hf : IsHolomorphicFactorOn ρ f V) (hfg : Set.EqOn f g V) :
    IsHolomorphicFactorOn ρ g V :=
  ⟨hf.isOpen, hf.mdifferentiableOn.congr fun x hx => (hfg hx).symm,
    fun x hx => by rw [← hfg hx]; exact hf.norm_eq x hx⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem ne_zero {x : X} (hρx : 0 < ρ x) (hf : IsHolomorphicFactorOn ρ f V) (hx : x ∈ V) :
    f x ≠ 0 := by
  intro h
  have := hf.norm_eq x hx
  rw [h, norm_zero] at this
  exact hρx.ne' this.symm

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem const_mul (hf : IsHolomorphicFactorOn ρ f V) {c : ℂ} (hc : ‖c‖ = 1) :
    IsHolomorphicFactorOn ρ (fun x => c * f x) V := by
  refine ⟨hf.isOpen, ?_, ?_⟩
  · convert (mdifferentiableOn_const (c := c)).mul hf.mdifferentiableOn using 1
  · intro x hx
    rw [norm_mul, hc, one_mul, hf.norm_eq x hx]

section Comp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Pulling back a local factor along a holomorphic map gives a local factor of the pulled-back
modulus. -/
theorem comp {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn ρ f V) {g : Y → X} {W : Set Y}
    (hW : IsOpen W) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W) (hmap : MapsTo g W V) :
    IsHolomorphicFactorOn (ρ ∘ g) (f ∘ g) W := by
  refine ⟨hW, ?_, fun y hy => hf.norm_eq (g y) (hmap hy)⟩
  simpa [Function.comp_def] using hf.mdifferentiableOn.comp hg hmap

end Comp

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem norm_div_eq_one {f g : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn ρ f V) (hg : IsHolomorphicFactorOn ρ g V)
    (hne : ∀ x ∈ V, f x ≠ 0) :
    ∀ x ∈ V, ‖g x / f x‖ = 1 := by
  intro x hx
  have hρx : 0 < ρ x := by
    rw [← hf.norm_eq x hx]
    exact norm_pos_iff.mpr (hne x hx)
  rw [norm_div, hg.norm_eq x hx, hf.norm_eq x hx, div_self hρx.ne']

/-- Two local factors of the same modulus which agree at a point where the modulus is positive
agree near that point; positivity is needed only at that point. -/
theorem eventuallyEq_of_eq {f g : X → ℂ} {V W : Set X} {x : X} (hρ : 0 < ρ x)
    (hf : IsHolomorphicFactorOn ρ f V) (hg : IsHolomorphicFactorOn ρ g W)
    (hxV : x ∈ V) (hxW : x ∈ W) (hfg : f x = g x) :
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
  have hfU : IsHolomorphicFactorOn ρ f U := hf.mono hUopen (fun y hy => hy.1.1)
  have hgU : IsHolomorphicFactorOn ρ g U := hg.mono hUopen (fun y hy => hy.1.2)
  have hne : ∀ y ∈ U, f y ≠ 0 := fun y hy => hy.2
  have hratio : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => g y / f y) U :=
    hgU.mdifferentiableOn.div hfU.mdifferentiableOn hne
  have hnorm : ∀ y ∈ U, ‖g y / f y‖ = ‖g x / f x‖ := by
    intro y hy
    rw [norm_div_eq_one hfU hgU hne y hy, norm_div_eq_one hfU hgU hne x hxU]
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => g y / f y) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact (hratio y hy).mdifferentiableAt (hUopen.mem_nhds hy)
  have hmax : IsLocalMax (norm ∘ fun y => g y / f y) x := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    rw [Function.comp_apply, Function.comp_apply, hnorm y hy, hnorm x hxU]
  have hev := MDifferentiableOn.eventually_eq_of_isLocalMax_norm hd hmax
  have hxratio : g x / f x = 1 := by
    rw [hfg]
    exact div_self (hg.ne_zero hρ hxW)
  filter_upwards [hUopen.mem_nhds hxU, hev] with y hyU hgy
  have hfy : f y ≠ 0 := hne y hyU
  rw [hxratio] at hgy
  exact ((div_eq_one_iff_eq hfy).mp hgy).symm

/-- **Uniqueness of local factors up to a unit constant.** On a preconnected open set two local
holomorphic factors of the same positive modulus differ by a constant of modulus one. -/
theorem exists_eqOn_const_mul (hρ : ∀ x ∈ V, 0 < ρ x) (hVpre : IsPreconnected V)
    (hf : IsHolomorphicFactorOn ρ f V) (hg : IsHolomorphicFactorOn ρ g V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun x => c * f x) V := by
  classical
  have hne : ∀ x ∈ V, f x ≠ 0 := fun x hx => hf.ne_zero (hρ x hx) hx
  have hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => g x / f x) V :=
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

/-- The space of pairs `(x, z)` with `‖z‖ = ρ x`, topologized below by the graphs of local
factors of `ρ`. It is a plain `def` rather than an `abbrev` so that instance search sees only the
graph topology below, not the subtype topology inherited from `X × ℂ`. -/
public def LocalFactorSpace (ρ : X → ℝ) : Type _ := {p : X × ℂ // ‖p.2‖ = ρ p.1}

namespace IsHolomorphicFactorOn

variable {ρ : X → ℝ} {f : X → ℂ} {V : Set X}

/-- The graph of a local factor on its domain, as a map into `LocalFactorSpace ρ`. -/
public def graph (hf : IsHolomorphicFactorOn ρ f V) (x : V) : LocalFactorSpace ρ :=
  ⟨(x.val, f x.val), hf.norm_eq x.val x.property⟩

end IsHolomorphicFactorOn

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
theorem proj_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn ρ f V) (x : V) :
    proj (hf.graph x) = x.val :=
  (rfl)

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem value_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn ρ f V) (x : V) :
    value (hf.graph x) = f x.val :=
  (rfl)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
@[ext]
theorem ext {e e' : LocalFactorSpace ρ} (hp : proj e = proj e') (hv : value e = value e') :
    e = e' :=
  Subtype.ext (Prod.ext hp hv)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A point of `LocalFactorSpace ρ` is determined by its base point and value. -/
@[simp]
theorem mk_proj_value (e : LocalFactorSpace ρ) :
    mk (proj e) (value e) (norm_value e) = e := by
  apply ext <;> rfl

-- `@[expose]` is required by Lean's module system to export the `rfl` characterization lemmas
-- below: a public theorem proved by `rfl` may unfold a definition only when that definition is
-- exposed. Downstream code should use the four lemmas rather than unfold `sectionGraphData`.
/-- The section-graph data of local factors: the circle `Circle` acts on values by multiplication
and preserves local factors. -/
@[expose]
def sectionGraphData (ρ : X → ℝ) : SectionGraphData X ℂ Circle (LocalFactorSpace ρ) where
  P := IsHolomorphicFactorOn ρ
  isOpen := fun hf => hf.isOpen
  mono := fun hf hW hWV => hf.mono hW hWV
  continuousOn := fun hf => hf.mdifferentiableOn.continuousOn
  smul := fun {f _V} hf g => by
    have h := hf.const_mul (c := (g : ℂ)) (Circle.norm_coe g)
    convert h using 1
    ext x
    simp [Circle.smul_def, smul_eq_mul]
  congr := fun hf hfg => hf.congr hfg
  proj := proj
  value := value
  graph := fun {f _V} hf x => hf.graph x
  proj_graph := fun hf x => LocalFactorSpace.proj_graph hf x
  value_graph := fun hf x => LocalFactorSpace.value_graph hf x
  ext := fun hp hv => LocalFactorSpace.ext hp hv

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem sectionGraphData_P (ρ : X → ℝ) :
    (sectionGraphData ρ).P = IsHolomorphicFactorOn ρ := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem sectionGraphData_proj (ρ : X → ℝ) :
    (sectionGraphData ρ).proj = proj (ρ := ρ) := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem sectionGraphData_value (ρ : X → ℝ) :
    (sectionGraphData ρ).value = value (ρ := ρ) := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem sectionGraphData_graph (ρ : X → ℝ) {f : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn ρ f V) :
    (sectionGraphData ρ).graph (f := f) (V := V)
      (by rw [sectionGraphData_P]; exact hf) = hf.graph := rfl

end LocalFactorSpace

-- The topology on `LocalFactorSpace ρ` is definitionally the graph topology of `sectionGraphData ρ`,
-- so the generic section-graph lemmas apply; the wrapper lemmas below identify the generic fields
-- with the named `proj`, `value`, `graph` and `IsHolomorphicFactorOn` through the `sectionGraphData_*`
-- lemmas rather than by unfolding the bundled data.
/-- The topology on `LocalFactorSpace ρ` generated by the graphs of all local factors of `ρ`. -/
instance instTopologicalSpaceLocalFactorSpace (ρ : X → ℝ) :
    TopologicalSpace (LocalFactorSpace ρ) :=
  (LocalFactorSpace.sectionGraphData ρ).topology

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The circle acts freely on the values of a local factor of a positive modulus. -/
private theorem localFactorCover_free (hρ : ∀ x, 0 < ρ x) {f : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn ρ f V) {x : X} (hx : x ∈ V) {g₁ g₂ : Circle}
    (h : g₁ • f x = g₂ • f x) : g₁ = g₂ := by
  have hfx : f x ≠ 0 := hf.ne_zero (hρ x) hx
  have h' : (g₁ : ℂ) * f x = (g₂ : ℂ) * f x := by
    simpa [Circle.smul_def, smul_eq_mul] using h
  exact Circle.ext (mul_right_cancel₀ hfx h')

namespace LocalFactorSpace

variable {ρ : X → ℝ}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Every point of `LocalFactorSpace ρ` over the domain of a local factor `f` is a unit multiple of
the value of `f` there. -/
theorem exists_value_eq_smul_of_proj_mem {f : X → ℂ} {V : Set X}
    (hf : IsHolomorphicFactorOn ρ f V) {x : X} (hx : x ∈ V) {e : LocalFactorSpace ρ}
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
    rw [Circle.smul_def, smul_eq_mul]
    change value e = (value e / f (proj e)) * f x
    rw [← he]
    exact (div_mul_cancel₀ (value e) hfx').symm

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A point of the total space lies on the graph of a local factor on `V` exactly when its base
point lies in `V` and its value is the factor value there. -/
theorem mem_range_graph_iff {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn ρ f V)
    (e : LocalFactorSpace ρ) :
    e ∈ Set.range hf.graph ↔ proj e ∈ V ∧ value e = f (proj e) := by
  have hfD : (sectionGraphData ρ).P f V := by rwa [sectionGraphData_P]
  have hgraph : (sectionGraphData ρ).graph hfD = hf.graph := rfl
  have h := (sectionGraphData ρ).mem_range_graph_iff hfD e
  rw [hgraph] at h
  simpa only [sectionGraphData_proj, sectionGraphData_value] using h

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The graph of a local factor is open in `LocalFactorSpace ρ`. -/
theorem isOpen_range_graph {f : X → ℂ} {V : Set X} (hf : IsHolomorphicFactorOn ρ f V) :
    IsOpen (Set.range hf.graph) := by
  have hfD : (sectionGraphData ρ).P f V := by rwa [sectionGraphData_P]
  have hgraph : (sectionGraphData ρ).graph hfD = hf.graph := rfl
  have h := (sectionGraphData ρ).isOpen_range_graph hfD
  rw [hgraph] at h
  exact h

/-- The graph of a local factor of a **positive** modulus is continuous. -/
theorem continuous_graph {f : X → ℂ} {V : Set X} (hρ : ∀ x ∈ V, 0 < ρ x)
    (hf : IsHolomorphicFactorOn ρ f V) : Continuous hf.graph := by
  have hfD : (sectionGraphData ρ).P f V := by rwa [sectionGraphData_P]
  have hcont := (sectionGraphData ρ).continuous_graph (f := f) hfD (by
    intro g W x hg hxV hxW hfg
    rw [sectionGraphData_P] at hg
    exact hf.eventuallyEq_of_eq (hρ x hxV) hg hxV hxW hfg)
  have hgraph : (sectionGraphData ρ).graph hfD = hf.graph := rfl
  rw [hgraph] at hcont
  exact hcont

/-- A map into `LocalFactorSpace ρ` whose projection is continuous at a parameter and whose value
agrees near it with a local factor at a point where the modulus is positive is continuous there. -/
theorem continuousAt_of_eventually_value_eq {Y : Type*} [TopologicalSpace Y]
    {Γ : Y → LocalFactorSpace ρ} {t : Y} (hΓ : ContinuousAt (fun s => proj (Γ s)) t)
    {f : X → ℂ} {V : Set X} (hρ : 0 < ρ (proj (Γ t))) (hf : IsHolomorphicFactorOn ρ f V)
    (ht : proj (Γ t) ∈ V)
    (hval : ∀ᶠ s in 𝓝 t, value (Γ s) = f (proj (Γ s))) :
    ContinuousAt Γ t := by
  have hΓ' : ContinuousAt (fun s => (sectionGraphData ρ).proj (Γ s)) t := by
    simpa only [sectionGraphData_proj] using hΓ
  have hcont : @ContinuousAt Y (LocalFactorSpace ρ) _ (sectionGraphData ρ).topology Γ t :=
    (sectionGraphData ρ).continuousAt_of_eventually_value_eq (f := f) hΓ' (by
      intro g W hg hxW hfg
      rw [sectionGraphData_P] at hg
      exact hf.eventuallyEq_of_eq hρ hg ht hxW hfg) hval
  exact hcont

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **The value is continuous.** When every point has a neighbourhood carrying a local holomorphic
factor of `ρ`, the value of a point of `LocalFactorSpace ρ` depends continuously on it. -/
theorem continuous_value_of_forall_exists_isHolomorphicFactorOn
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn ρ f V) :
    Continuous (value (ρ := ρ)) :=
  (sectionGraphData ρ).continuous_value
    (by
      intro f V x hf e he
      rw [sectionGraphData_P] at hf
      exact exists_value_eq_smul_of_proj_mem hf x.property he)
    (by simpa only [sectionGraphData_P] using hloc)

/-- **The covering space of local factors.** Let `ρ` be a positive modulus on a Riemann surface
and suppose every point has a neighbourhood carrying a local holomorphic factor of `ρ`. Then the
projection `LocalFactorSpace.proj : LocalFactorSpace ρ → X` is a covering map. Over a
neighbourhood `V` carrying a factor `f`, the sheets are the graphs of the unit multiples of `f`. -/
theorem isCoveringMap_proj_of_forall_exists_isHolomorphicFactorOn (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn ρ f V) :
    IsCoveringMap (proj (ρ := ρ)) := by
  have hcov := (sectionGraphData ρ).isCoveringMap_proj
    (by
      intro f g V W x hf hg hxV hxW hfg
      rw [sectionGraphData_P] at hf hg
      exact hf.eventuallyEq_of_eq (hρ x) hg hxV hxW hfg)
    (by
      intro f V hf x hx g₁ g₂ h
      rw [sectionGraphData_P] at hf
      exact localFactorCover_free hρ hf hx h)
    (by
      intro f V x hf e he
      rw [sectionGraphData_P] at hf
      exact exists_value_eq_smul_of_proj_mem hf x.property he)
    (by simpa only [sectionGraphData_P] using hloc)
  simpa only [sectionGraphData_proj] using hcov

end LocalFactorSpace

namespace IsHolomorphicFactorOn

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **Sections give global factors.** A continuous section of `LocalFactorSpace ρ → X` over a
modulus with local factors everywhere is locally the graph of a local factor, hence gives a global
holomorphic factor of `ρ`. -/
theorem of_continuous_section
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsHolomorphicFactorOn ρ f V)
    {s : X → LocalFactorSpace ρ} (hs : Continuous s) (hproj : LocalFactorSpace.proj ∘ s = id) :
    IsHolomorphicFactorOn ρ (LocalFactorSpace.value ∘ s) univ := by
  refine ⟨isOpen_univ, fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨f, V, hxV, hf⟩ := hloc x
    have hxproj : LocalFactorSpace.proj (s x) = x := congrFun hproj x
    have hprojV : LocalFactorSpace.proj (s x) ∈ V := by rw [hxproj]; exact hxV
    obtain ⟨c, hc⟩ :=
      LocalFactorSpace.exists_value_eq_smul_of_proj_mem hf hprojV rfl
    have hc' : LocalFactorSpace.value (s x) = (c : ℂ) * f x := by
      have h := hc
      rw [hxproj] at h
      simpa only [Circle.smul_def, smul_eq_mul] using h
    have hf' : IsHolomorphicFactorOn ρ (fun y => (c : ℂ) * f y) V :=
      hf.const_mul (Circle.norm_coe c)
    have hf'D : (LocalFactorSpace.sectionGraphData ρ).P (fun y => (c : ℂ) * f y) V := by
      rwa [LocalFactorSpace.sectionGraphData_P]
    have hval_t : (LocalFactorSpace.sectionGraphData ρ).value (s x) =
        (fun y => (c : ℂ) * f y) ((LocalFactorSpace.sectionGraphData ρ).proj (s x)) := by
      simpa only [LocalFactorSpace.sectionGraphData_proj, LocalFactorSpace.sectionGraphData_value,
        hxproj] using hc'
    have hxV' : (LocalFactorSpace.sectionGraphData ρ).proj (s x) ∈ V := by
      simpa only [LocalFactorSpace.sectionGraphData_proj] using hprojV
    have hev_range := (LocalFactorSpace.sectionGraphData ρ).eventually_value_eq_of_continuousAt
      (Γ := s) (t := x) hs.continuousAt hf'D hxV' hval_t
    have hev : (LocalFactorSpace.value ∘ s) =ᶠ[𝓝 x] fun y => (c : ℂ) * f y := by
      filter_upwards [hev_range] with y hy
      have hyproj : LocalFactorSpace.proj (s y) = y := by
        simpa [Function.comp_apply] using congrFun hproj y
      rw [Function.comp_apply, ← LocalFactorSpace.sectionGraphData_value, hy.2,
        LocalFactorSpace.sectionGraphData_proj, hyproj]
    have hf'_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => (c : ℂ) * f y) x :=
      (hf'.mdifferentiableOn x hxV).mdifferentiableAt (hf'.isOpen.mem_nhds hxV)
    exact (hf'_at.congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · have hxproj : LocalFactorSpace.proj (s x) = x := by
      simpa [Function.comp_apply] using congrFun hproj x
    rw [Function.comp_apply, LocalFactorSpace.norm_value, hxproj]

end IsHolomorphicFactorOn

end TauCeti.RiemannSurface

end

end
