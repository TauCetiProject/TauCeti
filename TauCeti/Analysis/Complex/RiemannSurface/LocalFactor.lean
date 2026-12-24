/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.MaximumPrinciple.NormConstancy
public import TauCeti.Topology.Covering.GraphSpace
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
modulus one and therefore locally constant (`IsLocalFactor.exists_eqOn_const_mul`).

This file develops the local uniqueness theory for such factors and the covering space they form:
the pairs `(x, z)` with `‖z‖ = ρ x`, topologized by the graphs of local factors. Over a
preconnected open set carrying a factor `f`, the sheets are the graphs of the unit multiples
`c * f`. The covering construction is an instance of the generic graph-space construction
`TauCeti.GraphSpace`, which also underlies `TauCeti.PrimitiveSpace` and proves the topology, the
continuity of graph maps and the covering theorem once. Here the circle `Circle` acts on fibre
values by multiplication.

A continuous section of this covering is locally the graph of a local factor, hence gives a global
holomorphic factor of `ρ` (`IsLocalFactor.of_continuous_section`). This is the elimination step used
to globalize a local factor.

## References

The covering-space construction is the multiplicative instance of
`TauCeti.GraphSpace`, which adapts `TauCeti.PrimitiveSpace` from
`TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic`: additive translates of local
primitives are replaced by unit multiples of local factors.

## Main declarations

* `TauCeti.RiemannSurface.IsLocalFactor`: a holomorphic factor of `ρ` on an open set.
* `TauCeti.RiemannSurface.IsLocalFactor.exists_eqOn_const_mul`: uniqueness up to a unit constant
  on a preconnected set.
* `TauCeti.RiemannSurface.IsLocalFactor.eventuallyEq_of_eq`: two local factors agreeing at a
  point agree near it.
* `TauCeti.RiemannSurface.LocalFactorSpace`: the space of points and factor values of modulus
  `ρ`, with its graph topology.
* `TauCeti.RiemannSurface.LocalFactorSpace.graphSpace`: the graph-space data of local factors,
  with `graphSpace_P`, `graphSpace_proj`, `graphSpace_value` and `graphSpace_graph` characterizing
  its fields.
* `TauCeti.RiemannSurface.LocalFactorSpace.isOpen_range_graph`,
  `TauCeti.RiemannSurface.LocalFactorSpace.mem_range_graph_iff` and
  `TauCeti.RiemannSurface.LocalFactorSpace.mk_proj_value`: the graph API of the space.
* `TauCeti.RiemannSurface.LocalFactorSpace.exists_value_eq_smul_of_proj_mem`: every point over
  the domain of a local factor is a unit multiple of the factor value there.
* `TauCeti.RiemannSurface.LocalFactorSpace.continuous_value_of_forall_exists_isLocalFactor` and
  `TauCeti.RiemannSurface.LocalFactorSpace.continuousAt_of_eventually_value_eq`: continuity of the
  value and a continuity criterion along a local graph.
* `TauCeti.RiemannSurface.LocalFactorSpace.isCoveringMap_proj_of_forall_exists_isLocalFactor`: its
  projection to the base is a covering map when local factors exist around every point.
* `TauCeti.RiemannSurface.IsLocalFactor.of_continuous_section`: a continuous section of the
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

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem mdifferentiableOn_div {f g : X → ℂ} {V : Set X}
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g V) (hne : ∀ x ∈ V, f x ≠ 0) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => g x / f x) V := by
  refine hg.mdifferentiableOn.div hf.mdifferentiableOn ?_
  exact hne

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem norm_div_eq_one {f g : X → ℂ} {V : Set X}
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g V) (hne : ∀ x ∈ V, f x ≠ 0) :
    ∀ x ∈ V, ‖g x / f x‖ = 1 := by
  intro x hx
  have hρx : 0 < ρ x := by
    rw [← hf.norm_eq x hx]
    exact norm_pos_iff.mpr (hne x hx)
  rw [norm_div, hg.norm_eq x hx, hf.norm_eq x hx, div_self hρx.ne']

/-- Two local factors of the same modulus which agree at a point where the modulus is positive
agree near that point; positivity is needed only at that point. -/
theorem eventuallyEq_of_eq {f g : X → ℂ} {V W : Set X} {x : X} (hρ : 0 < ρ x)
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g W)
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
  have hfU : IsLocalFactor ρ f U := hf.mono hUopen (fun y hy => hy.1.1)
  have hgU : IsLocalFactor ρ g U := hg.mono hUopen (fun y hy => hy.1.2)
  have hne : ∀ y ∈ U, f y ≠ 0 := fun y hy => hy.2
  have hratio : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => g y / f y) U :=
    mdifferentiableOn_div hfU hgU hne
  have hnorm : ∀ y ∈ U, ‖g y / f y‖ = ‖g x / f x‖ := by
    intro y hy
    rw [norm_div_eq_one hfU hgU hne y hy, norm_div_eq_one hfU hgU hne x hxU]
  have hev := MDifferentiableOn.eventually_eq_of_norm_eq_const hratio hUopen hxU hnorm
  have hxratio : g x / f x = 1 := by
    rw [hfg]
    exact div_self (hg.ne_zero hρ hxW)
  filter_upwards [hUopen.mem_nhds hxU, hev] with y hyU hgy
  have hfy : f y ≠ 0 := hne y hyU
  rw [hxratio] at hgy
  field_simp [hfy] at hgy
  exact hgy.symm

/-- **Uniqueness of local factors up to a unit constant.** On a preconnected open set two local
holomorphic factors of the same positive modulus differ by a constant of modulus one. -/
theorem exists_eqOn_const_mul (hρ : ∀ x ∈ V, 0 < ρ x) (hVpre : IsPreconnected V)
    (hf : IsLocalFactor ρ f V) (hg : IsLocalFactor ρ g V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun x => c * f x) V := by
  classical
  have hne : ∀ x ∈ V, f x ≠ 0 := fun x hx => hf.ne_zero (hρ x hx) hx
  have hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => g x / f x) V :=
    mdifferentiableOn_div hf hg hne
  have hnorm : ∀ x ∈ V, ‖g x / f x‖ = 1 := norm_div_eq_one hf hg hne
  obtain ⟨c, hc, hhc⟩ :=
    MDifferentiableOn.exists_eqOn_const_of_norm_eq_one hh hf.isOpen hVpre hnorm
  refine ⟨c, hc, fun x hx => ?_⟩
  have hhx : g x / f x = c := hhc hx
  have hfx : f x ≠ 0 := hne x hx
  calc g x = (g x / f x) * f x := by field_simp [hfx]
    _ = c * f x := by rw [hhx]

end IsLocalFactor

/-! ### The space of local factor values -/

/-- The space of pairs `(x, z)` with `‖z‖ = ρ x`, topologized below by the graphs of local
factors of `ρ`. It is a plain `def` rather than an `abbrev` so that instance search sees only the
graph topology below, not the subtype topology inherited from `X × ℂ`. -/
public def LocalFactorSpace (ρ : X → ℝ) : Type _ := {p : X × ℂ // ‖p.2‖ = ρ p.1}

namespace IsLocalFactor

variable {ρ : X → ℝ} {f : X → ℂ} {V : Set X}

/-- The graph of a local factor on its domain, as a map into `LocalFactorSpace ρ`. -/
public def graph (hf : IsLocalFactor ρ f V) (x : V) : LocalFactorSpace ρ :=
  ⟨(x.val, f x.val), hf.norm_eq x.val x.property⟩

end IsLocalFactor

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
    e = e' :=
  Subtype.ext (Prod.ext hp hv)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A point of `LocalFactorSpace ρ` is determined by its base point and value. -/
@[simp]
theorem mk_proj_value (e : LocalFactorSpace ρ) :
    mk (proj e) (value e) (norm_value e) = e := by
  apply ext <;> rfl

-- `@[expose]` is needed to export the `rfl` characterization lemmas below: exporting a theorem
-- that reduces this bundled instance requires exposing it under the module system.
/-- The graph-space data of local factors: the circle `Circle` acts on values by multiplication
and preserves local factors. -/
@[expose]
def graphSpace (ρ : X → ℝ) : GraphSpace X ℂ Circle (LocalFactorSpace ρ) where
  P := IsLocalFactor ρ
  isOpen := fun hf => hf.isOpen
  mono := fun hf hW hWV => hf.mono hW hWV
  continuousOn := fun hf => hf.mdifferentiableOn.continuousOn
  smul := fun {f _V} hf g => by
    have h := hf.const_mul (c := (g : ℂ)) (Circle.norm_coe g)
    convert h using 1
    ext x
    simp [Circle.smul_def, smul_eq_mul]
  proj := proj
  value := value
  graph := fun {f _V} hf x => hf.graph x
  proj_graph := fun hf x => LocalFactorSpace.proj_graph hf x
  value_graph := fun hf x => LocalFactorSpace.value_graph hf x
  ext := fun hp hv => LocalFactorSpace.ext hp hv

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem graphSpace_P (ρ : X → ℝ) : (graphSpace ρ).P = IsLocalFactor ρ := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem graphSpace_proj (ρ : X → ℝ) : (graphSpace ρ).proj = proj (ρ := ρ) := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem graphSpace_value (ρ : X → ℝ) : (graphSpace ρ).value = value (ρ := ρ) := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
@[simp]
theorem graphSpace_graph (ρ : X → ℝ) {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) :
    (graphSpace ρ).graph hf = hf.graph := rfl

end LocalFactorSpace

/-- The topology on `LocalFactorSpace ρ` generated by the graphs of all local factors of `ρ`. -/
instance instTopologicalSpaceLocalFactorSpace (ρ : X → ℝ) :
    TopologicalSpace (LocalFactorSpace ρ) :=
  (LocalFactorSpace.graphSpace ρ).topology

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The circle acts freely on the values of a local factor of a positive modulus. -/
private theorem localFactorCover_free (hρ : ∀ x, 0 < ρ x) {f : X → ℂ} {V : Set X}
    (hf : IsLocalFactor ρ f V) {x : X} (hx : x ∈ V) {g₁ g₂ : Circle}
    (h : g₁ • f x = g₂ • f x) : g₁ = g₂ := by
  have hfx : f x ≠ 0 := hf.ne_zero (hρ x) hx
  have h' : (g₁ : ℂ) * f x = (g₂ : ℂ) * f x := by
    simpa [Circle.smul_def, smul_eq_mul] using h
  exact Circle.ext (mul_right_cancel₀ hfx h')

namespace LocalFactorSpace

variable {ρ : X → ℝ}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Every point of `LocalFactorSpace ρ` over the domain of a local factor `f`, at a point where the
modulus is positive, is a unit multiple of the value of `f` there. -/
theorem exists_value_eq_smul_of_proj_mem {f : X → ℂ} {V : Set X}
    (hf : IsLocalFactor ρ f V) {e : LocalFactorSpace ρ} (hρ : 0 < ρ (proj e)) (he : proj e ∈ V) :
    ∃ c : Circle, value e = c • f (proj e) := by
  have hfx : f (proj e) ≠ 0 := hf.ne_zero hρ he
  have hnorm : ‖value e / f (proj e)‖ = 1 := by
    have hval : ‖value e‖ = ρ (proj e) := norm_value e
    have hfval : ‖f (proj e)‖ = ρ (proj e) := hf.norm_eq (proj e) he
    rw [norm_div, hval, hfval, div_self hρ.ne']
  let g : Circle := ⟨value e / f (proj e), by
    simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hnorm⟩
  refine ⟨g, ?_⟩
  rw [Circle.smul_def, smul_eq_mul]
  exact (div_mul_cancel₀ (value e) hfx).symm

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The same statement with the bundled projections of `graphSpace ρ`, in the form expected by
the generic graph-space lemmas. -/
private theorem graphSpace_exists_value_eq_smul_of_proj_mem (hρ : ∀ x, 0 < ρ x) {f : X → ℂ}
    {V : Set X} (hf : (graphSpace ρ).P f V) (x : V) (e : LocalFactorSpace ρ)
    (he : (graphSpace ρ).proj e = x.val) :
    ∃ c : Circle, (graphSpace ρ).value e = c • f x.val := by
  have hf' : IsLocalFactor ρ f V := hf
  have he' : proj e = x.val := he
  obtain ⟨c, hc⟩ :=
    exists_value_eq_smul_of_proj_mem hf' (by rw [he']; exact hρ x.val)
      (by rw [he']; exact x.property)
  exact ⟨c, by simpa [graphSpace_value, he'] using hc⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A point of the total space lies on the graph of a local factor on `V` exactly when its base
point lies in `V` and its value is the factor value there. -/
theorem mem_range_graph_iff {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V)
    (e : LocalFactorSpace ρ) :
    e ∈ Set.range hf.graph ↔ proj e ∈ V ∧ value e = f (proj e) :=
  (graphSpace ρ).mem_range_graph_iff hf e

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The graph of a local factor is open in `LocalFactorSpace ρ`. -/
theorem isOpen_range_graph {f : X → ℂ} {V : Set X} (hf : IsLocalFactor ρ f V) :
    IsOpen (Set.range hf.graph) :=
  (graphSpace ρ).isOpen_range_graph hf

/-- The graph of a local factor of a **positive** modulus is continuous. -/
theorem continuous_graph {f : X → ℂ} {V : Set X} (hρ : ∀ x ∈ V, 0 < ρ x)
    (hf : IsLocalFactor ρ f V) : Continuous hf.graph :=
  (graphSpace ρ).continuous_graph (f := f) hf (by
    intro g W x hg hxV hxW hfg
    exact hf.eventuallyEq_of_eq (hρ x hxV) hg hxV hxW hfg)

/-- A map into `LocalFactorSpace ρ` whose projection is continuous at a parameter and whose value
agrees near it with a local factor at a point where the modulus is positive is continuous there. -/
theorem continuousAt_of_eventually_value_eq {Y : Type*} [TopologicalSpace Y]
    {Γ : Y → LocalFactorSpace ρ} {t : Y} (hΓ : ContinuousAt (fun s => proj (Γ s)) t)
    {f : X → ℂ} {V : Set X} (hρ : 0 < ρ (proj (Γ t))) (hf : IsLocalFactor ρ f V)
    (ht : proj (Γ t) ∈ V)
    (hval : ∀ᶠ s in 𝓝 t, value (Γ s) = f (proj (Γ s))) :
    ContinuousAt Γ t :=
  (graphSpace ρ).continuousAt_of_eventually_value_eq (f := f) hΓ (by
    intro g W hg hxW hfg
    exact hf.eventuallyEq_of_eq hρ hg ht hxW hfg) hval

/-- **The value is continuous.** When every point has a neighbourhood carrying a local factor of
the positive modulus `ρ`, the value of a point of `LocalFactorSpace ρ` depends continuously on
it. -/
theorem continuous_value_of_forall_exists_isLocalFactor (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsLocalFactor ρ f V) :
    Continuous (value (ρ := ρ)) :=
  (graphSpace ρ).continuous_value
    (by
      intro f g V W x hf hg hxV hxW hfg
      exact hf.eventuallyEq_of_eq (hρ x) hg hxV hxW hfg)
    (by
      intro f V hf x hx g₁ g₂ h
      exact localFactorCover_free hρ hf hx h)
    (by
      intro f V x hf e he
      exact graphSpace_exists_value_eq_smul_of_proj_mem hρ hf x e he)
    hloc

/-- **The covering space of local factors.** Let `ρ` be a positive modulus on a Riemann surface
and suppose every point has a neighbourhood carrying a local holomorphic factor of `ρ`. Then the
projection `LocalFactorSpace.proj : LocalFactorSpace ρ → X` is a covering map. Over a
neighbourhood `V` carrying a factor `f`, the sheets are the graphs of the unit multiples of `f`. -/
theorem isCoveringMap_proj_of_forall_exists_isLocalFactor (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsLocalFactor ρ f V) :
    IsCoveringMap (proj (ρ := ρ)) :=
  (graphSpace ρ).isCoveringMap_proj
    (by
      intro f g V W x hf hg hxV hxW hfg
      exact hf.eventuallyEq_of_eq (hρ x) hg hxV hxW hfg)
    (by
      intro f V hf x hx g₁ g₂ h
      exact localFactorCover_free hρ hf hx h)
    (by
      intro f V x hf e he
      exact graphSpace_exists_value_eq_smul_of_proj_mem hρ hf x e he)
    hloc

end LocalFactorSpace

namespace IsLocalFactor

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **Sections give global factors.** A continuous section of `LocalFactorSpace ρ → X` over a
positive modulus with local factors everywhere is locally the graph of a local factor, hence gives
a global holomorphic factor of `ρ`. -/
theorem of_continuous_section (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ (f : X → ℂ) (V : Set X), x ∈ V ∧ IsLocalFactor ρ f V)
    {s : X → LocalFactorSpace ρ} (hs : Continuous s) (hproj : LocalFactorSpace.proj ∘ s = id) :
    IsLocalFactor ρ (LocalFactorSpace.value ∘ s) univ := by
  refine ⟨isOpen_univ, fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨f, V, hxV, hf⟩ := hloc x
    have hxproj : LocalFactorSpace.proj (s x) = x := congrFun hproj x
    have hprojV : LocalFactorSpace.proj (s x) ∈ V := by rw [hxproj]; exact hxV
    obtain ⟨c, hc⟩ :=
      LocalFactorSpace.exists_value_eq_smul_of_proj_mem hf (hρ (LocalFactorSpace.proj (s x))) hprojV
    have hc' : LocalFactorSpace.value (s x) = (c : ℂ) * f x := by
      have h := hc
      rw [hxproj] at h
      simpa only [Circle.smul_def, smul_eq_mul] using h
    have hf' : IsLocalFactor ρ (fun y => (c : ℂ) * f y) V :=
      hf.const_mul (Circle.norm_coe c)
    have hmem : s x ∈ Set.range hf'.graph := by
      rw [LocalFactorSpace.mem_range_graph_iff hf' (s x)]
      exact ⟨by rw [hxproj]; exact hxV, by simpa [hxproj] using hc'⟩
    have hopen : IsOpen (Set.range hf'.graph) := LocalFactorSpace.isOpen_range_graph hf'
    have hev : (LocalFactorSpace.value ∘ s) =ᶠ[𝓝 x] fun y => (c : ℂ) * f y := by
      filter_upwards [hs.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with y hy
      have hy' : s y ∈ Set.range hf'.graph := by simpa using hy
      rw [LocalFactorSpace.mem_range_graph_iff hf' (s y)] at hy'
      have hyproj : LocalFactorSpace.proj (s y) = y := by
        simpa [Function.comp_apply] using congrFun hproj y
      rw [Function.comp_apply, hy'.2, hyproj]
    have hf'_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => (c : ℂ) * f y) x :=
      (hf'.mdifferentiableOn x hxV).mdifferentiableAt (hf'.isOpen.mem_nhds hxV)
    exact (hf'_at.congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · have hxproj : LocalFactorSpace.proj (s x) = x := by
      simpa [Function.comp_apply] using congrFun hproj x
    rw [Function.comp_apply, LocalFactorSpace.norm_value, hxproj]

end IsLocalFactor

end TauCeti.RiemannSurface

end

end
