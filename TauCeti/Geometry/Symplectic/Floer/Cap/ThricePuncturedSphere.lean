/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.OutputSweep
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.PathSpace.CollaredTrans
import TauCeti.Topology.Path.Map

/-!
# The seamed pair of pants of a map of the thrice-punctured sphere

The pair-of-pants product counts maps `u` of the pair of pants `S = ℂ ∖ {0, 1}` whose loops
along the three ends converge to one-periodic orbits: the inputs `x₀`, `x₁` at the punctures `0`
and `1`, and the output `x_∞` at `∞`. Each such map is counted with the monomial of its class
`A = D_∞ + u - D₀ - D₁` relative to caps of the three orbits, the difference between a cap of the
output and the cap glued from caps of the inputs along `u`. The cap-class API takes a pair of
pants as a *seamed pair of pants*: seams `p₀` and `p₁` from the base points of the input loops to
the base point of the output loop, and a homotopy class `P` of homotopies of loops from the output
loop to the concatenation of the input loops conjugated along the seams
(`TauCeti.Floer.SphericalCapClass.pantsGlue`, `TauCeti.Floer.OrbitCapClass.pantsGlue`). This file
constructs the seamed pair of pants of an actual map `u`.

Let `u` be continuous on `S`, and suppose that its loops `t ↦ u(φ_q(s, t))` along the input ends
`q = 0, 1` converge to loops `γ_q` as `s → +∞`, and its loops along the output end converge to a
loop `γ` as `s → -∞`, jointly with the angular coordinate. (Here `φ_q = TauCeti.Floer.endChart q`;
the output end is parametrized by `s ≤ 0`.) The surface `S` is cut into four pieces.

* **The input ends.** The half-cylinder of the end `q` at the heights `s ≥ 0` is a cylinder from
  the asymptotic loop `γ_q` to the loop of `u` along the end circle at height `0`
  (`TauCeti.Floer.pairOfPantsInputLoop`). Read through the logit coordinate it is a free
  homotopy of loops (`TauCeti.Floer.pairOfPantsInputHomotopy`, an instance of
  `TauCeti.asymptoticLoopHomotopy`). The two input circles at height `0` touch at `1/2`, and both
  end loops start there.
* **The core and the output end.** The core of `S`, swept out by the core chart
  (`TauCeti.Floer.pairOfPantsCoreChart`) from the collared concatenation of the two input circles
  to the output circle, followed by the output cylinder
  (`TauCeti.Floer.pairOfPantsOutputCylinder`) and by the output end at the heights `s ≤ 0`, is a
  cylinder from the collared concatenation (`Path.collaredTrans`) of the input loops of `u` at
  height `0` to the asymptotic loop `γ`. It too is a free homotopy of loops
  (`TauCeti.Floer.pairOfPantsOutputHomotopy`).

The base points of these free homotopies move along the seams of `u`: from the base point of
`γ_q` along the image of the ray of the end `q` to `u(1/2)`, and on through the core and the output
end to the base point of `γ` (`TauCeti.Floer.pairOfPantsSeam`). Moving the comparison of the
collared concatenation with the concatenation (`Path.collaredTransHom`) back along the input
homotopies and forward along the output homotopy gives the **seamed pair of pants of `u`**
(`TauCeti.Floer.pairOfPantsHom`), a homotopy class from `γ` to the concatenation of the input
loops conjugated along the seams. Gluing caps along it is lifting caps of the input loops along
the input ends of `u`, gluing them side by side at `u(1/2)`, and lifting the result along the
core and the output end of `u`
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`).

For a map whose ends converge to orbits `x₀`, `x₁`, `x_∞`, the gluing map
`TauCeti.Floer.OrbitCapClass.pantsGlue (pairOfPantsSeam …) (pairOfPantsSeam …) (pairOfPantsHom …)`
of orbit cap classes is equivariant in each input
(`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`), and
`TauCeti.Floer.productClass` of it is the class `A` of `u` relative to caps of its asymptotic
orbits. The laws of `TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue` then apply to `u`: recapping
an orbit shifts the class, the topological energy and the expected index of `u` do not depend on
the caps, and the classes add when a cylinder is glued into an end.

**Continuous families.** The class of `u` does not change along a continuous family of maps
`u μ`, `μ ∈ [0, 1]`, continuous jointly in `μ` and the point, whose loops along the three ends
converge to fixed loops locally uniformly in `μ`, as along a path in a moduli space of pairs of
pants with fixed asymptotic orbits, whose members are counted by their class: gluing cap classes
along the seamed pairs of pants of `u 0` and `u 1` gives the same cap class
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`), so the gluing maps
of orbit cap classes, and with them the classes `TauCeti.Floer.productClass` of `u 0` and `u 1`
relative to any caps, agree
(`TauCeti.Floer.OrbitCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`). The input and output
homotopies of the members form continuous families of free homotopies of loops
(`TauCeti.Floer.continuous_pairOfPantsInputHomotopy_family`,
`TauCeti.Floer.continuous_pairOfPantsOutputHomotopy_family`), whose loops at height `0` move with
`μ`. Lifting fixed caps of the input loops along the input ends gives caps represented by a
continuous family of paths of loops
(`TauCeti.Floer.RawCap.exists_continuous_transportAlong_fromPath_mk`), and so do gluing them side
by side at `u μ (1/2)`
(`TauCeti.Floer.RawCap.exists_continuous_pantsGlue_inv_collaredTransHom`), also when the input
loops and their caps move continuously with `μ`
(`TauCeti.Floer.RawCap.exists_continuous_pantsGlue_transportAlong`), and lifting the result
along the continuous family of core and output ends; together these steps give
`TauCeti.Floer.RawCap.exists_continuous_transportAlong_pantsGlue`. This holds whether or not the
loops at the ends and their caps move with `μ`, as for the receiving halves of the capping and
associativity families, whose input loop at the plumbed end is the moving neck loop, and for the
inserted halves of the associativity family, whose output loop is the neck loop. When the output
loop is a fixed loop `γ`, the glued caps are thus the classes of a continuous family of paths of
loops with fixed ends, and so do not change with `μ`
(`TauCeti.Floer.RawCap.transportAlong_pantsGlue_eq_of_continuous`).
This is the pair-of-pants counterpart of the constancy of the cap of a plane along a continuous
family of planes (`TauCeti.Floer.PSSPlane.rawCap_eq_of_continuous`).

The convergence hypotheses follow from uniform convergence of the end loops to continuous loops
(`TendstoUniformly.tendsto_comp`). The area of the glued cap classes, which relates the class of
`u` to its energy, is not treated here.

## Main definitions

* `TauCeti.Floer.pairOfPantsInputLoop`: the loop of `u` along an input circle at height `0`.
* `TauCeti.Floer.pairOfPantsInputHomotopy`: the input end of `u` as a free homotopy of loops.
* `TauCeti.Floer.pairOfPantsOutputHomotopy`: the core and the output end of `u` as a free
  homotopy of loops.
* `TauCeti.Floer.pairOfPantsSeam`: the seam of `u` from an input loop to the output loop.
* `TauCeti.Floer.pairOfPantsHom`: the seamed pair of pants of `u`.
* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`: the cap class of the output loop glued from
  cap classes of the input loops along `u`.

## Main results

* `TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`: gluing caps along the seamed pair
  of pants of `u` is lifting them along the input ends, gluing them at `u(1/2)` and lifting the
  result along the core and the output end.
* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_vadd_left`,
  `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_vadd_right`: the glued cap class is
  equivariant in each input.
* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_congrLoop`: gluing along `u` is compatible with
  the identification of the cap classes of equal input loops.
* `TauCeti.Floer.RawCap.exists_path_transportAlong_pantsGlue_eq`: gluing discs along maps of the
  pair of pants commutes with images.
* `TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_congr`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_pairOfPantsHom_congr`: gluing caps along the seamed
  pairs of pants of equal maps gives the same result, whatever the proofs of continuity and
  convergence.
* `TauCeti.Floer.continuous_pairOfPantsInputLoop_family`,
  `TauCeti.Floer.continuous_pairOfPantsInputHomotopy_family`,
  `TauCeti.Floer.continuous_pairOfPantsOutputHomotopy_family`: the input loops and the input and
  output homotopies of a continuous family of maps form continuous families.
* `TauCeti.Floer.RawCap.exists_continuous_pantsGlue_transportAlong`: lifting continuous families
  of caps of moving input loops along the input ends of a continuous family of maps and gluing
  them at `u μ (1/2)` gives a continuous family of paths of loops.
* `TauCeti.Floer.RawCap.exists_continuous_transportAlong_pantsGlue`: gluing continuous families of
  caps along a continuous family of maps gives a continuous family of caps of the output loops.
* `TauCeti.Floer.RawCap.transportAlong_pantsGlue_eq_of_continuous`: gluing continuous families of
  caps of moving input loops along a continuous family of maps gives a constant cap of the output.
* `TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`: gluing caps along the
  seamed pair of pants, and so the class of a pair of pants, is constant along a continuous family
  of maps with fixed asymptotic loops.
* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_congr`: the cap class glued along a map depends
  only on the values of the map on `S`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their asymptotic orbits.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory ContinuousMap AlgebraicTopology
  TauCeti.ThricePuncturedSphere
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

section Homotopy

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

/-- A family of maps continuous jointly on `Λ × S` gives a continuous map when composed with a
continuous family of points of `S`. -/
private theorem continuous_comp_of_continuousOn {Λ Z : Type*} [TopologicalSpace Λ]
    [TopologicalSpace Z] {v : Λ → ℝ × ℝ → X}
    (hv : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ v z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    {μ : Z → Λ} {g : Z → ℝ × ℝ} (hμ : Continuous μ) (hg : Continuous g)
    (hgS : ∀ z, g z ∈ thricePuncturedSphereReal) : Continuous fun z ↦ v (μ z) (g z) :=
  hv.comp_continuous (hμ.prodMk hg) fun z ↦ ⟨mem_univ _, hgS z⟩

/-- A map continuous on the pair of pants is a family of maps indexed by `Unit`, continuous jointly
in the member and the point. -/
private theorem continuousOn_unit_family (hu : ContinuousOn u thricePuncturedSphereReal) :
    ContinuousOn (fun z : Unit × ℝ × ℝ ↦ u z.2) (univ ×ˢ thricePuncturedSphereReal) :=
  hu.comp continuousOn_snd fun _ hz ↦ hz.2

/-! ### The input ends -/

/-- The loops of a continuous family of maps along the circle of an input end at height `0` form
a continuous family. -/
private theorem continuous_apply_endChart_mk_zero_family {Λ : Type*} [TopologicalSpace Λ]
    {v : Λ → ℝ × ℝ → X}
    (hv : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ v z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    {q : Puncture} (hq : q ≠ .inf) : Continuous fun z : Λ × ℝ ↦ v z.1 (endChart q (0, z.2)) :=
  continuous_comp_of_continuousOn hv continuous_fst
    ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    fun _ ↦ endChart_mem_thricePuncturedSphereReal (by simp [Puncture.endSign_eq_one hq])

/-- The **loop of an input end at height `0`**: for an input end `q` of the pair of pants and a
map `u` continuous on the pair of pants, the loop `t ↦ u(φ_q(0, t))` of `u` along the circle of
radius `1/2` about the puncture `q`, based at the image of `1/2`, where the two input circles
touch. -/
def pairOfPantsInputLoop (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) : Path (u (1 / 2, 0)) (u (1 / 2, 0)) where
  toFun t := u (endChart q (0, t))
  continuous_toFun :=
    (continuous_apply_endChart_of_nonneg hu hq le_rfl).comp continuous_subtypeVal
  source' := by simp [endChart_mk_zero_zero hq]
  target' := by simpa [endChart_mk_zero_zero hq] using congrArg u (endChart_add_one q 0 0)

@[simp]
theorem pairOfPantsInputLoop_apply (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) (t : I) : pairOfPantsInputLoop hu hq t = u (endChart q (0, t)) :=
  (rfl)

/-- The half-cylinder of an input end at the heights `s ≥ 0`, read backwards: its loop at `s` is
the loop of `u` along the end at height `max (-s) 0`. -/
private def inputEndMap (u : ℝ × ℝ → X) (q : Puncture) (z : ℝ × ℝ) : X :=
  u (endChart q (max (-z.1) 0, z.2))

/-- The half-cylinders of an input end of a continuous family of maps form a continuous family. -/
private theorem continuous_inputEndMap_family {Λ : Type*} [TopologicalSpace Λ]
    {v : Λ → ℝ × ℝ → X}
    (hv : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ v z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    {q : Puncture} (hq : q ≠ .inf) : Continuous fun z : Λ × ℝ × ℝ ↦ inputEndMap (v z.1) q z.2 :=
  continuous_comp_of_continuousOn hv continuous_fst
    ((contDiff_endChart q 0).continuous.comp (by fun_prop)) fun _ ↦
      endChart_mem_thricePuncturedSphereReal
        (by rw [Puncture.endSign_eq_one hq, one_mul]; exact le_max_right _ _)

private theorem continuous_inputEndMap (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) : Continuous (inputEndMap u q) :=
  (continuous_inputEndMap_family (v := fun _ ↦ u) (continuousOn_unit_family hu) hq).comp
    (Continuous.prodMk_right ())

omit [TopologicalSpace X] in
/-- The half-cylinder of an input end is a cylinder of loops. -/
private theorem inputEndMap_mk_zero (u : ℝ × ℝ → X) (q : Puncture) (s : ℝ) :
    inputEndMap u q (s, 0) = inputEndMap u q (s, 1) := by
  simpa [inputEndMap] using congrArg u (endChart_add_one q (max (-s) 0) 0).symm

/-- The loops of the half-cylinders of an input end of a family of maps `v z` converge, as
`s → +∞` and along a filter `l` of members, to the limit of their loops at height `0`, where the
half-cylinders are constant. -/
private theorem tendsto_inputEndMap_atTop_family {Z : Type*} {l : Filter Z}
    {v : Z → ℝ × ℝ → X} {q : Puncture} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Z × ℝ ↦ v z.1 (endChart q (0, z.2))) (l ×ˢ 𝓝 t) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ inputEndMap (v z.1) q z.2) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine (h.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  simp [inputEndMap, hz]

/-- The loops of the half-cylinder of an input end converge to the loop of `u` at height `0` as
`s → +∞`, where the half-cylinder is constant. -/
private theorem tendsto_inputEndMap_atTop (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) (t : I) :
    Tendsto (inputEndMap u q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (pairOfPantsInputLoop hu hq t)) :=
  (tendsto_inputEndMap_atTop_family (l := (⊤ : Filter Unit)) (v := fun _ ↦ u)
    (((continuous_apply_endChart_of_nonneg hu hq le_rfl).tendsto (t : ℝ)).comp tendsto_snd)).comp
      ((tendsto_top (f := fun _ : ℝ × ℝ ↦ ())).prodMk tendsto_id)

/-- The loops of the half-cylinders of an input end of a family of maps `v z` converge, as
`s → -∞` and along a filter `l` of members, to the limit of their loops along the end. -/
private theorem tendsto_inputEndMap_atBot_family {Z : Type*} {l : Filter Z}
    {v : Z → ℝ × ℝ → X} {q : Puncture} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (endChart q z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ inputEndMap (v z.1) q z.2) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a) := by
  refine (h.comp (tendsto_id.prodMap (tendsto_neg_atBot_atTop.prodMap tendsto_id))).congr' ?_
  filter_upwards [((eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  simp [inputEndMap, Prod.map, max_eq_left (neg_nonneg.2 hz)]

/-- The loops of the half-cylinder of an input end converge to the asymptotic loop as
`s → -∞`. -/
private theorem tendsto_inputEndMap_atBot {q : Puncture} {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    Tendsto (inputEndMap u q) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
  (tendsto_inputEndMap_atBot_family (l := (⊤ : Filter Unit)) (v := fun _ ↦ u)
    ((hγ t).comp tendsto_snd)).comp ((tendsto_top (f := fun _ : ℝ × ℝ ↦ ())).prodMk tendsto_id)

/-- **An input end as a free homotopy of loops.** For a map `u` continuous on the pair of pants
whose loops `t ↦ u(φ_q(s, t))` along the input end `q` converge to the loop `γ` as `s → +∞`,
jointly with the angular coordinate, the half-cylinder of `u` along the end at the heights
`s ≥ 0` traces a free homotopy of loops from `γ` to the loop of `u` along the end circle at height
`0` (`TauCeti.asymptoticLoopHomotopy`). -/
def pairOfPantsInputHomotopy (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    HomotopyWith γ.toContinuousMap (pairOfPantsInputLoop hu hq).toContinuousMap
      fun g ↦ g 0 = g 1 :=
  asymptoticLoopHomotopy (continuous_inputEndMap hu hq) (inputEndMap_mk_zero u q)
    (tendsto_inputEndMap_atBot hγ) (tendsto_inputEndMap_atTop hu hq)

/-- At a time `r ∈ (0, 1)`, the loop of the input homotopy is the loop of `u` along the input end
at the height `max (-log (r / (1 - r))) 0`. -/
theorem pairOfPantsInputHomotopy_apply_of_mem_Ioo (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) {r : I}
    (hr : (r : ℝ) ∈ Ioo 0 1) (t : I) :
    pairOfPantsInputHomotopy hu hq hγ (r, t) =
      u (endChart q (max (-Real.log (r / (1 - r))) 0, t)) :=
  asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t

/-! ### The core and the output end -/

/-- The collared concatenation of the loops of `u` along the input circles at height `0` runs
along the core chart at `s = 0`. -/
theorem apply_pairOfPantsCoreChart_mk_zero (hu : ContinuousOn u thricePuncturedSphereReal)
    (t : I) :
    u (pairOfPantsCoreChart (0, t)) =
      (pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop hu (q := .one) (by decide)) t := by
  rw [pairOfPantsCoreChart_mk_zero, apply_loopwiseTrans u]
  exact loopwiseTrans_eq_collaredTrans (pairOfPantsInputLoop_apply hu _)
    (pairOfPantsInputLoop_apply hu _) t

/-- The loops of a continuous family of maps along the core chart at `s = 0` form a continuous
family. -/
private theorem continuous_apply_pairOfPantsCoreChart_mk_zero_family {Λ : Type*}
    [TopologicalSpace Λ] {v : Λ → ℝ × ℝ → X}
    (hv : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ v z.1 z.2) (univ ×ˢ thricePuncturedSphereReal)) :
    Continuous fun z : Λ × ℝ ↦ v z.1 (pairOfPantsCoreChart (0, z.2)) :=
  continuous_comp_of_continuousOn hv continuous_fst
    ((contDiff_pairOfPantsCoreChart (n := 0)).continuous.comp (by fun_prop))
    fun _ ↦ pairOfPantsCoreChart_mem_thricePuncturedSphereReal _

/-- The loops of a family of maps `v z` along the output sweep converge, as `s → -∞` and along a
filter `l` of members, to the limit of their loops along the core chart at `s = 0`. -/
private theorem tendsto_apply_pairOfPantsOutputSweep_atBot_family {Z : Type*} {l : Filter Z}
    {v : Z → ℝ × ℝ → X} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Z × ℝ ↦ v z.1 (pairOfPantsCoreChart (0, z.2))) (l ×ˢ 𝓝 t) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (pairOfPantsOutputSweep z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t))
      (𝓝 a) := by
  refine (h.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [((eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  simp [pairOfPantsOutputSweep_mk_of_le_one (hz.trans zero_le_one),
    pairOfPantsCoreChart_mk_of_nonpos hz]

/-- The loops of `u` along the output sweep start, as `s → -∞`, at the collared concatenation of
the input loops of `u`. -/
theorem tendsto_pairOfPantsOutputSweep_atBot (hu : ContinuousOn u thricePuncturedSphereReal)
    (t : I) :
    Tendsto (u ∘ pairOfPantsOutputSweep) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop hu (q := .one) (by decide)) t)) := by
  have hc : Continuous fun t : ℝ ↦ u (pairOfPantsCoreChart (0, t)) :=
    (continuous_apply_pairOfPantsCoreChart_mk_zero_family (v := fun _ ↦ u)
      (continuousOn_unit_family hu)).comp (Continuous.prodMk_right ())
  rw [← apply_pairOfPantsCoreChart_mk_zero hu t]
  exact (tendsto_apply_pairOfPantsOutputSweep_atBot_family (l := (⊤ : Filter Unit))
    (v := fun _ ↦ u) ((hc.tendsto (t : ℝ)).comp tendsto_snd)).comp
      ((tendsto_top (f := fun _ : ℝ × ℝ ↦ ())).prodMk tendsto_id)

/-- The loops of a family of maps `v z` along the output sweep converge, as `s → +∞` and along a
filter `l` of members, to the limit of their loops along the output end. -/
private theorem tendsto_apply_pairOfPantsOutputSweep_atTop_family {Z : Type*} {l : Filter Z}
    {v : Z → ℝ × ℝ → X} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (endChart .inf z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (pairOfPantsOutputSweep z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t))
      (𝓝 a) := by
  have h₂ : Tendsto (fun s : ℝ ↦ 2 - s) atTop atBot :=
    (tendsto_atBot_add_const_left atTop 2 tendsto_neg_atTop_atBot).congr fun s ↦
      (sub_eq_add_neg 2 s).symm
  refine (h.comp (tendsto_id.prodMap (h₂.prodMap tendsto_id))).congr' ?_
  filter_upwards [((eventually_gt_atTop (2 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  simp [Prod.map, pairOfPantsOutputSweep_mk_of_two_lt hz]

/-- The loops of `u` along the output sweep converge, as `s → +∞`, to the asymptotic loop of the
output end. -/
theorem tendsto_pairOfPantsOutputSweep_atTop {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    Tendsto (u ∘ pairOfPantsOutputSweep) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
  (tendsto_apply_pairOfPantsOutputSweep_atTop_family (l := (⊤ : Filter Unit)) (v := fun _ ↦ u)
    ((hγ t).comp tendsto_snd)).comp ((tendsto_top (f := fun _ : ℝ × ℝ ↦ ())).prodMk tendsto_id)

omit [TopologicalSpace X] in
/-- The loops of `u` along the output sweep form a cylinder of loops. -/
private theorem apply_pairOfPantsOutputSweep_mk_zero (u : ℝ × ℝ → X) (s : ℝ) :
    (u ∘ pairOfPantsOutputSweep) (s, 0) = (u ∘ pairOfPantsOutputSweep) (s, 1) :=
  congrArg u (by simpa using (pairOfPantsOutputSweep_apply_add_one s 0).symm)

/-- **The core and the output end as a free homotopy of loops.** For a map `u` continuous on the
pair of pants whose loops `t ↦ u(φ_∞(s, t))` along the output end converge to the loop `γ` as
`s → -∞`, jointly with the angular coordinate, the core of `u`, swept out by the core chart and
the output cylinder, followed by the output end at the heights `s ≤ 0`, traces a free homotopy of
loops from the collared concatenation of the loops of `u` along the two input circles at height
`0` to `γ`. -/
def pairOfPantsOutputHomotopy (hu : ContinuousOn u thricePuncturedSphereReal) {y : X}
    {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    HomotopyWith ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
      (pairOfPantsInputLoop hu (q := .one) (by decide))).toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1 :=
  asymptoticLoopHomotopy (hu.comp_continuous continuous_pairOfPantsOutputSweep
      pairOfPantsOutputSweep_mem_thricePuncturedSphereReal)
    (apply_pairOfPantsOutputSweep_mk_zero u) (tendsto_pairOfPantsOutputSweep_atBot hu)
    (tendsto_pairOfPantsOutputSweep_atTop hγ)

/-- At a time `r ∈ (0, 1)`, the loop of the output homotopy is the loop of `u` at the height
`σ = log (r / (1 - r))` of the output sweep (`TauCeti.Floer.pairOfPantsOutputSweep`), the cylinder
swept out by the core chart for `σ ≤ 1`, by the output cylinder at the height `σ - 1` for
`1 < σ ≤ 2`, and by the output end at the height `2 - σ` for `σ > 2`. -/
theorem pairOfPantsOutputHomotopy_apply_of_mem_Ioo (hu : ContinuousOn u thricePuncturedSphereReal)
    {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) {r : I}
    (hr : (r : ℝ) ∈ Ioo 0 1) (t : I) :
    pairOfPantsOutputHomotopy hu hγ (r, t) =
      u (pairOfPantsOutputSweep (Real.log (r / (1 - r)), t)) :=
  asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t

/-! ### Images of maps of the pair of pants

If a map `u` of the pair of pants is pointwise the image under `v` of a map `u'`, so are its input
loops and the free homotopies of loops traced by its ends, provided their asymptotic loops are. -/

section Image

variable {Z : Type*} [TopologicalSpace Z] (v : Z → X) {u' : ℝ × ℝ → Z}

/-- The input loop at height `0` of a map of the pair of pants which is pointwise the image under
`v` of another is pointwise the image of the input loop of the other. -/
theorem pairOfPantsInputLoop_apply_of_apply (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf) (t : I) :
    pairOfPantsInputLoop hu hq t = v (pairOfPantsInputLoop hu' hq t) := by
  rw [pairOfPantsInputLoop_apply, pairOfPantsInputLoop_apply, h]

/-- The free homotopy of loops traced by an input end of a map of the pair of pants which is
pointwise the image under `v` of another, with asymptotic loops related in the same way, is
pointwise the image of the one traced by the input end of the other. -/
theorem pairOfPantsInputHomotopy_apply_of_apply (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf)
    {y : X} {y' : Z} {γ : Path y y} {γ' : Path y' y'}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hγ' : ∀ t : I, Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (hγγ' : ∀ t, γ t = v (γ' t)) (p : I × I) :
    pairOfPantsInputHomotopy hu hq hγ p = v (pairOfPantsInputHomotopy hu' hq hγ' p) :=
  -- The half-cylinder `inputEndMap u q` of the end is `u` composed with a map of the plane.
  asymptoticLoopHomotopy_apply_of_apply v _ _ _ _ _ _ _ _ (fun _ ↦ h _) hγγ'
    (pairOfPantsInputLoop_apply_of_apply v h hu hu' hq) p

/-- The free homotopy of loops traced by the core and output end of a map of the pair of pants
which is pointwise the image under `v` of another, with asymptotic loops related in the same way,
is pointwise the image of the one traced by the core and output end of the other. -/
theorem pairOfPantsOutputHomotopy_apply_of_apply (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {y : X} {y' : Z} {γ : Path y y}
    {γ' : Path y' y'} (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hγ' : ∀ t : I, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (hγγ' : ∀ t, γ t = v (γ' t)) (p : I × I) :
    pairOfPantsOutputHomotopy hu hγ p = v (pairOfPantsOutputHomotopy hu' hγ' p) :=
  asymptoticLoopHomotopy_apply_of_apply v _ _ _ _ _ _ _ _ (fun _ ↦ h _)
    (fun t ↦ by
      rw [Path.collaredTrans_def, Path.collaredTrans_def, Path.coe_reparam, Path.coe_reparam]
      exact Path.trans_apply_of_apply v (pairOfPantsInputLoop_apply_of_apply v h hu hu' _)
        (pairOfPantsInputLoop_apply_of_apply v h hu hu' _) _) hγγ' p

end Image

/-! ### The seamed pair of pants -/

/-- **The seam of a map of the pair of pants** from the asymptotic loop `γ_q` of the input end
`q` to the asymptotic loop `γ` of the output end: the path traced by the base points of the input
homotopy of `q` and then of the output homotopy, from the base point of `γ_q` along the image of
the ray of the end to `u(1/2)`, and on through the core and the output end to the base point of
`γ`. It is exposed because the type of `TauCeti.Floer.pairOfPantsHom` is stated through it. -/
@[expose]
def pairOfPantsSeam (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) {y' y : X} {γ' : Path y' y'} {γ : Path y y}
    (hγ' : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) : Path y' y :=
  (pairOfPantsInputHomotopy hu hq hγ').basepointPath.trans
    (pairOfPantsOutputHomotopy hu hγ).basepointPath

theorem pairOfPantsSeam_def (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) {y' y : X} {γ' : Path y' y'} {γ : Path y y}
    (hγ' : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    pairOfPantsSeam hu hq hγ' hγ = (pairOfPantsInputHomotopy hu hq hγ').basepointPath.trans
      (pairOfPantsOutputHomotopy hu hγ).basepointPath :=
  (rfl)

variable {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **The seamed pair of pants of a map** `u` of the pair of pants whose loops along the input ends
`0` and `1` converge to `γ₀` and `γ₁` and whose loops along the output end converge to `γ`: the
homotopy class, in the fundamental groupoid of the loop space at the base point of `γ`, from `γ`
to the concatenation of `γ₀` and `γ₁` conjugated along the seams of `u`
(`TauCeti.Floer.pairOfPantsSeam`). It is the comparison of the collared concatenation of the input
loops of `u` at height `0` with their concatenation (`Path.collaredTransHom`), followed by the
input homotopies of `u` run backwards on the two factors, and moved along the output homotopy of
`u` out of its output (`ContinuousMap.HomotopyWith.pantsTransHom`). This is the form of a pair of
pants taken by `TauCeti.Floer.SphericalCapClass.pantsGlue` and
`TauCeti.Floer.OrbitCapClass.pantsGlue`. -/
def pairOfPantsHom (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨((pairOfPantsSeam hu (by decide) hγ₀ hγ).conjLoop γ₀).trans
        ((pairOfPantsSeam hu (by decide) hγ₁ hγ).conjLoop γ₁)⟩ :=
  (pairOfPantsOutputHomotopy hu hγ).pantsTransHom
    (pairOfPantsInputHomotopy hu (by decide) hγ₀).basepointPath
    (pairOfPantsInputHomotopy hu (by decide) hγ₁).basepointPath
    (Groupoid.inv (Path.collaredTransHom _ _) ≫
      HSpace.pathHmul (Groupoid.inv (pairOfPantsInputHomotopy hu (by decide) hγ₀).conjLoopHom)
        (Groupoid.inv (pairOfPantsInputHomotopy hu (by decide) hγ₁).conjLoopHom))

theorem pairOfPantsHom_def (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    pairOfPantsHom hu hγ₀ hγ₁ hγ = (pairOfPantsOutputHomotopy hu hγ).pantsTransHom
      (pairOfPantsInputHomotopy hu (by decide) hγ₀).basepointPath
      (pairOfPantsInputHomotopy hu (by decide) hγ₁).basepointPath
      (Groupoid.inv (Path.collaredTransHom _ _) ≫
        HSpace.pathHmul (Groupoid.inv (pairOfPantsInputHomotopy hu (by decide) hγ₀).conjLoopHom)
          (Groupoid.inv (pairOfPantsInputHomotopy hu (by decide) hγ₁).conjLoopHom)) :=
  (rfl)

end Homotopy

/-! ### Gluing discs commutes with images -/

/-- **Discs glued along images of maps.** Let `u = v ∘ u'` be a map of the pair of pants with
asymptotic loops the images under `v` of those of `u'`, and let the discs `d₀`, `d₁` be the images
of discs `D₀`, `D₁` bounding the input loops of `u'`. Then the cap glued from `d₀` and `d₁` along
`u` is the class of the image `d` of a disc `D` bounding the output loop of `u'`. -/
theorem RawCap.exists_path_transportAlong_pantsGlue_eq {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (v : C(Z, X)) {u : ℝ × ℝ → X} {u' : ℝ × ℝ → Z} (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {y₀ y₁ y : X} {z₀ z₁ z : Z}
    {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y} {Γ₀ : Path z₀ z₀} {Γ₁ : Path z₁ z₁}
    {Γ : Path z z}
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hΓ₀ : ∀ t : I, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ₀ t)))
    (hΓ₁ : ∀ t : I, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ₁ t)))
    (hΓ : ∀ t : I, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (Γ t)))
    (hγΓ : ∀ t, γ t = v (Γ t)) {d₀ : Path γ₀ (Path.refl y₀)} {d₁ : Path γ₁ (Path.refl y₁)}
    {D₀ : Path Γ₀ (Path.refl z₀)} {D₁ : Path Γ₁ (Path.refl z₁)}
    (hd₀ : ∀ r t, d₀ r t = v (D₀ r t)) (hd₁ : ∀ r t, d₁ r t = v (D₁ r t)) :
    ∃ (d : Path γ (Path.refl y)) (D : Path Γ (Path.refl z)), (∀ r t, d r t = v (D r t)) ∧
      transportAlong (pairOfPantsOutputHomotopy hu hγ)
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₀)
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₀)))
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₁)
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d) := by
  have hγΓ₀ (t : I) : γ₀ t = v (Γ₀ t) := by simpa using hd₀ 0 t
  have hγΓ₁ (t : I) : γ₁ t = v (Γ₁ t) := by simpa using hd₁ 0 t
  refine ⟨transportPath (pairOfPantsOutputHomotopy hu hγ) (collaredPantsGluePath
      (transportPath (pairOfPantsInputHomotopy hu (by decide) hγ₀) d₀)
      (transportPath (pairOfPantsInputHomotopy hu (by decide) hγ₁) d₁)),
    transportPath (pairOfPantsOutputHomotopy hu' hΓ) (collaredPantsGluePath
      (transportPath (pairOfPantsInputHomotopy hu' (by decide) hΓ₀) D₀)
      (transportPath (pairOfPantsInputHomotopy hu' (by decide) hΓ₁) D₁)), fun r t ↦ ?_, ?_⟩
  · exact transportPath_apply_of_apply v
      (pairOfPantsOutputHomotopy_apply_of_apply v h hu hu' hγ hΓ hγΓ)
      (collaredPantsGluePath_apply_of_apply v
        (transportPath_apply_of_apply v
          (pairOfPantsInputHomotopy_apply_of_apply v h hu hu' _ hγ₀ hΓ₀ hγΓ₀) hd₀)
        (transportPath_apply_of_apply v
          (pairOfPantsInputHomotopy_apply_of_apply v h hu hu' _ hγ₁ hΓ₁ hγΓ₁) hd₁)) r t
  · rw [transportAlong_fromPath_mk_eq_transportPath, transportAlong_fromPath_mk_eq_transportPath,
      pantsGlue_inv_collaredTransHom_fromPath_mk, transportAlong_fromPath_mk_eq_transportPath]

/-! ### Continuous families of maps of the pair of pants -/

section Family

variable {X : Type*} [TopologicalSpace X] {Λ : Type*} [TopologicalSpace Λ] {u : Λ → ℝ × ℝ → X}

/-- **The input loops of a continuous family of maps** of the pair of pants at height `0` form a
continuous family of loops. -/
theorem continuous_pairOfPantsInputLoop_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf) :
    Continuous ↿fun μ ↦ pairOfPantsInputLoop (hu μ) hq :=
  (continuous_apply_endChart_mk_zero_family hU hq).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- **The input ends of a continuous family of maps** of the pair of pants, whose loops along the
input end `q` converge to loops `γ μ`, a continuous family, locally uniformly in the member, trace
a continuous family of free homotopies of loops. The asymptotic loops may move with the member, as
for the receiving halves of a family of capped or plumbed maps, whose input loop at the plumbed end
is the moving neck loop. -/
theorem continuous_pairOfPantsInputHomotopy_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf)
    {y : Λ → X} {γ : ∀ μ, Path (y μ) (y μ)} (hγc : Continuous fun w : Λ × I ↦ γ w.1 w.2)
    (hγ : ∀ μ (t : I), Tendsto (u μ ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ μ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart q z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ μ t))) :
    Continuous fun w : Λ × I × I ↦ pairOfPantsInputHomotopy (hu w.1) hq (hγ w.1) w.2 := by
  have hloop₀ := continuous_apply_endChart_mk_zero_family hU hq
  refine continuous_asymptoticLoopHomotopy_family (w := fun μ ↦ inputEndMap (u μ) q)
    (γ₀ := γ) (γ₁ := fun μ ↦ pairOfPantsInputLoop (hu μ) hq)
    (fun μ ↦ continuous_inputEndMap (hu μ) hq) (fun μ ↦ inputEndMap_mk_zero (u μ) q)
    (fun μ ↦ tendsto_inputEndMap_atBot (hγ μ)) (fun μ ↦ tendsto_inputEndMap_atTop (hu μ) hq)
    (continuous_inputEndMap_family hU hq) hγc
    (hloop₀.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    (fun μ t ↦ tendsto_inputEndMap_atBot_family (Hγ μ t))
    (fun μ t ↦ tendsto_inputEndMap_atTop_family
      ((hloop₀.tendsto (μ, (t : ℝ))).mono_left nhds_prod_eq.ge))

/-- **The core and output end of a continuous family of maps** of the pair of pants, whose loops
along the output end converge to loops `γ μ`, a continuous family, locally uniformly in the member,
trace a continuous family of free homotopies of loops. The output loops may move with the member,
as for the receiving halves of a family of maps of the pair of pants capped by a plane at its
output and the inserted halves of a family of plumbed maps, whose output loop is the moving neck
loop. -/
theorem continuous_pairOfPantsOutputHomotopy_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal) {y : Λ → X}
    {γ : ∀ μ, Path (y μ) (y μ)} (hγc : Continuous fun w : Λ × I ↦ γ w.1 w.2)
    (hγ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ μ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ μ t))) :
    Continuous fun w : Λ × I × I ↦ pairOfPantsOutputHomotopy (hu w.1) (hγ w.1) w.2 := by
  have hcore := continuous_apply_pairOfPantsCoreChart_mk_zero_family hU
  refine continuous_asymptoticLoopHomotopy_family (w := fun μ ↦ u μ ∘ pairOfPantsOutputSweep)
    (γ₀ := fun μ ↦ (pairOfPantsInputLoop (hu μ) (q := .zero) (by decide)).collaredTrans
      (pairOfPantsInputLoop (hu μ) (q := .one) (by decide))) (γ₁ := γ)
    (fun μ ↦ (hu μ).comp_continuous continuous_pairOfPantsOutputSweep
      pairOfPantsOutputSweep_mem_thricePuncturedSphereReal)
    (fun μ ↦ apply_pairOfPantsOutputSweep_mk_zero (u μ))
    (fun μ ↦ tendsto_pairOfPantsOutputSweep_atBot (hu μ))
    (fun μ ↦ tendsto_pairOfPantsOutputSweep_atTop (hγ μ))
    (continuous_comp_of_continuousOn hU continuous_fst
      (continuous_pairOfPantsOutputSweep.comp continuous_snd)
      fun z ↦ pairOfPantsOutputSweep_mem_thricePuncturedSphereReal z.2)
    ((hcore.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
      fun z ↦ apply_pairOfPantsCoreChart_mk_zero (hu z.1) z.2)
    hγc (fun μ t ↦ ?_) (fun μ t ↦ tendsto_apply_pairOfPantsOutputSweep_atTop_family (Hγ μ t))
  -- As `s → -∞`, the output sweep runs along the core chart at `s = 0`.
  rw [← apply_pairOfPantsCoreChart_mk_zero (hu μ) t]
  exact tendsto_apply_pairOfPantsOutputSweep_atBot_family
    ((hcore.tendsto (μ, (t : ℝ))).mono_left nhds_prod_eq.ge)

/-- **Gluing continuous families of input caps along a continuous family of maps of the pair of
pants.** Let `u μ`, for `μ` in a topological space `Λ`, be maps of the pair of pants, continuous
jointly in `μ` and the point, whose loops along the input ends converge to loops `γ₀ μ` and `γ₁ μ`,
continuous families, locally uniformly in `μ`. Let `d₀ μ` and `d₁ μ` be raw caps of `γ₀ μ` and
`γ₁ μ` represented by paths of loops continuous jointly in `μ` and their two variables. Then lifting
them along the input ends of `u μ` and gluing them side by side at `u μ (1/2)` gives the classes of
paths of loops from the collared concatenation of the input loops of `u μ` at height `0` which,
read as loops in `X`, depend continuously on `μ` and on their two variables. -/
theorem RawCap.exists_continuous_pantsGlue_transportAlong
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal)
    {y₀ y₁ : Λ → X} {γ₀ : ∀ μ, Path (y₀ μ) (y₀ μ)} {γ₁ : ∀ μ, Path (y₁ μ) (y₁ μ)}
    (hγ₀c : Continuous fun w : Λ × I ↦ γ₀ w.1 w.2) (hγ₁c : Continuous fun w : Λ × I ↦ γ₁ w.1 w.2)
    (hγ₀ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ μ t)))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ μ t)))
    (hγ₁ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ μ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ μ t)))
    (d₀ : ∀ μ, Path (γ₀ μ) (Path.refl (y₀ μ)))
    (hd₀ : Continuous fun q : Λ × I × I ↦ d₀ q.1 q.2.1 q.2.2)
    (d₁ : ∀ μ, Path (γ₁ μ) (Path.refl (y₁ μ)))
    (hd₁ : Continuous fun q : Λ × I × I ↦ d₁ q.1 q.2.1 q.2.2) :
    ∃ f : ∀ μ, Path ((pairOfPantsInputLoop (hu μ) (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop (hu μ) (q := .one) (by decide))) (Path.refl (u μ (1 / 2, 0))),
      (Continuous fun q : Λ × I × I ↦ f q.1 q.2.1 q.2.2) ∧
      ∀ μ, pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy (hu μ) (q := .zero) (by decide) (hγ₀ μ))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₀ μ))))
          (transportAlong (pairOfPantsInputHomotopy (hu μ) (q := .one) (by decide) (hγ₁ μ))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₁ μ)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (f μ)) := by
  have h₀ : Puncture.zero ≠ .inf := by decide
  have h₁ : Puncture.one ≠ .inf := by decide
  -- The caps lifted along the input ends are the classes of continuous families of paths of loops.
  obtain ⟨e₀, he₀, hE₀⟩ := exists_continuous_transportAlong_fromPath_mk d₀ hd₀
    (fun μ ↦ pairOfPantsInputHomotopy (hu μ) h₀ (hγ₀ μ))
    (continuous_pairOfPantsInputHomotopy_family hU hu h₀ hγ₀c hγ₀ Hγ₀)
  obtain ⟨e₁, he₁, hE₁⟩ := exists_continuous_transportAlong_fromPath_mk d₁ hd₁
    (fun μ ↦ pairOfPantsInputHomotopy (hu μ) h₁ (hγ₁ μ))
    (continuous_pairOfPantsInputHomotopy_family hU hu h₁ hγ₁c hγ₁ Hγ₁)
  -- The cap glued at height `0` is the class of a continuous family of paths of loops.
  obtain ⟨f, hf, hF⟩ := exists_continuous_pantsGlue_inv_collaredTransHom
    (ℓ₀ := fun μ ↦ pairOfPantsInputLoop (hu μ) h₀) (ℓ₁ := fun μ ↦ pairOfPantsInputLoop (hu μ) h₁)
    (continuous_pairOfPantsInputLoop_family hU hu h₀)
    (continuous_pairOfPantsInputLoop_family hU hu h₁) e₀ he₀ e₁ he₁
  exact ⟨f, hf, fun μ ↦ (congrArg₂ (pantsGlue _) (hE₀ μ) (hE₁ μ)).trans (hF μ)⟩

/-- **Gluing continuous families of caps along a continuous family of maps of the pair of pants,
as paths of loops.** Let `u μ`, for `μ` in a topological space `Λ`, be maps of the pair of pants,
continuous jointly in `μ` and the point, whose loops along the input ends and the output end
converge to loops `γ₀ μ`, `γ₁ μ` and `γ μ`, continuous families which may move with `μ`, locally
uniformly in `μ`. Let `d₀ μ` and `d₁ μ` be raw caps of `γ₀ μ` and `γ₁ μ` represented by paths of
loops continuous jointly in `μ` and their two variables. Then lifting them along the input ends of
`u μ`, gluing them side by side at `u μ (1/2)` and lifting the result along the core and output end
of `u μ` gives the classes of paths of loops from `γ μ` to the constant loops which, read as loops
in `X`, depend continuously on `μ` and on their two variables. -/
theorem RawCap.exists_continuous_transportAlong_pantsGlue
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal)
    {y₀ y₁ y : Λ → X} {γ₀ : ∀ μ, Path (y₀ μ) (y₀ μ)} {γ₁ : ∀ μ, Path (y₁ μ) (y₁ μ)}
    {γ : ∀ μ, Path (y μ) (y μ)} (hγ₀c : Continuous fun w : Λ × I ↦ γ₀ w.1 w.2)
    (hγ₁c : Continuous fun w : Λ × I ↦ γ₁ w.1 w.2) (hγc : Continuous fun w : Λ × I ↦ γ w.1 w.2)
    (hγ₀ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ μ t)))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ μ t)))
    (hγ₁ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ μ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ μ t)))
    (hγ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ μ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart .inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ μ t)))
    (d₀ : ∀ μ, Path (γ₀ μ) (Path.refl (y₀ μ)))
    (hd₀ : Continuous fun q : Λ × I × I ↦ d₀ q.1 q.2.1 q.2.2)
    (d₁ : ∀ μ, Path (γ₁ μ) (Path.refl (y₁ μ)))
    (hd₁ : Continuous fun q : Λ × I × I ↦ d₁ q.1 q.2.1 q.2.2) :
    ∃ e : ∀ μ, Path (γ μ) (Path.refl (y μ)),
      Continuous (↿fun v : Λ × I ↦ e v.1 v.2) ∧
      ∀ μ, transportAlong (pairOfPantsOutputHomotopy (hu μ) (hγ μ))
          (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
            (transportAlong (pairOfPantsInputHomotopy (hu μ) (q := .zero) (by decide) (hγ₀ μ))
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₀ μ))))
            (transportAlong (pairOfPantsInputHomotopy (hu μ) (q := .one) (by decide) (hγ₁ μ))
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₁ μ))))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ)) := by
  -- The caps lifted along the input ends and glued at height `0` are the classes of a continuous
  -- family of paths of loops.
  obtain ⟨f, hfc, hf⟩ := exists_continuous_pantsGlue_transportAlong hU hu hγ₀c hγ₁c hγ₀ Hγ₀ hγ₁
    Hγ₁ d₀ hd₀ d₁ hd₁
  -- And so is its lift along the continuous family of core and output ends.
  obtain ⟨e, he, hE⟩ := exists_continuous_transportAlong_fromPath_mk f hfc
    (fun μ ↦ pairOfPantsOutputHomotopy (hu μ) (hγ μ))
    (continuous_pairOfPantsOutputHomotopy_family hU hu hγc hγ Hγ)
  refine ⟨e, he, fun μ ↦ ?_⟩
  rw [hf, hE]

/-- **Gluing continuous families of caps along a continuous family of maps of the pair of
pants.** Let `u μ`, for `μ ∈ [0, 1]`, be maps of the pair of pants, continuous jointly in `μ` and
the point, whose loops along the input ends converge to loops `γ₀ μ` and `γ₁ μ`, continuous families
which may move with `μ`, and whose loops along the output end converge to a fixed loop `γ`, all
locally uniformly in `μ`. Let `d₀ μ` and `d₁ μ` be raw caps of `γ₀ μ` and `γ₁ μ` represented by
paths of loops continuous jointly in `μ` and their two variables. Then lifting them along the input
ends of `u μ`, gluing them side by side at `u μ (1/2)` and lifting the result along the core and
output end of `u μ` gives the same raw cap of `γ` for `μ = 0` and `μ = 1`. This is the common step
of the constancy of the classes of pairs of pants and of pairs of pants capped by planes along
continuous families of maps. -/
theorem RawCap.transportAlong_pantsGlue_eq_of_continuous {u : I → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal)
    {y₀ y₁ : I → X} {γ₀ : ∀ μ, Path (y₀ μ) (y₀ μ)} {γ₁ : ∀ μ, Path (y₁ μ) (y₁ μ)} {y : X}
    {γ : Path y y} (hγ₀c : Continuous fun w : I × I ↦ γ₀ w.1 w.2)
    (hγ₁c : Continuous fun w : I × I ↦ γ₁ w.1 w.2)
    (hγ₀ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ μ t)))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ μ t)))
    (hγ₁ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ μ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ μ t)))
    (hγ : ∀ μ (t : I), Tendsto (u μ ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (d₀ : ∀ μ, Path (γ₀ μ) (Path.refl (y₀ μ)))
    (hd₀ : Continuous fun q : I × I × I ↦ d₀ q.1 q.2.1 q.2.2)
    (d₁ : ∀ μ, Path (γ₁ μ) (Path.refl (y₁ μ)))
    (hd₁ : Continuous fun q : I × I × I ↦ d₁ q.1 q.2.1 q.2.2) :
    transportAlong (pairOfPantsOutputHomotopy (hu 0) (hγ 0))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy (hu 0) (q := .zero) (by decide) (hγ₀ 0))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₀ 0))))
          (transportAlong (pairOfPantsInputHomotopy (hu 0) (q := .one) (by decide) (hγ₁ 0))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₁ 0))))) =
      transportAlong (pairOfPantsOutputHomotopy (hu 1) (hγ 1))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy (hu 1) (q := .zero) (by decide) (hγ₀ 1))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₀ 1))))
          (transportAlong (pairOfPantsInputHomotopy (hu 1) (q := .one) (by decide) (hγ₁ 1))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d₁ 1))))) := by
  -- The glued caps are the classes of a continuous family of paths of loops with fixed ends.
  obtain ⟨e, he, hE⟩ := exists_continuous_transportAlong_pantsGlue hU hu hγ₀c hγ₁c
    (γ := fun _ ↦ γ) (γ.continuous.comp continuous_snd) hγ₀ Hγ₀ hγ₁ Hγ₁ hγ Hγ d₀ hd₀ d₁ hd₁
  rw [hE 0, hE 1]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 (Path.homotopic_of_continuous_square _
    (Path.continuous_uncurry_iff.1 he) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Path.source _)
    (fun _ ↦ Path.target _)))

end Family

/-! ### Gluing caps along the seamed pair of pants -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {u : ℝ × ℝ → X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Gluing caps along the seamed pair of pants of a map** `u` of the pair of pants is lifting
cap classes `q₀` of `γ₀` and `q₁` of `γ₁` along the input ends of `u` to cap classes of the input
loops of `u` at height `0`, gluing them side by side at `u(1/2)` into a cap class of the collared
concatenation of these loops, and lifting the result along the core and the output end of `u` to
a cap class of `γ`. -/
theorem pantsGlue_pairOfPantsHom (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁) =
      transportAlong (pairOfPantsOutputHomotopy hu hγ)
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₀) q₀)
          (transportAlong (pairOfPantsInputHomotopy hu (by decide) hγ₁) q₁)) := by
  rw [transportAlong_def (pairOfPantsInputHomotopy hu _ hγ₀),
    transportAlong_def (pairOfPantsInputHomotopy hu _ hγ₁), pantsGlue_glue_glue,
    transportAlong_pantsGlue_transport, pairOfPantsHom_def]
  simp only [Groupoid.inv_eq_inv]
  -- The seams occur in the types of the cap classes, so `pairOfPantsSeam_def` cannot be used to
  -- rewrite them; unfolding them leaves syntactically equal sides.
  unfold pairOfPantsSeam
  rfl

section Glue

/-- The **cap class glued along a map of the pair of pants**: for a map `u` of the pair of pants,
continuous on it, whose loops along the input ends `0`, `1` converge to `γ₀`, `γ₁` and along the
output end to `γ`, the cap class of `γ` glued from cap classes `κ₀` and `κ₁` of the input loops
along the seamed pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`), after transporting them
along its seams. It depends only on `u`. -/
def pairOfPantsGlue (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) : SphericalCapClass ω c γ :=
  pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) κ₀)
    (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) κ₁)

variable (hu : ContinuousOn u thricePuncturedSphereReal)
  (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

theorem pairOfPantsGlue_def (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ = pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
      (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) κ₀)
      (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) κ₁) :=
  (rfl)

omit hu hγ₀ hγ₁ hγ in
/-- Gluing cap classes along a map does not see the identification of the cap classes of equal
loops. -/
theorem pairOfPantsGlue_congrLoop {y₀' y₁' : X} (hy₀ : y₀ = y₀') (hy₁ : y₁ = y₁')
    {γ₀' : Path y₀' y₀'} {γ₁' : Path y₁' y₁'} (h₀ : ∀ t, γ₀ t = γ₀' t) (h₁ : ∀ t, γ₁ t = γ₁' t)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hγ₀' : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀' t)))
    (hγ₁' : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁' t)))
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀' hγ₁' hγ (congrLoop hy₀ h₀ κ₀) (congrLoop hy₁ h₁ κ₁) =
      pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ := by
  subst hy₀ hy₁
  obtain rfl : γ₀ = γ₀' := Path.ext (funext h₀)
  obtain rfl : γ₁ = γ₁' := Path.ext (funext h₁)
  rw [congrLoop_refl, congrLoop_refl]

variable [PathConnectedSpace X]

/-- Recapping the first input by a class `B` of the spherical period group recaps the glued cap
class by `B`. -/
@[simp]
theorem pairOfPantsGlue_vadd_left (B : SphericalPeriodGroup ω c) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ (B +ᵥ κ₀) κ₁ = B +ᵥ pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ := by
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def, transport_vadd, pantsGlue_vadd_left]

/-- Recapping the second input by a class `B` of the spherical period group recaps the glued cap
class by `B`. -/
@[simp]
theorem pairOfPantsGlue_vadd_right (B : SphericalPeriodGroup ω c) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ (B +ᵥ κ₁) = B +ᵥ pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ := by
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def, transport_vadd, pantsGlue_vadd_right]

end Glue

/-- Gluing cap classes along the seamed pairs of pants of two equal maps gives the same cap class,
whatever the proofs of their continuity and convergence. -/
theorem pantsGlue_pairOfPantsHom_congr {v : ℝ × ℝ → X} (h : u = v)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hv : ContinuousOn v thricePuncturedSphereReal)
    (hvγ₀ : ∀ t : I, Tendsto (v ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hvγ₁ : ∀ t : I, Tendsto (v ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hvγ : ∀ t : I, Tendsto (v ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁) =
      pantsGlue (pairOfPantsHom hv hvγ₀ hvγ₁ hvγ)
        (transport (pairOfPantsSeam hv (by decide) hvγ₀ hvγ) q₀)
        (transport (pairOfPantsSeam hv (by decide) hvγ₁ hvγ) q₁) := by
  subst h
  rfl

/-- **The glued cap class is constant along a continuous family of maps** of the pair of pants with
fixed asymptotic loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the pair of pants, continuous
jointly in `μ` and the point, whose loops along the input ends `0` and `1` converge to `γ₀` and
`γ₁` and whose loops along the output end converge to `γ`, jointly with the angular coordinate and
locally uniformly in `μ`. Then gluing cap classes of `γ₀` and `γ₁` along the seamed pairs of pants
of `u 0` and of `u 1` gives the same cap class of `γ`. The continuity and convergence of `u 0` and
`u 1`, which follow from the joint hypotheses, are arguments because the statement involves them. -/
theorem pantsGlue_pairOfPantsHom_eq_of_continuous {u : I → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) thricePuncturedSphereReal)
    (h₀γ₀ : ∀ t : I, Tendsto (u 0 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) thricePuncturedSphereReal)
    (h₁γ₀ : ∀ t : I, Tendsto (u 1 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    pantsGlue (pairOfPantsHom hu₀ h₀γ₀ h₀γ₁ h₀γ)
        (transport (pairOfPantsSeam hu₀ (by decide) h₀γ₀ h₀γ) q₀)
        (transport (pairOfPantsSeam hu₀ (by decide) h₀γ₁ h₀γ) q₁) =
      pantsGlue (pairOfPantsHom hu₁ h₁γ₀ h₁γ₁ h₁γ)
        (transport (pairOfPantsSeam hu₁ (by decide) h₁γ₀ h₁γ) q₀)
        (transport (pairOfPantsSeam hu₁ (by decide) h₁γ₁ h₁γ) q₁) := by
  -- Every member is continuous and converges along the ends.
  have hu (μ : I) : ContinuousOn (u μ) thricePuncturedSphereReal :=
    hU.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hγ₀ (μ : I) (t : I) :
      Tendsto (u μ ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)) :=
    (Hγ₀ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₁ (μ : I) (t : I) :
      Tendsto (u μ ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [pantsGlue_pairOfPantsHom, pantsGlue_pairOfPantsHom]
  induction q₀ using induction_on with | h D₀ =>
  induction q₁ using induction_on with | h D₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₀ using Path.Homotopic.Quotient.ind with | mk d₀ =>
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  exact RawCap.transportAlong_pantsGlue_eq_of_continuous hU hu (γ₀ := fun _ ↦ γ₀)
    (γ₁ := fun _ ↦ γ₁) (γ₀.continuous.comp continuous_snd) (γ₁.continuous.comp continuous_snd)
    hγ₀ Hγ₀ hγ₁ Hγ₁ hγ Hγ (fun _ ↦ d₀)
    ((Path.continuous_uncurry_iff.2 d₀.continuous).comp continuous_snd) (fun _ ↦ d₁)
    ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd)

/-- **The cap class glued along a map of the pair of pants depends only on the values of the map on
`S`.** If `u` and `u'` agree on `S`, then gluing cap classes of `γ₀` and `γ₁` along `u` and along
`u'` gives the same cap class of `γ`. The continuity and convergence of `u'`, which follow from
those of `u`, are arguments because the statement involves them. -/
theorem pairOfPantsGlue_congr {u' : ℝ × ℝ → X}
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (h'γ₀ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h'γ₁ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h'γ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (h : EqOn u u' thricePuncturedSphereReal) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ = pairOfPantsGlue hu' h'γ₀ h'γ₁ h'γ κ₀ κ₁ := by
  -- The family which is `u` at the parameter `0` and `u'` at all others is constant on `S`, so it
  -- is continuous there, and the glued cap class is constant along it.
  obtain ⟨U, hU, rfl, rfl⟩ : ∃ U : unitInterval → ℝ × ℝ → X,
      (∀ μ, EqOn u (U μ) thricePuncturedSphereReal) ∧ U 0 = u ∧ U 1 = u' := by
    classical
    refine ⟨fun μ ↦ if μ = 0 then u else u', fun μ ↦ ?_, ite_eq_left rfl, ite_eq_right one_ne_zero⟩
    by_cases hμ : μ = 0
    · simpa [hμ] using eqOn_refl u _
    · simpa [hμ] using h
  have hin {q : Puncture} (hq : q ≠ .inf) {z : X} {t : ℝ}
      (hz : Tendsto (U 0 ∘ endChart q) (atTop ×ˢ 𝓝 t) (𝓝 z)) (μ : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart q z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t))
        (𝓝 z) := by
    refine (hz.comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with w hw
    exact hU w.1 (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hw _)
  have hout (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)) := by
    refine ((hγ t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with w hw
    exact hU w.1 (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hw _)
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def]
  exact pantsGlue_pairOfPantsHom_eq_of_continuous
    ((hu.comp continuousOn_snd mapsTo_snd_prod).congr fun z hz ↦ (hU z.1 hz.2).symm)
    (fun μ t ↦ hin (by decide) (hγ₀ t) μ) (fun μ t ↦ hin (by decide) (hγ₁ t) μ) hout hu hγ₀ hγ₁ hγ
    hu' h'γ₀ h'γ₁ h'γ κ₀ κ₁

end SphericalCapClass

/-! ### The class of a pair of pants along a continuous family -/

namespace OrbitCapClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓘 : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {V₀ V₁ V : ℝ → (x : M) → TangentSpace 𝓘 x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x₀ : contractiblePeriodicSolutions V₀ 1} {x₁ : contractiblePeriodicSolutions V₁ 1}
  {x : contractiblePeriodicSolutions V 1}

/-- **The class of a pair of pants is constant along a continuous family of maps** with fixed
asymptotic orbits. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the pair of pants into a manifold,
continuous jointly in `μ` and the point, whose loops along the input ends `0` and `1` converge to
the orbits `x₀` and `x₁` and whose loops along the output end converge to the orbit `x`, jointly
with the angular coordinate and locally uniformly in `μ`, as along a path in a moduli space of
pairs of pants. Then the gluing maps of orbit cap classes along the seamed pairs of pants of `u 0`
and of `u 1` agree, so `u 0` and `u 1` have the same class
`TauCeti.Floer.productClass (OrbitCapClass.pantsGlue p₀ p₁ P) q₀ q₁ q` relative to any caps. -/
theorem pantsGlue_pairOfPantsHom_eq_of_continuous {u : I → ℝ × ℝ → M}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (Hx₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x₀ t)))
    (Hx₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x₁ t)))
    (Hx : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x t)))
    (hu₀ : ContinuousOn (u 0) thricePuncturedSphereReal)
    (h₀x₀ : ∀ t : I, Tendsto (u 0 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (h₀x₁ : ∀ t : I, Tendsto (u 0 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (h₀x : ∀ t : I, Tendsto (u 0 ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (hu₁ : ContinuousOn (u 1) thricePuncturedSphereReal)
    (h₁x₀ : ∀ t : I, Tendsto (u 1 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (h₁x₁ : ∀ t : I, Tendsto (u 1 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (h₁x : ∀ t : I, Tendsto (u 1 ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t))) :
    pantsGlue (ω := ω) (c := c) (pairOfPantsSeam hu₀ (by decide) h₀x₀ h₀x)
        (pairOfPantsSeam hu₀ (by decide) h₀x₁ h₀x) (pairOfPantsHom hu₀ h₀x₀ h₀x₁ h₀x) =
      pantsGlue (pairOfPantsSeam hu₁ (by decide) h₁x₀ h₁x)
        (pairOfPantsSeam hu₁ (by decide) h₁x₁ h₁x) (pairOfPantsHom hu₁ h₁x₀ h₁x₁ h₁x) := by
  funext q₀ q₁
  apply toSphericalCapClass.injective
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue]
  exact SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous hU Hx₀ Hx₁ Hx
    hu₀ h₀x₀ h₀x₁ h₀x hu₁ h₁x₀ h₁x₁ h₁x _ _

/-- The gluing maps of orbit cap classes along the seamed pairs of pants of two equal maps agree,
whatever the proofs of their continuity and convergence. -/
theorem pantsGlue_pairOfPantsHom_congr {u v : ℝ × ℝ → M} (h : u = v)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hx₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (hx₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (hx : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (hv : ContinuousOn v thricePuncturedSphereReal)
    (hvx₀ : ∀ t : I, Tendsto (v ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (hvx₁ : ∀ t : I, Tendsto (v ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (hvx : ∀ t : I, Tendsto (v ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t))) :
    pantsGlue (ω := ω) (c := c) (pairOfPantsSeam hu (by decide) hx₀ hx)
        (pairOfPantsSeam hu (by decide) hx₁ hx) (pairOfPantsHom hu hx₀ hx₁ hx) =
      pantsGlue (pairOfPantsSeam hv (by decide) hvx₀ hvx)
        (pairOfPantsSeam hv (by decide) hvx₁ hvx) (pairOfPantsHom hv hvx₀ hvx₁ hvx) := by
  subst h
  rfl

end OrbitCapClass

end TauCeti.Floer
