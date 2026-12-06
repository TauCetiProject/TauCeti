/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.PathSpace.CollaredTrans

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

The convergence hypotheses follow from uniform convergence of the end loops to continuous loops
(`TendstoUniformly.tendsto_comp`). The area of the glued cap classes, which relates the class of
`u` to its energy, is not treated here.

## Main definitions

* `TauCeti.Floer.pairOfPantsInputLoop`: the loop of `u` along an input circle at height `0`.
* `TauCeti.Floer.pairOfPantsInputHomotopy`: the input end of `u` as a free homotopy of loops.
* `TauCeti.Floer.pairOfPantsOutputChart`: the cylinder swept out by the core chart, the output
  cylinder and the output end of the pair of pants.
* `TauCeti.Floer.pairOfPantsOutputHomotopy`: the core and the output end of `u` as a free
  homotopy of loops.
* `TauCeti.Floer.pairOfPantsSeam`: the seam of `u` from an input loop to the output loop.
* `TauCeti.Floer.pairOfPantsHom`: the seamed pair of pants of `u`.

## Main results

* `TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`: gluing caps along the seamed pair
  of pants of `u` is lifting them along the input ends, gluing them at `u(1/2)` and lifting the
  result along the core and the output end.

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

/-! ### The input ends -/

/-- The loop of `u` along the circle of an end at height `0` is continuous. -/
private theorem continuous_apply_endChart_mk_zero (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) : Continuous fun t : ℝ ↦ u (endChart q (0, t)) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    fun _ ↦ endChart_mem_thricePuncturedSphereReal (by simp [Puncture.endSign_eq_one hq])

/-- The **loop of an input end at height `0`**: for an input end `q` of the pair of pants and a
map `u` continuous on the pair of pants, the loop `t ↦ u(φ_q(0, t))` of `u` along the circle of
radius `1/2` about the puncture `q`, based at the image of `1/2`, where the two input circles
touch. -/
def pairOfPantsInputLoop (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) : Path (u (1 / 2, 0)) (u (1 / 2, 0)) where
  toFun t := u (endChart q (0, t))
  continuous_toFun := (continuous_apply_endChart_mk_zero hu hq).comp continuous_subtypeVal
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

private theorem continuous_inputEndMap (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) : Continuous (inputEndMap u q) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop)) fun _ ↦
    endChart_mem_thricePuncturedSphereReal
      (by rw [Puncture.endSign_eq_one hq, one_mul]; exact le_max_right _ _)

/-- The loops of the half-cylinder of an input end converge to the loop of `u` at height `0` as
`s → +∞`, where the half-cylinder is constant. -/
private theorem tendsto_inputEndMap_atTop (hu : ContinuousOn u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) (t : I) :
    Tendsto (inputEndMap u q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (pairOfPantsInputLoop hu hq t)) := by
  refine (((continuous_apply_endChart_mk_zero hu hq).tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  simp [inputEndMap, hz]

/-- The loops of the half-cylinder of an input end converge to the asymptotic loop as
`s → -∞`. -/
private theorem tendsto_inputEndMap_atBot {q : Puncture} {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    Tendsto (inputEndMap u q) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine ((hγ t).comp (tendsto_neg_atBot_atTop.prodMap tendsto_id)).congr' ?_
  filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  simp [inputEndMap, Prod.map, max_eq_left (neg_nonneg.2 hz)]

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
  asymptoticLoopHomotopy (continuous_inputEndMap hu hq)
    (fun s ↦ by simpa [inputEndMap] using congrArg u (endChart_add_one q (max (-s) 0) 0).symm)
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

/-- The **output chart** of the pair of pants: the cylinder swept out by the core chart
(`TauCeti.Floer.pairOfPantsCoreChart`) at the heights `s ≤ 1`, then by the output cylinder
(`TauCeti.Floer.pairOfPantsOutputCylinder`) at the height `s - 1` for `1 < s ≤ 2`, and then by
the output end at the height `2 - s ≤ 0` for `s > 2`. It is continuous, but not smooth at the
heights `1` and `2`. -/
def pairOfPantsOutputChart (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ 1 then pairOfPantsCoreChart z
  else if z.1 ≤ 2 then pairOfPantsOutputCylinder (z.1 - 1, z.2)
  else endChart .inf (2 - z.1, z.2)

theorem pairOfPantsOutputChart_of_le_one {s : ℝ} (hs : s ≤ 1) (t : ℝ) :
    pairOfPantsOutputChart (s, t) = pairOfPantsCoreChart (s, t) := by
  simp [pairOfPantsOutputChart, hs]

theorem pairOfPantsOutputChart_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc 1 2) (t : ℝ) :
    pairOfPantsOutputChart (s, t) = pairOfPantsOutputCylinder (s - 1, t) := by
  simp [pairOfPantsOutputChart, not_le.2 hs.1, hs.2]

theorem pairOfPantsOutputChart_of_two_lt {s : ℝ} (hs : 2 < s) (t : ℝ) :
    pairOfPantsOutputChart (s, t) = endChart .inf (2 - s, t) := by
  simp [pairOfPantsOutputChart, not_le.2 hs, not_le.2 (one_lt_two.trans hs)]

theorem continuous_pairOfPantsOutputChart : Continuous pairOfPantsOutputChart := by
  refine (contDiff_pairOfPantsCoreChart (n := 0)).continuous.if_le
    ((((contDiff_pairOfPantsOutputCylinder (n := 0)).continuous.comp (by fun_prop))).if_le
      ((contDiff_endChart .inf 0).continuous.comp (by fun_prop)) continuous_fst continuous_const
      fun z hz ↦ ?_) continuous_fst continuous_const fun z hz ↦ ?_ <;>
    obtain ⟨s, t⟩ := z <;> dsimp only at hz <;> subst hz
  · norm_num [pairOfPantsOutputCylinder_mk_one]
  · norm_num [pairOfPantsOutputCylinder_mk_zero]

theorem pairOfPantsOutputChart_mem_thricePuncturedSphereReal (z : ℝ × ℝ) :
    pairOfPantsOutputChart z ∈ thricePuncturedSphereReal := by
  unfold pairOfPantsOutputChart
  split_ifs with h₁ h₂
  · exact pairOfPantsCoreChart_mem_thricePuncturedSphereReal z
  · exact pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal _
  · exact endChart_mem_thricePuncturedSphereReal (by simp; linarith)

/-- The output chart is `1`-periodic in its second variable. -/
@[simp]
theorem pairOfPantsOutputChart_apply_add_one (s t : ℝ) :
    pairOfPantsOutputChart (s, t + 1) = pairOfPantsOutputChart (s, t) := by
  unfold pairOfPantsOutputChart
  split_ifs
  · exact pairOfPantsCoreChart_apply_add_one s t
  · exact pairOfPantsOutputCylinder_apply_add_one (s - 1) t
  · exact endChart_add_one .inf (2 - s) t

/-- The loops of the output cylinder start, as `s → -∞`, at the collared concatenation of the
input loops of `u`. -/
private theorem tendsto_pairOfPantsOutputChart_atBot (hu : ContinuousOn u thricePuncturedSphereReal)
    (t : I) :
    Tendsto (u ∘ pairOfPantsOutputChart) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop hu (q := .one) (by decide)) t)) := by
  have hc : Continuous fun t : ℝ ↦ u (pairOfPantsCoreChart (0, t)) :=
    hu.comp_continuous ((contDiff_pairOfPantsCoreChart (n := 0)).continuous.comp (by fun_prop))
      fun _ ↦ pairOfPantsCoreChart_mem_thricePuncturedSphereReal _
  rw [← apply_pairOfPantsCoreChart_mk_zero hu t]
  refine ((hc.tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  simp only [Function.comp_apply, pairOfPantsOutputChart, hz.trans zero_le_one, ↓reduceIte]
  rw [← pairOfPantsCoreChart_mk_of_nonpos hz]

/-- The loops of the output cylinder converge, as `s → +∞`, to the asymptotic loop of the output
end. -/
private theorem tendsto_pairOfPantsOutputChart_atTop {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    Tendsto (u ∘ pairOfPantsOutputChart) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  have h₂ : Tendsto (fun s : ℝ ↦ 2 - s) atTop atBot :=
    (tendsto_atBot_add_const_left atTop 2 tendsto_neg_atTop_atBot).congr fun s ↦
      (sub_eq_add_neg 2 s).symm
  refine ((hγ t).comp (h₂.prodMap tendsto_id)).congr' ?_
  filter_upwards [(eventually_gt_atTop (2 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  simp [pairOfPantsOutputChart, Prod.map, not_le.2 hz, not_le.2 (one_lt_two.trans hz)]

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
  asymptoticLoopHomotopy (hu.comp_continuous continuous_pairOfPantsOutputChart
      pairOfPantsOutputChart_mem_thricePuncturedSphereReal)
    (fun s ↦ congrArg u (by simpa using (pairOfPantsOutputChart_apply_add_one s 0).symm))
    (tendsto_pairOfPantsOutputChart_atBot hu)
    (tendsto_pairOfPantsOutputChart_atTop hγ)

/-- At a time `r ∈ (0, 1)`, the loop of the output homotopy is the loop of `u` at the height
`σ = log (r / (1 - r))` of the cylinder swept out by the core chart for `σ ≤ 1`, by the output
cylinder at the height `σ - 1` for `1 < σ ≤ 2`, and by the output end at the height `2 - σ` for
`σ > 2`. -/
theorem pairOfPantsOutputHomotopy_apply_of_mem_Ioo (hu : ContinuousOn u thricePuncturedSphereReal)
    {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) {r : I}
    (hr : (r : ℝ) ∈ Ioo 0 1) (t : I) :
    pairOfPantsOutputHomotopy hu hγ (r, t) =
      u (pairOfPantsOutputChart (Real.log (r / (1 - r)), t)) :=
  asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t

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

end SphericalCapClass

end TauCeti.Floer
