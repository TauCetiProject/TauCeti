/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.InnerProductSpace.Graph.OuterUnitNormal
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Domains with `C²` boundary and their outer unit normal

A set `Ω ⊆ ℝ × E` is a **`C²` domain** (`Set.IsC2Domain`) if it is open and at every frontier
point `x` there are rigid coordinates `e` with `e x = 0` in which, inside a normal cylinder, `Ω` is
the region `{z | φ z.snd < z.fst}` above the graph of a `C²` function `φ` that vanishes with its
derivative at the origin. This is the class of boundaries on which classical potential theory is
done: the layer potentials, their jump relations and the second-kind boundary integral equations
of the Laplace equation (Kress, §2.5 and Chapter 6). Such a domain is a Lipschitz domain with every
positive constant (`Set.IsC2Domain.isLipschitzDomainWith`).

At every boundary point a `C²` domain has exactly one outer unit normal, and the outer unit normal
is continuous on the boundary (`Set.IsC2Domain.isOuterUnitNormalAt`). This only needs the boundary
charts to be `C¹`. In a chart `e` with graph `φ`, the outer unit normal at a boundary point `y` is

`ν(y) = e⁻¹ ((-1, ∇φ(w)) / √(1 + ‖∇φ(w)‖²))`, `w = (e y).snd`,

(`TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff`), the graph case of
`TauCeti.isOuterUnitNormalAt_iff_of_inter_eq`. Balls are `C²` domains (`TauCeti.isC2Domain_ball`)
whose outer unit normal is radial (`TauCeti.outerUnitNormal_ball`).

## Main declarations

* `Set.IsC2Domain`: open sets with `C²` boundary charts.
* `Set.IsC2Domain.isLipschitzDomainWith`: `C²` domains are Lipschitz domains.
* `TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff`: the outer unit normal in a `C¹` boundary chart.
* `TauCeti.continuousOn_outerUnitNormal_of_symm_mem_iff`: it is continuous inside the chart.
* `Continuous.apply_fst_eq_of_symm_mem_iff`: inside the chart, the boundary lies on the graph.
* `Set.IsC2Domain.isOuterUnitNormalAt`: existence, uniqueness and continuity of the outer unit
  normal of a `C²` domain, also available one fact at a time
  (`Set.IsC2Domain.isOuterUnitNormalAt_outerUnitNormal`,
  `Set.IsC2Domain.eq_outerUnitNormal_of_isOuterUnitNormalAt`,
  `Set.IsC2Domain.norm_outerUnitNormal`, `Set.IsC2Domain.continuousOn_outerUnitNormal`).

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §2.5 (domains of class `C²` and
  their normal).
-/

public section

noncomputable section

open Filter Set Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Set

/-- A set `Ω ⊆ ℝ × E` is a **`C²` domain** if it is open and at every frontier point `x` there are
rigid coordinates `e` with `e x = 0` and a `C²` function `φ` with `φ 0 = 0` and `Dφ(0) = 0` such
that, inside the normal cylinder of radii `a` and `b`, `Ω` is the region `{z | φ z.snd < z.fst}`
above the graph of `φ` (Kress, §2.5). -/
def IsC2Domain (Ω : Set (WithLp 2 (ℝ × E))) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω, ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ)
    (a b : ℝ), e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiff ℝ 2 φ ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ z ∈ TauCeti.normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)

/-- Unfolding `Set.IsC2Domain`: openness and a `C²` boundary chart at every frontier point. -/
theorem isC2Domain_iff {Ω : Set (WithLp 2 (ℝ × E))} :
    Ω.IsC2Domain ↔ IsOpen Ω ∧ ∀ x ∈ frontier Ω,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiff ℝ 2 φ ∧ fderiv ℝ φ 0 = 0 ∧
          ∀ z ∈ TauCeti.normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst) :=
  Iff.rfl

/-- A `C²` domain is open. -/
theorem IsC2Domain.isOpen {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) : IsOpen Ω :=
  hΩ.1

/-- **`C²` domains are Lipschitz domains**, with every positive constant: near the centre of each
chart the graph is Lipschitz with any constant above `‖Dφ(0)‖ = 0`. -/
theorem IsC2Domain.isLipschitzDomainWith {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain)
    {L : ℝ≥0} (hL : 0 < L) : Ω.IsLipschitzDomainWith L := by
  refine TauCeti.isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero hΩ.1 hL fun x hx ↦ ?_
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := hΩ.2 x hx
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0, (hφ.of_le (by norm_num)).contDiffAt, hdφ, hgraph⟩

end Set

namespace TauCeti

/-! ### The outer unit normal in a `C¹` boundary chart -/

section Frontier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

/-- A frontier point of `Ω` in the chart is a frontier point of its image in chart coordinates. -/
theorem apply_mem_frontier_symm_preimage {y : F} (hyΩ : y ∈ frontier Ω) :
    e y ∈ frontier (e.symm ⁻¹' Ω) := by
  rw [← e.symm.coe_toHomeomorph, ← Homeomorph.preimage_frontier, mem_preimage,
    AffineIsometryEquiv.coe_toHomeomorph, AffineIsometryEquiv.symm_apply_apply]
  exact hyΩ

/-- **The boundary lies on the graph.** In a chart `e` in which, inside the normal cylinder of
radii `a` and `b`, `Ω` is the region above the graph of a continuous `φ`, a frontier point `y` of
`Ω` in the chart lies on the graph: `(e y).fst = φ (e y).snd`. -/
theorem _root_.Continuous.apply_fst_eq_of_symm_mem_iff (hφ : Continuous φ)
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) {y : F}
    (hy : e y ∈ normalCylinder a b) (hyΩ : y ∈ frontier Ω) : (e y).fst = φ (e y).snd := by
  have hC := isOpen_normalCylinder (E := E) a b
  have hinter : e.symm ⁻¹' Ω ∩ normalCylinder a b =
      {z | φ z.snd < z.fst} ∩ normalCylinder a b := by
    ext z
    exact and_congr_left (hΩ z)
  have hy' : e y ∈ frontier (e.symm ⁻¹' Ω) ∩ normalCylinder a b :=
    ⟨apply_mem_frontier_symm_preimage hyΩ, hy⟩
  rw [← frontier_inter_open_inter hC, hinter, frontier_inter_open_inter hC,
    frontier_setOf_lt_fst hφ] at hy'
  exact hy'.1

end Frontier

section Chart

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

/-- In the coordinates of a chart, `Ω` is a graph patch on the normal cylinder, with `ν = (1, 0)`
and `γ z = φ z.snd`. -/
private theorem inter_eq_of_symm_mem_iff
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) :
    normalCylinder a b ∩ e.symm ⁻¹' Ω = normalCylinder a b ∩
      {z | φ z.snd < ⟪z, WithLp.toLp 2 ((1 : ℝ), (0 : E))⟫} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, WithLp.prod_inner_apply, inner_zero_right,
    add_zero]
  refine and_congr_right fun hz ↦ ?_
  rw [hΩ z hz]
  simp

omit [InnerProductSpace ℝ E] in
/-- The direction `(1, 0)` of the graph patch of a chart is nonzero. -/
private theorem toLp_one_zero_ne_zero : WithLp.toLp 2 ((1 : ℝ), (0 : E)) ≠ 0 := fun h ↦ by
  simpa using congrArg WithLp.fst h

/-- The graph function `z ↦ φ z.snd` of a chart is invariant along `(1, 0)`. -/
private theorem comp_snd_add_smul (z : WithLp 2 (ℝ × E)) (t : ℝ) :
    φ (z + t • WithLp.toLp 2 ((1 : ℝ), (0 : E))).snd = φ z.snd := by
  simp

variable [CompleteSpace E]

/-- **The outer unit normal in chart coordinates**: at a frontier point `z` of `e.symm ⁻¹' Ω` in
the cylinder, it is `(-1, ∇φ(z.snd)) / √(1 + ‖∇φ(z.snd)‖²)`. This is the graph patch case of
`TauCeti.isOuterUnitNormalAt_iff_of_inter_eq`, with `ν = (1, 0)` and `γ z = φ z.snd`. -/
private theorem isOuterUnitNormalAt_symm_preimage_iff (hφ : Continuous φ)
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ normalCylinder a b) (hzΩ : z ∈ frontier (e.symm ⁻¹' Ω))
    (hφz : DifferentiableAt ℝ φ z.snd) {m : WithLp 2 (ℝ × E)} :
    (e.symm ⁻¹' Ω).IsOuterUnitNormalAt z m ↔
      m = (√(1 + ‖∇ φ z.snd‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ φ z.snd) := by
  have hγ : Continuous fun z : WithLp 2 (ℝ × E) ↦ φ z.snd := by fun_prop
  -- The vector `∇γ(z) - ν` of the graph patch is `(-1, ∇φ(z.snd))`.
  have hgrad : ∇ (fun z : WithLp 2 (ℝ × E) ↦ φ z.snd) z - WithLp.toLp 2 ((1 : ℝ), (0 : E)) =
      WithLp.toLp 2 (-1, ∇ φ z.snd) := by
    rw [gradient_comp_snd, ← WithLp.toLp_sub, Prod.mk_sub_mk, zero_sub, sub_zero]
  rw [isOuterUnitNormalAt_iff_of_inter_eq (isOpen_normalCylinder a b) toLp_one_zero_ne_zero
    hγ.continuousOn comp_snd_add_smul (inter_eq_of_symm_mem_iff hΩ) hz hzΩ
    (hφz.comp _ (WithLp.sndL 2 ℝ ℝ E).differentiableAt), hgrad, norm_toLp_neg_one]

/-- **The outer unit normal in a `C¹` boundary chart.** Let `e` be rigid coordinates in which,
inside the normal cylinder of radii `a` and `b`, `Ω` is the region above the graph of a continuous
`φ`. At a frontier point `y` of `Ω` in the chart where `φ` is differentiable at `w = (e y).snd`, the
outer unit normals of `Ω` at `y` are exactly `e⁻¹ ((-1, ∇φ(w)) / √(1 + ‖∇φ(w)‖²))`. -/
theorem isOuterUnitNormalAt_iff_of_symm_mem_iff (hφ : Continuous φ)
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) {y : F}
    (hy : e y ∈ normalCylinder a b) (hyΩ : y ∈ frontier Ω) (hφy : DifferentiableAt ℝ φ (e y).snd)
    {n : F} :
    Ω.IsOuterUnitNormalAt y n ↔ n = e.linearIsometryEquiv.symm
      ((√(1 + ‖∇ φ (e y).snd‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ φ (e y).snd)) := by
  have hpre : e ⁻¹' (e.symm ⁻¹' Ω) = Ω := by
    ext
    simp
  rw [← hpre, AffineIsometryEquiv.isOuterUnitNormalAt_preimage_iff,
    isOuterUnitNormalAt_symm_preimage_iff hφ hΩ hy (apply_mem_frontier_symm_preimage hyΩ) hφy,
    LinearIsometryEquiv.eq_symm_apply]

/-- **The formula for the outer unit normal in a `C¹` boundary chart**: under the hypotheses of
`TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff`,
`Set.outerUnitNormal Ω y = e⁻¹ ((-1, ∇φ(w)) / √(1 + ‖∇φ(w)‖²))`, `w = (e y).snd`. -/
theorem outerUnitNormal_eq_of_symm_mem_iff (hφ : Continuous φ)
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) {y : F}
    (hy : e y ∈ normalCylinder a b) (hyΩ : y ∈ frontier Ω)
    (hφy : DifferentiableAt ℝ φ (e y).snd) :
    Ω.outerUnitNormal y = e.linearIsometryEquiv.symm
      ((√(1 + ‖∇ φ (e y).snd‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ φ (e y).snd)) :=
  Set.outerUnitNormal_eq_of_iff fun _ ↦ isOuterUnitNormalAt_iff_of_symm_mem_iff hφ hΩ hy hyΩ hφy

/-- **The outer unit normal is continuous in a `C¹` boundary chart**: if the graph `φ` of the chart
is `C¹`, then `Set.outerUnitNormal Ω` is continuous on the part of the frontier of `Ω` inside the
chart. -/
theorem continuousOn_outerUnitNormal_of_symm_mem_iff (hφ : ContDiff ℝ 1 φ)
    (hΩ : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) :
    ContinuousOn Ω.outerUnitNormal (e ⁻¹' normalCylinder a b ∩ frontier Ω) := by
  have hγ : ContDiff ℝ 1 fun z : WithLp 2 (ℝ × E) ↦ φ z.snd :=
    hφ.comp (WithLp.sndL 2 ℝ ℝ E).contDiff
  have hφd : ∀ w, DifferentiableAt ℝ φ w := fun w ↦ hφ.differentiable one_ne_zero w
  -- In chart coordinates the outer unit normal is continuous on the frontier inside the cylinder.
  have hmodel := continuousOn_outerUnitNormal_of_inter_eq (isOpen_normalCylinder a b)
    toLp_one_zero_ne_zero hγ.contDiffOn comp_snd_add_smul (inter_eq_of_symm_mem_iff hΩ)
  have hcomp := (e.linearIsometryEquiv.symm.continuous.comp_continuousOn
    (hmodel.comp e.continuous.continuousOn
      fun y (hy : y ∈ e ⁻¹' normalCylinder a b ∩ frontier Ω) ↦
        ⟨hy.1, apply_mem_frontier_symm_preimage hy.2⟩))
  refine hcomp.congr fun y hy ↦ ?_
  rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hΩ hy.1 hy.2 (hφd _), Function.comp_apply,
    Function.comp_apply]
  congr 1
  exact (Set.outerUnitNormal_eq_of_iff fun _ ↦ isOuterUnitNormalAt_symm_preimage_iff
    hφ.continuous hΩ hy.1 (apply_mem_frontier_symm_preimage hy.2) (hφd _)).symm

end Chart

end TauCeti

namespace Set

/-- **The outer unit normal of a `C²` domain** (Kress, §2.5): at every boundary point
`Set.outerUnitNormal Ω` is an outer unit normal and the only one, and it is continuous on the
boundary. Only the `C¹` regularity of the boundary charts is used. -/
theorem IsC2Domain.isOuterUnitNormalAt [CompleteSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
    (hΩ : Ω.IsC2Domain) :
    (∀ x ∈ frontier Ω, Ω.IsOuterUnitNormalAt x (Ω.outerUnitNormal x) ∧
      ∀ n, Ω.IsOuterUnitNormalAt x n → n = Ω.outerUnitNormal x) ∧
      ContinuousOn Ω.outerUnitNormal (frontier Ω) := by
  refine ⟨fun x hx ↦ ?_, continuousOn_of_locally_continuousOn fun x hx ↦ ?_⟩
  · obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, -, hgraph⟩ := hΩ.2 x hx
    have hx' : e x ∈ TauCeti.normalCylinder a b := hex ▸ TauCeti.zero_mem_normalCylinder ha hb
    have hd := hφ.differentiable two_ne_zero (e x).snd
    have h := fun n ↦ TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff (n := n) hφ.continuous
      hgraph hx' hx hd
    rw [outerUnitNormal_eq_of_iff h]
    exact ⟨(h _).2 rfl, fun n hn ↦ (h n).1 hn⟩
  · obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, -, hgraph⟩ := hΩ.2 x hx
    refine ⟨e ⁻¹' TauCeti.normalCylinder a b,
      (TauCeti.isOpen_normalCylinder a b).preimage e.continuous, ?_, ?_⟩
    · rw [mem_preimage, hex]
      exact TauCeti.zero_mem_normalCylinder ha hb
    · rw [inter_comm]
      exact TauCeti.continuousOn_outerUnitNormal_of_symm_mem_iff (hφ.of_le (by norm_num)) hgraph

variable [CompleteSpace E] {Ω : Set (WithLp 2 (ℝ × E))} {x n : WithLp 2 (ℝ × E)}

/-- At a boundary point of a `C²` domain, `Set.outerUnitNormal Ω x` is an outer unit normal. -/
theorem IsC2Domain.isOuterUnitNormalAt_outerUnitNormal (hΩ : Ω.IsC2Domain)
    (hx : x ∈ frontier Ω) : Ω.IsOuterUnitNormalAt x (Ω.outerUnitNormal x) :=
  (hΩ.isOuterUnitNormalAt.1 x hx).1

/-- An outer unit normal of a `C²` domain is `Set.outerUnitNormal Ω x`. -/
theorem IsC2Domain.eq_outerUnitNormal_of_isOuterUnitNormalAt (hΩ : Ω.IsC2Domain)
    (hn : Ω.IsOuterUnitNormalAt x n) : n = Ω.outerUnitNormal x :=
  (hΩ.isOuterUnitNormalAt.1 x hn.mem_frontier).2 n hn

/-- At a boundary point of a `C²` domain, `Set.outerUnitNormal Ω x` is a unit vector. -/
theorem IsC2Domain.norm_outerUnitNormal (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω) :
    ‖Ω.outerUnitNormal x‖ = 1 :=
  (hΩ.isOuterUnitNormalAt_outerUnitNormal hx).norm_eq_one

/-- The outer unit normal of a `C²` domain is continuous on the boundary. -/
theorem IsC2Domain.continuousOn_outerUnitNormal (hΩ : Ω.IsC2Domain) :
    ContinuousOn Ω.outerUnitNormal (frontier Ω) :=
  hΩ.isOuterUnitNormalAt.2

end Set

namespace TauCeti

/-- **Balls are `C²` domains.** -/
theorem isC2Domain_ball (c : WithLp 2 (ℝ × E)) {r : ℝ} (hr : 0 < r) : (ball c r).IsC2Domain := by
  refine ⟨isOpen_ball, fun x hx ↦ ?_⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ :=
    exists_contDiff_graph_of_mem_frontier_ball c hr (k := 2) hx
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0, by exact_mod_cast hφ, hdφ, hgraph⟩

/-- **The outer unit normal of a ball** at a point `x` of its sphere is `(x - c) / r`, the only
outer unit normal there. -/
theorem outerUnitNormal_ball [CompleteSpace E] {c x : WithLp 2 (ℝ × E)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere c r) : (ball c r).outerUnitNormal x = r⁻¹ • (x - c) :=
  ((isC2Domain_ball c hr).eq_outerUnitNormal_of_isOuterUnitNormalAt
    (isOuterUnitNormalAt_ball hr hx)).symm

end TauCeti
