/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds.Flow
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.AssociativityPath

/-!
# The class of a member of the associativity family

The associativity of the pair-of-pants product is proved with the family of Floer data
`TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three moving
input ends. The input end `i` of the member `τ` has center `c_i(τ)` and scale `a_i(τ)`
(`TauCeti.Floer.associativityCenter f τ`, `TauCeti.Floer.associativityScale f τ`, for the
plumbing factor `f = exp (-2πL) / 4` of the neck length `L`), and is the image of the end lift
`z ↦ c_i(τ) + a_i(τ) φ₀(z)`; the output end is the end at `∞` of the pair of pants. Members are
counted by their class relative to caps of their asymptotic orbits, and the boundary of a
one-dimensional moduli space of the family, along which `τ` moves, is read class by class. For the
members `τ ≤ 0`, plumbed four-punctured spheres, this class is that of the seamed four-holed sphere
of `TauCeti.Floer.plumbedSphereHomLeft`. This file defines the class of every member and proves
that it does not change along a path in such a moduli space.

**The flow along the associativity path.** The discs `‖w - c_i(τ)‖ < ‖a_i(τ)‖ / 2` stay pairwise
disjoint and inside the disc `‖w‖ ≤ 2 exp (2π)` along the whole path, which is smooth. So the flow
`TauCeti.ThricePuncturedSphere.configurationFlow` moving the input discs of the path from time `0`
to time `τ`, `Φ_τ = TauCeti.Floer.associativityFlow L τ`, is a homeomorphism of `ℂ` which

* carries the part `s ≥ 1` of the input end `i` at `0` to the same part of the input end `i` at
  `τ`, point by point in the end coordinates: `Φ_τ (c_i(0) + a_i(0) φ₀(z)) = c_i(τ) + a_i(τ) φ₀(z)`
  (`TauCeti.Floer.associativityFlow_add_mul_cylindricalEndLift`);
* is the identity on the part `s ≤ -2` of the output end
  (`TauCeti.Floer.associativityFlow_of_lt_norm`), and for `τ ≤ 0`, where the configuration does not
  move, everywhere (`TauCeti.Floer.associativityFlow_of_nonpos`);
* carries the plumbed sphere `ℂ ∖ {0, ψ(1), 1}` of `(x₁ x₂) x₃`, the sphere of the member `0`, onto
  the sphere `ℂ ∖ {c_0(τ), c_1(τ), c_2(τ)}` of the member `τ`
  (`TauCeti.Floer.associativityFlow_ne_iff`);
* depends continuously on `τ` and the point (`TauCeti.Floer.continuous_associativityFlow`).

**The class of a member.** Let `u` be continuous on the sphere of the member `τ`, with loops along
its input ends `i` converging to `γ₁`, `γ₂`, `γ₃` and along its output end to `γ`. Then `u ∘ Φ_τ`
is continuous on the plumbed sphere of `(x₁ x₂) x₃`, with the same loops along its ends. The cap of
`γ` glued from cap classes `q₁`, `q₂`, `q₃` along `u` is the cap glued along the seamed four-holed
sphere of `u ∘ Φ_τ` (`TauCeti.Floer.SphericalCapClass.associativityGlue`), and the class of `u`
relative to a cap class `q₀` of `γ` is `q₀ -ᵥ associativityGlue …`.

* **Members that do not move.** For `τ ≤ 0`, `Φ_τ` is the identity, and the glued cap is that of
  the seamed four-holed sphere of `u` itself, `TauCeti.Floer.plumbedSphereHomLeft`
  (`TauCeti.Floer.SphericalCapClass.associativityGlue_of_nonpos`).
* **Continuous families.** Let `τ μ` and maps `u μ`, `μ ∈ [0, 1]`, be continuous in `μ`, with `u μ`
  continuous on the sphere of the member `τ μ` jointly in `μ` and the point, and with loops along
  the input ends at `τ μ` and along the output end converging to fixed loops locally uniformly in
  `μ`. Then the maps `u μ ∘ Φ_(τ μ)` form such a family on the fixed plumbed sphere, and the
  constancy of the glued cap along it
  (`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_eq_of_continuous`) gives the same
  glued cap for `μ = 0` and `μ = 1`
  (`TauCeti.Floer.SphericalCapClass.associativityGlue_eq_of_continuous`).

So along a path in a moduli space of the family the class of the members is constant, whether or
not the path crosses the members `0 < τ < 1`, which are not plumbed. The members `τ ≥ 1` are
plumbed spheres of `x₁ (x₂ x₃)`; that their class defined here is the class of their seamed
four-holed sphere `TauCeti.Floer.plumbedSphereHomRight` is not proved here.

## Main definitions

* `TauCeti.Floer.associativityFlow`: the flow `Φ_τ` carrying the member `0` of the associativity
  path to the member `τ`.
* `TauCeti.Floer.SphericalCapClass.associativityGlue`: the cap of the output glued from caps of the
  inputs along a map of the sphere of a member of the associativity family.

## Main results

* `TauCeti.Floer.associativityFlow_add_mul_cylindricalEndLift`,
  `TauCeti.Floer.associativityFlow_of_lt_norm`, `TauCeti.Floer.associativityFlow_ne_iff`,
  `TauCeti.Floer.continuous_associativityFlow`, `TauCeti.Floer.associativityFlow_of_nonpos`: the
  flow carries the ends of the member `0` to those of the member `τ`, and the plumbed sphere onto
  the sphere of the member `τ`.
* `TauCeti.Floer.SphericalCapClass.associativityGlue_def`: the glued cap is the cap glued along
  the seamed four-holed sphere of `u ∘ Φ_τ`.
* `TauCeti.Floer.SphericalCapClass.associativityGlue_of_nonpos`: for the plumbed members `τ ≤ 0`
  the glued cap is that of the seamed four-holed sphere.
* `TauCeti.Floer.SphericalCapClass.associativityGlue_eq_of_continuous`: the glued cap is constant
  along continuous families of members.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

noncomputable section

open Filter Set Topology AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped Real unitInterval

namespace TauCeti.Floer

/-! ### The flow along the associativity path -/

section Flow

variable {L τ : ℝ}

/-- The plumbing factor `exp (-2πL) / 4` of a neck length `L ≥ 0` lies in `(0, 1/4]`. -/
private theorem plumbingFactor_pos_and_le (hL : 0 ≤ L) :
    0 < Real.exp (-(2 * π * L)) / 4 ∧ Real.exp (-(2 * π * L)) / 4 ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  have := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos] : -(2 * π * L) ≤ 0)
  linarith

/-- The center path of the associativity family is `C²`. -/
private theorem contDiff_two_associativityCenter (f : ℝ) : ContDiff ℝ 2 (associativityCenter f) :=
  contDiff_associativityCenter f

/-- The scale path of the associativity family is `C²`. -/
private theorem contDiff_two_associativityScale (f : ℝ) : ContDiff ℝ 2 (associativityScale f) :=
  contDiff_associativityScale f

/-- **The flow along the associativity path**: the flow
`TauCeti.ThricePuncturedSphere.configurationFlow` moving the input discs of the associativity
path of plumbing factor `exp (-2πL) / 4` from time `0` to time `τ`. It carries the plumbed sphere
of `(x₁ x₂) x₃`, the sphere of the member `0`, to the sphere of the member `τ`. -/
def associativityFlow (L τ : ℝ) (w : ℂ) : ℂ :=
  configurationFlow (associativityCenter (Real.exp (-(2 * π * L)) / 4))
    (associativityScale (Real.exp (-(2 * π * L)) / 4)) 0 τ w

variable (hL : 0 ≤ L)
include hL

/-- **The flow along the associativity path carries the input ends of the member `0` to those of
the member `τ`**, point by point in the end coordinates, beyond the height `1`. -/
theorem associativityFlow_add_mul_cylindricalEndLift (τ : ℝ) (i : Fin 3) {z : ℂ}
    (hz : 1 ≤ z.re) :
    associativityFlow L τ (associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i * zero.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z := by
  obtain ⟨hf, hf₄⟩ := plumbingFactor_pos_and_le hL
  have hnorm : ‖zero.cylindricalEndLift z‖ ≤ 1 / 4 := by
    have h := norm_add_mul_cylindricalEndLift_sub 0 1 z
    rw [zero_add, one_mul, sub_zero, norm_one, one_mul] at h
    rw [h]
    have hexp : 2 ≤ Real.exp (2 * π * z.re) := by
      have := Real.add_one_le_exp (2 * π * z.re)
      nlinarith [Real.two_le_pi]
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num) hexp
    linarith
  exact configurationFlow_add_mul (contDiff_two_associativityCenter _)
    (contDiff_two_associativityScale _) (associativityScale_ne_zero hf)
    (pairwise_add_le_norm_associativityCenter_sub hf.le (by linarith)) i hnorm 0 τ

/-- **The flow along the associativity path is the identity outside the disc of radius
`2 exp (2π)`**, in particular on the part `s ≤ -2` of the output end. -/
theorem associativityFlow_of_lt_norm (τ : ℝ) {w : ℂ} (hw : 2 * Real.exp (2 * π) < ‖w‖) :
    associativityFlow L τ w = w := by
  obtain ⟨hf, hf₄⟩ := plumbingFactor_pos_and_le hL
  exact configurationFlow_of_lt_norm (contDiff_two_associativityCenter _)
    (contDiff_two_associativityScale _) (associativityScale_ne_zero hf)
    (norm_associativityCenter_add_le hf.le (by linarith)) hw 0 τ

/-- **The flow along the associativity path carries the sphere of the member `0` onto the sphere
of the member `τ`**: a point is off the centers at `τ` after the flow exactly when it is off the
centers at `0`. -/
theorem associativityFlow_ne_iff (τ : ℝ) (w : ℂ) :
    (∀ i, associativityFlow L τ w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) ↔
      ∀ i, w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i := by
  obtain ⟨hf, hf₄⟩ := plumbingFactor_pos_and_le hL
  exact configurationFlow_ne_iff (contDiff_two_associativityCenter _)
    (contDiff_two_associativityScale _) (associativityScale_ne_zero hf)
    (norm_associativityCenter_add_le hf.le (by linarith))
    (pairwise_add_le_norm_associativityCenter_sub hf.le (by linarith)) 0 τ w

/-- **The flow along the associativity path is jointly continuous** in the member and the point. -/
theorem continuous_associativityFlow :
    Continuous fun p : ℝ × ℂ ↦ associativityFlow L p.1 p.2 := by
  obtain ⟨hf, hf₄⟩ := plumbingFactor_pos_and_le hL
  exact (continuous_configurationFlow (contDiff_two_associativityCenter _)
    (contDiff_two_associativityScale _) (associativityScale_ne_zero hf)
    (norm_associativityCenter_add_le hf.le (by linarith))).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

/-- **The flow along the associativity path is the identity at the members `τ ≤ 0`**, where the
configuration is that of the plumbed sphere of `(x₁ x₂) x₃` throughout. -/
theorem associativityFlow_of_nonpos (hτ : τ ≤ 0) (w : ℂ) : associativityFlow L τ w = w := by
  obtain ⟨hf, -⟩ := plumbingFactor_pos_and_le hL
  exact configurationFlow_eq_self_of_le (contDiff_two_associativityCenter _)
    (contDiff_two_associativityScale _) (associativityScale_ne_zero hf)
    (s₀ := 0)
    (fun x hx ↦ by rw [associativityCenter_of_nonpos hx, associativityCenter_of_nonpos le_rfl])
    (fun x hx ↦ by rw [associativityScale_of_nonpos hx, associativityScale_of_nonpos le_rfl])
    le_rfl hτ w

end Flow

/-! ### The ends of the member `0` as ends of the plumbed sphere -/

section Ends

variable {L τ : ℝ}

/-- The plumbed sphere of `(x₁ x₂) x₃` is the sphere of the member `0` of the associativity path:
its punctures `0`, `ψ(1)`, `1` are the centers at `0`. -/
private theorem plumbed_iff_forall_ne_associativityCenter (w : ℂ) :
    ((w ≠ 0 ∧ w ≠ 1) ∧ w ≠ zero.plumbingMap L 1) ↔
      ∀ i, w ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i := by
  rw [associativityCenter_eq_plumbingMap_of_nonpos le_rfl, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, endCenter_zero, endCenter_one]
  tauto

/-- At the member `0`, the input end lifts of the associativity path are those of the plumbed
sphere of `(x₁ x₂) x₃`: the inputs `0` and `1` of the inserted pair of pants read through the
plumbing map `ψ`, and the input `1` of the receiving one. -/
private theorem plumbingMap_cylindricalEndLift_zero (z : ℂ) :
    zero.plumbingMap L (zero.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 0 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl, plumbingMap_apply,
    plumbingFactor_zero]
  simp

private theorem plumbingMap_cylindricalEndLift_one (z : ℂ) :
    zero.plumbingMap L (one.cylindricalEndLift z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 1 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl, plumbingMap_apply,
    plumbingFactor_zero]
  simp only [endCenter_zero, cylindricalEndLift_one, cylindricalEndLift_zero, zero_add,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private theorem cylindricalEndLift_one_eq (z : ℂ) :
    one.cylindricalEndLift z =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 2 * zero.cylindricalEndLift z := by
  rw [associativityCenter_of_nonpos le_rfl, associativityScale_of_nonpos le_rfl]
  simp only [cylindricalEndLift_one, cylindricalEndLift_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- **Reading an input end of the plumbed sphere through the flow.** If a chart `e` of an end of
the plumbed sphere is the end lift of the input `i` of the member `0`, then beyond the height `1`
the flow to the member `τ` reads it as the end lift of the input `i` of the member `τ`. -/
private theorem realChart_associativityFlow_of_eq (hL : 0 ≤ L) (i : Fin 3) {e : ℝ × ℝ → ℝ × ℝ}
    (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {z : ℝ × ℝ} (hz : 1 ≤ z.1) :
    realChart (associativityFlow L τ) (e z) =
      realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift w) z := by
  rw [realChart_apply, he, associativityFlow_add_mul_cylindricalEndLift hL τ i (by simpa using hz),
    realChart_apply]

/-- The chart of the input `0` of the inserted pair of pants of the plumbed sphere is the end lift
of the input `0` of the member `0`. -/
theorem equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart (zero.plumbingMap L) (endChart zero z)) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 0 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [equivRealProdCLM_symm_realChart, endChart_eq_realChart, equivRealProdCLM_symm_realChart,
    plumbingMap_cylindricalEndLift_zero]

/-- The chart of the input `1` of the inserted pair of pants of the plumbed sphere is the end lift
of the input `1` of the member `0`. -/
theorem equivRealProdCLM_symm_realChart_plumbingMap_endChart_one (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart (zero.plumbingMap L) (endChart one z)) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 1 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [equivRealProdCLM_symm_realChart, endChart_eq_realChart, equivRealProdCLM_symm_realChart,
    plumbingMap_cylindricalEndLift_one]

/-- The chart of the input `1` of the receiving pair of pants of the plumbed sphere is the end lift
of the input `2` of the member `0`. -/
theorem equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (endChart one z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 2 *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [endChart_eq_realChart, equivRealProdCLM_symm_realChart, cylindricalEndLift_one_eq]

/-- **The output end of the plumbed sphere is fixed by the flow** below the height `-2`. -/
private theorem realChart_associativityFlow_endChart_inf (hL : 0 ≤ L) {z : ℝ × ℝ}
    (hz : z.1 ≤ -2) : realChart (associativityFlow L τ) (endChart inf z) = endChart inf z := by
  rw [realChart_apply, endChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    associativityFlow_of_lt_norm hL τ]
  have hre : (-(2 * (π : ℂ)) * Complex.equivRealProdCLM.symm z).re = -(2 * π) * z.1 := by
    rw [show -(2 * (π : ℂ)) = ((-(2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    simp
  rw [cylindricalEndLift_inf, norm_mul, Complex.norm_exp, hre, Complex.norm_two]
  have : Real.exp (2 * π) < Real.exp (-(2 * π) * z.1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  linarith

end Ends

/-! ### Maps of the sphere of a member read on the plumbed sphere -/

section Transfer

variable {X : Type*} [TopologicalSpace X] {L τ : ℝ} {u : ℝ × ℝ → X}

/-- The flow along the associativity path, in real coordinates, is continuous. -/
private theorem continuous_realChart_associativityFlow (hL : 0 ≤ L) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ realChart (associativityFlow L p.1) p.2 := by
  simp_rw [realChart_apply]
  exact Complex.equivRealProdCLM.continuous.comp ((continuous_associativityFlow hL).comp
    (continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd)))

/-- A point of the plumbed sphere is carried by the flow onto the sphere of the member `τ`. -/
private theorem forall_symm_realChart_associativityFlow_ne (hL : 0 ≤ L) {z : ℝ × ℝ}
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1) (τ : ℝ) (i : Fin 3) :
    Complex.equivRealProdCLM.symm (realChart (associativityFlow L τ) z) ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i := by
  rw [equivRealProdCLM_symm_realChart]
  exact (associativityFlow_ne_iff hL τ _).2 ((plumbed_iff_forall_ne_associativityCenter _).1 hz) i

/-- **A map of the sphere of the member `τ`, read through the flow, is continuous on the plumbed
sphere.** -/
theorem continuousOn_comp_realChart_associativityFlow (hL : 0 ≤ L)
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ContinuousOn (u ∘ realChart (associativityFlow L τ)) {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} :=
  hu.comp ((continuous_realChart_associativityFlow hL).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hz ↦ forall_symm_realChart_associativityFlow_ne hL hz τ

/-- **The loops of a map of the sphere of the member `τ` along an input end, read through the flow
on the plumbed sphere.** If the chart `e` of an end of the plumbed sphere is the end lift of the
input `i` of the member `0`, then the loops of `u ∘ Φ_τ` along it converge to the limit of the
loops of `u` along the input end `i` of the member `τ`. -/
theorem tendsto_comp_realChart_associativityFlow_of_eq (hL : 0 ≤ L) (i : Fin 3)
    {e : ℝ × ℝ → ℝ × ℝ} (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {t : ℝ} {x : X}
    (h : Tendsto (u ∘ realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift w))
        (atTop ×ˢ 𝓝 t) (𝓝 x)) :
    Tendsto (u ∘ realChart (associativityFlow L τ) ∘ e) (atTop ×ˢ 𝓝 t) (𝓝 x) :=
  h.congr' <| ((eventually_ge_atTop 1).prod_inl (𝓝 t)).mono fun z hz ↦ by
    simp only [Function.comp_apply, realChart_associativityFlow_of_eq hL i he hz]

/-- **The loops of a map along the output end, read through the flow on the plumbed sphere**, are
the loops of the map: the flow is the identity on the part `s ≤ -2` of the output end. -/
theorem tendsto_comp_realChart_associativityFlow_endChart_inf (hL : 0 ≤ L) {t : ℝ} {x : X}
    (h : Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 t) (𝓝 x)) :
    Tendsto (u ∘ realChart (associativityFlow L τ) ∘ endChart inf) (atBot ×ˢ 𝓝 t) (𝓝 x) :=
  h.congr' <| ((eventually_le_atBot (-2)).prod_inl (𝓝 t)).mono fun z hz ↦ by
    simp only [Function.comp_apply, realChart_associativityFlow_endChart_inf hL hz]

/-- **Continuous families of maps of the spheres of moving members, read through the flow on the
plumbed sphere**, are continuous families. -/
theorem continuousOn_comp_realChart_associativityFlow_family {Λ : Type*} [TopologicalSpace Λ]
    (hL : 0 ≤ L) {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} (hτ : Continuous τ)
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z.2 ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4)
        (τ z.1) i}) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1)) z.2))
      (univ ×ˢ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1}) :=
  hU.comp (continuous_fst.prodMk ((continuous_realChart_associativityFlow hL).comp
      ((hτ.comp continuous_fst).prodMk continuous_snd))).continuousOn
    fun z hz ↦ forall_symm_realChart_associativityFlow_ne hL hz.2 (τ z.1)

/-- The family form of `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_of_eq`, locally
uniformly in the parameter. -/
theorem tendsto_comp_realChart_associativityFlow_of_eq_family {Λ : Type*} [TopologicalSpace Λ]
    (hL : 0 ≤ L) (i : Fin 3) {e : ℝ × ℝ → ℝ × ℝ}
    (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} {μ : Λ} {t : ℝ} {x : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) i * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 x)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1)) (e z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 x) :=
  h.congr' <| (((eventually_ge_atTop 1).prod_inl (𝓝 t)).prod_inr (𝓝 μ)).mono fun z hz ↦ by
    simp only [realChart_associativityFlow_of_eq hL i he hz]

/-- The family form of `TauCeti.Floer.tendsto_comp_realChart_associativityFlow_endChart_inf`. -/
theorem tendsto_comp_realChart_associativityFlow_endChart_inf_family {Λ : Type*}
    [TopologicalSpace Λ] (hL : 0 ≤ L) {u : Λ → ℝ × ℝ → X} {τ : Λ → ℝ} {μ : Λ} {t : ℝ} {x : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t))
      (𝓝 x)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (associativityFlow L (τ z.1))
      (endChart inf z.2))) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 x) :=
  h.congr' <| (((eventually_le_atBot (-2)).prod_inl (𝓝 t)).prod_inr (𝓝 μ)).mono fun z hz ↦ by
    simp only [realChart_associativityFlow_endChart_inf hL hz]

end Transfer

/-! ### The class of a member of the associativity family -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L τ : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y₂ y₃ y : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **The cap glued along a member of the associativity family.** Let `u` be a map of the sphere of
the member `τ`, continuous off its centers, whose loops along the input ends `0`, `1`, `2` of the
member converge to `γ₁`, `γ₂`, `γ₃`, and along the output end to `γ`. Then `u ∘ Φ_τ`, for the flow
`Φ_τ = TauCeti.Floer.associativityFlow L τ`, is a map of the plumbed sphere of `(x₁ x₂) x₃` with
the same loops along its ends, and the cap of `γ` glued from cap classes `q₁`, `q₂`, `q₃` along
`u` is the cap glued along the seamed four-holed sphere of `u ∘ Φ_τ`
(`TauCeti.Floer.plumbedSphereHomLeft`). The class of `u` relative to a cap class `q₀` of `γ` is
`q₀ -ᵥ associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃`. -/
def associativityGlue
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) : SphericalCapClass ω c γ :=
  have hL₀ : 0 ≤ L := by linarith
  have hv := continuousOn_comp_realChart_associativityFlow hL₀ hu
  have hv₁ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 0
    equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero (hγ₁ t)
  have hv₂ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 1
    equivRealProdCLM_symm_realChart_plumbingMap_endChart_one (hγ₂ t)
  have hv₃ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 2
    equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (hγ₃ t)
  have hvγ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_endChart_inf hL₀ (hγ t)
  glue₃ (plumbedSphereHomLeft hL hv hv₁ hv₂ hv₃ hvγ)
    (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₁).trans
      (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
    (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₂).trans
      (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
    (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hv₃ hvγ) q₃)

/-- **The cap glued along a member is the cap glued along the seamed four-holed sphere of the map
read on the plumbed sphere**, for any proofs of the hypotheses on `u ∘ Φ_τ`. -/
theorem associativityGlue_def
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hv : ContinuousOn (u ∘ realChart (associativityFlow L τ)) {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hv₁ : ∀ t : I, Tendsto (u ∘ realChart (associativityFlow L τ) ∘
      realChart (zero.plumbingMap L) ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hv₂ : ∀ t : I, Tendsto (u ∘ realChart (associativityFlow L τ) ∘
      realChart (zero.plumbingMap L) ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hv₃ : ∀ t : I, Tendsto (u ∘ realChart (associativityFlow L τ) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hvγ : ∀ t : I, Tendsto (u ∘ realChart (associativityFlow L τ) ∘ endChart inf)
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ =
      glue₃ (plumbedSphereHomLeft hL hv hv₁ hv₂ hv₃ hvγ)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₁).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₂).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
        (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hv₃ hvγ)
          q₃) :=
  (rfl)

/-- **The cap glued along a member of the associativity family is constant along continuous
families of members.** Let `τ μ` and maps `u μ`, for `μ ∈ [0, 1]`, be continuous in `μ`, with
`u μ` continuous on the sphere of the member `τ μ` jointly in `μ` and the point, and with loops
along the input ends `0`, `1`, `2` of the member `τ μ` converging to `γ₁`, `γ₂`, `γ₃` and along the
output end to `γ`, jointly with the angular coordinate and locally uniformly in `μ`, as along a path
in a moduli space of the associativity family, along which the member moves. Then gluing cap
classes of `γ₁`, `γ₂`, `γ₃` along `u 0` and along `u 1` gives the same cap class of `γ`, so `u 0`
and `u 1` have the same class relative to any cap classes of their four loops. The continuity and
convergence of `u 0` and `u 1`, which follow from the joint hypotheses, are arguments because the
statement involves them. -/
theorem associativityGlue_eq_of_continuous {u : I → ℝ × ℝ → X} {τ : I → ℝ} (hτ : Continuous τ)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) {z : I × ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z.2 ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4)
        (τ z.1) i})
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 0 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ₂ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 1 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₂ t)))
    (Hγ₃ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 2 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₃ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) i})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ₂ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₀γ₃ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) i})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ₂ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₁γ₃ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu₀ h₀γ₁ h₀γ₂ h₀γ₃ h₀γ q₁ q₂ q₃ =
      associativityGlue hL hu₁ h₁γ₁ h₁γ₂ h₁γ₃ h₁γ q₁ q₂ q₃ := by
  have hL₀ : 0 ≤ L := by linarith
  exact glue₃_plumbedSphereHomLeft_eq_of_continuous hL
    (u := fun μ ↦ u μ ∘ realChart (associativityFlow L (τ μ)))
    (continuousOn_comp_realChart_associativityFlow_family hL₀ hτ hU)
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 0
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero (Hγ₁ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 1
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_one (Hγ₂ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 2
      equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (Hγ₃ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_endChart_inf_family hL₀ (Hγ μ t))
    _ _ _ _ _ _ _ _ _ _ q₁ q₂ q₃

/-- Gluing caps along the seamed four-holed spheres of two equal maps of the plumbed sphere gives
the same cap. -/
private theorem glue₃_plumbedSphereHomLeft_congr {v w : ℝ × ℝ → X} (h : v = w)
    (hv : ContinuousOn v {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hvγ₁ : ∀ t : I, Tendsto (v ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hvγ₂ : ∀ t : I, Tendsto (v ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hvγ₃ : ∀ t : I, Tendsto (v ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hvγ : ∀ t : I, Tendsto (v ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hw : ContinuousOn w {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hwγ₁ : ∀ t : I, Tendsto (w ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hwγ₂ : ∀ t : I, Tendsto (w ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hwγ₃ : ∀ t : I, Tendsto (w ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hwγ : ∀ t : I, Tendsto (w ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomLeft hL hv hvγ₁ hvγ₂ hvγ₃ hvγ)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₁).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₂).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
        (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hvγ₃ hvγ)
          q₃) =
      glue₃ (plumbedSphereHomLeft hL hw hwγ₁ hwγ₂ hwγ₃ hwγ)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₁).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₁)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₂).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₂)
        (transport (plumbedReceivingSeam hw (by decide) hL (by decide) (by decide) hwγ₃ hwγ)
          q₃) := by
  subst h
  -- the remaining hypotheses are propositions, equal by proof irrelevance
  rfl

/-- **For the plumbed members `τ ≤ 0` the cap glued along a member is the cap glued along its
seamed four-holed sphere.** For `τ ≤ 0` the member `τ` of the associativity path is the plumbed
sphere of `(x₁ x₂) x₃`, and the flow `TauCeti.Floer.associativityFlow L τ` is the identity, so the
cap glued along a map `u` of it as a member of the family
(`TauCeti.Floer.SphericalCapClass.associativityGlue`) is the cap glued along the seamed four-holed
sphere of `u` (`TauCeti.Floer.plumbedSphereHomLeft`). The hypotheses on `u` in the two forms are
arguments because the statement involves them. -/
theorem associativityGlue_of_nonpos (hτ : τ ≤ 0)
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu' : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁' : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂' : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃' : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ =
      glue₃ (plumbedSphereHomLeft hL hu' hγ₁' hγ₂' hγ₃' hγ)
        (transport ((plumbedInsertedSeam hu' (by decide) hL (by decide) hγ₁').trans
          (plumbedNeckSeam hu' (by decide) hL hγ)) q₁)
        (transport ((plumbedInsertedSeam hu' (by decide) hL (by decide) hγ₂').trans
          (plumbedNeckSeam hu' (by decide) hL hγ)) q₂)
        (transport (plumbedReceivingSeam hu' (by decide) hL (by decide) (by decide) hγ₃' hγ)
          q₃) := by
  have hv : u ∘ realChart (associativityFlow L τ) = u := funext fun z ↦ by
    rw [Function.comp_apply, realChart_apply, associativityFlow_of_nonpos (by linarith) hτ,
      ContinuousLinearEquiv.apply_symm_apply]
  exact glue₃_plumbedSphereHomLeft_congr hL hv _ _ _ _ _ _ _ _ _ _ q₁ q₂ q₃

end SphericalCapClass

end TauCeti.Floer
