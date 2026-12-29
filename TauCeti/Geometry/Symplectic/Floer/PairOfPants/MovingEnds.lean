/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Hamiltonian perturbation data on spheres with moving input ends

The associativity of the pair-of-pants product compares the two ways of composing two products.
Both are ends of one family of four-punctured spheres: the inputs sit at moving punctures of
`ℂ`, the output at `∞`, and along the family two inputs collide in one of the two possible ways.
The family needs Hamiltonian perturbation data whose ends move with the punctures. This file
constructs such data for any finite set of input ends.

An input end is given by a center `c` and a nonzero scale `a`: its end lift is
`z ↦ c + a φ₀(z)`, where `φ₀(z) = exp (-2πz) / 2` is the end lift of the input end at `0` of the
pair of pants `ℂ ∖ {0, 1}`. The datum `TauCeti.Floer.inputEndPerturbation c a H` is the pushforward
along the affine map `w ↦ c + a w` of the positive plane datum
`TauCeti.Floer.positivePlanePerturbation H`, the pair-of-pants datum whose only nonzero
Hamiltonian is `H` at the input `0`. In the coordinates `(s, t)` of the moved end it is
`β(s - 1) H(t) dt`, and it vanishes off the disc `‖w - c‖ < ‖a‖ exp (-2π) / 2`. For finitely many
input ends with centers `c i`, scales `a i` and period-one Hamiltonians `H i`, and an output
Hamiltonian `Hout` at `∞`, `TauCeti.Floer.puncturedSpherePerturbation c a H Hout` is the sum of the
input data and the negative plane datum `TauCeti.Floer.negativePlanePerturbation Hout` of the
output end.

Suppose that the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)` on which the output datum vanishes. Then:

* off the supports of the input end data, in the disc `‖w‖ ≤ 2 exp (2π)`, the datum vanishes
  (`TauCeti.Floer.puncturedSpherePerturbation_eq_zero_of_le_norm_sub_of_norm_le`);
* near each input end the datum is that end's datum alone, and far out on the end it is
  `H i(t) dt` (`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift`); its pullback along
  the end chart `z ↦ c i + a i φ₀(z)`, in real coordinates, is `β(s - 1) H i(t) dt`
  (`TauCeti.Floer.perturbationPullback_realChart_puncturedSpherePerturbation`), which is
  `H i(t) dt` for `s ≥ 2`
  (`TauCeti.Floer.perturbationPullback_realChart_puncturedSpherePerturbation_of_two_le`); far out
  on the output end it is `Hout(t) dt`
  (`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift_inf`), and its pullback along the
  positive end chart `φ'_∞` is `H'(t) dt` for `H'(t, x) = -Hout(-t, x)`
  (`TauCeti.Floer.perturbationPullback_positiveEndChart_inf_puncturedSpherePerturbation`); so any
  perturbation which is `H i(t) dt` and `Hout(t) dt` far out on these ends is the datum off a
  truncation of the sphere
  (`TauCeti.Floer.eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation`);
* it is `C^n` jointly in the centers, the scales, the domain point and the target point, away
  from the punctures (`TauCeti.Floer.contMDiffAt_puncturedSpherePerturbation`), so it is a smooth
  family over any smooth path of configurations; for a fixed configuration and a normed target,
  `TauCeti.Floer.contDiffAt_puncturedSpherePerturbation_prod` is the form in real coordinates,
  `TauCeti.Floer.contDiffAt_uncurry_puncturedSpherePerturbation` that of its components, and
  `TauCeti.Floer.contMDiffAt_uncurry_puncturedSpherePerturbation` that of its components for a
  manifold target, with `TauCeti.Floer.differentiableAt_puncturedSpherePerturbation_domain` its
  consequence for the domain point alone; along a `C^n` family of configurations over a normed
  space of parameters and for a normed target,
  `TauCeti.Floer.contDiffAt_puncturedSpherePerturbation_comp` is the form jointly in the
  parameter, and for a manifold target
  `TauCeti.Floer.isOpen_and_contMDiffAt_puncturedSpherePerturbation` is that of its components on
  the open set of parameters with nonzero scales and domain points off the centers;
* for a symplectic vector space target, its integrated curvature along any map is at most
  `∑ i, sup |H i| + sup |Hout|`, whatever the configuration
  (`TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le`),
  and likewise for a manifold target with a two-form
  (`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le`),
  so the same bound holds for its integral over any set
  (`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_puncturedSpherePerturbation_le`).
  This bound only needs the smaller supports `‖w - c i‖ < ‖a i‖ exp (-2π) / 2` of the input end
  data to be pairwise disjoint and to lie in the disc `‖w‖ ≤ 2 exp (2π)`.

The pair-of-pants datum itself is the case of the inputs `0` and `1` with scales `1` and `-1`
(`TauCeti.Floer.puncturedSpherePerturbation_eq_pairOfPantsPerturbation`), and with one input
switched off it is the case of the single input end of the other input
(`TauCeti.Floer.pairOfPantsPerturbation_update_zero_eq_puncturedSpherePerturbation`).

Under the disjointness hypotheses above, every end chart `TauCeti.Floer.movingEndChart c a e`
lies in the plane minus the centers beyond the height `1`
(`TauCeti.Floer.movingEndChart_mem_of_one_lt`).

## References

* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Sections 9 and 10, on
  families of punctured discs with strip-like ends and consistent perturbation data over them.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations and their curvature.
-/

public noncomputable section

open Set Real Manifold Topology Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*}

section InputEnd

variable {H : ℝ → M → ℝ} {c a : ℂ}

/-- The datum of an input end with center `c` and scale `a`: the pushforward
`v ↦ K((w - c) / a)(v / a)` along the affine map `w ↦ c + a w` of the positive plane datum `K` of
`H`, the pair-of-pants datum whose only nonzero Hamiltonian is `H`, at the input `0`. Its end lift
is `z ↦ c + a φ₀(z)`, where `φ₀` is the end lift of the input `0`, and in the coordinates `(s, t)`
of that end lift it is `β(s - 1) H(t) dt` (`inputEndPerturbation_cylindricalEndLift_apply`). -/
def inputEndPerturbation (c a : ℂ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (positivePlanePerturbation H ((w - c) / a) x).comp (ContinuousLinearMap.mul ℝ ℂ a⁻¹)

theorem inputEndPerturbation_apply (c a : ℂ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) (v : ℂ) :
    inputEndPerturbation c a H w x v =
      positivePlanePerturbation H ((w - c) / a) x (a⁻¹ * v) :=
  (rfl)

/-- The pullback of the input end datum along the affine map `w ↦ c + a w` is the positive plane
datum of `H`. -/
theorem inputEndPerturbation_add_mul (ha : a ≠ 0) (w : ℂ) (x : M) (v : ℂ) :
    inputEndPerturbation c a H (c + a * w) x (a * v) = positivePlanePerturbation H w x v := by
  rw [inputEndPerturbation_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ ha,
    inv_mul_cancel_left₀ ha]

/-- **The support of an input end datum.** It vanishes off the disc
`‖w - c‖ < ‖a‖ exp (-2π) / 2`. -/
theorem inputEndPerturbation_eq_zero_of_le_norm_sub {w : ℂ}
    (hw : ‖a‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c‖) (x : M) :
    inputEndPerturbation c a H w x = 0 := by
  rw [inputEndPerturbation, positivePlanePerturbation_def,
    smoothTransition_endCoord_zero_eq_zero_of_le_norm_sub hw, zero_mul, zero_smul,
    ContinuousLinearMap.zero_comp]

/-- The input end datum vanishes at the points of height at most `1` on its end, whatever its
Hamiltonian. -/
theorem inputEndPerturbation_eq_zero_of_re_le_one {w : ℂ}
    (hw : (zero.endCoord ((w - c) / a)).re ≤ 1) (x : M) :
    inputEndPerturbation c a H w x = 0 := by
  ext v
  simp [inputEndPerturbation_apply, positivePlanePerturbation_def,
    smoothTransition.zero_of_nonpos
      (show (zero.endCoord ((w - c) / a)).re - 1 ≤ 0 by linarith)]

/-- At its center `c`, where the end coordinate takes the junk longitudinal value `0` (from
`Complex.log 0 = 0`), the input end datum is `0`. -/
@[simp]
theorem inputEndPerturbation_self (c a : ℂ) (H : ℝ → M → ℝ) (x : M) :
    inputEndPerturbation c a H c x = 0 := by
  ext v
  simp [inputEndPerturbation_apply, positivePlanePerturbation_def]

/-- The input end datum of the zero Hamiltonian vanishes. -/
@[simp]
theorem inputEndPerturbation_zero (c a : ℂ) (w : ℂ) (x : M) :
    inputEndPerturbation c a (0 : ℝ → M → ℝ) w x = 0 := by
  ext v
  simp [inputEndPerturbation_apply, positivePlanePerturbation_def]

/-- An input end of scale zero contributes the zero perturbation at every point. -/
@[simp]
theorem inputEndPerturbation_zero_scale (c : ℂ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    inputEndPerturbation c 0 H w x = 0 :=
  inputEndPerturbation_eq_zero_of_le_norm_sub (by simp) x

/-- **Pushing an input end forward along an affine map.** The pushforward
`v ↦ K((w - c₀) / f)(v / f)` of the datum of the input end with center `c` and scale `a` along
`w ↦ c₀ + f w` is the datum of the input end with center `c₀ + f c` and scale `f a`. -/
theorem inputEndPerturbation_sub_div_comp (c₀ f c a : ℂ) (H : ℝ → M → ℝ) (w : ℂ) (x : M) :
    (inputEndPerturbation c a H ((w - c₀) / f) x).comp (ContinuousLinearMap.mul ℝ ℂ f⁻¹) =
      inputEndPerturbation (c₀ + f * c) (f * a) H w x := by
  ext v
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hw : ((w - c₀) / f - c) / a = (w - (c₀ + f * c)) / (f * a) := by
    field_simp
    ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    inputEndPerturbation_apply, hw, mul_inv, mul_assoc, mul_left_comm a⁻¹]

/-- **The input end datum on its end.** The pullback of the datum along its end lift
`z ↦ c + a φ₀(z)` is the continuation datum `β(s - 1) H(t) dt`. -/
theorem inputEndPerturbation_cylindricalEndLift_apply (hH : Periodic H 1) (ha : a ≠ 0) (z : ℂ)
    (x : M) (v : ℂ) :
    inputEndPerturbation c a H (c + a * zero.cylindricalEndLift z) x
        (a * (deriv zero.cylindricalEndLift z * v)) =
      v.im * (smoothTransition (z.re - 1) * H z.im x) := by
  rw [inputEndPerturbation_add_mul ha, positivePlanePerturbation_cylindricalEndLift_apply hH]

end InputEnd

section Sphere

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}

/-- **The perturbation datum on a sphere with moving input ends.** For input ends with centers
`c i`, scales `a i` and Hamiltonians `H i`, and the output end at `∞` with Hamiltonian
`Hout`, the sum of the input end data `inputEndPerturbation (c i) (a i) (H i)` and of the
negative plane datum of `Hout`. -/
def puncturedSpherePerturbation (c a : ι → ℂ) (H : ι → ℝ → M → ℝ) (Hout : ℝ → M → ℝ) (w : ℂ)
    (x : M) : ℂ →L[ℝ] ℝ :=
  ∑ i, inputEndPerturbation (c i) (a i) (H i) w x + negativePlanePerturbation Hout w x

theorem puncturedSpherePerturbation_def (c a : ι → ℂ) (H : ι → ℝ → M → ℝ) (Hout : ℝ → M → ℝ)
    (w : ℂ) (x : M) :
    puncturedSpherePerturbation c a H Hout w x =
      ∑ i, inputEndPerturbation (c i) (a i) (H i) w x + negativePlanePerturbation Hout w x :=
  (rfl)

/-- **Changing one input Hamiltonian.** The datum whose input Hamiltonian at `i` is `K` is the
datum whose input Hamiltonian at `i` is `0`, plus the input end datum of `K` at `i`. -/
theorem puncturedSpherePerturbation_update_eq_add [DecidableEq ι] {i : ι} (K : ℝ → M → ℝ) (w : ℂ)
    (x : M) :
    puncturedSpherePerturbation c a (update H i K) Hout w x =
      puncturedSpherePerturbation c a (update H i 0) Hout w x +
        inputEndPerturbation (c i) (a i) K w x := by
  simp only [puncturedSpherePerturbation_def,
    apply_update (fun j (K' : ℝ → M → ℝ) ↦ inputEndPerturbation (c j) (a j) K' w x),
    Finset.sum_update_of_mem (Finset.mem_univ i), inputEndPerturbation_zero]
  abel

/-- Restricting the inputs to those of nonzero scale preserves the punctured-sphere datum. -/
theorem puncturedSpherePerturbation_eq_subtype_ne_zero (c a : ι → ℂ) (H : ι → ℝ → M → ℝ)
    (Hout : ℝ → M → ℝ) :
    puncturedSpherePerturbation c a H Hout =
      puncturedSpherePerturbation (fun i : {i // a i ≠ 0} ↦ c i) (fun i ↦ a i) (fun i ↦ H i)
        Hout := by
  classical
  funext w x
  simp only [puncturedSpherePerturbation_def]
  congr 1
  refine Finset.sum_congr_set {i | a i ≠ 0} _ _ (fun _ _ ↦ rfl) ?_
  intro i hi
  simp only [mem_ofPred_eq, not_not] at hi
  simp [hi]

/-- **Normalizing the Hamiltonians.** Adding functions `k i` and `kout` of time to the input and
output Hamiltonians adds the datum of the target-independent Hamiltonians `k i` and `kout`. -/
theorem puncturedSpherePerturbation_add_const (c a : ι → ℂ) (H : ι → ℝ → M → ℝ)
    (Hout : ℝ → M → ℝ) (k : ι → ℝ → ℝ) (kout : ℝ → ℝ) (w : ℂ) (x : M) :
    puncturedSpherePerturbation c a (fun i t y ↦ H i t y + k i t) (fun t y ↦ Hout t y + kout t)
        w x =
      puncturedSpherePerturbation c a H Hout w x +
        puncturedSpherePerturbation c a (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t) w x := by
  ext v
  simp only [puncturedSpherePerturbation_def, add_apply,
    sum_apply, inputEndPerturbation_apply, positivePlanePerturbation_def,
    negativePlanePerturbation_def, smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

/-- The datum of target-independent Hamiltonians does not depend on the target point. -/
theorem puncturedSpherePerturbation_const_target (c a : ι → ℂ) (k : ι → ℝ → ℝ) (kout : ℝ → ℝ)
    (w : ℂ) (x y : M) :
    puncturedSpherePerturbation c a (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t) w x =
      puncturedSpherePerturbation c a (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t) w y := by
  ext v
  simp only [puncturedSpherePerturbation_def, add_apply,
    sum_apply, inputEndPerturbation_apply, positivePlanePerturbation_def,
    negativePlanePerturbation_def]

/-- **The pair of pants has two input ends.** The pair-of-pants datum is the datum of the input
ends with centers `0` and `1` and scales `1` and `-1`, and of its output Hamiltonian. -/
theorem puncturedSpherePerturbation_eq_pairOfPantsPerturbation (H : Puncture → ℝ → M → ℝ) :
    puncturedSpherePerturbation ![0, 1] ![1, -1] ![H zero, H one] (H inf) =
      pairOfPantsPerturbation H := by
  funext w x
  have h₀ : inputEndPerturbation 0 1 (H zero) w x =
      (smoothTransition (zero.endSign * (zero.endCoord w).re - 1) *
        H zero (zero.endCoord w).im x) • zero.endAngularForm w := by
    ext v
    rw [inputEndPerturbation_apply, sub_zero, div_one, inv_one, one_mul,
      ← pairOfPantsPerturbation_single_zero, pairOfPantsPerturbation_single]
  -- The input end at `1` is the image of the input end at `0` under `w ↦ 1 - w`.
  have hc : zero.endCoord ((w - 1) / -1) = one.endCoord w := by
    simpa using endCoord_zero_sub_endCenter_div one w
  have h₁ : inputEndPerturbation 1 (-1) (H one) w x =
      (smoothTransition (one.endSign * (one.endCoord w).re - 1) *
        H one (one.endCoord w).im x) • one.endAngularForm w := by
    ext v
    rw [inputEndPerturbation_apply, ← pairOfPantsPerturbation_single_zero,
      pairOfPantsPerturbation_single, hc]
    simp only [smul_apply, endAngularForm_apply, endSign_zero, endSign_one, endCenter_zero,
      endCenter_one, div_neg, div_one, sub_zero, mul_neg, neg_neg, inv_neg]
    congr 2
    ring
  rw [puncturedSpherePerturbation_def, Fin.sum_univ_two, pairOfPantsPerturbation_def,
    Puncture.sum_univ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h₀, h₁, negativePlanePerturbation_def, endSign_inf, neg_one_mul]

/-- **A pair of pants with one input switched off has one input end.** With the Hamiltonian of the
input `q` set to zero, the pair-of-pants datum is the datum of the single input end of the other
input `r`, with center `c_r` and scale `2 b_r`, and of the output Hamiltonian. -/
theorem pairOfPantsPerturbation_update_zero_eq_puncturedSpherePerturbation {q r : Puncture}
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (H : Puncture → ℝ → M → ℝ) :
    pairOfPantsPerturbation (update H q 0) =
      puncturedSpherePerturbation ![r.endCenter] ![2 * r.endScale] ![H r] (H inf) := by
  funext w x
  rw [← puncturedSpherePerturbation_eq_pairOfPantsPerturbation, puncturedSpherePerturbation_def,
    puncturedSpherePerturbation_def, Fin.sum_univ_two, Fin.sum_univ_one]
  cases q <;> cases r <;> simp_all

/-- **Off the input ends the datum is the output datum.** At a point outside the supports
`‖w - c i‖ < ‖a i‖ exp (-2π) / 2` of all the input end data, the datum is the negative plane
datum of the output Hamiltonian. -/
theorem puncturedSpherePerturbation_eq_negativePlanePerturbation {w : ℂ}
    (hw : ∀ i, ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c i‖) (x : M) :
    puncturedSpherePerturbation c a H Hout w x = negativePlanePerturbation Hout w x := by
  rw [puncturedSpherePerturbation_def,
    Finset.sum_eq_zero fun i _ => inputEndPerturbation_eq_zero_of_le_norm_sub (hw i) x, zero_add]

/-- **Off all the ends the datum vanishes.** At a point outside the supports
`‖w - c i‖ < ‖a i‖ exp (-2π) / 2` of all the input end data, in the disc `‖w‖ ≤ 2 exp (2π)` where
the output datum vanishes, the datum vanishes. -/
theorem puncturedSpherePerturbation_eq_zero_of_le_norm_sub_of_norm_le {w : ℂ}
    (hc : ∀ i, ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c i‖) (hw : ‖w‖ ≤ 2 * Real.exp (2 * π)) :
    puncturedSpherePerturbation c a H Hout w = fun _ ↦ 0 :=
  funext fun x ↦ by
    rw [puncturedSpherePerturbation_eq_negativePlanePerturbation hc,
      negativePlanePerturbation_eq_zero_of_norm_le hw]

/-- **At a point off the supports of the other input ends the datum is that end's datum.** At a
point `w` of the disc `‖w‖ ≤ 2 exp (2π)`, where the output datum vanishes, and outside the
supports `‖w - c j‖ < ‖a j‖ exp (-2π) / 2` of the input end data of all `j ≠ i`, the datum is the
input end datum of `i`. -/
theorem puncturedSpherePerturbation_eq_inputEndPerturbation_of_forall_ne {i : ι} {w : ℂ}
    (hne : ∀ j, j ≠ i → ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c j‖)
    (hw : ‖w‖ ≤ 2 * Real.exp (2 * π)) (x : M) :
    puncturedSpherePerturbation c a H Hout w x = inputEndPerturbation (c i) (a i) (H i) w x := by
  rw [puncturedSpherePerturbation_def, Finset.sum_eq_single i
    (fun j _ hj => inputEndPerturbation_eq_zero_of_le_norm_sub (hne j hj) x) (by simp),
    negativePlanePerturbation_eq_zero_of_norm_le hw, add_zero]

/-- If discs `‖w - c j‖ < r j` containing the supports of the input end data are pairwise disjoint
and lie in the disc `‖w‖ ≤ 2 exp (2π)`, then on the disc of the input `i` the datum is the input
end datum of `i`. -/
private theorem puncturedSpherePerturbation_eq_inputEndPerturbation_of_norm_sub_lt
    {r : ι → ℝ} (hr : ∀ j, ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ r j)
    (hsep : Pairwise fun i j => r i + r j ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + r i ≤ 2 * Real.exp (2 * π)) {i : ι} {w : ℂ} (hw : ‖w - c i‖ < r i)
    (x : M) :
    puncturedSpherePerturbation c a H Hout w x = inputEndPerturbation (c i) (a i) (H i) w x :=
  puncturedSpherePerturbation_eq_inputEndPerturbation_of_forall_ne
    (le_norm_sub_of_norm_sub_lt (fun j _ => hr j) (fun _ hji => hsep hji.symm) hw)
    (norm_le_two_mul_exp_of_norm_sub_lt (hout i) hw) x

/-- **Near an input end the datum is that end's datum.** If the discs `‖w - c j‖ < ‖a j‖ / 2` are
pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, then on the disc of the input `i` the
datum is the input end datum of `i`. -/
theorem puncturedSpherePerturbation_eq_inputEndPerturbation
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {w : ℂ}
    (hw : ‖w - c i‖ < ‖a i‖ / 2) (x : M) :
    puncturedSpherePerturbation c a H Hout w x = inputEndPerturbation (c i) (a i) (H i) w x :=
  puncturedSpherePerturbation_eq_inputEndPerturbation_of_norm_sub_lt
    (fun j => by nlinarith [norm_nonneg (a j), exp_neg_two_pi_lt_one]) hsep hout hw x

/-- **The datum on an input end.** If the discs `‖w - c j‖ < ‖a j‖ / 2` are pairwise disjoint and
lie in the disc `‖w‖ ≤ 2 exp (2π)`, then on the part `s > 0` of the input end `i`, the pullback of
the datum along the end lift `z ↦ c i + a i φ₀(z)` is the continuation datum
`β(s - 1) H i(t) dt`. -/
theorem puncturedSpherePerturbation_cylindricalEndLift_of_pos
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} (hH : Periodic (H i) 1)
    (ha : a i ≠ 0) {z : ℂ} (hz : 0 < z.re) (x : M) (v : ℂ) :
    puncturedSpherePerturbation c a H Hout (c i + a i * zero.cylindricalEndLift z) x
        (a i * (deriv zero.cylindricalEndLift z * v)) =
      v.im * (smoothTransition (z.re - 1) * H i z.im x) := by
  have hlt : ‖c i + a i * zero.cylindricalEndLift z - c i‖ < ‖a i‖ / 2 := by
    simpa using norm_mul_cylindricalEndLift_zero_lt ha hz
  rw [puncturedSpherePerturbation_eq_inputEndPerturbation hsep hout hlt,
    inputEndPerturbation_cylindricalEndLift_apply hH ha]

/-- **The datum is `H i(t) dt` far out on each input end.** Under the hypotheses of
`puncturedSpherePerturbation_cylindricalEndLift_of_pos`, on the part `s ≥ 2` of the input end `i`
the pullback of the datum along its end lift sends a tangent vector `v` of the cylinder to
`Im v · H i(Im z)`. -/
theorem puncturedSpherePerturbation_cylindricalEndLift
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} (hH : Periodic (H i) 1)
    (ha : a i ≠ 0) {z : ℂ} (hz : 2 ≤ z.re) (x : M) (v : ℂ) :
    puncturedSpherePerturbation c a H Hout (c i + a i * zero.cylindricalEndLift z) x
        (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x := by
  rw [puncturedSpherePerturbation_cylindricalEndLift_of_pos hsep hout hH ha (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The datum on the output end.** If the discs `‖w - c i‖ < ‖a i‖ / 2` lie in the disc
`‖w‖ ≤ 2 exp (2π)`, then on the part `s ≤ -1` of the output end the pullback of the datum along
the end lift `φ_∞` is the continuation datum `β(-s - 1) Hout(t) dt`. -/
theorem puncturedSpherePerturbation_cylindricalEndLift_inf_of_le
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hH : Periodic Hout 1) {z : ℂ}
    (hz : z.re ≤ -1) (x : M) (v : ℂ) :
    puncturedSpherePerturbation c a H Hout (inf.cylindricalEndLift z) x
        (deriv inf.cylindricalEndLift z * v) =
      v.im * (smoothTransition (-z.re - 1) * Hout z.im x) := by
  have hnorm : 2 * Real.exp (2 * π) ≤ ‖inf.cylindricalEndLift z‖ := by
    simpa only [mul_one] using two_mul_exp_le_norm_cylindricalEndLift_inf (R := 1) hz
  rw [puncturedSpherePerturbation_eq_negativePlanePerturbation fun i => ?_,
    negativePlanePerturbation_cylindricalEndLift_apply hH]
  have h := norm_sub_norm_le (inf.cylindricalEndLift z) (c i)
  nlinarith [hout i, norm_nonneg (a i), exp_neg_two_pi_lt_one]

/-- **The datum is `Hout(t) dt` far out on the output end.** Under the hypothesis of
`puncturedSpherePerturbation_cylindricalEndLift_inf_of_le`, on the part `s ≤ -2` of the output end
the pullback of the datum along `φ_∞` sends a tangent vector `v` of the cylinder to
`Im v · Hout(Im z)`. -/
theorem puncturedSpherePerturbation_cylindricalEndLift_inf
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hH : Periodic Hout 1) {z : ℂ}
    (hz : z.re ≤ -2) (x : M) (v : ℂ) :
    puncturedSpherePerturbation c a H Hout (inf.cylindricalEndLift z) x
        (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x := by
  rw [puncturedSpherePerturbation_cylindricalEndLift_inf_of_le hout hH (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

open TauCeti.Complex (equivRealProdCLM_symm_realChart) in
/-- A perturbation which is `H_i(t) dt` beyond the height `T₀` on every input end and `Hout(t) dt`
beyond `T₀` on the output end agrees, at the points of the sphere off the truncation `Σ_R`,
`R ≥ max T₀ 2`, with the datum of the moving input ends built from the `H_i` and `Hout`. -/
theorem eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ R : ℝ}
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (c i + a i * zero.cylindricalEndLift z) x
      (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hR : max T₀ 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∈ movingEndsDomain c)
    (hzR : z ∉ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :
    K (Complex.equivRealProdCLM.symm z) =
      puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) := by
  obtain ⟨hR₀, hR₂⟩ := max_le_iff.1 hR
  refine eq_of_notMem_preimage_puncturedSphereTruncation ha (T := R)
    (f := fun z ↦ K (Complex.equivRealProdCLM.symm z))
    (f' := fun z ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z))
    (fun i ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hz hzR
  · -- Every tangent vector of the sphere is the image of a tangent vector of the input end.
    set w := Complex.equivRealProdCLM.symm ζ
    have hw : w.re = ζ.1 := by simp [w]
    funext x
    refine eq_of_forall_apply_mul_deriv_cylindricalEndLift (ha i) (q := zero) (z := w)
      fun v ↦ ?_
    rw [equivRealProdCLM_symm_realChart, hKin i w x v (by linarith),
      puncturedSpherePerturbation_cylindricalEndLift hsep hout (hH i) (ha i) (by linarith)]
  · -- The same on the output end.
    set w := Complex.equivRealProdCLM.symm (inf.endSign • ζ)
    have hw : w.re = -ζ.1 := by simp [w]
    funext x
    refine eq_of_forall_apply_mul_deriv_cylindricalEndLift one_ne_zero (q := inf) (z := w)
      fun v ↦ ?_
    rw [one_mul, positiveEndChart_apply, equivRealProdCLM_symm_endChart, hKout w x v (by linarith),
      puncturedSpherePerturbation_cylindricalEndLift_inf hout hHout (by linarith)]

open TauCeti.Complex (realChart) in
/-- On the part `s > 0` of the input end `i`, the datum of a sphere with moving input ends is the
continuation datum `β(s - 1) H_i(t) dt` in the coordinates of the end lift
`z ↦ c i + a i φ₀(z)`. -/
theorem perturbationPullback_realChart_puncturedSpherePerturbation
    {i : ι} (hH : Periodic (H i) 1) (ha : a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {w : ℝ × ℝ} (hw : 0 < w.1)
    (v : ℝ × ℝ) (x : M) :
    perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v w x =
      (Complex.equivRealProdCLM.symm v).im * (smoothTransition (w.1 - 1) * H i w.2 x) := by
  rw [perturbationPullback_realChart _ (hasDerivAt_add_mul_cylindricalEndLift _ _ _), mul_assoc,
    puncturedSpherePerturbation_cylindricalEndLift_of_pos hsep hout hH ha
      (by simpa using hw)]
  simp

open TauCeti.Complex (realChart) in
/-- On the part `s ≥ 2` of the input end `i`, the datum of a sphere with moving input ends is
`H_i(t) dt` in the coordinates of the end lift `z ↦ c i + a i φ₀(z)`. -/
theorem perturbationPullback_realChart_puncturedSpherePerturbation_of_two_le
    {i : ι} (hH : Periodic (H i) 1) (ha : a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (v : ℝ × ℝ) :
    perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ = fun x ↦ (Complex.equivRealProdCLM.symm v).im * H i ζ.2 x :=
  funext fun x ↦ by
    rw [perturbationPullback_realChart_puncturedSpherePerturbation hH ha hsep hout
      (by linarith) v x, smoothTransition.one_of_one_le (by linarith), one_mul]

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` lie in the disc `‖w‖ ≤ 2 exp (2π)`, then on the part
`s ≥ 2` of the output end, in the positive end chart `φ'_∞`, the datum of a sphere with moving
input ends is `H'(t) dt` for `H'(t, x) = -Hout(-t, x)`. -/
theorem perturbationPullback_positiveEndChart_inf_puncturedSpherePerturbation
    (hHout : Periodic Hout 1) (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (positiveEndChart inf)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ x =
      -((Complex.equivRealProdCLM.symm v).im * Hout (-ζ.2) x) := by
  have hre : (Complex.equivRealProdCLM.symm (inf.endSign • ζ)).re ≤ -2 := by
    simpa only [endSign_inf, Complex.equivRealProdCLM_symm_apply_re, Prod.smul_fst, smul_eq_mul,
      neg_one_mul, neg_le_neg_iff] using hζ
  simp only [perturbationPullback_positiveEndChart,
    perturbationPullback_endChart_eq_cylindricalEndLift,
    puncturedSpherePerturbation_cylindricalEndLift_inf hout hHout hre]
  simp

omit [Fintype ι] in
/-- If the centers lie in the disc `‖w‖ ≤ 2 exp (2π)`, then beyond `s = 1` the output end, in the
positive end chart `φ'_∞`, lies outside that disc, so it misses every center. -/
theorem equivRealProdCLM_symm_positiveEndChart_inf_ne
    (hc : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * π)) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) (j : ι) :
    Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ c j := by
  intro h
  have h₁ := norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
  rw [Prod.mk.eta, h] at h₁
  have : Real.exp (2 * π) < Real.exp (2 * π * ζ.1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  linarith [hc j]

omit [Fintype ι] in
/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, then beyond the height `1` every end chart `movingEndChart c a e`, of nonzero
scale for an input end, lies in the plane minus the centers. -/
theorem movingEndChart_mem_of_one_lt {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    movingEndChart c a e ζ ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun j ↦ by linarith [hout j, norm_nonneg (a j)]) hζ
  | some i =>
    rw [movingEndChart_some]
    exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i rfl)
      (zero_lt_one.trans hζ)

end Sphere

section Smooth

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The input end datum is smooth in its center and scale.** For a period-one Hamiltonian of
class `C^n` on `ℝ × M`, the input end datum is `C^n` jointly in the center `c`, the scale `a`, the
domain point `w` and the target point, at every point with `a ≠ 0` and `w ≠ c`. -/
theorem contMDiffAt_inputEndPerturbation {n : ℕ∞} {H : ℝ → M → ℝ} (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry H)) {c a w : ℂ} (ha : a ≠ 0)
    (hw : w ≠ c) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : (ℂ × ℂ) × (ℂ × M) => inputEndPerturbation p.1.1 p.1.2 H p.2.1 p.2.2)
      ((c, a), (w, x)) := by
  have hinv : ContDiffAt ℝ n (fun q : ℂ × ℂ => ContinuousLinearMap.mul ℝ ℂ q.2⁻¹) (c, a) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp (c, a)
      ((contDiffAt_inv ℝ ha).comp (c, a) contDiffAt_snd)
  have hmul : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) n
      (fun p : (ℂ × ℂ) × (ℂ × M) => ContinuousLinearMap.mul ℝ ℂ p.1.2⁻¹) ((c, a), (w, x)) :=
    ContMDiffAt.comp (g := fun q : ℂ × ℂ => ContinuousLinearMap.mul ℝ ℂ q.2⁻¹) (f := Prod.fst)
      ((c, a), (w, x)) hinv.contMDiffAt contMDiffAt_fst
  exact ((contMDiffAt_positivePlanePerturbation hH hHs
    (div_ne_zero (sub_ne_zero.2 hw) ha) x).comp ((c, a), (w, x))
    (contMDiffAt_sub_div_prodMk ha w x)).clm_comp hmul

variable {ι : Type*} [Fintype ι] {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}

/-- **The datum is smooth in the configuration.** For period-one Hamiltonians of class `C^n` on
`ℝ × M`, the perturbation datum is `C^n` jointly in the centers, the scales, the domain point and
the target point, at every configuration with nonzero scales and every domain point other than
the centers. Composing with a smooth path of configurations gives a smooth family of data. -/
theorem contMDiffAt_puncturedSpherePerturbation {n : ℕ∞} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry Hout)) {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {w : ℂ} (hw : ∀ i, w ≠ c i) (x : M) :
    ContMDiffAt (𝓘(ℝ, (ι → ℂ) × (ι → ℂ)).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ((ι → ℂ) × (ι → ℂ)) × (ℂ × M) =>
        puncturedSpherePerturbation p.1.1 p.1.2 H Hout p.2.1 p.2.2) ((c, a), (w, x)) := by
  simp only [puncturedSpherePerturbation_def]
  refine (contMDiffAt_finsetSum fun i _ => ?_).add
    ((contMDiff_negativePlanePerturbation hHout hHouts).contMDiffAt.comp _ contMDiffAt_snd)
  exact (contMDiffAt_inputEndPerturbation (hH i) (hHs i) (ha i) (hw i) x).comp ((c, a), (w, x))
    (contMDiff_apply_prodMk i).contMDiffAt

/-- Off the centers of the input ends, for period-one Hamiltonians of class `C^n` and nonzero
scales, the components of the datum are `C^n` jointly in the domain point, in real coordinates,
and the target point. -/
theorem contMDiffAt_uncurry_puncturedSpherePerturbation {n : ℕ∞} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry Hout)) {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) (x : M)
    (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦
        puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x v) (z, x) := by
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I)
      (𝓘(ℝ, (ι → ℂ) × (ι → ℂ)).prod (𝓘(ℝ, ℂ).prod I)) n
      (fun p : (ℝ × ℝ) × M ↦ ((c, a), (Complex.equivRealProdCLM.symm p.1, p.2))) (z, x) :=
    contMDiffAt_const.prodMk
      ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _
        contMDiffAt_fst).prodMk contMDiffAt_snd)
  exact ((contMDiffAt_puncturedSpherePerturbation hH hHs hHout hHouts ha hz x).comp (z, x)
    hφ).clm_apply contMDiffAt_const

/-- Along a `C^n` family of configurations `p ↦ (c p, a p)` of input ends on an open set `U` of a
normed space of parameters, the points `(p, z)` with `p ∈ U`, nonzero scales and `z` off the centers
form an open set, on which the components of the datum of the sphere with moving input ends are
`C^n` jointly in `(p, z)` and the point of `M`. -/
theorem isOpen_and_contMDiffAt_puncturedSpherePerturbation {n : ℕ∞} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry Hout)) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {c a : P → ι → ℂ} {U : Set P} (hU : IsOpen U)
    (hc : ContDiffOn ℝ n c U) (ha : ContDiffOn ℝ n a U) :
    IsOpen {q : P × (ℝ × ℝ) | q.1 ∈ U ∧ (∀ i, a q.1 i ≠ 0) ∧
      ∀ i, Complex.equivRealProdCLM.symm q.2 ≠ c q.1 i} ∧
    ∀ (w : ℂ), ∀ q ∈ {q : P × (ℝ × ℝ) | q.1 ∈ U ∧ (∀ i, a q.1 i ≠ 0) ∧
      ∀ i, Complex.equivRealProdCLM.symm q.2 ≠ c q.1 i}, ∀ x : M,
      ContMDiffAt (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ) n
        (uncurry fun (q : P × (ℝ × ℝ)) x ↦
          puncturedSpherePerturbation (c q.1) (a q.1) H Hout (Complex.equivRealProdCLM.symm q.2)
            x w)
        (q, x) := by
  set S := {q : P × (ℝ × ℝ) | q.1 ∈ U ∧ (∀ i, a q.1 i ≠ 0) ∧
    ∀ i, Complex.equivRealProdCLM.symm q.2 ≠ c q.1 i}
  have hSo : IsOpen S := by
    have hO : IsOpen {r : ((ι → ℂ) × (ι → ℂ)) × ℂ | (∀ i, r.1.2 i ≠ 0) ∧ ∀ i, r.2 ≠ r.1.1 i} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (by fun_prop) (by fun_prop))
    have hcont : ContinuousOn
        (fun q : P × (ℝ × ℝ) ↦ ((c q.1, a q.1), Complex.equivRealProdCLM.symm q.2)) (U ×ˢ univ) :=
      ((hc.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (ha.continuousOn.comp continuousOn_fst mapsTo_fst_prod)).prodMk
        (by fun_prop : Continuous fun q : P × (ℝ × ℝ) ↦
          Complex.equivRealProdCLM.symm q.2).continuousOn
    convert hcont.isOpen_inter_preimage (hU.prod isOpen_univ) hO using 1
    ext q
    simp [S]
  refine ⟨hSo, fun w q hq x ↦ ?_⟩
  have hfst : ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ, P) n
      (fun y : (P × (ℝ × ℝ)) × M ↦ y.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have hcq := (hc.contDiffAt (hU.mem_nhds hq.1)).contMDiffAt.comp (q, x) hfst.contMDiffAt
  have haq := (ha.contDiffAt (hU.mem_nhds hq.1)).contMDiffAt.comp (q, x) hfst.contMDiffAt
  have hg : ContMDiffAt (𝓘(ℝ, P × (ℝ × ℝ)).prod I)
      (𝓘(ℝ, (ι → ℂ) × (ι → ℂ)).prod (𝓘(ℝ, ℂ).prod I)) n
      (fun y : (P × (ℝ × ℝ)) × M ↦
        ((c y.1.1, a y.1.1), (Complex.equivRealProdCLM.symm y.1.2, y.2))) (q, x) :=
    (hcq.prodMk_space haq).prodMk
      ((((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp
        contMDiff_fst).contMDiffAt).prodMk contMDiffAt_snd)
  exact ((contMDiffAt_puncturedSpherePerturbation hH hHs hHout hHouts hq.2.1 hq.2.2 x).comp (q, x)
    hg).clm_apply contMDiffAt_const

/-- Off the centers of the input ends, the components of the datum of period-one `C¹`
Hamiltonians on a manifold are differentiable in the domain point, in real coordinates, for
nonzero scales. -/
theorem differentiableAt_puncturedSpherePerturbation_domain (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) (x : M)
    (v : ℂ) :
    DifferentiableAt ℝ
      (fun z' ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z') x v)
      z := by
  have h := (contMDiffAt_uncurry_puncturedSpherePerturbation hH hHs hHout hHouts ha hz x v).comp z
    (f := fun z' : ℝ × ℝ ↦ (z', x)) (contMDiffAt_id.prodMk contMDiffAt_const)
  exact h.contDiffAt.differentiableAt one_ne_zero

end Smooth

section SmoothProd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At points other than its center, the input end datum is `C^n` jointly in the domain point and
the target point, for a period-one `C^n` Hamiltonian. -/
theorem contDiffAt_inputEndPerturbation_prod {n : ℕ∞} {H : ℝ → V → ℝ} (hH : Periodic H 1)
    (hHs : ContDiff ℝ n (uncurry H)) {c a w : ℂ} (ha : a ≠ 0) (hw : w ≠ c) (x : V) :
    ContDiffAt ℝ n (fun p : ℂ × V => inputEndPerturbation c a H p.1 p.2) (w, x) := by
  have h := (contMDiffAt_inputEndPerturbation hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) ha hw x).comp (w, x)
    (f := fun p : ℂ × V => ((c, a), p)) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact (contMDiffAt_prod_modelWithCornersSelf_iff.1 h).contDiffAt

/-- At points other than the centers, the perturbation datum is `C^n` jointly in the domain point
and the target point, for period-one `C^n` Hamiltonians and nonzero scales. -/
theorem contDiffAt_puncturedSpherePerturbation_prod {ι : Type*} [Fintype ι] {n : ℕ∞}
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ n (uncurry Hout)) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0) {w : ℂ}
    (hw : ∀ i, w ≠ c i) (x : V) :
    ContDiffAt ℝ n (fun p : ℂ × V => puncturedSpherePerturbation c a H Hout p.1 p.2) (w, x) := by
  have h := (contMDiffAt_puncturedSpherePerturbation hH
    (fun i => contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha hw x).comp (w, x)
    (f := fun p : ℂ × V => ((c, a), p)) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact (contMDiffAt_prod_modelWithCornersSelf_iff.1 h).contDiffAt

/-- Off the centers of the input ends, the components of the datum are `C^n` jointly in the domain
point, in real coordinates, and the target point, for period-one `C^n` Hamiltonians and nonzero
scales. -/
theorem contDiffAt_uncurry_puncturedSpherePerturbation {ι : Type*} [Fintype ι] {n : ℕ∞}
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ n (uncurry Hout)) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦
        puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x v) (z, x) :=
  ((contDiffAt_puncturedSpherePerturbation_prod hH hHs hHout hHouts ha hz x).comp
    (f := fun p : (ℝ × ℝ) × V ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x)
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt).clm_apply contDiffAt_const

/-- For a family of configurations `p ↦ (c p, a p)` over a normed space of parameters, the
perturbation datum is `C^n` jointly in the parameter, the domain point and the target point, at
parameters where the family is `C^n` and the scales do not vanish, and at domain points other than
the centers. -/
theorem contDiffAt_puncturedSpherePerturbation_comp {ι : Type*} [Fintype ι] {n : ℕ∞}
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ n (uncurry Hout)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c a : P → ι → ℂ} {p : P} (hc : ContDiffAt ℝ n c p) (ha : ContDiffAt ℝ n a p)
    (ha₀ : ∀ i, a p i ≠ 0) {w : ℂ} (hw : ∀ i, w ≠ c p i) (x : V) :
    ContDiffAt ℝ n
      (fun q : P × (ℂ × V) => puncturedSpherePerturbation (c q.1) (a q.1) H Hout q.2.1 q.2.2)
      (p, (w, x)) := by
  have hg : ContMDiffAt 𝓘(ℝ, P × (ℂ × V)) (𝓘(ℝ, (ι → ℂ) × (ι → ℂ)).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V)))
      n (fun q : P × (ℂ × V) => ((c q.1, a q.1), (q.2.1, q.2.2))) (p, (w, x)) :=
    ((hc.comp (p, (w, x)) contDiffAt_fst).prodMk
      (ha.comp (p, (w, x)) contDiffAt_fst)).contMDiffAt.prodMk
      ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
        (contDiff_snd.comp contDiff_snd).contMDiff).contMDiffAt
  exact ((contMDiffAt_puncturedSpherePerturbation hH
    (fun i => contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha₀ hw x).comp (p, (w, x))
    hg).contDiffAt

end SmoothProd

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory
open TauCeti.Complex (realChart realChart_apply contDiff_realChart realChart_injective)

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

variable {H : ℝ → M → ℝ} {c a : ℂ}

/-- Off its center, the components of the input end datum of a `C¹` Hamiltonian on a manifold are
differentiable in the domain point. -/
private theorem differentiableAt_inputEndPerturbation_domain (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (ha : a ≠ 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) (x : M) (v : ℂ) :
    DifferentiableAt ℝ
      (fun z' ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z') x v) z := by
  have hK : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (fun w ↦ inputEndPerturbation c a H w x)
      (Complex.equivRealProdCLM.symm z) :=
    (contMDiffAt_inputEndPerturbation (n := 1) hH hHs ha hz x).comp
      (f := fun w : ℂ ↦ ((c, a), (w, x))) _
      (contMDiffAt_const.prodMk (contMDiffAt_id.prodMk contMDiffAt_const))
  exact ((hK.contDiffAt.differentiableAt one_ne_zero).comp z
    Complex.equivRealProdCLM.symm.differentiableAt).clm_apply (differentiableAt_const v)

/-- Off its center, the components of the input end datum of a `C¹` Hamiltonian on a manifold are
differentiable in the target point. -/
private theorem mdifferentiableAt_inputEndPerturbation_target (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (ha : a ≠ 0) {w : ℂ} (hw : w ≠ c)
    (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ inputEndPerturbation c a H w y v) x :=
  (((contMDiffAt_inputEndPerturbation (n := 1) hH hHs ha hw x).comp
    (f := fun y : M ↦ ((c, a), (w, y))) x
    (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))).clm_apply
    contMDiffAt_const).mdifferentiableAt one_ne_zero

variable [IsManifold I (⊤ : ℕ∞) M]

/-- On the image under the affine chart of the plane without its origin, the integrated curvature
of the input end datum is that of the positive plane datum of `H`, along the reparametrized map,
for a manifold target. -/
private theorem setLIntegral_image_enorm_hamiltonianCurvature_inputEndPerturbation
    (ω : SmoothTwoForm I M) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (ha : a ≠ 0) (u : ℝ × ℝ → M) :
    ∫⁻ z in realChart (c + a * ·) '' {z | Complex.equivRealProdCLM.symm z ≠ 0},
      ‖ω.hamiltonianCurvature
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ =
      ∫⁻ w in {z | Complex.equivRealProdCLM.symm z ≠ 0}, ‖ω.hamiltonianCurvature
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) w
        ((u ∘ realChart (c + a * ·)) w)‖ₑ := by
  set S := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0}
  have hSm : MeasurableSet S :=
    (measurableSet_singleton 0).compl.preimage Complex.equivRealProdCLM.symm.continuous.measurable
  -- The affine chart maps `S` off the center, where the datum is differentiable.
  have hc {w : ℝ × ℝ} (hw : w ∈ S) :
      Complex.equivRealProdCLM.symm (realChart (c + a * ·) w) ≠ c := by
    rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact fun h => hw (by simpa [ha] using h)
  -- The pullback of the datum along the affine chart is the positive plane datum.
  have hpull (v : ℝ × ℝ) : perturbationPullback (realChart (c + a * ·))
      (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      fun w x ↦ positivePlanePerturbation H (Complex.equivRealProdCLM.symm w) x
        (Complex.equivRealProdCLM.symm v) := by
    funext w x
    rw [perturbationPullback_realChart _
      (by simpa using ((hasDerivAt_id _).const_mul a).const_add c), inputEndPerturbation_add_mul ha]
  rw [ω.lintegral_enorm_hamiltonianCurvature_image hSm
    (realChart_injective fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)).injOn
    (fun w _ ↦ (contDiff_realChart (by fun_prop)).contDiffAt)
    (fun w hw ↦ differentiableAt_inputEndPerturbation_domain hH hHs ha (hc hw) _ 1)
    (fun w hw ↦ differentiableAt_inputEndPerturbation_domain hH hHs ha (hc hw) _ Complex.I)
    (fun w hw ↦ mdifferentiableAt_inputEndPerturbation_target hH hHs ha (hc hw) _ 1)
    (fun w hw ↦ mdifferentiableAt_inputEndPerturbation_target hH hHs ha (hc hw) _ Complex.I),
    hpull, hpull, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag]
  rfl

/-- **The integrated curvature of an input end datum, for a manifold target.** Let `K` be the
input end datum with center `c` and nonzero scale `a` of a period-one `C¹` Hamiltonian `H` on a
manifold `M` with a two-form `ω`, with `|H| ≤ B`, and write its components in the global
coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map
`u` into `M`, the integral of `|R_K(z, u(z))|` over the plane is at most `B`, whatever the center
and the scale. -/
theorem lintegral_enorm_hamiltonianCurvature_inputEndPerturbation_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (ha : a ≠ 0)
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  -- The plane is, up to the center `c`, the image under the affine chart of `ℂ ∖ {0}`.
  have hcover : univ ⊆ realChart (c + a * ·) '' {z | Complex.equivRealProdCLM.symm z ≠ 0} ∪
      {Complex.equivRealProdCLM c} := by
    intro z _
    by_cases h : Complex.equivRealProdCLM.symm z = c
    · exact Or.inr (by simp [← h])
    · refine Or.inl ⟨Complex.equivRealProdCLM ((Complex.equivRealProdCLM.symm z - c) / a), ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]
        exact div_ne_zero (sub_ne_zero.2 h) ha
      · rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply, mul_div_cancel₀ _ ha,
          add_sub_cancel, ContinuousLinearEquiv.apply_symm_apply]
  have hN : volume ({Complex.equivRealProdCLM c} : Set (ℝ × ℝ)) = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Set.toFinite _).measure_zero _
  calc _ = ∫⁻ z in univ, ‖ω.hamiltonianCurvature
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ := (setLIntegral_univ _).symm
    _ ≤ _ := lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by rw [setLIntegral_measure_zero _ _ hN, add_zero,
        setLIntegral_image_enorm_hamiltonianCurvature_inputEndPerturbation ω hH hHs ha u]
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := ω.lintegral_enorm_hamiltonianCurvature_positivePlanePerturbation_le hH hHs hB
        (u ∘ realChart (c + a * ·))

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}

/-- **The integrated curvature on a sphere with moving input ends is bounded uniformly in the
configuration, for a manifold target.** Let the input ends have period-one `C¹` Hamiltonians `H i`
on a manifold `M` with a two-form `ω`, with `|H i| ≤ B i`, nonzero scales `a i` and centers `c i`,
such that the supports `‖w - c i‖ < ‖a i‖ exp (-2π) / 2` of the input end data are pairwise
disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, and let the output end have a period-one `C¹`
Hamiltonian `Hout` with `|Hout| ≤ Bout`. Write the components of the datum `K` in the global
coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map
`u` into `M`, the integral of `|R_K(z, u(z))|` over the plane is at most `∑ i, B i + Bout`. -/
theorem lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le
    (ω : SmoothTwoForm I M) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j =>
      ‖a i‖ * Real.exp (-(2 * π)) / 2 + ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ}
    {Bout : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z)‖ₑ ≤ ∑ i, ENNReal.ofReal (B i) + ENNReal.ofReal Bout := by
  classical
  -- The plane is covered, up to the boundary circles `N` of the supports of the input end data,
  -- by these supports `D i`, on each of which the datum is the datum of that end, and the open
  -- set `O` off them, on which it is the output datum.
  set r : ι → ℝ := fun i ↦ ‖a i‖ * Real.exp (-(2 * π)) / 2
  set f : ℝ × ℝ → ENNReal := fun z ↦ ‖ω.hamiltonianCurvature
    (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
      Complex.I) z (u z)‖ₑ
  set D : ι → Set (ℝ × ℝ) := fun i ↦ {z | ‖Complex.equivRealProdCLM.symm z - c i‖ < r i}
  set O : Set (ℝ × ℝ) := {z | ∀ i, r i < ‖Complex.equivRealProdCLM.symm z - c i‖}
  set N : Set (ℝ × ℝ) :=
    ⋃ i, Complex.equivRealProdCLM.symm ⁻¹' Metric.sphere (c i) (r i)
  have hDo (i : ι) : IsOpen (D i) := isOpen_lt (by fun_prop) continuous_const
  have hOo : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)
  have hcover : univ ⊆ ((⋃ i, D i) ∪ O) ∪ N := by
    intro z _
    by_cases h : ∃ i, z ∈ D i
    · exact Or.inl (Or.inl (mem_iUnion.2 h))
    by_cases h' : ∃ i, ‖Complex.equivRealProdCLM.symm z - c i‖ = r i
    · obtain ⟨i, hi⟩ := h'
      exact Or.inr (mem_iUnion.2 ⟨i, by simpa [dist_eq_norm] using hi⟩)
    · exact Or.inl (Or.inr fun i ↦ lt_of_le_of_ne (not_lt.1 (not_exists.1 h i))
        fun hi ↦ h' ⟨i, hi.symm⟩)
  have hN : volume N = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hpre := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      (s := Metric.sphere (c i) (r i)) Metric.isClosed_sphere.measurableSet.nullMeasurableSet
    exact hpre.trans (Measure.addHaar_sphere volume (c i) (r i))
  -- Perturbation data that agree on an open set have the same integrated curvature over it.
  have hcongr {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K : ℂ → M → ℂ →L[ℝ] ℝ}
      (hK : ∀ z ∈ U, ∀ x, puncturedSpherePerturbation c a H Hout
        (Complex.equivRealProdCLM.symm z) x = K (Complex.equivRealProdCLM.symm z) x) :
      ∫⁻ z in U, f z = ∫⁻ z in U, ‖ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ :=
    setLIntegral_congr_fun hU.measurableSet fun z hz ↦ by
      have hev := Filter.eventually_of_mem (hU.mem_nhds hz) hK
      refine congrArg (‖·‖ₑ)
        (congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq ?_ ?_) (u z)) <;>
      exact hev.mono fun z' hz' ↦ funext fun x ↦ by simp only [hz' x]
  have hD (i : ι) : ∫⁻ z in D i, f z ≤ ENNReal.ofReal (B i) :=
    (hcongr (hDo i) fun z hz x ↦
      puncturedSpherePerturbation_eq_inputEndPerturbation_of_norm_sub_lt
        (r := r) (fun _ ↦ le_rfl) hsep hout hz x).trans_le
      ((setLIntegral_le_lintegral _ _).trans
        (lintegral_enorm_hamiltonianCurvature_inputEndPerturbation_le ω (hH i) (hHs i) (ha i)
          (hB i) u))
  have hO : ∫⁻ z in O, f z ≤ ENNReal.ofReal Bout :=
    (hcongr hOo fun z hz x ↦
      puncturedSpherePerturbation_eq_negativePlanePerturbation (fun i ↦ (hz i).le) x).trans_le
      ((setLIntegral_le_lintegral _ _).trans
        (lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le ω hHout hHouts hBout
          u))
  calc ∫⁻ z, f z = ∫⁻ z in univ, f z := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ z in ((⋃ i, D i) ∪ O) ∪ N, f z := lintegral_mono_set hcover
    _ ≤ (∫⁻ z in (⋃ i, D i) ∪ O, f z) + ∫⁻ z in N, f z := lintegral_union_le _ _ _
    _ = ∫⁻ z in (⋃ i, D i) ∪ O, f z := by rw [setLIntegral_measure_zero _ _ hN, add_zero]
    _ ≤ (∫⁻ z in ⋃ i, D i, f z) + ∫⁻ z in O, f z := lintegral_union_le _ _ _
    _ ≤ (∑' i, ∫⁻ z in D i, f z) + ∫⁻ z in O, f z := by
        gcongr
        exact lintegral_iUnion_le _ _
    _ = (∑ i, ∫⁻ z in D i, f z) + ∫⁻ z in O, f z := by rw [tsum_fintype]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ ↦ hD i) hO

/-- **The integrated curvature on a sphere with moving input ends is bounded.** Let `K` be the
datum `puncturedSpherePerturbation c a H Hout` of input ends with centers `c i`, nonzero scales
`a i` and period-one `C¹` Hamiltonians `H i`, and of the output end at `∞` with the period-one
`C¹` Hamiltonian `Hout`, and suppose the supports `‖w - c i‖ < ‖a i‖ exp (-2π) / 2` of the input
end data are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`. If `|H i| ≤ B i`
and `|Hout| ≤ Bout`, then along any map `u` the integral of the curvature over any set is at most
`∑ i, B i + Bout` in absolute value, uniformly in the configuration of the input ends. -/
theorem abs_setIntegral_hamiltonianCurvature_puncturedSpherePerturbation_le
    (ω : SmoothTwoForm I M) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j =>
      ‖a i‖ * Real.exp (-(2 * π)) / 2 + ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ}
    {Bout : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (u : ℝ × ℝ → M) (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z)| ≤ ∑ i, B i + Bout := by
  have hB₀ (i : ι) : 0 ≤ B i := (abs_nonneg _).trans (hB i 0 (u 0))
  have hBout₀ : 0 ≤ Bout := (abs_nonneg _).trans (hBout 0 (u 0))
  have hsum₀ : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ ↦ hB₀ i
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hsum₀ hBout₀), ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_add hsum₀ hBout₀, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hB₀ i]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le hH hHs hHout hHouts ha
      hsep hout hB hBout u))

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {H : ℝ → V → ℝ} {c a : ℂ}

variable [FiniteDimensional ℝ V]

/-- **The integrated curvature of an input end datum.** Let `K` be the input end datum with center
`c` and nonzero scale `a` of a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, with components
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`. Then for
every map `u` into the target, the integral of `|R_K(z, u(z))|` over the plane is at most `B`,
whatever the center and the scale. -/
theorem lintegral_enorm_hamiltonianCurvature_inputEndPerturbation_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) (ha : a ≠ 0) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ inputEndPerturbation c a H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal B := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_inputEndPerturbation_le hH
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) ha hB u

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}

/-- **The integrated curvature on a sphere with moving input ends is bounded uniformly in the
configuration.** Let the input ends have period-one `C¹` Hamiltonians `H i` with `|H i| ≤ B i`,
nonzero scales `a i` and centers `c i`, such that the supports `‖w - c i‖ < ‖a i‖ exp (-2π) / 2`
of the input end data are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, and let the
output end have a period-one `C¹` Hamiltonian `Hout` with `|Hout| ≤ Bout`. Write the components of
the datum `K` in the global coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and
`K_t(z) = K(z)(i)`. Then for every map `u` into the target, the integral of `|R_K(z, u(z))|` over
the plane is at most `∑ i, B i + Bout`. -/
theorem lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le
    (ω : SymplecticForm V) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j =>
      ‖a i‖ * Real.exp (-(2 * π)) / 2 + ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ 2 * Real.exp (2 * π)) {B : ι → ℝ}
    {Bout : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z)‖ₑ ≤ ∑ i, ENNReal.ofReal (B i) + ENNReal.ofReal Bout := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le
    hH (fun i ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs i).contMDiff) hHout
    (contMDiff_prod_modelWithCornersSelf_iff.2 hHouts.contMDiff) ha hsep hout hB hBout u

end TauCeti.SymplecticForm
