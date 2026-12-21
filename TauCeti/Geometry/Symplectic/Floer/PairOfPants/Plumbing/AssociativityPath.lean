/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.MovingEnds
public import TauCeti.Topology.Separation.Hausdorff

/-!
# A path of moving-end configurations between the two associativity compositions

The associativity of the pair-of-pants product compares `(a ⋆ b) ⋆ c` with `a ⋆ (b ⋆ c)`. Each
composition is a plumbed four-punctured sphere, and with the Hamiltonian of its neck switched off
its datum is a datum on a sphere with three moving input ends
(`TauCeti.Floer.plumbedPerturbation_update_zero_eq_puncturedSpherePerturbation`). Write
`f = exp (-2πL) / 4` for the plumbing factor of the neck length `L`. Labelling the inputs
`a`, `b`, `c` in this order, the two configurations of centers and scales are

* for `(a ⋆ b) ⋆ c`: `a` at `0` with scale `f`, `b` at `f` with scale `-f`, `c` at `1` with
  scale `-1`;
* for `a ⋆ (b ⋆ c)`: `a` at `0` with scale `1`, `b` at `1` with scale `-f`, `c` at `1 - f` with
  scale `f`.

In the first, `a` and `b` sit on the small affine copy `w ↦ f w` of the pair of pants; in the
second, `b` and `c` sit on the copy `w ↦ 1 - f w`. This file joins the two by an explicit smooth
path of configurations `τ ↦ (associativityCenter f τ, associativityScale f τ)`, constant for
`τ ≤ 0` and for `τ ≥ 1`. On the eight intervals `[k/8, (k+1)/8]` it moves one center or one scale
along a segment, reparametrized by the smooth transition `β(8τ - k)`:

1. the scale of `c` shrinks from `-1` to `-f`;
2. `c` moves up from `1` to `1 + i`;
3. `b` moves along the real axis from `f` to `1`, passing under `c`;
4. `c` moves left to `1 - f + i`;
5. and 6. the scale of `c` turns from `-f` through `i f` to `f`, avoiding `0`;
7. `c` moves down to `1 - f`;
8. the scale of `a` grows from `f` to `1`.

For `0 ≤ f` and `3 f ≤ 1`, which holds for every neck length `L ≥ 0`, along the whole path the
discs `‖w - c_i‖ < ‖a_i‖ / 2` of the three input ends are pairwise disjoint
(`TauCeti.Floer.pairwise_add_le_norm_associativityCenter_sub`) and lie in the disc
`‖w‖ ≤ 2 exp (2π)` on which the output datum vanishes
(`TauCeti.Floer.norm_associativityCenter_add_le`); the centers themselves lie in the disc
`‖w‖ ≤ 3 / 2` (`TauCeti.Floer.norm_associativityCenter_le`). For `0 < f` the scales do not vanish
(`TauCeti.Floer.associativityScale_ne_zero`). The same holds for the smaller discs
`‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` on which the input data are supported
(`TauCeti.Floer.pairwise_mul_exp_add_le_norm_associativityCenter_sub`,
`TauCeti.Floer.norm_associativityCenter_add_mul_exp_le`), the separation hypotheses of the data
on spheres with moving input ends. The pairs `(τ, z)` with `z` off the centers form an open set
(`TauCeti.Floer.isOpen_setOf_forall_ne_associativityCenter`). Therefore the data
`K_τ = puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H Hout`
form a family that is smooth jointly in `f` and `τ`
(`TauCeti.Floer.contMDiffAt_puncturedSpherePerturbation_associativity`), which is `H_i(t) dt` far
out on each input end and `Hout(t) dt` far out on the output end at every `τ`
(`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift`,
`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift_inf`), and whose integrated curvature
along any map into a manifold is bounded uniformly in `τ`
(`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_associativity_le`).
For the plumbing factor `f = exp (-2πL) / 4` of a neck length `L`, the configuration at `τ ≤ 0` is
that of the plumbed sphere of `(a ⋆ b) ⋆ c`
(`TauCeti.Floer.associativityCenter_eq_plumbingMap_of_nonpos`,
`TauCeti.Floer.associativityScale_eq_plumbingFactor_of_nonpos`), and at `τ ≥ 1`, with the inputs
relabelled by `finRotate 3`, that of `a ⋆ (b ⋆ c)`
(`TauCeti.Floer.associativityCenter_comp_finRotate_of_one_le`,
`TauCeti.Floer.associativityScale_comp_finRotate_of_one_le`). In particular the input discs of
both plumbed spheres are separated (`TauCeti.Floer.pairwise_mul_exp_add_le_norm_plumbingMap_sub`,
`TauCeti.Floer.norm_plumbingMap_add_mul_exp_le`). So at `τ ≤ 0` the datum is the plumbed
datum of `(a ⋆ b) ⋆ c` with the neck switched off
(`TauCeti.Floer.puncturedSpherePerturbation_associativity_of_nonpos`), and at `τ ≥ 1` that of
`a ⋆ (b ⋆ c)` (`TauCeti.Floer.puncturedSpherePerturbation_associativity_of_one_le`).

Concatenated with the families `λ ↦ K_λ` that switch the neck Hamiltonian back on at either end
(`TauCeti.Floer.plumbedPerturbation_update_smul`), this path joins the plumbed data of the two
compositions through Floer data with the same end Hamiltonians. The end data of the two pairs of
pants of each composition, read off from the input, output and neck data, are
`TauCeti.Floer.associativityLeftInserted`, `TauCeti.Floer.associativityLeftReceiving`,
`TauCeti.Floer.associativityRightInserted` and `TauCeti.Floer.associativityRightReceiving`; they
take values in any type, such as Hamiltonians or almost complex structures.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Sections 9 and 10, on
  families of punctured surfaces with cylindrical ends and consistent perturbation data over them.
-/

public noncomputable section

open Set Real Manifold Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*}

/-! ### The path of configurations -/

section Path

variable {f τ : ℝ}

/-- **The centers along the associativity path.** The input `a` stays at `0`; `b` moves from `f`
to `1` during the third eighth of the path; `c` moves from `1` up to `1 + i`, left to
`1 - f + i`, and down to `1 - f`, during the second, fourth and seventh eighths. -/
def associativityCenter (f τ : ℝ) : Fin 3 → ℂ :=
  ![0, ((f + (1 - f) * smoothTransition (8 * τ - 2) : ℝ) : ℂ),
    ((1 - f * smoothTransition (8 * τ - 3) : ℝ) : ℂ) +
      ((smoothTransition (8 * τ - 1) - smoothTransition (8 * τ - 6) : ℝ) : ℂ) * Complex.I]

/-- **The scales along the associativity path.** The scale of `b` is `-f` throughout; the scale
of `c` shrinks from `-1` to `-f` during the first eighth of the path and turns through `i f` to
`f` during the fifth and sixth; the scale of `a` grows from `f` to `1` during the last eighth. -/
def associativityScale (f τ : ℝ) : Fin 3 → ℂ :=
  ![((f + (1 - f) * smoothTransition (8 * τ - 7) : ℝ) : ℂ), -(f : ℂ),
    ((-1 + (1 - f) * smoothTransition (8 * τ) + f * smoothTransition (8 * τ - 4) +
        f * smoothTransition (8 * τ - 5) : ℝ) : ℂ) +
      ((f * smoothTransition (8 * τ - 4) - f * smoothTransition (8 * τ - 5) : ℝ) : ℂ) * Complex.I]

@[simp] theorem associativityCenter_zero (f τ : ℝ) : associativityCenter f τ 0 = 0 :=
  (rfl)

theorem associativityCenter_one (f τ : ℝ) :
    associativityCenter f τ 1 = ((f + (1 - f) * smoothTransition (8 * τ - 2) : ℝ) : ℂ) :=
  (rfl)

theorem associativityCenter_two (f τ : ℝ) :
    associativityCenter f τ 2 = ((1 - f * smoothTransition (8 * τ - 3) : ℝ) : ℂ) +
      ((smoothTransition (8 * τ - 1) - smoothTransition (8 * τ - 6) : ℝ) : ℂ) * Complex.I :=
  (rfl)

theorem associativityScale_zero (f τ : ℝ) :
    associativityScale f τ 0 = ((f + (1 - f) * smoothTransition (8 * τ - 7) : ℝ) : ℂ) :=
  (rfl)

@[simp] theorem associativityScale_one (f τ : ℝ) : associativityScale f τ 1 = -(f : ℂ) :=
  (rfl)

theorem associativityScale_two (f τ : ℝ) :
    associativityScale f τ 2 = ((-1 + (1 - f) * smoothTransition (8 * τ) +
        f * smoothTransition (8 * τ - 4) + f * smoothTransition (8 * τ - 5) : ℝ) : ℂ) +
      ((f * smoothTransition (8 * τ - 4) - f * smoothTransition (8 * τ - 5) : ℝ) : ℂ) *
        Complex.I :=
  (rfl)

@[simp] theorem associativityCenter_one_re (f τ : ℝ) :
    (associativityCenter f τ 1).re = f + (1 - f) * smoothTransition (8 * τ - 2) := by
  simp [associativityCenter_one]

@[simp] theorem associativityCenter_one_im (f τ : ℝ) : (associativityCenter f τ 1).im = 0 := by
  simp [associativityCenter_one]

@[simp] theorem associativityCenter_two_re (f τ : ℝ) :
    (associativityCenter f τ 2).re = 1 - f * smoothTransition (8 * τ - 3) := by
  simp [associativityCenter_two]

@[simp] theorem associativityCenter_two_im (f τ : ℝ) :
    (associativityCenter f τ 2).im =
      smoothTransition (8 * τ - 1) - smoothTransition (8 * τ - 6) := by
  simp [associativityCenter_two]

@[simp] theorem associativityScale_two_re (f τ : ℝ) :
    (associativityScale f τ 2).re = -1 + (1 - f) * smoothTransition (8 * τ) +
      f * smoothTransition (8 * τ - 4) + f * smoothTransition (8 * τ - 5) := by
  simp [associativityScale_two]

@[simp] theorem associativityScale_two_im (f τ : ℝ) :
    (associativityScale f τ 2).im = f * smoothTransition (8 * τ - 4) -
      f * smoothTransition (8 * τ - 5) := by
  simp [associativityScale_two]

/-- The transition of the `k`-th eighth vanishes before it starts. -/
private theorem stage_eq_zero {k : ℝ} (h : 8 * τ ≤ k) : smoothTransition (8 * τ - k) = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The transition of the `k`-th eighth is `1` after it ends. -/
private theorem stage_eq_one {k : ℝ} (h : k + 1 ≤ 8 * τ) : smoothTransition (8 * τ - k) = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The transition of the first eighth vanishes before it starts. -/
private theorem stage_zero_eq_zero (h : 8 * τ ≤ 0) : smoothTransition (8 * τ) = 0 :=
  smoothTransition.zero_of_nonpos h

/-- The transition of the first eighth is `1` after it ends. -/
private theorem stage_zero_eq_one (h : 1 ≤ 8 * τ) : smoothTransition (8 * τ) = 1 :=
  smoothTransition.one_of_one_le h

/-- **The path starts at the configuration of `(a ⋆ b) ⋆ c`.** -/
theorem associativityCenter_of_nonpos (hτ : τ ≤ 0) :
    associativityCenter f τ = ![0, (f : ℂ), 1] := by
  funext i
  fin_cases i
  · simp
  · simp [associativityCenter_one, stage_eq_zero (show 8 * τ ≤ 2 by linarith)]
  · simp [associativityCenter_two, stage_eq_zero (show 8 * τ ≤ 1 by linarith),
      stage_eq_zero (show 8 * τ ≤ 3 by linarith), stage_eq_zero (show 8 * τ ≤ 6 by linarith)]

/-- **The path starts at the configuration of `(a ⋆ b) ⋆ c`.** -/
theorem associativityScale_of_nonpos (hτ : τ ≤ 0) :
    associativityScale f τ = ![(f : ℂ), -(f : ℂ), -1] := by
  funext i
  fin_cases i
  · simp [associativityScale_zero, stage_eq_zero (show 8 * τ ≤ 7 by linarith)]
  · simp
  · simp [associativityScale_two, stage_zero_eq_zero (show 8 * τ ≤ 0 by linarith),
      stage_eq_zero (show 8 * τ ≤ 4 by linarith), stage_eq_zero (show 8 * τ ≤ 5 by linarith)]

/-- **The path ends at the configuration of `a ⋆ (b ⋆ c)`.** -/
theorem associativityCenter_of_one_le (hτ : 1 ≤ τ) :
    associativityCenter f τ = ![0, 1, 1 - (f : ℂ)] := by
  funext i
  fin_cases i
  · simp
  · simp [associativityCenter_one, stage_eq_one (show 2 + 1 ≤ 8 * τ by linarith)]
  · simp [associativityCenter_two, stage_eq_one (show 1 + 1 ≤ 8 * τ by linarith),
      stage_eq_one (show 3 + 1 ≤ 8 * τ by linarith), stage_eq_one (show 6 + 1 ≤ 8 * τ by linarith)]

/-- **The path ends at the configuration of `a ⋆ (b ⋆ c)`.** -/
theorem associativityScale_of_one_le (hτ : 1 ≤ τ) :
    associativityScale f τ = ![1, -(f : ℂ), (f : ℂ)] := by
  funext i
  fin_cases i
  · simp [associativityScale_zero, stage_eq_one (show 7 + 1 ≤ 8 * τ by linarith)]
  · simp
  · simp only [Fin.reduceFinMk, associativityScale_two,
      stage_zero_eq_one (show 1 ≤ 8 * τ by linarith), stage_eq_one (show 4 + 1 ≤ 8 * τ by linarith),
      stage_eq_one (show 5 + 1 ≤ 8 * τ by linarith), Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    push_cast
    ring

/-- **The path of centers is smooth jointly in the plumbing factor and the parameter.** -/
theorem contDiff_uncurry_associativityCenter {n : ℕ∞} :
    ContDiff ℝ n (uncurry associativityCenter) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa [uncurry_def] using contDiff_const
  · simp only [Fin.mk_one, uncurry_def, associativityCenter_one, ← Complex.ofRealCLM_apply]
    fun_prop
  · simp only [Fin.reduceFinMk, uncurry_def, associativityCenter_two, ← Complex.ofRealCLM_apply]
    fun_prop

/-- **The path of centers is smooth.** -/
theorem contDiff_associativityCenter {n : ℕ∞} (f : ℝ) : ContDiff ℝ n (associativityCenter f) :=
  contDiff_uncurry_associativityCenter.comp (contDiff_const.prodMk contDiff_id)

/-- **The path of scales is smooth jointly in the plumbing factor and the parameter.** -/
theorem contDiff_uncurry_associativityScale {n : ℕ∞} :
    ContDiff ℝ n (uncurry associativityScale) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, uncurry_def, associativityScale_zero, ← Complex.ofRealCLM_apply]
    fun_prop
  · simp only [Fin.mk_one, uncurry_def, associativityScale_one, ← Complex.ofRealCLM_apply]
    fun_prop
  · simp only [Fin.reduceFinMk, uncurry_def, associativityScale_two, ← Complex.ofRealCLM_apply]
    fun_prop

/-- **The path of scales is smooth.** -/
theorem contDiff_associativityScale {n : ℕ∞} (f : ℝ) : ContDiff ℝ n (associativityScale f) :=
  contDiff_uncurry_associativityScale.comp (contDiff_const.prodMk contDiff_id)

/-- **The parameters and the points off the centers form an open set.** The pairs `(τ, z)` with `z`,
in real coordinates, off the three centers `associativityCenter f τ i` form an open subset of
`ℝ × (ℝ × ℝ)`: the set over which the data of the associativity family are smooth. -/
theorem isOpen_setOf_forall_ne_associativityCenter (f : ℝ) :
    IsOpen {q : ℝ × (ℝ × ℝ) |
      ∀ i, Complex.equivRealProdCLM.symm q.2 ≠ associativityCenter f q.1 i} :=
  isOpen_forall_ne_fun (by fun_prop)
    ((contDiff_associativityCenter (n := 0) f).continuous.comp continuous_fst)

/-! #### Norm estimates along the path -/

/-- After the first eighth, the scale of `c` has norm at most `f`. -/
private theorem norm_associativityScale_two_le (hf : 0 ≤ f) (hτ : 1 ≤ 8 * τ) :
    ‖associativityScale f τ 2‖ ≤ f := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [associativityScale_two_re, associativityScale_two_im, stage_zero_eq_one hτ]
  have h₄ := smoothTransition.nonneg (8 * τ - 4)
  have h₄' := smoothTransition.le_one (8 * τ - 4)
  have h₅ := smoothTransition.nonneg (8 * τ - 5)
  have h₅' := smoothTransition.le_one (8 * τ - 5)
  rcases le_or_gt (8 * τ) 5 with h | h
  · rw [stage_eq_zero h, abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]
    linarith
  · rw [stage_eq_one (by linarith), abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
    linarith

/-- The scale of `c` has norm at most `1`. -/
private theorem norm_associativityScale_two_le_one (hf : 0 ≤ f) (hf₁ : f ≤ 1) :
    ‖associativityScale f τ 2‖ ≤ 1 := by
  rcases le_or_gt 1 (8 * τ) with h | h
  · exact (norm_associativityScale_two_le hf h).trans hf₁
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [associativityScale_two_re, associativityScale_two_im,
    stage_eq_zero (show 8 * τ ≤ 4 by linarith), stage_eq_zero (show 8 * τ ≤ 5 by linarith),
    sub_self, abs_zero]
  have h₀ := smoothTransition.nonneg (8 * τ)
  have h₀' := smoothTransition.le_one (8 * τ)
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith

/-- The norm of the scale of `a`. -/
private theorem norm_associativityScale_zero (hf : 0 ≤ f) :
    ‖associativityScale f τ 0‖ = f + (1 - f) * smoothTransition (8 * τ - 7) := by
  rw [associativityScale_zero]
  refine Complex.norm_of_nonneg ?_
  have := smoothTransition.nonneg (8 * τ - 7)
  have := smoothTransition.le_one (8 * τ - 7)
  nlinarith

/-- The norm of the scale of `b`. -/
private theorem norm_associativityScale_one (hf : 0 ≤ f) : ‖associativityScale f τ 1‖ = f := by
  rw [associativityScale_one, norm_neg, Complex.norm_of_nonneg hf]

/-- The norm of the center of `b`. -/
private theorem norm_associativityCenter_one (hf : 0 ≤ f) (hf₁ : f ≤ 1) :
    ‖associativityCenter f τ 1‖ = f + (1 - f) * smoothTransition (8 * τ - 2) :=
  Complex.norm_of_nonneg (add_nonneg hf (mul_nonneg (by linarith) (smoothTransition.nonneg _)))

/-- **The scales along the associativity path do not vanish.** -/
theorem associativityScale_ne_zero (hf : 0 < f) (τ : ℝ) (i : Fin 3) :
    associativityScale f τ i ≠ 0 := by
  have h₀ := smoothTransition.nonneg (8 * τ)
  have h₀' := smoothTransition.le_one (8 * τ)
  have h₇ := smoothTransition.nonneg (8 * τ - 7)
  have h₇' := smoothTransition.le_one (8 * τ - 7)
  fin_cases i
  · simp only [Fin.zero_eta, associativityScale_zero, ne_eq, Complex.ofReal_eq_zero]
    rcases h₇.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg hf.le (sub_nonneg.2 h₇')]
  · simp [hf.ne']
  · simp only [Fin.reduceFinMk]
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [associativityScale_two_re, Complex.zero_re] at hre
    rw [associativityScale_two_im, Complex.zero_im] at him
    rcases le_or_gt (8 * τ) 4 with h | h
    · rw [stage_eq_zero h, stage_eq_zero (by linarith)] at hre
      rcases h₀.eq_or_lt with h0' | h0'
      · rw [← h0'] at hre
        linarith
      · nlinarith [mul_pos hf h0']
    rcases le_or_gt (8 * τ) 5 with h' | h'
    · have hpos := smoothTransition.pos_of_pos (show 0 < 8 * τ - 4 by linarith)
      rw [stage_eq_zero h'] at him
      nlinarith
    · have hpos := smoothTransition.pos_of_pos (show 0 < 8 * τ - 5 by linarith)
      rw [stage_zero_eq_one (by linarith), stage_eq_one (by linarith)] at hre
      nlinarith

/-- The discs of the inputs `a` and `b` are disjoint: `b` has reached `1` before `a` starts to
grow. -/
private theorem associativity_add_le_norm_sub_zero_one (hf : 0 ≤ f) (hf₁ : f ≤ 1) :
    ‖associativityScale f τ 0‖ / 2 + ‖associativityScale f τ 1‖ / 2 ≤
      ‖associativityCenter f τ 0 - associativityCenter f τ 1‖ := by
  have h₂ := smoothTransition.nonneg (8 * τ - 2)
  have h₇ := smoothTransition.le_one (8 * τ - 7)
  rw [associativityCenter_zero, zero_sub, norm_neg, norm_associativityCenter_one hf hf₁,
    norm_associativityScale_zero hf, norm_associativityScale_one hf]
  rcases le_or_gt (8 * τ) 7 with h | h
  · rw [stage_eq_zero h]
    nlinarith
  · rw [stage_eq_one (k := 2) (by linarith)]
    nlinarith

/-- The discs of the inputs `a` and `c` are disjoint: the real part of `c` stays at least
`1 - f`. -/
private theorem associativity_add_le_norm_sub_zero_two (hf : 0 ≤ f) (hf₃ : 3 * f ≤ 1) :
    ‖associativityScale f τ 0‖ / 2 + ‖associativityScale f τ 2‖ / 2 ≤
      ‖associativityCenter f τ 0 - associativityCenter f τ 2‖ := by
  have hf₁ : f ≤ 1 := by linarith
  have h₃ := smoothTransition.le_one (8 * τ - 3)
  have h₇ := smoothTransition.le_one (8 * τ - 7)
  have hre : 1 - f ≤ ‖associativityCenter f τ 0 - associativityCenter f τ 2‖ := by
    rw [associativityCenter_zero, zero_sub, norm_neg]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [associativityCenter_two_re, abs_of_nonneg (by nlinarith)]
    nlinarith
  rw [norm_associativityScale_zero hf]
  rcases le_or_gt (8 * τ) 7 with h | h
  · have := norm_associativityScale_two_le_one hf hf₁ (τ := τ)
    rw [stage_eq_zero h]
    linarith
  · have := norm_associativityScale_two_le hf (τ := τ) (by linarith)
    nlinarith

/-- The discs of the inputs `b` and `c` are disjoint: `c` passes above `b` while `b` moves. -/
private theorem associativity_add_le_norm_sub_one_two (hf : 0 ≤ f) (hf₃ : 3 * f ≤ 1) :
    ‖associativityScale f τ 1‖ / 2 + ‖associativityScale f τ 2‖ / 2 ≤
      ‖associativityCenter f τ 1 - associativityCenter f τ 2‖ := by
  have hf₁ : f ≤ 1 := by linarith
  rw [norm_associativityScale_one hf]
  rcases le_or_gt (8 * τ) 2 with h | h
  · have := norm_associativityScale_two_le_one hf hf₁ (τ := τ)
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, associativityCenter_one_re, associativityCenter_two_re, stage_eq_zero h,
      stage_eq_zero (show 8 * τ ≤ 3 by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hc : ‖associativityScale f τ 2‖ ≤ f := norm_associativityScale_two_le hf (by linarith)
  rcases le_or_gt (8 * τ) 6 with h' | h'
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, associativityCenter_one_im, associativityCenter_two_im,
      stage_eq_one (k := 1) (by linarith), stage_eq_zero h']
    norm_num
    linarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, associativityCenter_one_re, associativityCenter_two_re,
      stage_eq_one (k := 2) (by linarith), stage_eq_one (k := 3) (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- **The input discs stay disjoint along the associativity path.** For `0 ≤ f` and `3 f ≤ 1`,
the discs `‖w - c_i‖ < ‖a_i‖ / 2` of the three input ends are pairwise disjoint at every point of
the path. -/
theorem pairwise_add_le_norm_associativityCenter_sub (hf : 0 ≤ f) (hf₃ : 3 * f ≤ 1) (τ : ℝ) :
    Pairwise fun i j => ‖associativityScale f τ i‖ / 2 + ‖associativityScale f τ j‖ / 2 ≤
      ‖associativityCenter f τ i - associativityCenter f τ j‖ := by
  have hab := associativity_add_le_norm_sub_zero_one (τ := τ) hf (by linarith)
  have hac := associativity_add_le_norm_sub_zero_two (τ := τ) hf hf₃
  have hbc := associativity_add_le_norm_sub_one_two (τ := τ) hf hf₃
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  · exact absurd rfl hij
  · exact hab
  · exact hac
  · rw [add_comm, norm_sub_rev]
    exact hab
  · exact absurd rfl hij
  · exact hbc
  · rw [add_comm, norm_sub_rev]
    exact hac
  · rw [add_comm, norm_sub_rev]
    exact hbc
  · exact absurd rfl hij

/-- **The centers along the associativity path stay in the disc of radius `3 / 2`.** For
`0 ≤ f ≤ 1`, the centers `0`, `f + (1 - f) β` and `1 - f β' + (β₁ - β₆) i` of the path, with
`β`, `β'`, `β₁`, `β₆` values of the smooth transition in `[0, 1]`, have norm at most `3 / 2`: the
first two lie in `[0, 1]`, and the third has real part in `[0, 1]` and imaginary part in
`[-1, 1]`. So the part `|w| ≥ 2` of the output end stays at distance at least `|w| / 4` from every
center. -/
theorem norm_associativityCenter_le (hf : 0 ≤ f) (hf₁ : f ≤ 1) (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter f τ i‖ ≤ 3 / 2 := by
  have h₁ := smoothTransition.nonneg (8 * τ - 1)
  have h₁' := smoothTransition.le_one (8 * τ - 1)
  have h₂ := smoothTransition.nonneg (8 * τ - 2)
  have h₂' := smoothTransition.le_one (8 * τ - 2)
  have h₃ := smoothTransition.nonneg (8 * τ - 3)
  have h₃' := smoothTransition.le_one (8 * τ - 3)
  have h₆ := smoothTransition.nonneg (8 * τ - 6)
  have h₆' := smoothTransition.le_one (8 * τ - 6)
  fin_cases i
  · norm_num
  · rw [Fin.mk_one, norm_associativityCenter_one hf hf₁]
    nlinarith [h₂, h₂']
  · -- The real part lies in `[0, 1]` and the imaginary part in `[-1, 1]`, so `‖c‖² ≤ 2`.
    simp only [Fin.reduceFinMk]
    have hsq : ‖associativityCenter f τ 2‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, associativityCenter_two_re,
        associativityCenter_two_im]
      have hre₀ : 0 ≤ 1 - f * smoothTransition (8 * τ - 3) := by nlinarith
      have hre₁ : 1 - f * smoothTransition (8 * τ - 3) ≤ 1 := by nlinarith
      have him : |smoothTransition (8 * τ - 1) - smoothTransition (8 * τ - 6)| ≤ 1 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [him, abs_mul_abs_self (smoothTransition (8 * τ - 1) -
        smoothTransition (8 * τ - 6)),
        abs_nonneg (smoothTransition (8 * τ - 1) - smoothTransition (8 * τ - 6))]
    nlinarith [norm_nonneg (associativityCenter f τ 2)]

/-- **The input discs stay inside the disc where the output datum vanishes.** For `0 ≤ f ≤ 1`,
every input disc `‖w - c_i‖ < ‖a_i‖ / 2` along the associativity path lies in the disc
`‖w‖ ≤ 2 exp (2π)`. -/
theorem norm_associativityCenter_add_le (hf : 0 ≤ f) (hf₁ : f ≤ 1) (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter f τ i‖ + ‖associativityScale f τ i‖ / 2 ≤ 2 * Real.exp (2 * π) := by
  have hexp : 2 ≤ Real.exp (2 * π) := by
    have := Real.add_one_le_exp (2 * π)
    linarith [Real.two_le_pi]
  have hc := norm_associativityCenter_le hf hf₁ τ i
  have ha : ‖associativityScale f τ i‖ ≤ 1 := by
    fin_cases i
    · rw [Fin.zero_eta, norm_associativityScale_zero hf]
      have h₇' := smoothTransition.le_one (8 * τ - 7)
      nlinarith
    · rw [Fin.mk_one, norm_associativityScale_one hf]
      exact hf₁
    · exact norm_associativityScale_two_le_one hf hf₁
  linarith

/-- The disc `‖w - c‖ < ‖a‖ exp (-2π) / 2`, on which the datum of an input end of center `c` and
scale `a` is supported, lies in the disc `‖w - c‖ < ‖a‖ / 2`. -/
private theorem norm_mul_exp_div_two_le (a : ℂ) : ‖a‖ * Real.exp (-(2 * π)) / 2 ≤ ‖a‖ / 2 := by
  have := norm_nonneg a
  nlinarith [exp_neg_two_pi_lt_one]

/-- **The supports of the input data stay disjoint along the associativity path.** For `0 ≤ f` and
`3 f ≤ 1`, the discs `‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` of the three input ends, on which their
data are supported, are pairwise disjoint at every point of the path. -/
theorem pairwise_mul_exp_add_le_norm_associativityCenter_sub (hf : 0 ≤ f) (hf₃ : 3 * f ≤ 1)
    (τ : ℝ) :
    Pairwise fun i j => ‖associativityScale f τ i‖ * Real.exp (-(2 * π)) / 2 +
      ‖associativityScale f τ j‖ * Real.exp (-(2 * π)) / 2 ≤
        ‖associativityCenter f τ i - associativityCenter f τ j‖ := fun _ _ hij =>
  (add_le_add (norm_mul_exp_div_two_le _) (norm_mul_exp_div_two_le _)).trans
    (pairwise_add_le_norm_associativityCenter_sub hf hf₃ τ hij)

/-- **The supports of the input data stay inside the disc where the output datum vanishes.** For
`0 ≤ f ≤ 1`, every disc `‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` along the associativity path lies in the
disc `‖w‖ ≤ 2 exp (2π)`. -/
theorem norm_associativityCenter_add_mul_exp_le (hf : 0 ≤ f) (hf₁ : f ≤ 1) (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter f τ i‖ + ‖associativityScale f τ i‖ * Real.exp (-(2 * π)) / 2 ≤
      2 * Real.exp (2 * π) :=
  (add_le_add_right (norm_mul_exp_div_two_le _) _).trans
    (norm_associativityCenter_add_le hf hf₁ τ i)

end Path

/-! ### The two compositions at the ends of the path -/

section Ends

variable {τ L : ℝ}

/-- **The supports of the input data stay disjoint along the path with a plumbing factor.** For
the plumbing factor `f = exp (-2πL) / 4` of a neck length `L ≥ 0`, the discs
`‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` of the three input ends are pairwise disjoint at every point of
the path. -/
theorem pairwise_mul_exp_add_le_norm_associativityCenter_sub_of_nonneg (hL : 0 ≤ L) (τ : ℝ) :
    Pairwise fun i j =>
      ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ i‖ * Real.exp (-(2 * π)) / 2 +
        ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ j‖ * Real.exp (-(2 * π)) / 2 ≤
        ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i -
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j‖ :=
  pairwise_mul_exp_add_le_norm_associativityCenter_sub (by positivity)
    (by linarith [Real.exp_le_one_iff.2 (by nlinarith [pi_pos] : -(2 * π * L) ≤ 0)]) τ

/-- **The supports of the input data stay inside the disc where the output datum vanishes, along
the path with a plumbing factor.** For the plumbing factor `f = exp (-2πL) / 4` of a neck length
`L ≥ 0`, every disc `‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` along the path lies in the disc
`‖w‖ ≤ 2 exp (2π)`. -/
theorem norm_associativityCenter_add_mul_exp_le_of_nonneg (hL : 0 ≤ L) (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ +
        ‖associativityScale (Real.exp (-(2 * π * L)) / 4) τ i‖ * Real.exp (-(2 * π)) / 2 ≤
      2 * Real.exp (2 * π) :=
  norm_associativityCenter_add_mul_exp_le (by positivity)
    (by linarith [Real.exp_le_one_iff.2 (by nlinarith [pi_pos] : -(2 * π * L) ≤ 0)]) τ i

/-- **The centers along the path with a plumbing factor stay in the disc of radius `3 / 2`.** For
the plumbing factor `f = exp (-2πL) / 4` of a neck length `L ≥ 0`, every center along the path has
norm at most `3 / 2`. -/
theorem norm_associativityCenter_le_of_nonneg (hL : 0 ≤ L) (τ : ℝ) (i : Fin 3) :
    ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ ≤ 3 / 2 :=
  norm_associativityCenter_le (by positivity)
    (by linarith [Real.exp_le_one_iff.2 (by nlinarith [pi_pos] : -(2 * π * L) ≤ 0)]) τ i

/-- **The path starts at the plumbed configuration of `(a ⋆ b) ⋆ c`.** For `τ ≤ 0` and the
plumbing factor `f = exp (-2πL) / 4`, the centers of the associativity path are the centers `c_0`,
`ψ(1)` and `c_1` of the sphere obtained by plumbing the output end of a pair of pants into the
input end `0` of another, where `ψ` is the plumbing map. -/
theorem associativityCenter_eq_plumbingMap_of_nonpos (hτ : τ ≤ 0) :
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ =
      ![zero.endCenter, zero.plumbingMap L 1, one.endCenter] := by
  rw [associativityCenter_of_nonpos hτ, plumbingMap_apply, plumbingFactor_zero]
  simp

/-- **The path starts at the plumbed configuration of `(a ⋆ b) ⋆ c`.** For `τ ≤ 0` and the
plumbing factor `f = exp (-2πL) / 4`, the scales of the associativity path are the scales `f`,
`-f` and `2 b_1` of the sphere obtained by plumbing the output end of a pair of pants into the
input end `0` of another, where `b_1` is the scale of the end `1`. -/
theorem associativityScale_eq_plumbingFactor_of_nonpos (hτ : τ ≤ 0) :
    associativityScale (Real.exp (-(2 * π * L)) / 4) τ =
      ![zero.plumbingFactor L, -zero.plumbingFactor L, 2 * one.endScale] := by
  rw [associativityScale_of_nonpos hτ, plumbingFactor_zero]
  simp

/-- **The path ends at the plumbed configuration of `a ⋆ (b ⋆ c)`.** For `τ ≥ 1` and the plumbing
factor `f = exp (-2πL) / 4`, the centers of the associativity path, listed from the input `b`
(`finRotate 3`), are the centers `c_1`, `ψ(1)` and `c_0` of the sphere obtained by plumbing the
output end of a pair of pants into the input end `1` of another, where `ψ` is the plumbing map. -/
theorem associativityCenter_comp_finRotate_of_one_le (hτ : 1 ≤ τ) :
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ ∘ finRotate 3 =
      ![one.endCenter, one.plumbingMap L 1, zero.endCenter] := by
  rw [associativityCenter_of_one_le hτ, plumbingMap_apply, plumbingFactor_one,
    plumbingFactor_zero]
  funext i
  fin_cases i <;> simp [sub_eq_add_neg]

/-- **The path ends at the plumbed configuration of `a ⋆ (b ⋆ c)`.** For `τ ≥ 1` and the plumbing
factor `f = exp (-2πL) / 4`, the scales of the associativity path, listed from the input `b`
(`finRotate 3`), are the scales `-f`, `f` and `2 b_0` of the sphere obtained by plumbing the
output end of a pair of pants into the input end `1` of another, where `b_0` is the scale of the
end `0`. -/
theorem associativityScale_comp_finRotate_of_one_le (hτ : 1 ≤ τ) :
    associativityScale (Real.exp (-(2 * π * L)) / 4) τ ∘ finRotate 3 =
      ![one.plumbingFactor L, -one.plumbingFactor L, 2 * zero.endScale] := by
  rw [associativityScale_of_one_le hτ, plumbingFactor_one, plumbingFactor_zero]
  funext i
  fin_cases i <;> simp

/-- **The input discs of a plumbed sphere are disjoint.** Plumb the output end of a pair of pants
into the input end `q ≠ ∞` of another along a neck of length `L ≥ 0`, and let `r` be the other
input. The discs `‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` of the three input ends, of centers `c_q`,
`ψ(1)`, `c_r` and scales `f`, `-f`, `2 b_r`, are pairwise disjoint: this configuration is an
endpoint of the associativity path. -/
theorem pairwise_mul_exp_add_le_norm_plumbingMap_sub {q r : Puncture} (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hL : 0 ≤ L) :
    Pairwise fun i j =>
      ‖(![q.plumbingFactor L, -q.plumbingFactor L, 2 * r.endScale] : Fin 3 → ℂ) i‖ *
          Real.exp (-(2 * π)) / 2 +
        ‖(![q.plumbingFactor L, -q.plumbingFactor L, 2 * r.endScale] : Fin 3 → ℂ) j‖ *
          Real.exp (-(2 * π)) / 2 ≤
        ‖(![q.endCenter, q.plumbingMap L 1, r.endCenter] : Fin 3 → ℂ) i -
          (![q.endCenter, q.plumbingMap L 1, r.endCenter] : Fin 3 → ℂ) j‖ := by
  cases q <;> cases r <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true]
    at hq hrq hr
  · rw [← associativityCenter_eq_plumbingMap_of_nonpos (τ := 0) le_rfl,
      ← associativityScale_eq_plumbingFactor_of_nonpos (τ := 0) le_rfl]
    exact pairwise_mul_exp_add_le_norm_associativityCenter_sub_of_nonneg hL 0
  · rw [← associativityCenter_comp_finRotate_of_one_le (τ := 1) le_rfl,
      ← associativityScale_comp_finRotate_of_one_le (τ := 1) le_rfl]
    exact (pairwise_mul_exp_add_le_norm_associativityCenter_sub_of_nonneg hL 1).comp_of_injective
      (finRotate 3).injective

/-- **The input discs of a plumbed sphere lie in the disc `‖w‖ ≤ 2 exp (2π)`.** For the plumbed
sphere of `pairwise_mul_exp_add_le_norm_plumbingMap_sub`, every disc
`‖w - c_i‖ < ‖a_i‖ exp (-2π) / 2` of its three input ends lies in the disc `‖w‖ ≤ 2 exp (2π)`. -/
theorem norm_plumbingMap_add_mul_exp_le {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (hL : 0 ≤ L) (i : Fin 3) :
    ‖(![q.endCenter, q.plumbingMap L 1, r.endCenter] : Fin 3 → ℂ) i‖ +
      ‖(![q.plumbingFactor L, -q.plumbingFactor L, 2 * r.endScale] : Fin 3 → ℂ) i‖ *
        Real.exp (-(2 * π)) / 2 ≤ 2 * Real.exp (2 * π) := by
  cases q <;> cases r <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true]
    at hq hrq hr
  · rw [← associativityCenter_eq_plumbingMap_of_nonpos (τ := 0) le_rfl,
      ← associativityScale_eq_plumbingFactor_of_nonpos (τ := 0) le_rfl]
    exact norm_associativityCenter_add_mul_exp_le_of_nonneg hL 0 i
  · rw [← associativityCenter_comp_finRotate_of_one_le (τ := 1) le_rfl,
      ← associativityScale_comp_finRotate_of_one_le (τ := 1) le_rfl]
    exact norm_associativityCenter_add_mul_exp_le_of_nonneg hL 1 (finRotate 3 i)

/-- **At its start the family is the composition `(a ⋆ b) ⋆ c`.** For `τ ≤ 0` and the plumbing
factor `f = exp (-2πL) / 4` of a neck length `L ≥ 0`, the datum of the sphere with the input ends
of the associativity path is the plumbed datum of the output end of a pair of pants with
Hamiltonians `Ha` glued into the input end `0` of one with Hamiltonians `Hb`, with the neck
Hamiltonian switched off. -/
theorem puncturedSpherePerturbation_associativity_of_nonpos (hτ : τ ≤ 0) (hL : 0 ≤ L)
    (Ha Hb : Puncture → ℝ → M → ℝ) :
    puncturedSpherePerturbation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) ![Ha zero, Ha one, Hb one]
        (Hb inf) =
      plumbedPerturbation (update Ha inf 0) (update Hb zero 0) zero L := by
  rw [plumbedPerturbation_update_zero_eq_puncturedSpherePerturbation (r := one) (by simp)
    (by simp) (by simp) hL, associativityCenter_eq_plumbingMap_of_nonpos hτ,
    associativityScale_eq_plumbingFactor_of_nonpos hτ]

/-- **At its end the family is the composition `a ⋆ (b ⋆ c)`.** For `τ ≥ 1` and the plumbing
factor `f = exp (-2πL) / 4` of a neck length `L ≥ 0`, the datum of the sphere with the input ends
of the associativity path is the plumbed datum of the output end of a pair of pants with
Hamiltonians `Ha` glued into the input end `1` of one with Hamiltonians `Hb`, with the neck
Hamiltonian switched off. The inputs `a`, `b`, `c` carry the Hamiltonians `Hb 0`, `Ha 0`,
`Ha 1`. -/
theorem puncturedSpherePerturbation_associativity_of_one_le (hτ : 1 ≤ τ) (hL : 0 ≤ L)
    (Ha Hb : Puncture → ℝ → M → ℝ) :
    puncturedSpherePerturbation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) ![Hb zero, Ha zero, Ha one]
        (Hb inf) =
      plumbedPerturbation (update Ha inf 0) (update Hb one 0) one L := by
  rw [plumbedPerturbation_update_zero_eq_puncturedSpherePerturbation (r := zero) (by simp)
    (by simp) (by simp) hL, ← associativityCenter_comp_finRotate_of_one_le hτ,
    ← associativityScale_comp_finRotate_of_one_le hτ]
  -- The two data list the same three input ends in the orders `a, b, c` and `b, c, a`.
  funext w x
  rw [puncturedSpherePerturbation_def, puncturedSpherePerturbation_def]
  congr 1
  exact (Fintype.sum_equiv (finRotate 3) _ _ fun i => by fin_cases i <;> simp).symm

/-- The centers of the associativity path with the plumbing factor `exp (-2πL) / 4` are
continuous jointly in the neck length `L` and the parameter `τ`. -/
theorem continuous_associativityCenter_apply (i : Fin 3) :
    Continuous fun q : ℝ × ℝ =>
      associativityCenter (Real.exp (-(2 * π * q.1)) / 4) q.2 i :=
  (continuous_apply i).comp ((contDiff_uncurry_associativityCenter (n := 0)).continuous.comp
    ((by fun_prop : Continuous fun L : ℝ => Real.exp (-(2 * π * L)) / 4).comp continuous_fst
      |>.prodMk continuous_snd))

end Ends

/-! ### The end data of the two compositions -/

section Compositions

variable {α : Type*}

/-- The end data of the inserted pair of pants of `(x₁ x₂) x₃`: the data `A 0` and `A 1` of the
first two inputs on its inputs, and the neck datum `G` on its output. -/
def associativityLeftInserted (A : Fin 3 → α) (G : α) : Puncture → α
  | zero => A 0
  | one => A 1
  | inf => G

/-- The end data of the receiving pair of pants of `(x₁ x₂) x₃`: the neck datum `G` on its input
`0`, the datum `A 2` of the third input on its input `1`, and the output datum `Aout`. -/
def associativityLeftReceiving (A : Fin 3 → α) (Aout G : α) : Puncture → α
  | zero => G
  | one => A 2
  | inf => Aout

/-- The end data of the inserted pair of pants of `x₁ (x₂ x₃)`: the data `A 1` and `A 2` of the
last two inputs on its inputs, and the neck datum `G'` on its output. -/
def associativityRightInserted (A : Fin 3 → α) (G' : α) : Puncture → α
  | zero => A 1
  | one => A 2
  | inf => G'

/-- The end data of the receiving pair of pants of `x₁ (x₂ x₃)`: the datum `A 0` of the first
input on its input `0`, the neck datum `G'` on its input `1`, and the output datum `Aout`. -/
def associativityRightReceiving (A : Fin 3 → α) (Aout G' : α) : Puncture → α
  | zero => A 0
  | one => G'
  | inf => Aout

variable (A : Fin 3 → α) (Aout G : α)

@[simp] theorem associativityLeftInserted_zero : associativityLeftInserted A G zero = A 0 := (rfl)

@[simp] theorem associativityLeftInserted_one : associativityLeftInserted A G one = A 1 := (rfl)

@[simp] theorem associativityLeftInserted_inf : associativityLeftInserted A G inf = G := (rfl)

@[simp] theorem associativityLeftReceiving_zero : associativityLeftReceiving A Aout G zero = G :=
  (rfl)

@[simp] theorem associativityLeftReceiving_one :
    associativityLeftReceiving A Aout G one = A 2 := (rfl)

@[simp] theorem associativityLeftReceiving_inf :
    associativityLeftReceiving A Aout G inf = Aout := (rfl)

@[simp] theorem associativityRightInserted_zero : associativityRightInserted A G zero = A 1 :=
  (rfl)

@[simp] theorem associativityRightInserted_one : associativityRightInserted A G one = A 2 := (rfl)

@[simp] theorem associativityRightInserted_inf : associativityRightInserted A G inf = G := (rfl)

@[simp] theorem associativityRightReceiving_zero :
    associativityRightReceiving A Aout G zero = A 0 := (rfl)

@[simp] theorem associativityRightReceiving_one :
    associativityRightReceiving A Aout G one = G := (rfl)

@[simp] theorem associativityRightReceiving_inf :
    associativityRightReceiving A Aout G inf = Aout := (rfl)

variable {S : Set α} {A Aout G}

/-- The end data of the inserted pair of pants of `(x₁ x₂) x₃` lie in any set containing the
input data and the neck datum. -/
theorem associativityLeftInserted_mem (hA : ∀ i, A i ∈ S) (hG : G ∈ S) (p : Puncture) :
    associativityLeftInserted A G p ∈ S := by
  cases p
  exacts [hA 0, hA 1, hG]

/-- The end data of the receiving pair of pants of `(x₁ x₂) x₃` lie in any set containing the
input, output and neck data. -/
theorem associativityLeftReceiving_mem (hA : ∀ i, A i ∈ S) (hAout : Aout ∈ S) (hG : G ∈ S)
    (p : Puncture) : associativityLeftReceiving A Aout G p ∈ S := by
  cases p
  exacts [hG, hA 2, hAout]

/-- The end data of the inserted pair of pants of `x₁ (x₂ x₃)` lie in any set containing the
input data and the neck datum. -/
theorem associativityRightInserted_mem (hA : ∀ i, A i ∈ S) (hG : G ∈ S) (p : Puncture) :
    associativityRightInserted A G p ∈ S := by
  cases p
  exacts [hA 1, hA 2, hG]

/-- The end data of the receiving pair of pants of `x₁ (x₂ x₃)` lie in any set containing the
input, output and neck data. -/
theorem associativityRightReceiving_mem (hA : ∀ i, A i ∈ S) (hAout : Aout ∈ S) (hG : G ∈ S)
    (p : Puncture) : associativityRightReceiving A Aout G p ∈ S := by
  cases p
  exacts [hA 0, hG, hAout]

end Compositions

/-! ### The family of data along the path -/

section Family

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {f τ : ℝ}

/-- **The data along the associativity path form a smooth family.** For period-one Hamiltonians
of class `C^n` and `0 < f`, the datum of the sphere with the input ends of the associativity
path is `C^n` jointly in the plumbing factor `f`, the parameter `τ`, the domain point and the
target point, at every domain point other than the three centers. -/
theorem contMDiffAt_puncturedSpherePerturbation_associativity {n : ℕ∞}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry Hout))
    (hf : 0 < f) {w : ℂ} (hw : ∀ i, w ≠ associativityCenter f τ i) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : (ℝ × ℝ) × (ℂ × M) => puncturedSpherePerturbation
        (associativityCenter p.1.1 p.1.2) (associativityScale p.1.1 p.1.2) H Hout p.2.1 p.2.2)
      ((f, τ), (w, x)) := by
  have hcfg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 3 → ℂ) × (Fin 3 → ℂ)) n
      (fun p : ℝ × ℝ => (associativityCenter p.1 p.2, associativityScale p.1 p.2)) (f, τ) :=
    (contDiff_uncurry_associativityCenter.prodMk
      contDiff_uncurry_associativityScale).contMDiff.contMDiffAt
  exact (contMDiffAt_puncturedSpherePerturbation hH hHs hHout hHouts
    (associativityScale_ne_zero hf τ) hw x).comp ((f, τ), (w, x))
    ((hcfg.comp ((f, τ), (w, x)) contMDiffAt_fst).prodMk contMDiffAt_snd)

end Family

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {f : ℝ}

/-- **The curvature along the associativity path is bounded uniformly.** Let the inputs `a`, `b`,
`c` carry period-one `C¹` Hamiltonians `H i` on a manifold `M` with a two-form `ω`, with
`|H i| ≤ B i`, and let the output carry a period-one `C¹` Hamiltonian `Hout` with `|Hout| ≤ Bout`.
For `0 < f` and `3 f ≤ 1`, at every point `τ` of the associativity path and for every map `u` into
`M`, the integral over the plane of `|R_K(z, u(z))|` for the datum `K` of the sphere with the input
ends of the path is at most `∑ i, B i + Bout`. -/
theorem lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_associativity_le
    (ω : SmoothTwoForm I M) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hf : 0 < f)
    (hf₃ : 3 * f ≤ 1) (τ : ℝ) {B : Fin 3 → ℝ} {Bout : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
          Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
          Hout (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ ≤
      ∑ i, ENNReal.ofReal (B i) + ENNReal.ofReal Bout :=
  lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le ω hH hHs hHout hHouts
    (associativityScale_ne_zero hf τ)
    (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ τ)
    (norm_associativityCenter_add_mul_exp_le hf.le (by linarith) τ) hB hBout u

end TauCeti.SmoothTwoForm
