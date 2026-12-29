/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.PDE.Prandtl.Stationary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# The Blasius boundary layer

For a uniform outer flow `U∞ > 0` along a wall `{y = 0}`, viscosity `ν > 0` and a shift `x₀`, the
similarity variable `z = y √(U∞ / (ν (x + x₀)))` turns the stationary Prandtl equations with
constant pressure into one ordinary differential equation. The similarity field of a function `f` is

`U = U∞ f′(z)`, `V = ½ √(ν U∞ / (x + x₀)) (z f′(z) - f(z))`.

It is divergence-free for every `f`, and it solves the equations on `{x > -x₀, y > 0}` exactly when
`f′′′ + f f′′ / 2 = 0` on `(0, ∞)`. The conditions at the wall and at infinity become `f(0) = 0`,
`f′(0) = 0` and `f′(z) → 1`. A function with all these properties is a Blasius function; its
existence is not proved here.

## Main declarations

* `TauCeti.blasiusVariable`, `TauCeti.blasiusProfile`: the similarity variable and the similarity
  field of a function.
* `TauCeti.IsBlasiusFunction`: Blasius functions.
* `TauCeti.deriv_blasiusProfile_fst_add_deriv_blasiusProfile_snd`: the similarity field is
  divergence-free.
* `TauCeti.blasiusProfile_momentum`: its momentum defect is
  `-(U∞² / (x + x₀)) (f′′′(z) + f(z) f′′(z) / 2)`.
* `TauCeti.isStationaryPrandtlSolution_blasiusProfile_iff`: it solves the stationary Prandtl
  equations with constant pressure exactly when `f′′′ + f f′′ / 2 = 0` on `(0, ∞)`.
* `TauCeti.isBlasiusFunction_iff`: a `C³` function is a Blasius function exactly when its similarity
  field solves the equations with the no-slip condition and matches the outer flow.
* `TauCeti.forall_blasius_comp_sqrt_two_iff`, `TauCeti.blasiusProfile_eq_comp_sqrt_two`: the
  normalisation `g′′′ + g g′′ = 0`, with `g(η) = f(√2 η) / √2` and `η = y √(U∞ / (2 ν (x + x₀)))`.

## Normalisations

The equation and the similarity variable have to be normalised together: `f′′′ + f f′′ / 2 = 0` goes
with `z = y √(U∞ / (ν (x + x₀)))`, and `g′′′ + g g′′ = 0` with `η = z / √2`. Iyer and Masmoudi work
with `U∞ = ν = x₀ = 1`; their formulas (1.21)–(1.23) print the first variable with the second
equation and omit the factor `½` in `V`.

## References

* H. Blasius, *Grenzschichten in Flüssigkeiten mit kleiner Reibung*, Z. Math. Phys. 56 (1908),
  1–37.
* S. Iyer, N. Masmoudi, *Global-in-x stability of steady Prandtl expansions for 2D Navier–Stokes
  flows*, arXiv:2008.12347, equations (1.21)–(1.24).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {Uinf ν x₀ : ℝ} {f : ℝ → ℝ} {x y : ℝ}

/-! ### The similarity variable -/

/-- The Blasius similarity variable `z = y √(U∞ / (ν (x + x₀)))` of a uniform outer flow `U∞`,
viscosity `ν` and shift `x₀`, at the point `(x, y)`. -/
noncomputable def blasiusVariable (Uinf ν x₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 * √(Uinf / (ν * (z.1 + x₀)))

theorem blasiusVariable_apply (Uinf ν x₀ : ℝ) (z : ℝ × ℝ) :
    blasiusVariable Uinf ν x₀ z = z.2 * √(Uinf / (ν * (z.1 + x₀))) := (rfl)

/-- The similarity variable vanishes at the wall. -/
@[simp]
theorem blasiusVariable_mk_zero (Uinf ν x₀ x : ℝ) : blasiusVariable Uinf ν x₀ (x, 0) = 0 := by
  simp [blasiusVariable_apply]

/-- The similarity variable is positive off the wall. -/
theorem blasiusVariable_pos (hc : 0 < Uinf / ν) {z : ℝ × ℝ} (hx : -x₀ < z.1) (hy : 0 < z.2) :
    0 < blasiusVariable Uinf ν x₀ z := by
  rw [blasiusVariable_apply, ← div_div]
  exact mul_pos hy (Real.sqrt_pos.2 (div_pos hc (neg_lt_iff_pos_add.1 hx)))

/-- At the abscissa `U∞ / ν - x₀` the similarity variable is the distance to the wall. -/
theorem blasiusVariable_mk_div_sub (hU : Uinf ≠ 0) (hν : ν ≠ 0) (x₀ y : ℝ) :
    blasiusVariable Uinf ν x₀ (Uinf / ν - x₀, y) = y := by
  simp [blasiusVariable_apply, mul_div_cancel₀, hU, hν]

/-- Along the wall the similarity variable `z` has derivative `-z / (2 (x + x₀))`. -/
theorem hasDerivAt_blasiusVariable_fst (hx : x + x₀ ≠ 0) :
    HasDerivAt (fun x ↦ blasiusVariable Uinf ν x₀ (x, y))
      (-(blasiusVariable Uinf ν x₀ (x, y) / (2 * (x + x₀)))) x := by
  simp only [blasiusVariable_apply, ← div_div]
  by_cases hc : Uinf / ν = 0
  · simpa [hc] using hasDerivAt_const x (0 : ℝ)
  have hs := ((hasDerivAt_const x (Uinf / ν)).fun_div ((hasDerivAt_id' x).add_const x₀) hx).sqrt
    (div_ne_zero hc hx)
  refine (hs.const_mul y).congr_deriv ?_
  rcases le_or_gt (Uinf / ν / (x + x₀)) 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h]
  · have hr : √(Uinf / ν / (x + x₀)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have hq : Uinf / ν = √(Uinf / ν / (x + x₀)) ^ 2 * (x + x₀) := by
      rw [Real.sq_sqrt h.le, div_mul_cancel₀ _ hx]
    generalize √(Uinf / ν / (x + x₀)) = r at hr hq ⊢
    rw [hq]
    field_simp
    ring

/-- Across the layer the similarity variable has derivative `√(U∞ / (ν (x + x₀)))`. -/
theorem hasDerivAt_blasiusVariable_snd :
    HasDerivAt (fun y ↦ blasiusVariable Uinf ν x₀ (x, y)) (√(Uinf / (ν * (x + x₀)))) y := by
  simpa [blasiusVariable_apply] using (hasDerivAt_id y).mul_const (√(Uinf / (ν * (x + x₀))))

/-- The similarity variable is smooth away from the line `{x = -x₀}`. -/
theorem contDiffOn_blasiusVariable {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (blasiusVariable Uinf ν x₀) {z | z.1 + x₀ ≠ 0} := by
  by_cases hc : Uinf / ν = 0
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun z _ ↦ by
      simp [blasiusVariable_apply, ← div_div, hc]
  have h : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ z.2 * √(Uinf / ν / (z.1 + x₀))) {z | z.1 + x₀ ≠ 0} :=
    contDiffOn_snd.mul ((contDiffOn_const.div (contDiffOn_fst.add contDiffOn_const)
      fun _ hz ↦ hz).sqrt fun _ hz ↦ div_ne_zero hc hz)
  exact h.congr fun z _ ↦ by rw [blasiusVariable_apply, div_div]

/-! ### The similarity field -/

/-- The Blasius similarity field of a function `f`: `U = U∞ f′(z)` and
`V = ½ √(ν U∞ / (x + x₀)) (z f′(z) - f(z))`, with `z` the similarity variable
`TauCeti.blasiusVariable`. For a Blasius function `f` it is the Blasius profile. -/
noncomputable def blasiusProfile (Uinf ν x₀ : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Uinf * deriv f (blasiusVariable Uinf ν x₀ z),
    √(ν * Uinf / (z.1 + x₀)) / 2 *
      (blasiusVariable Uinf ν x₀ z * deriv f (blasiusVariable Uinf ν x₀ z) -
        f (blasiusVariable Uinf ν x₀ z)))

theorem blasiusProfile_fst (Uinf ν x₀ : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    (blasiusProfile Uinf ν x₀ f z).1 = Uinf * deriv f (blasiusVariable Uinf ν x₀ z) := (rfl)

theorem blasiusProfile_snd (Uinf ν x₀ : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    (blasiusProfile Uinf ν x₀ f z).2 = √(ν * Uinf / (z.1 + x₀)) / 2 *
      (blasiusVariable Uinf ν x₀ z * deriv f (blasiusVariable Uinf ν x₀ z) -
        f (blasiusVariable Uinf ν x₀ z)) := (rfl)

/-- The wall values of the similarity field: `U(x, 0) = U∞ f′(0)` and
`V(x, 0) = -½ √(ν U∞ / (x + x₀)) f(0)`. -/
@[simp]
theorem blasiusProfile_mk_zero (Uinf ν x₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    blasiusProfile Uinf ν x₀ f (x, 0) =
      (Uinf * deriv f 0, -(√(ν * Uinf / (x + x₀)) / 2 * f 0)) := by
  ext <;> simp [blasiusProfile_fst, blasiusProfile_snd]

/-- The similarity field satisfies the no-slip condition at a point of the wall exactly when
`f(0) = 0` and `f′(0) = 0`. -/
theorem blasiusProfile_mk_zero_eq_zero_iff (hc : 0 < Uinf / ν) (hx : -x₀ < x) :
    blasiusProfile Uinf ν x₀ f (x, 0) = 0 ↔ f 0 = 0 ∧ deriv f 0 = 0 := by
  have hU : Uinf ≠ 0 := (div_ne_zero_iff.1 hc.ne').1
  have hνU : 0 < ν * Uinf :=
    mul_pos_iff.2 ((div_pos_iff.1 hc).imp And.symm And.symm)
  have hr : √(ν * Uinf / (x + x₀)) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos hνU (neg_lt_iff_pos_add.1 hx))).ne'
  simp [Prod.ext_iff, hU, hr, and_comm]

/-- The tangential velocity of the similarity field tends to the outer flow `U∞` away from the wall
exactly when `f′(z) → 1` as `z → ∞`. -/
theorem tendsto_blasiusProfile_fst_atTop_iff (hc : 0 < Uinf / ν) (hx : -x₀ < x) :
    Tendsto (fun y ↦ (blasiusProfile Uinf ν x₀ f (x, y)).1) atTop (𝓝 Uinf) ↔
      Tendsto (deriv f) atTop (𝓝 1) := by
  have hU : Uinf ≠ 0 := (div_ne_zero_iff.1 hc.ne').1
  have hr : 0 < √(Uinf / (ν * (x + x₀))) := by
    rw [← div_div]
    exact Real.sqrt_pos.2 (div_pos hc (neg_lt_iff_pos_add.1 hx))
  have hmap : map (fun y ↦ y * √(Uinf / (ν * (x + x₀)))) atTop = atTop :=
    (OrderIso.mulRight₀ _ hr).map_atTop
  simp only [blasiusProfile_fst, blasiusVariable_apply]
  conv_rhs => rw [← hmap, tendsto_map'_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def, hU] using h.const_mul Uinf⁻¹
  · simpa [Function.comp_def] using h.const_mul Uinf

/-! ### Derivatives of the similarity field -/

/-- The product of the two square roots in `V` and in `∂_yU` is `U∞ / (x + x₀)`. -/
private theorem sqrt_mul_sqrt_eq {s : ℝ} (hU : 0 ≤ Uinf) (hν : 0 < ν) (hs : 0 < s) :
    √(ν * Uinf / s) * √(Uinf / (ν * s)) = Uinf / s := by
  rw [← Real.sqrt_mul (by positivity), show ν * Uinf / s * (Uinf / (ν * s)) = (Uinf / s) ^ 2 by
    field_simp, Real.sqrt_sq (by positivity)]

/-- Where the similarity variable vanishes, it vanishes on a whole horizontal segment ending at the
point, since `U∞ / (ν (x + x₀))` changes sign at most at `x = -x₀`. -/
private theorem exists_forall_mem_uIcc_blasiusVariable_eq_zero
    (h0 : blasiusVariable Uinf ν x₀ (x, y) = 0) :
    ∃ t ≠ x, ∀ x' ∈ uIcc t x, blasiusVariable Uinf ν x₀ (x', y) = 0 := by
  simp only [blasiusVariable_apply, ← div_div, mul_eq_zero, Real.sqrt_eq_zero'] at h0 ⊢
  rcases h0 with hy | hA
  · exact ⟨x + 1, by simp, fun _ _ ↦ .inl hy⟩
  rcases div_nonpos_iff.1 hA with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · refine ⟨x - 1, by simp, fun x' hx' ↦ .inr (div_nonpos_of_nonneg_of_nonpos hc ?_)⟩
    rw [uIcc_of_le (by linarith)] at hx'
    linarith [hx'.2]
  · refine ⟨x + 1, by simp, fun x' hx' ↦ .inr (div_nonpos_of_nonpos_of_nonneg hc ?_)⟩
    rw [uIcc_of_ge (by linarith)] at hx'
    linarith [hx'.1]

/-- The derivative `∂ₓU = -U∞ z f′′(z) / (2 (x + x₀))` of the similarity field. No
differentiability of `f′` is needed, as both sides are `0` where it fails. -/
theorem deriv_blasiusProfile_fst_fst :
    deriv (fun x ↦ (blasiusProfile Uinf ν x₀ f (x, y)).1) x =
      -(Uinf * blasiusVariable Uinf ν x₀ (x, y) *
        iteratedDeriv 2 f (blasiusVariable Uinf ν x₀ (x, y)) / (2 * (x + x₀))) := by
  simp only [blasiusProfile_fst, iteratedDeriv_succ, iteratedDeriv_zero, deriv_const_mul_field]
  by_cases h0 : blasiusVariable Uinf ν x₀ (x, y) = 0
  · -- `U` is constant on a segment ending at `x`, so its derivative can only be `0`.
    obtain ⟨t, ht, hvar⟩ := exists_forall_mem_uIcc_blasiusVariable_eq_zero h0
    have hd : deriv (fun x ↦ deriv f (blasiusVariable Uinf ν x₀ (x, y))) x = 0 :=
      deriv_eq_zero_of_forall_mem_uIcc_eq (c := deriv f 0) ht (fun x' hx' ↦ by rw [hvar x' hx'])
        right_mem_uIcc
    simp [hd, h0]
  · have hx : x + x₀ ≠ 0 := fun hx ↦ h0 (by simp [blasiusVariable_apply, hx])
    have hs : ContDiffAt ℝ 1 (fun x ↦ blasiusVariable Uinf ν x₀ (x, y)) x :=
      (contDiffOn_blasiusVariable.contDiffAt
        ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hx)).comp x (by fun_prop)
    have h := (hs.hasStrictDerivAt (hasDerivAt_blasiusVariable_fst hx)
      one_ne_zero).deriv_scomp_of_ne_zero
        (neg_ne_zero.2 (div_ne_zero h0 (mul_ne_zero two_ne_zero hx))) (deriv f)
    simp only [Function.comp_def, smul_eq_mul] at h
    rw [h]
    ring

/-- The derivative `∂_yU = U∞ √(U∞ / (ν (x + x₀))) f′′(z)` of the similarity field. No
differentiability of `f′` is needed, as both sides are `0` where it fails. -/
theorem deriv_blasiusProfile_fst_snd :
    (deriv fun y ↦ (blasiusProfile Uinf ν x₀ f (x, y)).1) = fun y ↦
      Uinf * (√(Uinf / (ν * (x + x₀))) * iteratedDeriv 2 f (blasiusVariable Uinf ν x₀ (x, y))) := by
  funext y
  simp only [blasiusProfile_fst, blasiusVariable_apply, mul_comm _ (√(Uinf / (ν * (x + x₀)))),
    deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [deriv_comp_mul_left, smul_eq_mul]

/-- The second derivative `∂_y²U = (U∞² / (ν (x + x₀))) f′′′(z)` of the similarity field. -/
theorem deriv_deriv_blasiusProfile_fst_snd (h : 0 ≤ Uinf / (ν * (x + x₀))) :
    deriv (deriv fun y ↦ (blasiusProfile Uinf ν x₀ f (x, y)).1) y =
      Uinf * (Uinf / (ν * (x + x₀)) * iteratedDeriv 3 f (blasiusVariable Uinf ν x₀ (x, y))) := by
  simp only [deriv_blasiusProfile_fst_snd, blasiusVariable_apply,
    mul_comm _ (√(Uinf / (ν * (x + x₀)))), deriv_const_mul_field]
  rw [deriv_comp_mul_left, ← iteratedDeriv_succ, smul_eq_mul, ← mul_assoc (√_),
    Real.mul_self_sqrt h]

/-- The identity `sqrt_mul_sqrt_eq` holds for every viscosity after multiplication by the similarity
variable, which vanishes for `ν ≤ 0`. -/
private theorem sqrt_mul_sqrt_mul_blasiusVariable (hU : 0 ≤ Uinf) (hx : -x₀ < x) :
    √(ν * Uinf / (x + x₀)) * √(Uinf / (ν * (x + x₀))) * blasiusVariable Uinf ν x₀ (x, y) =
      Uinf / (x + x₀) * blasiusVariable Uinf ν x₀ (x, y) := by
  have hs : 0 < x + x₀ := by linarith
  rcases le_or_gt ν 0 with hν | hν
  · have h : blasiusVariable Uinf ν x₀ (x, y) = 0 := by
      rw [blasiusVariable_apply, Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hU (mul_nonpos_of_nonpos_of_nonneg hν hs.le)), mul_zero]
    simp [h]
  · rw [sqrt_mul_sqrt_eq hU hν hs]

/-- The derivative `∂_yV = U∞ z f′′(z) / (2 (x + x₀))` of the similarity field. -/
theorem hasDerivAt_blasiusProfile_snd_snd (hU : 0 ≤ Uinf) (hx : -x₀ < x)
    (hf : DifferentiableAt ℝ f (blasiusVariable Uinf ν x₀ (x, y)))
    (hf' : DifferentiableAt ℝ (deriv f) (blasiusVariable Uinf ν x₀ (x, y))) :
    HasDerivAt (fun y ↦ (blasiusProfile Uinf ν x₀ f (x, y)).2)
      (Uinf * blasiusVariable Uinf ν x₀ (x, y) *
        iteratedDeriv 2 f (blasiusVariable Uinf ν x₀ (x, y)) / (2 * (x + x₀))) y := by
  set η := blasiusVariable Uinf ν x₀ (x, y)
  have hG : HasDerivAt (fun η ↦ η * deriv f η - f η) (η * iteratedDeriv 2 f η) η := by
    refine (((hasDerivAt_id η).fun_mul hf'.hasDerivAt).fun_sub hf.hasDerivAt).congr_deriv ?_
    simp [iteratedDeriv_succ]
  refine ((hG.comp y hasDerivAt_blasiusVariable_snd).const_mul
    (√(ν * Uinf / (x + x₀)) / 2)).congr_deriv ?_
  rw [div_mul_eq_div_div _ 2]
  linear_combination (iteratedDeriv 2 f η / 2) *
    sqrt_mul_sqrt_mul_blasiusVariable (ν := ν) (y := y) hU hx

/-- **The Blasius similarity field is divergence-free**, for every function `f` that is twice
differentiable at the similarity variable and every viscosity. -/
theorem deriv_blasiusProfile_fst_add_deriv_blasiusProfile_snd (hU : 0 ≤ Uinf) {z : ℝ × ℝ}
    (hx : -x₀ < z.1) (hf : DifferentiableAt ℝ f (blasiusVariable Uinf ν x₀ z))
    (hf' : DifferentiableAt ℝ (deriv f) (blasiusVariable Uinf ν x₀ z)) :
    deriv (fun x ↦ (blasiusProfile Uinf ν x₀ f (x, z.2)).1) z.1 +
      deriv (fun y ↦ (blasiusProfile Uinf ν x₀ f (z.1, y)).2) z.2 = 0 := by
  rw [deriv_blasiusProfile_fst_fst,
    (hasDerivAt_blasiusProfile_snd_snd hU hx hf hf').deriv, neg_add_cancel]

/-- **The momentum defect of the Blasius similarity field**:
`U ∂ₓU + V ∂_yU - ν ∂_y²U = -(U∞² / (x + x₀)) (f′′′(z) + f(z) f′′(z) / 2)`. It holds for every
function `f`, the derivatives being `0` where they do not exist. -/
theorem blasiusProfile_momentum (hU : 0 ≤ Uinf) (hν : 0 < ν) {z : ℝ × ℝ} (hx : -x₀ < z.1) :
    (blasiusProfile Uinf ν x₀ f z).1 * deriv (fun x ↦ (blasiusProfile Uinf ν x₀ f (x, z.2)).1) z.1 +
        (blasiusProfile Uinf ν x₀ f z).2 *
          deriv (fun y ↦ (blasiusProfile Uinf ν x₀ f (z.1, y)).1) z.2 -
        ν * deriv (deriv fun y ↦ (blasiusProfile Uinf ν x₀ f (z.1, y)).1) z.2 =
      -(Uinf ^ 2 / (z.1 + x₀) * (iteratedDeriv 3 f (blasiusVariable Uinf ν x₀ z) +
        f (blasiusVariable Uinf ν x₀ z) *
          iteratedDeriv 2 f (blasiusVariable Uinf ν x₀ z) / 2)) := by
  have hs : 0 < z.1 + x₀ := neg_lt_iff_pos_add.1 hx
  rw [deriv_blasiusProfile_fst_fst,
    deriv_deriv_blasiusProfile_fst_snd (by positivity), deriv_blasiusProfile_fst_snd,
    blasiusProfile_fst, blasiusProfile_snd, div_mul_eq_div_div _ 2]
  set η := blasiusVariable Uinf ν x₀ z
  have hν' : ν * (Uinf / (ν * (z.1 + x₀))) = Uinf / (z.1 + x₀) := by field_simp
  linear_combination (Uinf * iteratedDeriv 2 f η * (η * deriv f η - f η) / 2) *
    sqrt_mul_sqrt_eq hU hν hs - Uinf * iteratedDeriv 3 f η * hν'

/-! ### The Prandtl equations -/

/-- The similarity field of a function of class `C^(n+1)` on `(0, ∞)` is of class `C^n` on
`{x > -x₀, y > 0}`. For `U∞ / ν ≤ 0` the field is constant. -/
theorem contDiffOn_blasiusProfile {n : WithTop ℕ∞} (hf : ContDiffOn ℝ (n + 1) f (Ioi 0)) :
    ContDiffOn ℝ n (blasiusProfile Uinf ν x₀ f) {z | -x₀ < z.1 ∧ 0 < z.2} := by
  have hs (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | -x₀ < z.1 ∧ 0 < z.2}) : 0 < z.1 + x₀ :=
    neg_lt_iff_pos_add.1 hz.1
  rcases le_or_gt (Uinf / ν) 0 with hc | hc
  · refine (contDiffOn_const (c := (Uinf * deriv f 0, (0 : ℝ)))).congr fun z hz ↦ ?_
    have hvar : blasiusVariable Uinf ν x₀ z = 0 := by
      rw [blasiusVariable_apply, ← div_div, Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hc (hs z hz).le), mul_zero]
    have hνU : ν * Uinf ≤ 0 :=
      mul_nonpos_iff.2 ((div_nonpos_iff.1 hc).symm.imp And.symm And.symm)
    ext
    · rw [blasiusProfile_fst, hvar]
    · rw [blasiusProfile_snd, Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hνU (hs z hz).le), zero_div, zero_mul]
  · have hνU : 0 < ν * Uinf :=
      mul_pos_iff.2 ((div_pos_iff.1 hc).imp And.symm And.symm)
    have hvar : ContDiffOn ℝ n (blasiusVariable Uinf ν x₀) {z | -x₀ < z.1 ∧ 0 < z.2} :=
      contDiffOn_blasiusVariable.mono fun z hz ↦ (hs z hz).ne'
    have hmaps : MapsTo (blasiusVariable Uinf ν x₀) {z | -x₀ < z.1 ∧ 0 < z.2} (Ioi 0) :=
      fun _ hz ↦ blasiusVariable_pos hc hz.1 hz.2
    have hf₁ := (hf.deriv_of_isOpen isOpen_Ioi le_rfl).comp hvar hmaps
    have hr : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ √(ν * Uinf / (z.1 + x₀)))
        {z | -x₀ < z.1 ∧ 0 < z.2} :=
      (contDiffOn_const.div (contDiffOn_fst.add contDiffOn_const) fun z hz ↦ (hs z hz).ne').sqrt
        fun z hz ↦ (div_pos hνU (hs z hz)).ne'
    exact (contDiffOn_const.mul hf₁).prodMk ((hr.div_const 2).mul
      ((hvar.mul hf₁).sub ((hf.of_le le_self_add).comp hvar hmaps)))

/-- If `f′′′` is continuous on `(0, ∞)`, then `∂_y²U` is continuous on `{x > -x₀, y > 0}`. -/
private theorem continuousOn_deriv_deriv_blasiusProfile_fst_snd (hU : 0 < Uinf) (hν : 0 < ν)
    (hf : ContinuousOn (iteratedDeriv 3 f) (Ioi 0)) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦ deriv (deriv fun y ↦ (blasiusProfile Uinf ν x₀ f (z.1, y)).1) z.2)
      {z | -x₀ < z.1 ∧ 0 < z.2} := by
  have hs (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | -x₀ < z.1 ∧ 0 < z.2}) : 0 < ν * (z.1 + x₀) :=
    mul_pos hν (neg_lt_iff_pos_add.1 hz.1)
  have hvar : ContinuousOn (blasiusVariable Uinf ν x₀) {z | -x₀ < z.1 ∧ 0 < z.2} :=
    (contDiffOn_blasiusVariable (n := 0)).continuousOn.mono fun _ hz ↦
      (neg_lt_iff_pos_add.1 hz.1).ne'
  have hc : ContinuousOn (fun z : ℝ × ℝ ↦ Uinf * (Uinf / (ν * (z.1 + x₀)) *
      iteratedDeriv 3 f (blasiusVariable Uinf ν x₀ z))) {z | -x₀ < z.1 ∧ 0 < z.2} :=
    continuousOn_const.mul ((continuousOn_const.div (by fun_prop) fun z hz ↦ (hs z hz).ne').mul
      (hf.comp hvar fun _ hz ↦ blasiusVariable_pos (div_pos hU hν) hz.1 hz.2))
  exact hc.congr fun z hz ↦ deriv_deriv_blasiusProfile_fst_snd (div_pos hU (hs z hz)).le

/-- **The Blasius similarity field and the Prandtl equations.** Let `U∞, ν > 0`, `x₀ ∈ ℝ` and let
`f` be of class `C³` on `(0, ∞)`. On `{x > -x₀, y > 0}` the similarity field of `f` is a classical
solution of the stationary Prandtl equations with constant pressure exactly when
`f′′′ + f f′′ / 2 = 0` on `(0, ∞)`. -/
theorem isStationaryPrandtlSolution_blasiusProfile_iff (hU : 0 < Uinf) (hν : 0 < ν)
    (hf : ContDiffOn ℝ 3 f (Ioi 0)) :
    IsStationaryPrandtlSolution ν 0 {z | -x₀ < z.1 ∧ 0 < z.2} (blasiusProfile Uinf ν x₀ f) ↔
      ∀ η, 0 < η → iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η / 2 = 0 := by
  have hf₁ : ContDiffOn ℝ 2 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf₂ : ContDiffOn ℝ 1 (iteratedDeriv 2 f) (Ioi 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hf₁.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf₃ : ContinuousOn (iteratedDeriv 3 f) (Ioi 0) := by
    rw [iteratedDeriv_succ]
    exact hf₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hd {η : ℝ} (hη : 0 < η) : DifferentiableAt ℝ (deriv f) η :=
    (hf₁.contDiffAt (Ioi_mem_nhds hη)).differentiableAt two_ne_zero
  have hpos {z : ℝ × ℝ} (hz : z ∈ {z : ℝ × ℝ | -x₀ < z.1 ∧ 0 < z.2}) :
      0 < blasiusVariable Uinf ν x₀ z := blasiusVariable_pos (div_pos hU hν) hz.1 hz.2
  constructor
  · intro h η hη
    have hs : -x₀ < Uinf / ν - x₀ := by linarith [div_pos hU hν]
    have hm := (blasiusProfile_momentum hU.le hν (z := (Uinf / ν - x₀, η)) hs).symm.trans
      (h.momentum _ ⟨hs, hη⟩)
    simpa [blasiusVariable_mk_div_sub hU.ne' hν.ne', hU.ne', hν.ne'] using hm
  · intro h
    refine ⟨(isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd),
      contDiffOn_blasiusProfile (hf.of_le (by norm_num)), fun z hz ↦ ?_, ?_, fun z hz ↦ ?_,
      fun z hz ↦ ?_⟩
    · rw [deriv_blasiusProfile_fst_snd]
      have h₂ : DifferentiableAt ℝ (iteratedDeriv 2 f) (blasiusVariable Uinf ν x₀ (z.1, z.2)) :=
        (hf₂.contDiffAt (Ioi_mem_nhds (hpos hz))).differentiableAt one_ne_zero
      exact ((h₂.comp z.2 hasDerivAt_blasiusVariable_snd.differentiableAt).const_mul _).const_mul _
    · exact continuousOn_deriv_deriv_blasiusProfile_fst_snd hU hν hf₃
    · rw [blasiusProfile_momentum hU.le hν hz.1, h _ (hpos hz)]
      simp
    · exact deriv_blasiusProfile_fst_add_deriv_blasiusProfile_snd hU.le hz.1
        ((hf.contDiffAt (Ioi_mem_nhds (hpos hz))).differentiableAt three_ne_zero) (hd (hpos hz))

/-! ### Blasius functions -/

/-- A Blasius function is a `C³` function `f` with `f′′′ + f f′′ / 2 = 0` on `(0, ∞)`,
`f(0) = f′(0) = 0` and `f′(z) → 1` as `z → ∞`. Only its values on `[0, ∞)` enter the boundary-layer
profile `TauCeti.blasiusProfile`. -/
structure IsBlasiusFunction (f : ℝ → ℝ) : Prop where
  /-- The function is three times continuously differentiable. -/
  contDiff : ContDiff ℝ 3 f
  /-- The Blasius equation. -/
  ode : ∀ η, 0 < η → iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η / 2 = 0
  /-- The normal velocity vanishes at the wall. -/
  apply_zero : f 0 = 0
  /-- The tangential velocity vanishes at the wall. -/
  deriv_zero : deriv f 0 = 0
  /-- The tangential velocity matches the outer flow. -/
  tendsto_deriv : Tendsto (deriv f) atTop (𝓝 1)

/-- **Blasius functions are the boundary layers of similarity form.** For `U∞, ν > 0`, a `C³`
function `f` is a Blasius function exactly when its similarity field solves the stationary Prandtl
equations with constant pressure on `{x > -x₀, y > 0}`, vanishes at the wall, and has tangential
velocity tending to `U∞` as `y → ∞`. -/
theorem isBlasiusFunction_iff (hU : 0 < Uinf) (hν : 0 < ν) (x₀ : ℝ) (hf : ContDiff ℝ 3 f) :
    IsBlasiusFunction f ↔
      IsStationaryPrandtlSolution ν 0 {z | -x₀ < z.1 ∧ 0 < z.2} (blasiusProfile Uinf ν x₀ f) ∧
        (∀ x, -x₀ < x → blasiusProfile Uinf ν x₀ f (x, 0) = 0) ∧
        ∀ x, -x₀ < x → Tendsto (fun y ↦ (blasiusProfile Uinf ν x₀ f (x, y)).1) atTop (𝓝 Uinf) := by
  rw [isStationaryPrandtlSolution_blasiusProfile_iff hU hν hf.contDiffOn]
  refine ⟨fun h ↦ ⟨h.ode, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hode, hwall, hlim⟩ ↦ ?_⟩
  · exact (blasiusProfile_mk_zero_eq_zero_iff (div_pos hU hν) hx).2 ⟨h.apply_zero, h.deriv_zero⟩
  · exact (tendsto_blasiusProfile_fst_atTop_iff (div_pos hU hν) hx).2 h.tendsto_deriv
  · have hx : -x₀ < -x₀ + 1 := by linarith
    obtain ⟨h₀, h₁⟩ := (blasiusProfile_mk_zero_eq_zero_iff (div_pos hU hν) hx).1 (hwall _ hx)
    exact ⟨hf, hode, h₀, h₁,
      (tendsto_blasiusProfile_fst_atTop_iff (div_pos hU hν) hx).1 (hlim _ hx)⟩

/-! ### The normalisation `g′′′ + g g′′ = 0` -/

/-- **The second normalisation of the Blasius equation.** The function `g(η) = f(√2 η) / √2` solves
`g′′′ + g g′′ = 0` on `(0, ∞)` exactly when `f′′′ + f f′′ / 2 = 0` there. -/
theorem forall_blasius_comp_sqrt_two_iff :
    (∀ η, 0 < η → iteratedDeriv 3 (fun η ↦ f (√2 * η) / √2) η +
        f (√2 * η) / √2 * iteratedDeriv 2 (fun η ↦ f (√2 * η) / √2) η = 0) ↔
      ∀ η, 0 < η → iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η / 2 = 0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have key (η : ℝ) : iteratedDeriv 3 (fun η ↦ f (√2 * η) / √2) η +
      f (√2 * η) / √2 * iteratedDeriv 2 (fun η ↦ f (√2 * η) / √2) η =
        2 * (iteratedDeriv 3 f (√2 * η) + f (√2 * η) * iteratedDeriv 2 f (√2 * η) / 2) := by
    have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    simp only [iteratedDeriv_div_const, iteratedDeriv_comp_mul_left, smul_eq_mul]
    field_simp
    linear_combination iteratedDeriv 3 f (√2 * η) * hsq
  simp only [key, mul_eq_zero, two_ne_zero, false_or]
  refine ⟨fun h η hη ↦ ?_, fun h η hη ↦ h _ (mul_pos h2 hη)⟩
  simpa [mul_div_cancel₀, h2.ne'] using h (η / √2) (div_pos hη h2)

/-- **The Blasius profile in the second normalisation.** With `g(η) = f(√2 η) / √2` and
`η = y √(U∞ / (2 ν (x + x₀)))`, the similarity field of `f` is `U = U∞ g′(η)`,
`V = √(ν U∞ / (2 (x + x₀))) (η g′(η) - g(η))`. -/
theorem blasiusProfile_eq_comp_sqrt_two (Uinf ν x₀ : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    blasiusProfile Uinf ν x₀ f z =
      let g : ℝ → ℝ := fun η ↦ f (√2 * η) / √2
      let η := z.2 * √(Uinf / (2 * (ν * (z.1 + x₀))))
      (Uinf * deriv g η, √(ν * Uinf / (2 * (z.1 + x₀))) * (η * deriv g η - g η)) := by
  have h2 : √2 ≠ (0 : ℝ) := by positivity
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hsqrt (a b : ℝ) : √(a / (2 * b)) = √(a / b) / √2 := by
    rw [mul_comm, ← div_div, Real.sqrt_div' _ zero_le_two]
  have hη : √2 * (z.2 * √(Uinf / (2 * (ν * (z.1 + x₀))))) = blasiusVariable Uinf ν x₀ z := by
    rw [hsqrt, blasiusVariable_apply]
    field_simp
  have hg (η : ℝ) : deriv (fun η ↦ f (√2 * η) / √2) η = deriv f (√2 * η) := by
    rw [deriv_div_const, deriv_comp_mul_left, smul_eq_mul, mul_div_cancel_left₀ _ h2]
  ext
  · simp only [blasiusProfile_fst, hg, hη]
  · simp only [blasiusProfile_snd, hg, hη]
    rw [hsqrt, hsqrt, blasiusVariable_apply]
    field_simp
    rw [hsq]
    ring

end TauCeti
