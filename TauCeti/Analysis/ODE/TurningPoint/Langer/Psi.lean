/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.ODE.TurningPoint.Langer.Variable
import TauCeti.Analysis.ODE.Liouville.Transformation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The coefficient `ψ` of the Langer transformation

Let `I` be an open interval, `x₀ ∈ I`, and `f(x) = (x - x₀) p(x)` with `p` positive and `C²` on
`I`, and let `ζ = langerZeta f x₀` be the Langer variable, so that `ζ (dζ/dx)² = f` on `I`. The
change of variables `x ↦ ζ`, `W = (dζ/dx)^{1/2} w` carries `w'' = (u² f + g) w` to
`d²W/dζ² = (u² ζ + ψ) W`, with the coefficient

  `ψ = 5 / (16 ζ²) + (4 f f'' - 5 f'²) ζ / (16 f³) + ζ g / f`,

regarded here as a function of `x` (`TauCeti.langerPsi`). The first two terms are separately
singular at the turning point `x₀`, where `ζ` and `f` vanish; the value of `langerPsi` at `x₀` is
the junk value `0`. The density of the variation of Olver's error-control function is
`|ψ| |ζ|^{-1/2} dζ/dx` (`TauCeti.langerErrorDensity`).

## Main results

* `TauCeti.langerPsiRegular` and `TauCeti.continuousOn_langerPsiRegular`: the nonsingular
  formula and its continuity for continuous `g`;
* `TauCeti.langerPsi_eq`: for `x ∈ I`, `x ≠ x₀`, `ψ(x) = -F^{-3/4} d²(F^{-1/4})/dx² + g/F` with
  `F = (dζ/dx)²`;
* `TauCeti.continuousOn_update_langerPsi`: for `g` continuous on `I`, `ψ` extends continuously
  across `x₀`, the value at `x₀` being that of the second formula;
* `TauCeti.langerPsi_spec`: both statements together.

The interval is given as an open, order-connected set `I`, as in
`TauCeti.contDiffOn_langerZeta`; infinite endpoints are allowed.

## Proof

Write `d = dζ/dx`, which is positive and `C²` on `I` because `ζ` is `C³`. Both formulas equal
`(2 d d'' - 3 d'²) / (4 d⁴) + g / d²` off `x₀`: the second by differentiating
`F^{-1/4} = d^{-1/2}` twice, the first by differentiating `f = ζ d²` twice and simplifying with
`ζ ≠ 0`. The common value is continuous on all of `I`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 11, §3.1, (3.04)–(3.08), pp. 398–399, and Lemma 3.1, p. 399.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- The coefficient `ψ` of the transformed equation `d²W/dζ² = (u² ζ + ψ) W`, as a function of
`x`: `ψ = 5 / (16 ζ²) + (4 f f'' - 5 f'²) ζ / (16 f³) + ζ g / f` with `ζ = langerZeta f x₀`
(Olver, *Asymptotics and Special Functions*, Ch. 11, (3.06)). Its value at the turning point
`x₀` is a junk value; `TauCeti.continuousOn_update_langerPsi` extends it continuously. -/
noncomputable def langerPsi (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) : ℂ :=
  ((5 / (16 * langerZeta f x₀ x ^ 2) +
      (4 * f x * iteratedDeriv 2 f x - 5 * deriv f x ^ 2) * langerZeta f x₀ x / (16 * f x ^ 3) :
        ℝ) : ℂ) +
    (langerZeta f x₀ x : ℂ) * g x / (f x : ℂ)

/-- The defining formula of `TauCeti.langerPsi`. -/
theorem langerPsi_def (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) :
    langerPsi f g x₀ x =
      ((5 / (16 * langerZeta f x₀ x ^ 2) +
        (4 * f x * iteratedDeriv 2 f x - 5 * deriv f x ^ 2) * langerZeta f x₀ x /
          (16 * f x ^ 3) : ℝ) : ℂ) +
        (langerZeta f x₀ x : ℂ) * g x / (f x : ℂ) := (rfl)

/-- The density `|ψ| |ζ|^{-1/2} dζ/dx` of the variation of Olver's error-control function, as a
function of `x` (Olver, *Asymptotics and Special Functions*, Ch. 11, (3.07)–(3.08)). At the
turning point `x₀` it is `0`, a junk value, since `0 ^ (-1/2) = 0` for the real power. -/
noncomputable def langerErrorDensity (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) : ℝ :=
  ‖langerPsi f g x₀ x‖ * |langerZeta f x₀ x| ^ (-(1 / 2 : ℝ)) * deriv (langerZeta f x₀) x

/-- The defining formula of `TauCeti.langerErrorDensity`. -/
theorem langerErrorDensity_def (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) :
    langerErrorDensity f g x₀ x =
      ‖langerPsi f g x₀ x‖ * |langerZeta f x₀ x| ^ (-(1 / 2 : ℝ)) *
        deriv (langerZeta f x₀) x := (rfl)

/-- At the turning point `langerPsi` has the junk value `0`, since `ζ(x₀) = 0`. -/
@[simp]
theorem langerPsi_self (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ : ℝ) : langerPsi f g x₀ x₀ = 0 := by
  simp [langerPsi_def]

/-- At the turning point `langerErrorDensity` has the junk value `0`, since `ζ(x₀) = 0`. -/
@[simp]
theorem langerErrorDensity_self (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ : ℝ) :
    langerErrorDensity f g x₀ x₀ = 0 := by
  simp [langerErrorDensity_def]

variable {I : Set ℝ} {f p : ℝ → ℝ} {x₀ x : ℝ}

/-- The derivatives of the Langer variable up to the third, for `p` of class `C²`. -/
private lemma hasDerivAt_deriv_langerZeta (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x) :
    (∀ y ∈ I, HasDerivAt (langerZeta f x₀) (deriv (langerZeta f x₀) y) y) ∧
    (∀ y ∈ I, HasDerivAt (deriv (langerZeta f x₀)) (deriv (deriv (langerZeta f x₀)) y) y) ∧
    (∀ y ∈ I, HasDerivAt (deriv (deriv (langerZeta f x₀)))
      (deriv (deriv (deriv (langerZeta f x₀))) y) y) ∧
    ContinuousOn (deriv (deriv (deriv (langerZeta f x₀)))) I := by
  have h3 := contDiffOn_langerZeta (n := 2) hI hI' hx₀ hp hp0 hf
  have h2 := h3.deriv_of_isOpen hI (m := 2) le_rfl
  have h1 := h2.deriv_of_isOpen hI (m := 1) le_rfl
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
    (h1.deriv_of_isOpen hI (m := 0) le_rfl).continuousOn⟩
  · exact ((h3.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hy)).hasDerivAt
  · exact ((h2.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hy)).hasDerivAt
  · exact ((h1.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hy)).hasDerivAt

/-- The second formula for `ψ` without `g`: with `d = dζ/dx`,
`-(d²)^{-3/4} d²((d²)^{-1/4})/dx² = (2 d d'' - 3 d'²) / (4 d⁴)` on `I`. This is the
Liouville potential of the change of variables `ζ` (`TauCeti.liouvillePotential_eq`), divided by
`-d²`. -/
private lemma neg_rpow_mul_iteratedDeriv_two (hI : IsOpen I) (hI' : I.OrdConnected)
    (hx₀ : x₀ ∈ I) (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x)
    (hf : ∀ x ∈ I, f x = (x - x₀) * p x) (hx : x ∈ I) :
    -(deriv (langerZeta f x₀) x ^ 2) ^ (-(3 / 4 : ℝ)) *
        iteratedDeriv 2 (fun y ↦ (deriv (langerZeta f x₀) y ^ 2) ^ (-(1 / 4 : ℝ))) x =
      (2 * deriv (langerZeta f x₀) x * deriv (deriv (deriv (langerZeta f x₀))) x -
          3 * deriv (deriv (langerZeta f x₀)) x ^ 2) / (4 * deriv (langerZeta f x₀) x ^ 4) := by
  have hpos : ∀ y ∈ I, 0 < deriv (langerZeta f x₀) y := fun y hy ↦
    deriv_langerZeta_pos hI hI' hx₀ hp.continuousOn hp0 hf hy
  have h := liouvillePotential_eq (langerZeta f x₀) (fun _ ↦ 0)
    ((contDiffOn_langerZeta (n := 2) hI hI' hx₀ hp hp0 hf).contDiffAt (hI.mem_nhds hx))
    (hpos x hx)
  -- `(d²)^{-1/4} = (√d)⁻¹` near `x`, so both sides involve the same second derivative
  have hfun : (fun y ↦ (deriv (langerZeta f x₀) y ^ 2) ^ (-(1 / 4 : ℝ))) =ᶠ[𝓝 x]
      fun t ↦ (Real.sqrt (deriv (langerZeta f x₀) t))⁻¹ :=
    eventually_of_mem (hI.mem_nhds hx) fun t ht ↦ by
      beta_reduce
      rw [← Real.rpow_natCast_mul (hpos t ht).le, Real.sqrt_eq_rpow, ← Real.rpow_neg (hpos t ht).le]
      norm_num
  simp only [liouvillePotential_apply, mul_zero, zero_add] at h
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun.deriv.deriv_eq]
  set d := deriv (langerZeta f x₀) x
  set D := deriv (deriv fun t ↦ (Real.sqrt (deriv (langerZeta f x₀) t))⁻¹) x
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 (hpos x hx)
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt (hpos x hx).le
  have h34 : (d ^ 2) ^ (-(3 / 4 : ℝ)) = (Real.sqrt d ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast_mul (hpos x hx).le, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (hpos x hx).le, ← Real.rpow_neg (hpos x hx).le]
    norm_num
  have hD : D = (3 * deriv (deriv (langerZeta f x₀)) x ^ 2 / (4 * d ^ 2) -
      deriv (deriv (deriv (langerZeta f x₀))) x / (2 * d)) / Real.sqrt d := by
    rw [← h]
    field_simp
  rw [h34, hD]
  generalize Real.sqrt d = s at hs hs0 ⊢
  rw [← hs]
  field_simp
  ring

/-- The real part of the first formula for `ψ`: off the turning point,
`5 / (16 ζ²) + (4 f f'' - 5 f'²) ζ / (16 f³) = (2 d d'' - 3 d'²) / (4 d⁴)` with `d = dζ/dx`. -/
private lemma langerPsi_real_part_eq (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (hx : x ∈ I) (hz : langerZeta f x₀ x ≠ 0) :
    5 / (16 * langerZeta f x₀ x ^ 2) +
        (4 * f x * iteratedDeriv 2 f x - 5 * deriv f x ^ 2) * langerZeta f x₀ x /
          (16 * f x ^ 3) =
      (2 * deriv (langerZeta f x₀) x * deriv (deriv (deriv (langerZeta f x₀))) x -
          3 * deriv (deriv (langerZeta f x₀)) x ^ 2) / (4 * deriv (langerZeta f x₀) x ^ 4) := by
  obtain ⟨hζ, hd, hd1, -⟩ := hasDerivAt_deriv_langerZeta hI hI' hx₀ hp hp0 hf
  have hfeq : ∀ y ∈ I, langerZeta f x₀ y * deriv (langerZeta f x₀) y ^ 2 = f y :=
    fun y hy ↦ langerZeta_mul_deriv_sq hI hI' hx₀ hp.continuousOn hp0 hf hy
  have he := (deriv_langerZeta_pos hI hI' hx₀ hp.continuousOn hp0 hf hx).ne'
  set ζ := langerZeta f x₀
  set d := deriv ζ
  set d1 := deriv d
  -- `f = ζ d²` on `I`, differentiated twice
  have hf1 : ∀ y ∈ I, HasDerivAt f (d y ^ 3 + 2 * ζ y * d y * d1 y) y := fun y hy ↦ by
    convert ((hζ y hy).mul ((hd y hy).pow 2)).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hy) fun t ht ↦ (hfeq t ht).symm) using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hf2 := ((((hd x hx).pow 3).add ((((hζ x hx).const_mul 2).mul (hd x hx)).mul
    (hd1 x hx)))).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hx) fun y hy ↦ (hf1 y hy).deriv)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hf2.deriv, (hf1 x hx).deriv, ← hfeq x hx]
  simp only [Pi.mul_apply]
  field_simp
  push_cast
  ring

/-- Olver's coefficient in the original coordinate, using the nonsingular expression
`-F^(-3/4) (F^(-1/4))'' + g/F` for `F = (ζ')²`. -/
noncomputable def langerPsiRegular (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) : ℂ :=
  ((-(deriv (langerZeta f x₀) x ^ 2) ^ (-(3 / 4 : ℝ)) *
    iteratedDeriv 2 (fun y ↦ (deriv (langerZeta f x₀) y ^ 2) ^ (-(1 / 4 : ℝ))) x : ℝ) : ℂ) +
    g x / ((deriv (langerZeta f x₀) x ^ 2 : ℝ) : ℂ)

theorem langerPsiRegular_def (f : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) :
    langerPsiRegular f g x₀ x =
      ((-(deriv (langerZeta f x₀) x ^ 2) ^ (-(3 / 4 : ℝ)) *
        iteratedDeriv 2 (fun y ↦ (deriv (langerZeta f x₀) y ^ 2) ^ (-(1 / 4 : ℝ))) x : ℝ) : ℂ) +
        g x / ((deriv (langerZeta f x₀) x ^ 2 : ℝ) : ℂ) := (rfl)

/-- **The second formula for `ψ`.** Off the turning point, `ψ = -F^{-3/4} d²(F^{-1/4})/dx² + g/F`
with `F = (dζ/dx)²` (Olver, *Asymptotics and Special Functions*, Ch. 11, (3.04)–(3.06)). -/
theorem langerPsi_eq (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    (g : ℝ → ℂ) (hx : x ∈ I) (hne : x ≠ x₀) :
    langerPsi f g x₀ x = langerPsiRegular f g x₀ x := by
  have hz : langerZeta f x₀ x ≠ 0 := fun h ↦ hne <|
    (strictMonoOn_langerZeta hI hI' hx₀ hp.continuousOn hp0 hf).injOn hx hx₀
      (h.trans (langerZeta_self f x₀).symm)
  have he := (deriv_langerZeta_pos hI hI' hx₀ hp.continuousOn hp0 hf hx).ne'
  rw [langerPsi_def, langerPsiRegular_def, langerPsi_real_part_eq hI hI' hx₀ hp hp0 hf hx hz,
    neg_rpow_mul_iteratedDeriv_two hI hI' hx₀ hp hp0 hf hx,
    ← langerZeta_mul_deriv_sq hI hI' hx₀ hp.continuousOn hp0 hf hx]
  push_cast
  have hz' : (langerZeta f x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz
  have he' : ((deriv (langerZeta f x₀) x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  field_simp

/-- The perturbation is continuous through the turning point for continuous `g`. -/
theorem continuousOn_langerPsiRegular (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    {g : ℝ → ℂ} (hg : ContinuousOn g I) :
    ContinuousOn (langerPsiRegular f g x₀) I := by
  obtain ⟨-, hd, hd1, hd2⟩ := hasDerivAt_deriv_langerZeta hI hI' hx₀ hp hp0 hf
  have hpos : ∀ y ∈ I, deriv (langerZeta f x₀) y ≠ 0 := fun y hy ↦
    (deriv_langerZeta_pos hI hI' hx₀ hp.continuousOn hp0 hf hy).ne'
  have hc : ContinuousOn (deriv (langerZeta f x₀)) I := fun y hy ↦
    (hd y hy).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (deriv (deriv (langerZeta f x₀))) I := fun y hy ↦
    (hd1 y hy).continuousAt.continuousWithinAt
  -- the common value of the two formulas, continuous on `I`
  have hF : ContinuousOn (fun y ↦
      (((2 * deriv (langerZeta f x₀) y * deriv (deriv (deriv (langerZeta f x₀))) y -
          3 * deriv (deriv (langerZeta f x₀)) y ^ 2) / (4 * deriv (langerZeta f x₀) y ^ 4) :
          ℝ) : ℂ) + g y / ((deriv (langerZeta f x₀) y ^ 2 : ℝ) : ℂ)) I :=
    (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.mul hc).mul hd2).sub
      (continuousOn_const.mul (hc1.pow 2)) |>.div (continuousOn_const.mul (hc.pow 4))
        fun y hy ↦ by simp [hpos y hy])).add
      (hg.div (Complex.continuous_ofReal.comp_continuousOn (hc.pow 2)) fun y hy ↦ by
        simp [hpos y hy])
  refine hF.congr fun y hy ↦ ?_
  rw [langerPsiRegular_def, neg_rpow_mul_iteratedDeriv_two hI hI' hx₀ hp hp0 hf hy]

/-- **Continuity of `ψ` across the turning point.** For `g` continuous on `I`, the coefficient `ψ`,
redefined at `x₀` as the value there of the second formula
`-F^{-3/4} d²(F^{-1/4})/dx² + g/F`, `F = (dζ/dx)²`, is continuous on `I` (Olver, *Asymptotics
and Special Functions*, Ch. 11, §3.1 and Lemma 3.1). -/
theorem continuousOn_update_langerPsi (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    {g : ℝ → ℂ} (hg : ContinuousOn g I) :
    ContinuousOn (Function.update (langerPsi f g x₀) x₀ (langerPsiRegular f g x₀ x₀)) I := by
  refine (continuousOn_langerPsiRegular hI hI' hx₀ hp hp0 hf hg).congr fun y hy ↦ ?_
  rcases eq_or_ne y x₀ with rfl | hne
  · rw [Function.update_self]
  · rw [Function.update_of_ne hne, langerPsi_eq hI hI' hx₀ hp hp0 hf g hy hne]

/-- **The coefficient `ψ`.** For `g` continuous on `I`, `ψ` extends continuously across the
turning point, and off it equals `-F^{-3/4} d²(F^{-1/4})/dx² + g/F` with `F = (dζ/dx)²` (Olver,
*Asymptotics and Special Functions*, Ch. 11, (3.04)–(3.06) and Lemma 3.1). -/
theorem langerPsi_spec (hI : IsOpen I) (hI' : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hp0 : ∀ x ∈ I, 0 < p x) (hf : ∀ x ∈ I, f x = (x - x₀) * p x)
    {g : ℝ → ℂ} (hg : ContinuousOn g I) :
    (∃ L : ℂ, ContinuousOn (Function.update (langerPsi f g x₀) x₀ L) I) ∧
      ∀ x ∈ I, x ≠ x₀ → langerPsi f g x₀ x = langerPsiRegular f g x₀ x :=
  ⟨⟨_, continuousOn_update_langerPsi hI hI' hx₀ hp hp0 hf hg⟩,
    fun _ hx hne ↦ langerPsi_eq hI hI' hx₀ hp hp0 hf g hx hne⟩

end TauCeti
