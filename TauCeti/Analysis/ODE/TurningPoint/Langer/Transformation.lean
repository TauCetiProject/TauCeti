/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TurningPoint.Langer.Psi
import TauCeti.Analysis.ODE.Liouville.Transformation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Langer transformation through a simple turning point

For `ζ = langerZeta f x₀`, write `d = ζ'`. The substitution `w = d^(-1/2) W ∘ ζ` relates
the equation with coefficient `u² f + g` to an Airy equation with a regular perturbation.
The coefficient `langerPsiRegular` uses Olver's second formula even at the turning point,
where the two singular terms in `langerPsi` cannot be evaluated separately.

* `iteratedDeriv_two_langer_iff` transports the equation in either direction at each point.
* `exists_langer_solution` constructs the transformed solution on the whole image interval.

The cancellation of the first derivative is the Liouville rescaling identity
`TauCeti.iteratedDeriv_two_deriv_rpow_smul_comp`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 11, §3.1, (3.01)–(3.06),
  pp. 397–398.
-/

public section

open scoped ContDiff
open Set Filter Topology Function

namespace TauCeti

variable {I : Set ℝ} {f p : ℝ → ℝ} {x₀ x : ℝ} {g w W : ℝ → ℂ}
  (hI : IsOpen I) (hc : I.OrdConnected) (hx₀ : x₀ ∈ I)
  (hp : ContDiffOn ℝ 2 p I) (hpos : ∀ t ∈ I, 0 < p t)
  (hf : ∀ t ∈ I, f t = (t - x₀) * p t)

include hI hc hx₀ hp hpos hf

/-- The factor multiplying the perturbation cancels the second derivative of the rescaling. -/
private theorem langerPsiRegular_mul (hx : x ∈ I) :
    let d := deriv (langerZeta f x₀)
    let A := fun y ↦ d y ^ (-(1 / 2) : ℝ)
    ((A x * d x ^ 2 : ℝ) : ℂ) * langerPsiRegular f g x₀ x =
      A x * g x - iteratedDeriv 2 A x := by
  intro d A
  have hd (t) (ht : t ∈ I) : 0 < d t :=
    deriv_langerZeta_pos hI hc hx₀ hp.continuousOn hpos hf ht
  have he : (fun y ↦ (d y ^ 2) ^ (-(1 / 4 : ℝ))) =ᶠ[𝓝 x] A := by
    filter_upwards [hI.mem_nhds hx] with y hy
    dsimp [A]
    rw [← Real.rpow_natCast_mul (hd y hy).le]
    norm_num
  have hD := hd x hx
  have hcancel : A x * d x ^ 2 * (d x ^ 2) ^ (-(3 / 4 : ℝ)) = 1 := by
    dsimp [A]
    rw [← Real.rpow_natCast_mul hD.le, ← Real.rpow_natCast (d x) 2,
      ← Real.rpow_add hD, ← Real.rpow_add hD]
    norm_num
  rw [langerPsiRegular_def, (he.iteratedDeriv 2).eq_of_nhds]
  have hne := Complex.ofReal_ne_zero.mpr hD.ne'
  have hcan : (A x : ℂ) * (d x : ℂ) ^ 2 * ((d x ^ 2) ^ (-(3 / 4 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast hcancel
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [mul_add, ← mul_assoc, mul_neg, hcan, neg_one_mul, mul_assoc _ _ (g x / _),
    mul_div_cancel₀ _ (pow_ne_zero 2 hne)]
  ring

/-- The Langer substitution transports the complex equation in both directions, including
at the turning point. The parameter `c` can in particular be `u²`. -/
theorem iteratedDeriv_two_langer_iff (hW : ContDiffAt ℝ 2 W (langerZeta f x₀ x))
    (hw : w =ᶠ[𝓝 x] fun t ↦ deriv (langerZeta f x₀) t ^ (-(1 / 2) : ℝ) • W (langerZeta f x₀ t))
    (c : ℂ) (hx : x ∈ I) :
    iteratedDeriv 2 w x = (c * f x + g x) * w x ↔
      iteratedDeriv 2 W (langerZeta f x₀ x) =
        (c * langerZeta f x₀ x + langerPsiRegular f g x₀ x) * W (langerZeta f x₀ x) := by
  set ζ := langerZeta f x₀
  have hz : ContDiffOn ℝ 3 ζ I := contDiffOn_langerZeta (n := 2) hI hc hx₀ hp hpos hf
  have hd (t) (ht : t ∈ I) : 0 < deriv ζ t :=
    deriv_langerZeta_pos hI hc hx₀ hp.continuousOn hpos hf ht
  obtain ⟨U, hU, hWU⟩ := hW.contDiffOn le_rfl (by simp)
  have hJ := hz.continuousOn.isOpen_inter_preimage hI (isOpen_interior (s := U))
  have hxJ : x ∈ I ∩ ζ ⁻¹' interior U := ⟨hx, mem_interior_iff_mem_nhds.mpr hU⟩
  have hD := hd x hx
  have ha := Real.rpow_pos_of_pos hD (-(1 / 2) : ℝ)
  have hn := Complex.ofReal_ne_zero.mpr (mul_pos ha (sq_pos_of_pos hD)).ne'
  rw [(hw.iteratedDeriv 2).eq_of_nhds,
    iteratedDeriv_two_deriv_rpow_smul_comp hJ isOpen_interior (hz.mono inter_subset_left)
      (fun t ht ↦ hd t ht.1) (hWU.mono interior_subset) (fun _ ht ↦ ht.2) hxJ,
    hw.eq_of_nhds, ← langerZeta_mul_deriv_sq hI hc hx₀ hp.continuousOn hpos hf hx]
  conv_rhs => rw [← mul_right_inj' hn]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have h := langerPsiRegular_mul (g := g) hI hc hx₀ hp hpos hf hx
  dsimp only at h
  rw [Complex.ofReal_mul] at h
  constructor
  · intro e
    linear_combination e - W (ζ x) * h
  · intro e
    linear_combination e + W (ζ x) * h

/-- A solution in the original coordinate gives a solution on the whole image interval.
The identity at `ζ t` specifies the transformed function everywhere on that interval. -/
theorem exists_langer_solution (hw : ContDiffOn ℝ 2 w I) (c : ℂ)
    (heq : ∀ t ∈ I, iteratedDeriv 2 w t = (c * f t + g t) * w t) :
    ∃ W : ℝ → ℂ, ContDiffOn ℝ 2 W (langerZeta f x₀ '' I) ∧
      ∀ t ∈ I, W (langerZeta f x₀ t) = Real.sqrt (deriv (langerZeta f x₀) t) • w t ∧
        iteratedDeriv 2 W (langerZeta f x₀ t) =
          (c * langerZeta f x₀ t + langerPsiRegular f g x₀ t) * W (langerZeta f x₀ t) := by
  let ζ := langerZeta f x₀
  have hz : ContDiffOn ℝ 3 ζ I := contDiffOn_langerZeta (n := 2) hI hc hx₀ hp hpos hf
  have hd (t) (ht : t ∈ I) : 0 < deriv ζ t :=
    deriv_langerZeta_pos hI hc hx₀ hp.continuousOn hpos hf ht
  have hi : InjOn ζ I := (strictMonoOn_langerZeta hI hc hx₀ hp.continuousOn hpos hf).injOn
  have hinv := contDiffOn_invFunOn_langerZeta (n := 2) hI hc hx₀ hpos hf hp
  let W := (fun t ↦ Real.sqrt (deriv ζ t) • w t) ∘ invFunOn ζ I
  have hW : ContDiffOn ℝ 2 W (ζ '' I) := by
    have hd2 : ContDiffOn ℝ 2 (deriv ζ) I := hz.deriv_of_isOpen hI le_rfl
    exact ((hd2.sqrt fun t ht ↦ (hd t ht).ne').smul hw).comp
      (hinv.of_le (by norm_num)) (surjOn_image ζ I).mapsTo_invFunOn
  have hval (t) (ht : t ∈ I) : W (ζ t) = Real.sqrt (deriv ζ t) • w t := by
    dsimp only [W, comp_apply]
    rw [hi.leftInvOn_invFunOn ht]
  have hback (t) (ht : t ∈ I) : w t = deriv ζ t ^ (-(1 / 2) : ℝ) • W (ζ t) := by
    rw [hval t ht, Real.rpow_neg (hd t ht).le, ← Real.sqrt_eq_rpow, inv_smul_smul₀
      (Real.sqrt_pos.mpr (hd t ht)).ne']
  have ho := isOpen_image_langerZeta hI hc hx₀ hpos hf hp.continuousOn
  exact ⟨W, hW, fun t ht ↦ ⟨hval t ht,
    (iteratedDeriv_two_langer_iff hI hc hx₀ hp hpos hf
      (hW.contDiffAt (ho.mem_nhds (mem_image_of_mem ζ ht)))
      (eventually_of_mem (hI.mem_nhds ht) hback) c ht).mp (heq t ht)⟩⟩

end TauCeti
