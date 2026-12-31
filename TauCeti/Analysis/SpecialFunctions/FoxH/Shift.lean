/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Contour
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Shift of the parameters of the Fox `H`-function

The substitution `s ↦ s + σ` in the Mellin–Barnes integral of a Fox `H`-function corresponds to an
operation on its parameters: the *shift* `TauCeti.FoxHParams.shift` by `σ ∈ ℂ` replaces every pair
`(a, α)` by `(a + α σ, α)`. The kernel becomes `K(s + σ)`, and `z ^ σ H(z)` becomes the function
with the shifted parameters.

In the logarithmic variable `w`, with `z = e ^ w`, the identity for the function holds for separated
parameters in the open strip `|Im w| < π Δ / 2`. For the contour integral on a given vertical line,
with its residue corrections, it holds for all parameters and all `w`, the line being moved by
`Re σ`.

## Main declarations

* `TauCeti.FoxHParams.shift`: the shifted parameters, with the projections
  `TauCeti.FoxHParams.aTop_shift`, `TauCeti.FoxHParams.aBot_shift`,
  `TauCeti.FoxHParams.bTop_shift`, `TauCeti.FoxHParams.bBot_shift`.
* `TauCeti.FoxHParams.shift_zero`, `TauCeti.FoxHParams.shift_shift`,
  `TauCeti.FoxHParams.shift_append`: shifts form an action of `ℂ` and respect concatenation.

## Main results

* `TauCeti.FoxHParams.foxHKernel_shift`, `TauCeti.FoxHParams.foxHIntegrand_shift`: the kernel
  `K(s + σ)` and the integrand.
* `TauCeti.FoxHParams.delta_shift`, `TauCeti.FoxHParams.kappa_shift`,
  `TauCeti.FoxHParams.radius_shift`: the constants `Δ`, `κ`, `ρ` do not change.
* `TauCeti.FoxHParams.leftPoles_shift`, `TauCeti.FoxHParams.rightPoles_shift`,
  `TauCeti.FoxHParams.lineAvoidsPoles_shift`, `TauCeti.FoxHParams.separated_shift`: each family of
  poles is translated by `-σ`, with the consequences for vertical lines and for separation.
* `TauCeti.FoxHParams.foxHContour_shift`: the formula for the corrected contour integral on a
  vertical line.
* `TauCeti.FoxHParams.cexp_mul_foxHLog`: the shift formula `e^{σ w} H(w | P) = H(w | P.shift σ)`.

## References

* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, 8.2.2.15, p. 619 (for the Meijer `G`-function).
* S. B. Yakubovich, Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, (1.48)–(1.49), p. 7.
-/

public section

noncomputable section

open Complex Set MeasureTheory
open scoped Real

namespace TauCeti.FoxHParams

variable (P : FoxHParams) (σ : ℂ)

/-! ### Shift of the parameters -/

/-- The argument of a Gamma factor `Γ(a + α s)` after the shift. -/
private theorem add_mul_shift (x : ℂ × ℝ) (s : ℂ) :
    x.1 + x.2 * σ + x.2 * s = x.1 + x.2 * (s + σ) := by ring

/-- The argument of a Gamma factor `Γ(1 - a - α s)` after the shift. -/
private theorem one_sub_sub_mul_shift (x : ℂ × ℝ) (s : ℂ) :
    1 - (x.1 + x.2 * σ) - x.2 * s = 1 - x.1 - x.2 * (s + σ) := by ring

/-- The shifted parameters: every pair `(a, α)` is replaced by `(a + α σ, α)`. The kernel of
`P.shift σ` is `s ↦ K(s + σ)` (`TauCeti.FoxHParams.foxHKernel_shift`). For unit weights all
parameters are increased by `σ`. -/
def shift : FoxHParams where
  aTop := P.aTop.map fun x => (x.1 + x.2 * σ, x.2)
  aBot := P.aBot.map fun x => (x.1 + x.2 * σ, x.2)
  bTop := P.bTop.map fun x => (x.1 + x.2 * σ, x.2)
  bBot := P.bBot.map fun x => (x.1 + x.2 * σ, x.2)
  pos x hx := by
    simp only [List.mem_append, List.mem_map] at hx
    obtain ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ := hx
    exacts [P.aTop_pos (x := y) hy, P.aBot_pos (x := y) hy, P.bTop_pos (x := y) hy,
      P.bBot_pos (x := y) hy]

@[simp]
theorem aTop_shift : (P.shift σ).aTop = P.aTop.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem aBot_shift : (P.shift σ).aBot = P.aBot.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem bTop_shift : (P.shift σ).bTop = P.bTop.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem bBot_shift : (P.shift σ).bBot = P.bBot.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

/-- The shift by `0` changes nothing. -/
@[simp]
theorem shift_zero : P.shift 0 = P := by
  ext1 <;> simp

/-- Shifts compose additively. -/
@[simp]
theorem shift_shift (τ : ℂ) : (P.shift σ).shift τ = P.shift (σ + τ) := by
  ext1 <;> simp [Function.comp_def, mul_add, add_assoc]

/-- The shift commutes with concatenation of parameters. -/
@[simp]
theorem shift_append (Q : FoxHParams) :
    (P.append Q).shift σ = (P.shift σ).append (Q.shift σ) := by
  ext1 <;> simp

/-- The kernel of the shifted parameters is `s ↦ K(s + σ)`. -/
@[simp]
theorem foxHKernel_shift (s : ℂ) : (P.shift σ).foxHKernel s = P.foxHKernel (s + σ) := by
  simp only [foxHKernel_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_map,
    Function.comp_def, add_mul_shift, one_sub_sub_mul_shift]

/-- The integrand of the shifted parameters at `s` is `e^{σ w}` times that of `P` at `s + σ`. -/
theorem foxHIntegrand_shift (w s : ℂ) :
    (P.shift σ).foxHIntegrand w s = cexp (σ * w) * P.foxHIntegrand w (s + σ) := by
  rw [foxHIntegrand_def, foxHIntegrand_def, foxHKernel_shift, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The shift does not change the constant `Δ`. -/
@[simp]
theorem delta_shift : (P.shift σ).delta = P.delta := by
  simp only [delta_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_map,
    Function.comp_def]

/-- The shift does not change the constant `κ`. -/
@[simp]
theorem kappa_shift : (P.shift σ).kappa = P.kappa := by
  simp only [kappa_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_append,
    List.map_map, Function.comp_def]

/-- The shift does not change the constant `ρ`. -/
@[simp]
theorem radius_shift : (P.shift σ).radius = P.radius := by
  simp only [radius_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_append,
    List.map_map, Function.comp_def]

/-- The left poles of the shifted parameters are the left poles translated by `-σ`. -/
@[simp]
theorem leftPoles_shift : (P.shift σ).leftPoles = (· + σ) ⁻¹' P.leftPoles := by
  ext s
  simp only [mem_preimage, mem_leftPoles_iff_exists_eq_neg_natCast, bTop_shift, List.mem_map,
    exists_exists_and_eq_and, add_mul_shift]

/-- The right poles of the shifted parameters are the right poles translated by `-σ`. -/
@[simp]
theorem rightPoles_shift : (P.shift σ).rightPoles = (· + σ) ⁻¹' P.rightPoles := by
  ext s
  simp only [mem_preimage, mem_rightPoles_iff_exists_eq_neg_natCast, aTop_shift, List.mem_map,
    exists_exists_and_eq_and, one_sub_sub_mul_shift]

/-- The line `Re s = c` meets no pole of the shifted parameters exactly when the line
`Re s = c + Re σ` meets no pole of the original ones. -/
@[simp]
theorem lineAvoidsPoles_shift {c : ℝ} :
    (P.shift σ).LineAvoidsPoles c ↔ P.LineAvoidsPoles (c + σ.re) := by
  rw [lineAvoidsPoles_iff, lineAvoidsPoles_iff, leftPoles_shift, rightPoles_shift,
    ← preimage_union]
  refine (Equiv.addRight σ).forall_congr fun s => ?_
  simp only [mem_preimage, Equiv.coe_addRight, add_re, ne_eq, add_left_inj]

/-- The shift preserves separation of the two families of poles. -/
@[simp]
theorem separated_shift : (P.shift σ).Separated ↔ P.Separated := by
  rw [separated_iff_disjoint, separated_iff_disjoint, leftPoles_shift, rightPoles_shift,
    disjoint_preimage_iff (add_right_surjective σ)]

/-! ### The contour integral -/

/-- **Shift on a vertical line.** The corrected contour integral of the shifted parameters on the
line `Re s = c` is `e^{σ w}` times that of `P` on the line `Re s = c + Re σ`. This holds for all
parameters and all `w`: if one of the two integrands is not integrable on its line, neither is the
other. -/
theorem foxHContour_shift (c : ℝ) (w : ℂ) :
    (P.shift σ).foxHContour c w = cexp (σ * w) * P.foxHContour (c + σ.re) w := by
  have hint : ∫ t : ℝ, (P.shift σ).foxHIntegrand w (c + t * I) =
      cexp (σ * w) * ∫ t : ℝ, P.foxHIntegrand w ((c + σ.re : ℝ) + t * I) := by
    rw [← integral_add_right_eq_self (fun t : ℝ => P.foxHIntegrand w (_ + t * I)) σ.im,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h : (c : ℂ) + t * I + σ = ((c + σ.re : ℝ) : ℂ) + ((t + σ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    simp only [foxHIntegrand_shift, h]
  have hres (p : ℂ) : Contour.residue ((P.shift σ).foxHIntegrand w) p =
      cexp (σ * w) * Contour.residue (P.foxHIntegrand w) (p + σ) := by
    rw [funext (P.foxHIntegrand_shift σ w), Contour.residue_const_mul,
      Contour.residue_comp_add_const]
  have hsum {S T : Set ℂ} (h : ∀ s, s ∈ S ↔ s + σ ∈ T) :
      ∑ᶠ s ∈ S, Contour.residue ((P.shift σ).foxHIntegrand w) s =
        cexp (σ * w) * ∑ᶠ s ∈ T, Contour.residue (P.foxHIntegrand w) s := by
    simp only [hres, h, ← smul_eq_mul, ← smul_finsum]
    exact congrArg _ (finsum_comp_equiv (Equiv.addRight σ)
      (f := fun s => ∑ᶠ _ : s ∈ T, Contour.residue (P.foxHIntegrand w) s))
  rw [foxHContour_def, foxHContour_def, hint,
    hsum (T := P.leftPoles ∩ {s | c + σ.re < s.re}) (by simp),
    hsum (T := P.rightPoles ∩ {s | s.re < c + σ.re}) (by simp)]
  ring

/-! ### The Fox `H`-function -/

variable {P} {w : ℂ}

/-- **Shift formula for the Fox `H`-function.** For separated parameters, `|Im w| < π Δ / 2` and
`σ ∈ ℂ`, `e^{σ w} H(w | P) = H(w | P.shift σ)`; in the variable `z = e ^ w` this is
`z ^ σ H(z | P) = H(z | P.shift σ)`. -/
theorem cexp_mul_foxHLog (hP : P.Separated) (hw : |w.im| < π / 2 * P.delta) (σ : ℂ) :
    cexp (σ * w) * P.foxHLog w = (P.shift σ).foxHLog w := by
  rw [foxHLog_def (P.shift σ), foxHContour_shift, (foxHLog_eq_foxHContour hP hw
    ((P.lineAvoidsPoles_shift σ).1 (P.shift σ).lineAvoidsPoles_foxHAbscissa)).2]

end TauCeti.FoxHParams
