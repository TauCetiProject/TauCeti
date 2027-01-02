/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.ModularUnit
import TauCeti.Data.ZMod.Units
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.FunctionField

/-!
# The action of `GL(2, ℤ/Nℤ)` on the smoothed Siegel units

Kato's smoothed Siegel unit `c-g_{a/N}` of level `N` is the Siegel modular unit
`± g_{a/N}^{c²} / g_{c a/N}` (`TauCeti.ModularForm.smoothedSiegelUnit`). The quadratic sum
`∑ mᵢ aᵢ₁ aᵢ₂ = c² a₁ a₂ - (c a₁) (c a₂)` of its exponents vanishes, so its Fourier coefficients
at `∞` lie in `ℚ(ζ_N)`: for every `c`, it is an element of the field `F_N` of modular functions of
level `N` (`TauCeti.ModularForm.smoothedSiegelUnit_mem_modularFunctionField`).

For `c` prime to `6`, the right action of `GL(2, ℤ/Nℤ)` on `F_N` permutes the units `c-g_{a/N}`
through their indices: `γ` sends `c-g_{a/N}` to `c-g_{b/N}` for any `b ≡ a γ` modulo `N`, the row
vector `a` being multiplied on the right by `γ`, and with no root of unity
(`TauCeti.ModularForm.coe_unop_modularFunctionFieldGLAction_smoothedSiegelUnit`). For example, at
level `5` the upper shear `[[1, 1], [0, 1]]` sends `c-g_{(1/5, 0)}` to `c-g_{(1/5, 1/5)}`, and the
lower shear `[[1, 0], [1, 1]]` fixes it. For the unsmoothed units `∏ g_{aᵢ/N}^{mᵢ}` the same
formula needs exponents divisible by `12 N / gcd(6, N)`
(`TauCeti.ModularForm.coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction`), which
excludes the exponents `(c², -1)` of the smoothed units.

Writing `γ = g diag(1, d)` with `g ∈ SL(2, ℤ/Nℤ)`, the factor `g` acts by
`TauCeti.ModularForm.unop_modularFunctionAction_smoothedSiegelUnit`, and `diag(1, d)` acts on the
Fourier coefficients by `ζ_N ↦ ζ_N^d`, which multiplies the second numerators by an odd lift of
`d`. The lifts do not matter, because `c-g_{a/N}` depends only on `a` modulo `N`
(`TauCeti.ModularForm.smoothedSiegelUnit_eq_of_intCast_eq`).

## Main results

* `TauCeti.ModularForm.smoothedSiegelUnit_mem_modularFunctionField`: `c-g_{a/N} ∈ F_N`.
* `TauCeti.ModularForm.coe_modularFunctionFieldDiagAction_smoothedSiegelUnit`: the action of
  `diag(1, d)`, for every `c`.
* `TauCeti.ModularForm.coe_unop_modularFunctionFieldGLAction_smoothedSiegelUnit`: the action of
  `GL(2, ℤ/Nℤ)`, for `c` prime to `6`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: §1.6 (the action of `GL₂(ℤ/N)` on the smoothed Siegel units).
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1.
-/

public section

open CongruenceSubgroup MulOpposite TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped Matrix MatrixGroups

namespace TauCeti.ModularForm

variable {N c : ℕ} [NeZero N] {a b : Fin 2 → ℤ}

/-- The Siegel modular unit `g_{a/N}^{c²} / g_{c a/N}` lies in `F_N`, since the quadratic sum
`c² a₁ a₂ - (c a₁) (c a₂)` vanishes. -/
private theorem siegelMeromorphicFunction_smoothing_mem_modularFunctionField :
    siegelMeromorphicFunction N Finset.univ ![a, (c : ℤ) • a] ![(c : ℤ) ^ 2, -1] ∈
      modularFunctionField N :=
  siegelMeromorphicFunction_mem_modularFunctionField_of_two_mul_dvd <| by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    exact ⟨0, by ring⟩

/-- **The smoothed Siegel unit `c-g_{a/N}` lies in `F_N`**: it is a modular function of level `N`
with Fourier coefficients at `∞` in `ℚ(ζ_N)`, for every `c`. -/
theorem smoothedSiegelUnit_mem_modularFunctionField :
    smoothedSiegelUnit N c a ∈ modularFunctionField N := by
  rw [smoothedSiegelUnit_def, map_pow, map_neg, map_one]
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _)
    siegelMeromorphicFunction_smoothing_mem_modularFunctionField

/-- **The action of `diag(1, d)` on the smoothed Siegel units.** For every `c`, the coefficient
action `ζ_N ↦ ζ_N^d` sends `c-g_{(a₁, a₂)/N}` to `c-g_{(a₁, e a₂)/N}`, for any integer `e` reducing
to `d` modulo `N`. -/
theorem coe_modularFunctionFieldDiagAction_smoothedSiegelUnit {d : (ZMod N)ˣ} {e : ℤ}
    (he : (e : ZMod N) = d) :
    (modularFunctionFieldDiagAction N d
        ⟨smoothedSiegelUnit N c a, smoothedSiegelUnit_mem_modularFunctionField⟩ :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      smoothedSiegelUnit N c ![a 0, e * a 1] := by
  -- The formula for Siegel modular units needs an odd lift `e'` of `d`.
  obtain ⟨e', hcop, heo, hed⟩ := ZMod.exists_odd_unitOfCoprime_eq d
  have he' : ((e' : ℤ) : ZMod N) = d := by
    rw [← hed, ZMod.coe_unitOfCoprime, Int.cast_natCast]
  have hsplit : (⟨smoothedSiegelUnit N c a, smoothedSiegelUnit_mem_modularFunctionField⟩ :
      modularFunctionField N) = (-1) ^ (c.choose 2 + c ^ 2 + 1) *
        ⟨_, siegelMeromorphicFunction_smoothing_mem_modularFunctionField (c := c) (a := a)⟩ :=
    Subtype.ext <| by simp [smoothedSiegelUnit_def]
  have hdata : (fun i ↦ ![![a, (c : ℤ) • a] i 0, (e' : ℤ) * ![a, (c : ℤ) • a] i 1]) =
      ![![a 0, e' * a 1], (c : ℤ) • ![a 0, e' * a 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
  have hmod : smoothedSiegelUnit N c ![a 0, e * a 1] = smoothedSiegelUnit N c ![a 0, e' * a 1] :=
    smoothedSiegelUnit_eq_of_intCast_eq fun j ↦ by fin_cases j <;> simp [he, ← he']
  rw [hsplit, map_mul, map_pow, map_neg, map_one, Subfield.coe_mul,
    coe_modularFunctionFieldDiagAction_siegelMeromorphicFunction he' ((Int.odd_natCast e').mpr heo),
    hdata, hmod, smoothedSiegelUnit_def]
  simp

/-- **The action of `GL(2, ℤ/Nℤ)` on the smoothed Siegel units** (Kato, §1.6). For `c` prime to
`6`, `γ ∈ GL(2, ℤ/Nℤ)` sends `c-g_{a/N}` to `c-g_{b/N}`, for any integral vector `b` reducing
modulo `N` to the row vector `a γ`. When `c a ∈ N ℤ²`, both units are `0`. -/
theorem coe_unop_modularFunctionFieldGLAction_smoothedSiegelUnit (hc : c.Coprime 6)
    (γ : GL (Fin 2) (ZMod N))
    (hb : (fun j ↦ (b j : ZMod N)) =
      (fun j ↦ (a j : ZMod N)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) :
    (unop (modularFunctionFieldGLAction N γ)
        ⟨smoothedSiegelUnit N c a, smoothedSiegelUnit_mem_modularFunctionField⟩ :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      smoothedSiegelUnit N c b := by
  -- Write `γ = g diag(1, d)`, and lift `g` to `γ₀ ∈ SL(2, ℤ)` and `d` to an integer `e`.
  obtain ⟨γ₀, hγ₀⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) γ.slFactor
  obtain ⟨e, he⟩ := ZMod.intCast_surjective (det γ : ZMod N)
  have hSL : unop (modularFunctionFieldActionZMod N γ.slFactor)
      ⟨smoothedSiegelUnit N c a, smoothedSiegelUnit_mem_modularFunctionField⟩ =
      ⟨smoothedSiegelUnit N c (a ᵥ* (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)),
        smoothedSiegelUnit_mem_modularFunctionField⟩ :=
    Subtype.ext <| by
      rw [coe_unop_modularFunctionFieldActionZMod_apply, ← hγ₀, modularFunctionActionZMod_map,
        unop_modularFunctionAction_smoothedSiegelUnit hc]
  rw [unop_modularFunctionFieldGLAction_apply, hSL,
    coe_modularFunctionFieldDiagAction_smoothedSiegelUnit he]
  -- The numerator `((a γ₀)₁, e (a γ₀)₂)` reduces modulo `N` to `a γ ≡ b`.
  refine smoothedSiegelUnit_eq_of_intCast_eq fun j ↦ ?_
  have hγa : (fun k ↦ (a k : ZMod N)) ᵥ* (γ.slFactor : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      fun k ↦ ((a ᵥ* (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)) k : ZMod N) := by
    rw [← hγ₀]
    exact Matrix.map_intCast_vecMul a _
  rw [congrFun hb j, Matrix.GeneralLinearGroup.vecMul_eq_vecMul_slFactor, hγa, ← he]
  fin_cases j <;> simp

end TauCeti.ModularForm
