/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# The exponential covering map and its monodromy

The exponential map `exp : ℂ → ℂ ∖ {0}` is a covering map (`Complex.isCoveringMap_exp`) whose
fibre over a point `x` is a coset of `2πiℤ`. This file computes its monodromy: transporting a
point of the fibre along a path `γ` of `ℂ ∖ {0}` adds the displacement `f 1 - f 0` of any
continuous logarithm `f` of `γ`. In particular the loop `t ↦ x e^{2πint}`, which winds `n` times
around the origin, acts on the fibre over `x` by translation by `2πin`. So the fundamental group of
`ℂ ∖ {0}` acts on the fibre `2πiℤ` over `1` through translations by `2πiℤ`.

The periodic exponential `z ↦ exp (2πiz)`, as a map from `ℂ` to its group of units, is a covering
map as well.

## Main results

* `Complex.exists_continuous_exp_eq_of_loop`: a continuous logarithm of a nonvanishing loop
  with its integer endpoint displacement.

* `Complex.coe_monodromy_exp`: monodromy along a path adds the displacement of a logarithm of the
  path.
* `Complex.coe_monodromy_exp_of_winding`: monodromy along the loop winding `n` times around the
  origin adds `2πin`.
* `Complex.coe_monodromyPerm_exp`: under the quotient-cover identification of the fundamental
  group with `ℤ`, an arbitrary loop class acts on the fibre by integer translation.
* `TauCeti.isCoveringMap_expTwoPiIMulHom`: the periodic exponential `ℂ → ℂˣ` is a covering map.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.1 (the computation of
  `π₁(S¹)` by lifting loops along the exponential).
-/

public section

open Real

namespace Complex

/-- **Monodromy of the exponential cover is translation by the displacement of a logarithm.** If
`f` is a continuous logarithm of a path `γ` from `x` to `y` in `ℂ ∖ {0}`, then transporting a point
`e` of the fibre of `exp` over `x` along `γ` gives `e + (f 1 - f 0)`. -/
theorem coe_monodromy_exp {x y : {z : ℂ // z ≠ 0}} (γ : Path x y) (f : C(unitInterval, ℂ))
    (hf : ∀ t, exp (f t) = γ t)
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + (f 1 - f 0) := by
  have he : exp (e : ℂ) = exp (f 0) := by
    rw [hf, γ.source]
    exact congrArg Subtype.val e.property
  -- The lift of `γ` starting at `e` is `t ↦ e - f 0 + f t`.
  rw [isCoveringMap_exp.monodromy_eq_apply_one (Γ := ⟨fun t ↦ (e : ℂ) - f 0 + f t, by fun_prop⟩)
    (funext fun t ↦ Subtype.ext ?_) (by simp)]
  · simp only [ContinuousMap.coe_mk]
    ring
  · simp [exp_add, exp_sub, he, hf, x.property]

/-- **The loop winding `n` times around the origin translates the fibre by `2πin`.** If `γ` is the
loop `t ↦ x e^{2πint}` at `x` in `ℂ ∖ {0}`, then transporting a point `e` of the fibre of `exp`
over `x` along `γ` gives `e + 2πin`. -/
theorem coe_monodromy_exp_of_winding {x : {z : ℂ // z ≠ 0}} (n : ℤ) (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x * exp (2 * π * I * n * (t : ℝ)))
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + 2 * π * I * n := by
  have he : exp (e : ℂ) = x := congrArg Subtype.val e.property
  rw [coe_monodromy_exp γ ⟨fun t ↦ (e : ℂ) + 2 * π * I * n * (t : ℝ), by fun_prop⟩
    (fun t ↦ by simp [exp_add, he, hγ])]
  simp

/-- **The exponential monodromy representation is integer translation.** Choosing a lift `e₀`
identifies the fundamental group with `ℤ` via Mathlib's quotient-cover equivalence and
`AddSubgroup.zmultiplesEquivInt`. A class with integer coordinate `n` translates every point of
the fibre by `n * (2πi)`. At `x = 1` with `e₀ = 0`, the fibre is `2πiℤ` itself. -/
theorem coe_monodromyPerm_exp {x : {z : ℂ // z ≠ 0}}
    (e₀ : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x})
    (γ : FundamentalGroup {z : ℂ // z ≠ 0} x)
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    let w := (isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀).trans
      (MulOpposite.opMulEquiv.symm.trans
        (AddSubgroup.zmultiplesEquivInt
          (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0)).toMultiplicative)
    (isCoveringMap_exp.monodromyPerm x γ e : ℂ) = e + (w γ).toAdd * (2 * π * I) := by
  let ν := AddSubgroup.zmultiplesEquivInt
    (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0)
  have h := isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := γ)
  rw [← isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_eq e₀ e] at h
  -- Express Mathlib's multiplicatively tagged subgroup action as addition in ℂ.
  change ((isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀ γ).unop.toAdd : ℂ) + e =
    (isCoveringMap_exp.monodromyPerm x γ e : ℂ) at h
  rw [← h, add_comm]
  have hn := congrArg Subtype.val (ν.symm_apply_apply
    (isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀ γ).unop.toAdd).symm
  dsimp only [ν] at hn
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_eq_mul] at hn
  exact congrArg ((e : ℂ) + ·) hn

/-- **Winding number of a loop in the punctured plane.** Every continuous nonvanishing loop
has a logarithm lift starting at its principal logarithm, with integral endpoint displacement. -/
theorem exists_continuous_exp_eq_of_loop {γ : unitInterval → ℂ} (hγ : Continuous γ)
    (hloop : γ 1 = γ 0) (hγ0 : ∀ t, γ t ≠ 0) :
    ∃ (n : ℤ) (ℓ : unitInterval → ℂ), Continuous ℓ ∧ (∀ t, exp (ℓ t) = γ t) ∧
      ℓ 0 = log (γ 0) ∧ ℓ 1 = ℓ 0 + n * (2 * Real.pi * I) := by
  let γ' : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t ↦ ⟨γ t, hγ0 t⟩, hγ.subtype_mk _⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := isCoveringMap_exp.exists_path_lifts γ' (log (γ 0))
    (Subtype.ext (by simp [γ', exp_log (hγ0 0)]))
  have hexp : ∀ t, exp (Γ t) = γ t := fun t ↦
    congrArg Subtype.val (congrFun hΓ t)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp
    ((hexp 1).trans (hloop.trans (hexp 0).symm))
  refine ⟨n, Γ, Γ.continuous, hexp, hΓ0, ?_⟩
  rw [hn]

end Complex

namespace TauCeti

open Complex

/-- The periodic exponential `z ↦ exp (2πi z)` is a covering map from the complex plane to its
group of units. -/
theorem isCoveringMap_expTwoPiIMulHom :
    IsCoveringMap fun x ↦ (expTwoPiIMulHom x).toMul := by
  have h := (isCoveringMap_exp.comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * π * I) two_pi_I_ne_zero)).homeomorph_comp unitsHomeomorphNeZero.symm
  convert h using 1
  funext x
  -- `unitsHomeomorphNeZero` sends a unit to its value, by definition.
  exact unitsHomeomorphNeZero.eq_symm_apply.2 <| Subtype.ext <|
    congrArg (fun u ↦ (u.toMul : ℂ)) (expTwoPiIMulHom_apply x)

end TauCeti
