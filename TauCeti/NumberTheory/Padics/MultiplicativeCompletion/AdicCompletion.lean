/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Basic
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion

/-!
# Multiplicative completion as adic completion

For a commutative monoid `L`, the multiplicative completion
`lim_m Lˣ/(Lˣ)^(p^m)` is the `(p)`-adic completion of the abelian group `Lˣ`,
viewed additively as a `ℤ`-module. No finiteness assumption on the unit group is needed.

`padicCompletionUnitsAdicEquiv` identifies the existing multiplicative completion with
Mathlib's `AdicCompletion`. The comparison is characterized in each quotient coordinate
and carries the class of a unit to its image under `AdicCompletion.of`.
For prime `p` it intertwines the intrinsic `ℤ_p`-action with the completed-ring action,
using `PadicInt.adicCompletionRingEquiv` to identify the scalar rings.
This allows adic-completion results to be used for multiplicative groups without
introducing another completion carrier.

At finite level the construction uses `quotIdealPowSMulTopPowerClassEquiv`, which reuses
`quotSMulTopPowerClassEquiv` after rewriting `(p)^m` as multiplication by `p^m`.
-/

public section

noncomputable section

namespace TauCeti

open scoped Pointwise

variable (p : ℕ) (L : Type*) [CommMonoid L]

/-- The quotient comparisons commute with the transition maps in the two towers. -/
theorem quotIdealPowSMulTopPowerClassEquiv_transitionMap (m : ℕ)
    (x : Additive Lˣ ⧸
      (Ideal.span {(p : ℤ)}) ^ (m + 1) • (⊤ : Submodule ℤ (Additive Lˣ))) :
    (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m
        (AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) (Additive Lˣ) m.le_succ x)).toMul =
      padicCompletionTransition p L m
        ((quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p (m + 1) x).toMul) := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
    obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
    simp

private def adicToUnits :
    AdicCompletion (Ideal.span {(p : ℤ)}) (Additive Lˣ) →ₗ[ℤ]
      Additive (padicCompletionUnits p L) where
  toFun x := Additive.ofMul ⟨fun m ↦
    (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m (x.val m)).toMul, by
    rw [mem_padicCompletionUnits_iff]
    intro m
    rw [← quotIdealPowSMulTopPowerClassEquiv_transitionMap, x.property m.le_succ]⟩
  map_add' x y := by
    apply Additive.toMul.injective
    ext m
    exact congrArg Additive.toMul ((quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).map_add _ _)
  map_smul' r x := by
    apply Additive.toMul.injective
    ext m
    exact congrArg Additive.toMul ((quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).map_smul r _)

private theorem adicToUnits_bijective : Function.Bijective (adicToUnits p L) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext m
    apply (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).injective
    exact congrArg (fun z : Additive (padicCompletionUnits p L) ↦
      Additive.ofMul (z.toMul.val m)) h
  · intro x
    let y := fun m ↦ (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).symm
      (Additive.ofMul (x.toMul.val m))
    have hy (m : ℕ) :
        AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) (Additive Lˣ) m.le_succ
          (y (m + 1)) = y m := by
      apply (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).injective
      apply Additive.toMul.injective
      rw [quotIdealPowSMulTopPowerClassEquiv_transitionMap]
      simpa only [y, LinearEquiv.apply_symm_apply, toMul_ofMul] using
        (mem_padicCompletionUnits_iff p L _).mp x.toMul.property m
    refine ⟨⟨y, fun {m n} hmn ↦ ?_⟩, ?_⟩
    · exact (Submodule.eq_factor_of_eq_factor_succ
        (fun _ _ h ↦ Submodule.pow_smul_top_le _ _ h) y (fun m ↦ (hy m).symm) hmn).symm
    · apply Additive.toMul.injective
      ext m
      exact congrArg Additive.toMul
        ((quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).apply_symm_apply _)

/-- The multiplicative `p`-adic completion is Mathlib's `(p)`-adic completion of the additive
unit group. This comparison works for any commutative monoid, without a finite-generation
hypothesis or a primality hypothesis on `p`. -/
def padicCompletionUnitsAdicEquiv :
    Additive (padicCompletionUnits p L) ≃ₗ[ℤ]
      AdicCompletion (Ideal.span {(p : ℤ)}) (Additive Lˣ) :=
  (LinearEquiv.ofBijective (adicToUnits p L) (adicToUnits_bijective p L)).symm

/-- Each coordinate of the inverse comparison is the corresponding power-class comparison. -/
@[simp]
theorem padicCompletionUnitsAdicEquiv_symm_apply
    (x : AdicCompletion (Ideal.span {(p : ℤ)}) (Additive Lˣ)) (m : ℕ) :
    ((padicCompletionUnitsAdicEquiv p L).symm x).toMul.val m =
      (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m (AdicCompletion.eval _ _ m x)).toMul := by
  -- The inverse of the comparison is the original map `adicToUnits`: the double
  -- symmetry and `ofBijective` preserve its coordinate function, as does `eval`.
  rfl

/-- Each coordinate of the completion comparison is the inverse power-class comparison. -/
@[simp]
theorem padicCompletionUnitsAdicEquiv_apply (x : Additive (padicCompletionUnits p L)) (m : ℕ) :
    AdicCompletion.eval _ _ m (padicCompletionUnitsAdicEquiv p L x) =
      (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).symm (Additive.ofMul (x.toMul.val m)) := by
  apply (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p m).injective
  apply Additive.toMul.injective
  simpa only [LinearEquiv.apply_symm_apply, padicCompletionUnitsAdicEquiv_symm_apply,
    toMul_ofMul] using
    congrArg (fun z : Additive (padicCompletionUnits p L) ↦ z.toMul.val m)
      ((padicCompletionUnitsAdicEquiv p L).symm_apply_apply x)

/-- The canonical map from units agrees with the canonical map to adic completion. -/
@[simp]
theorem padicCompletionUnitsAdicEquiv_of (u : Lˣ) :
    padicCompletionUnitsAdicEquiv p L (Additive.ofMul (padicCompletionUnitsOf p L u)) =
      AdicCompletion.of (Ideal.span {(p : ℤ)}) (Additive Lˣ) (Additive.ofMul u) := by
  apply (padicCompletionUnitsAdicEquiv p L).symm.injective
  apply Additive.toMul.injective
  ext m
  simp [AdicCompletion.eval_of]

/-- The inverse comparison sends the adic image of a unit to its multiplicative completion
class. -/
@[simp]
theorem padicCompletionUnitsAdicEquiv_symm_of (u : Lˣ) :
    (padicCompletionUnitsAdicEquiv p L).symm
        (AdicCompletion.of (Ideal.span {(p : ℤ)}) (Additive Lˣ) (Additive.ofMul u)) =
      Additive.ofMul (padicCompletionUnitsOf p L u) := by
  rw [LinearEquiv.symm_apply_eq, padicCompletionUnitsAdicEquiv_of]

/-- The comparison preserves the intrinsic `ℤ_p`-action after identifying `ℤ_p` with the
adic completion of `ℤ`. -/
@[simp]
theorem padicCompletionUnitsAdicEquiv_smul [Fact p.Prime] (a : ℤ_[p])
    (x : Additive (padicCompletionUnits p L)) :
    padicCompletionUnitsAdicEquiv p L (a • x) =
      PadicInt.adicCompletionRingEquiv p a • padicCompletionUnitsAdicEquiv p L x := by
  apply (padicCompletionUnitsAdicEquiv p L).symm.injective
  apply Additive.toMul.injective
  ext m
  have ha : AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) m
      (PadicInt.adicCompletionRingEquiv p a) =
        (a.appr m : ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ m) := by
    simp [PadicInt.toZModPow_eq_natCast_appr]
  have hsmul (y : AdicCompletion (Ideal.span {(p : ℤ)}) (Additive Lˣ)) :
      AdicCompletion.eval _ _ m (PadicInt.adicCompletionRingEquiv p a • y) =
        a.appr m • AdicCompletion.eval _ _ m y := by
    simp only [AdicCompletion.eval_apply, AdicCompletion.smul_eval,
      AdicCompletion.val_smul_eq_evalₐ_smul, ha, Nat.cast_smul_eq_nsmul]
  simp [padicCompletionUnits_smul_apply, hsmul]

end TauCeti
