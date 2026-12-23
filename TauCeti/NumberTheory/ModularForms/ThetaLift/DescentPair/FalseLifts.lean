/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.TypeProjection
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# False lifts on the forms of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with space `W` of rank `card r`,
definite space of rank `n`, difference of ranks `t = n - card r` and character `ν_W`
(`TauCeti.ThetaLift.DescentPair.charW`). For a place `w` off the level, of norm `q`, the
**test value** is `X_*(w) = (ν_W(w) q^{t-1})⁻¹`, where `ν_W(w)` is the Frobenius value of `ν_W` in
rank `card r` at a uniformiser of `w`; it is the root of the factor `1 - q^{t-1} ν_W(w) T` of the
Hecke polynomial of a lift (`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial`).

Let `e` be an element of the group algebra `ℂ[G_O]`, acting on the forms through
`TauCeti.ThetaLift.DescentPair.formsAction`, and `Z` a subspace of the forms. The **false lifts**
at `w`, for `e` and `Z`, are the forms of `Z` in the image of `e` that the Hecke polynomial
`H_w(X_*(w))` kills. A form is **orthogonal to the false lifts**, for a pairing
`TauCeti.ThetaLift.DescentPair.formsPairing`, if it is orthogonal to the false lifts at every place
off the level.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.liftHeckeRoot`: the test value `X_*(w)`.
* `TauCeti.ThetaLift.DescentPair.falseLiftsAt`: the false lifts at `w` for `e` and `Z`.
* `TauCeti.ThetaLift.DescentPair.orthogonalFalseLifts`: the forms orthogonal to the false lifts
  for `e` and `Z`.

## Main results

* `TauCeti.ThetaLift.DescentPair.mem_falseLiftsAt_iff`,
  `TauCeti.ThetaLift.DescentPair.mem_orthogonalFalseLifts_iff`: membership.
* `TauCeti.ThetaLift.DescentPair.falseLiftsAt_mem_invtSubmodule`: if `Z` is stable under the
  Hecke polynomial `H_u(Y)` at a place `u` off the level, so are the false lifts at `w`.
* `TauCeti.ThetaLift.DescentPair.formsHeckePolynomialOperator_liftHeckeRoot_eq_zero`: a form with
  the Hecke polynomials of a lift is killed by `H_w(X_*(w))` at every place `w` off the level;
  hence (`TauCeti.ThetaLift.DescentPair.mem_falseLiftsAt_of_hasLiftHeckePolynomial`) such a form
  of `Z` in the image of `e` is a false lift.

## Attribution

Adapted from `New.DescentPair.falseLiftsAt` and `New.DescentPair.IsOrthogonalToFalseLifts` in
`src/New/OneLift/TestedForms.lean` and `New.DescentPair.liftHeckeRoot` in
`src/New/UpperBound/Objects/AuxiliaryPair.lean`, and from
`New.DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero` in
`src/New/OneLift/HeckeValues/CharacterLift.lean`, of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
pairing is the class inner product of complex forms; here it is that of any invariant form `B`.
-/

public noncomputable section

open IsDedekindDomain NumberField Representation
open scoped WithZero

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)
  (D : WeilData Φ)
  (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})

/-- The test value `X_*(w) = (ν_W(w) q^{t-1})⁻¹` at a finite place `w` of norm `q`, where
`t = n - card r` and `ν_W(w)` is the Frobenius value of `ν_W` in rank `card r` at the uniformiser
`ϖ_w`. -/
def liftHeckeRoot (w : HeightOneSpectrum (𝓞 E)) : ℂ :=
  (D.frobeniusValue (O.charW D) (Fintype.card r) w (ϖ w) *
    (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ ((n : ℤ) - Fintype.card r - 1))⁻¹

/-- The defining formula of `liftHeckeRoot`. -/
theorem liftHeckeRoot_def (w : HeightOneSpectrum (𝓞 E)) :
    O.liftHeckeRoot D ϖ w = (D.frobeniusValue (O.charW D) (Fintype.card r) w (ϖ w) *
      (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ ((n : ℤ) - Fintype.card r - 1))⁻¹ :=
  (rfl)

/-- The false lifts at a place `w` off the level, for `e` in the group algebra `ℂ[G_O]` and a
subspace `Z` of the forms: the forms of `Z` in the image of `e`, acting through `formsAction`,
that the Hecke polynomial `H_w(X_*(w))` at the test value kills. -/
def falseLiftsAt (w : O.liftPlaces) (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) : Submodule ℂ O.formsV :=
  LinearMap.range (O.formsAction.asAlgebraHom e) ⊓
    LinearMap.ker (O.formsHeckePolynomialOperator w (O.liftHeckeRoot D ϖ w.val)) ⊓ Z

/-- A form is a false lift at `w` for `e` and `Z` when it lies in the image of `e`, in the kernel
of `H_w(X_*(w))`, and in `Z`. -/
theorem mem_falseLiftsAt_iff (w : O.liftPlaces)
    (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) (Z : Submodule ℂ O.formsV)
    (y : O.formsV) :
    y ∈ O.falseLiftsAt D ϖ w e Z ↔ y ∈ LinearMap.range (O.formsAction.asAlgebraHom e) ∧
      O.formsHeckePolynomialOperator w (O.liftHeckeRoot D ϖ w.val) y = 0 ∧ y ∈ Z := by
  rw [falseLiftsAt, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- If `Z` is stable under the Hecke polynomial `H_u(Y)` at a place `u` off the level, then so are
the false lifts at every place `w` off the level: the image of `e` and the kernel of `H_w(X)` are
stable under `H_u(Y)`, since the Hecke polynomials commute with each other and with `ℂ[G_O]`. -/
theorem falseLiftsAt_mem_invtSubmodule (w : O.liftPlaces)
    (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) {Z : Submodule ℂ O.formsV}
    {u : O.liftPlaces} {Y : ℂ} (hZ : Z ∈ (O.formsHeckePolynomialOperator u Y).invtSubmodule) :
    O.falseLiftsAt D ϖ w e Z ∈ (O.formsHeckePolynomialOperator u Y).invtSubmodule := by
  refine Module.End.invtSubmodule.inf_mem (Module.End.invtSubmodule.inf_mem
    (O.range_asAlgebraHom_mem_invtSubmodule e u Y) ?_) hZ
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro y hy
  rw [LinearMap.mem_ker] at hy ⊢
  rw [← mul_apply_eq_comp,
    (O.commute_formsHeckePolynomialOperator w u (O.liftHeckeRoot D ϖ w.val) Y).eq,
    mul_apply_eq_comp, hy, map_zero]

/-- **The test value is a root of the Hecke polynomial of a lift.** If a form `y` has the lift
Hecke polynomial of some family `z`, then `H_w(X_*(w)) y = 0` at every place `w` off the level:
`H_w(T)` acts on `y` by a multiple of the factor `1 - q^{t-1} ν_W(w) T`, which vanishes at
`T = X_*(w)`. -/
theorem formsHeckePolynomialOperator_liftHeckeRoot_eq_zero {y : O.formsV}
    {z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ} (hy : O.HasLiftHeckePolynomial D ϖ y z)
    (w : O.liftPlaces) :
    O.formsHeckePolynomialOperator w (O.liftHeckeRoot D ϖ w.val) y = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n - Fintype.card r = k + 1 := ⟨n - Fintype.card r - 1, by
    have := O.card_lt
    omega⟩
  have hq : (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr w.val.natCard_quotient_ne_zero
  have hν := D.frobeniusValue_ne_zero (O.charW D) (Fintype.card r) w.val (ϖ w.val)
  have hz : ((n : ℤ) - Fintype.card r - 1) = (k : ℤ) := by
    have := O.card_lt
    omega
  -- The last factor of `(ν X_*(w); q)_t` is `1 - ν X_*(w) q^{t-1} = 0`.
  have h0 : qPochhammer (D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val) *
      O.liftHeckeRoot D ϖ w.val) (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) (n - Fintype.card r) = 0 := by
    rw [hk, qPochhammer_succ, liftHeckeRoot_def, hz, zpow_natCast, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hν, one_mul, inv_mul_cancel₀ (pow_ne_zero k hq), sub_self, mul_zero]
  obtain ⟨-, hT⟩ := (O.hasLiftHeckePolynomial_iff D ϖ y z).mp hy w
  apply Subtype.ext
  rw [coe_formsHeckePolynomialOperator_apply, hT, h0, zero_mul, zero_smul, ZeroMemClass.coe_zero]

/-- A form of `Z` in the image of `e` with the Hecke polynomials of a lift is a false lift at every
place off the level. -/
theorem mem_falseLiftsAt_of_hasLiftHeckePolynomial (w : O.liftPlaces)
    (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) {Z : Submodule ℂ O.formsV}
    {y : O.formsV} {z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (hy : O.HasLiftHeckePolynomial D ϖ y z)
    (he : y ∈ LinearMap.range (O.formsAction.asAlgebraHom e)) (hZ : y ∈ Z) :
    y ∈ O.falseLiftsAt D ϖ w e Z :=
  (O.mem_falseLiftsAt_iff D ϖ w e Z y).mpr
    ⟨he, O.formsHeckePolynomialOperator_liftHeckeRoot_eq_zero D ϖ hy w, hZ⟩

variable {B : (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ⋆[ℂ]
  (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ[ℂ] ℂ}
  (hB : IsInvariantSesqForm ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    B)

/-- The forms orthogonal to the false lifts for `e` and `Z`: the forms `y` with
`formsPairing hB z y = 0` for every false lift `z` at every place off the level. -/
def orthogonalFalseLifts (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) : Submodule ℂ O.formsV :=
  ⨅ w : O.liftPlaces, (O.falseLiftsAt D ϖ w e Z).orthogonalBilin (O.formsPairing hB)

/-- A form `y` is orthogonal to the false lifts for `e` and `Z` exactly when
`formsPairing hB z y = 0` for every place `w` off the level and every false lift `z` at `w`. -/
theorem mem_orthogonalFalseLifts_iff (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) (y : O.formsV) :
    y ∈ O.orthogonalFalseLifts D ϖ hB e Z ↔
      ∀ w : O.liftPlaces, ∀ z ∈ O.falseLiftsAt D ϖ w e Z, O.formsPairing hB z y = 0 := by
  simp only [orthogonalFalseLifts, Submodule.mem_iInf, Submodule.mem_orthogonalBilin]

end DescentPair

end TauCeti.ThetaLift
