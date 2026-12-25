/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.TypeProjection
import TauCeti.Algebra.Group.Semiconj

/-!
# False lifts on the forms of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) and `w` a place off the level
(`TauCeti.ThetaLift.DescentPair.liftPlaces`: split, with neither `w` nor `conj w` a level place).
Let `X_*(w)` be the test value (`TauCeti.ThetaLift.DescentPair.liftHeckeRoot`), the root of the
factor `1 - q^{t-1} ν_W(w) T` of the Hecke polynomial of a lift.

Let `e` be an element of the group algebra `ℂ[G_O]`, acting on the forms through
`TauCeti.ThetaLift.DescentPair.formsAction`, and `Z` a subspace of the forms. The **false lifts**
at `w`, for `e` and `Z`, are the forms of `Z` in the image of `e` that the Hecke polynomial
`H_w(X_*(w))` kills. A form is **orthogonal to the false lifts**, for a pairing
`TauCeti.ThetaLift.DescentPair.formsPairing`, if it is orthogonal to the false lifts at every place
off the level.

In the intended use `Z` is the orthogonal complement of a space of lifts. A false lift then
satisfies the condition of a lift at `w`
(`TauCeti.ThetaLift.DescentPair.formsHeckePolynomialOperator_liftHeckeRoot_eq_zero`) while being
orthogonal to the lifts, and orthogonality to the false lifts is the condition that controls the
projection of a form to the lifts.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.falseLiftsAt`: the false lifts at `w` for `e` and `Z`.
* `TauCeti.ThetaLift.DescentPair.falseLiftsOrthogonal`: the forms orthogonal to the false lifts
  for `e` and `Z`.

## Main results

* `TauCeti.ThetaLift.DescentPair.mem_falseLiftsAt_iff`,
  `TauCeti.ThetaLift.DescentPair.mem_falseLiftsOrthogonal_iff`: membership.
* `TauCeti.ThetaLift.DescentPair.falseLiftsAt_mem_invtSubmodule`: if `Z` is stable under the
  Hecke polynomial `H_u(Y)` at a place `u` off the level, so are the false lifts at `w`.
* `TauCeti.ThetaLift.DescentPair.mem_falseLiftsAt_of_hasLiftHeckePolynomial`: a form of `Z` in
  the image of `e` with the Hecke polynomials of a lift is a false lift.

## Attribution

Adapted from `New.DescentPair.falseLiftsAt` and `New.DescentPair.IsOrthogonalToFalseLifts` in
`src/New/OneLift/TestedForms.lean` of leanprover-community/riemann-hypothesis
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

/-- The false lifts at a place `w` off the level, for `e` in the group algebra `ℂ[G_O]` and a
subspace `Z` of the forms: the forms of `Z` in the image of `e`, acting through `formsAction`,
that the Hecke polynomial `H_w(X_*(w))` at the test value kills. -/
def falseLiftsAt (w : O.liftPlaces) (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) : Submodule ℂ O.formsV :=
  LinearMap.range (O.formsAction.asAlgebraHom e) ⊓
    LinearMap.ker (O.formsHeckePolynomialOperator w (O.liftHeckeRoot D ϖ w.val)) ⊓ Z

/-- A form is a false lift at `w` for `e` and `Z` when it lies in the image of `e`, in the kernel
of `H_w(X_*(w))`, and in `Z`. -/
@[simp]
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
  exact SemiconjBy.apply_eq_zero
    (O.commute_formsHeckePolynomialOperator u w Y (O.liftHeckeRoot D ϖ w.val)) hy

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
def falseLiftsOrthogonal (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) : Submodule ℂ O.formsV :=
  ⨅ w : O.liftPlaces, (O.falseLiftsAt D ϖ w e Z).orthogonalBilin (O.formsPairing hB)

/-- A form `y` is orthogonal to the false lifts for `e` and `Z` exactly when
`formsPairing hB z y = 0` for every place `w` off the level and every false lift `z` at `w`. -/
theorem mem_falseLiftsOrthogonal_iff (e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val)))
    (Z : Submodule ℂ O.formsV) (y : O.formsV) :
    y ∈ O.falseLiftsOrthogonal D ϖ hB e Z ↔
      ∀ w : O.liftPlaces, ∀ z ∈ O.falseLiftsAt D ϖ w e Z, O.formsPairing hB z y = 0 := by
  simp only [falseLiftsOrthogonal, Submodule.mem_iInf, Submodule.mem_orthogonalBilin]

end DescentPair

end TauCeti.ThetaLift
