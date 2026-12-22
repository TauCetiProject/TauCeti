/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary

/-!
# Adelic unitary points concentrated at one infinite place

Let `Φ` be a CM type of `E` and `w` an infinite place. An element `g` of the unitary group `U(s)` of
the Fock model gives the point of `G(s)` whose component at `w`, read through `Φ_w`, is `g`, and
whose other components are `1`. This is a continuous homomorphism, which carries compact subgroups
of `U(s)` to compact subgroups of `G(s)`.

## Main definitions

* `TauCeti.adelicUnitaryGroup.ofFockUnitaryAt Φ w s`: the homomorphism `U(s) → G(s)` at `w`.

## Main results

* `TauCeti.adelicUnitaryGroup.fockUnitaryAt_infinitePart_ofFockUnitaryAt` and
  `TauCeti.adelicUnitaryGroup.finitePart_ofFockUnitaryAt`: its components.

## Attribution

The points are the elements `(Pi.mulSingle τ u, 1)` of
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), used there in
`New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero`.
-/

public noncomputable section

open NumberField Matrix

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point of `G(s)` whose component at the infinite place `w`, read through `Φ_w`, is
`g ∈ U(s)`, and whose other components are `1`, as a continuous homomorphism in `g`. -/
def ofFockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    Fock.unitaryGroup s →ₜ* adelicUnitaryGroup E s where
  toMonoidHom := (ofInfinite E s).comp ((fockUnitaryEquiv Φ s).symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.mulSingle (fun _ ↦ Fock.unitaryGroup s) w))
  continuous_toFun := (continuous_ofInfinite s).comp ((fockUnitaryEquiv Φ s).symm.continuous.comp
    (continuous_mulSingle (A := fun _ ↦ Fock.unitaryGroup s) w))

/-- `ofFockUnitaryAt Φ w s g` is the archimedean point with the family of components
`Pi.mulSingle w g`. -/
theorem ofFockUnitaryAt_apply (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : Fock.unitaryGroup s) :
    ofFockUnitaryAt Φ w s g =
      ofInfinite E s ((fockUnitaryEquiv Φ s).symm (Pi.mulSingle w g)) :=
  (rfl)

/-- The component of `ofFockUnitaryAt Φ w s g` at `w'`, read through `Φ_{w'}`, is `g` if `w' = w`
and `1` otherwise. -/
@[simp]
theorem fockUnitaryAt_infinitePart_ofFockUnitaryAt (Φ : CMType E) (w w' : InfinitePlace E)
    {s : ι → ℤˣ} (g : Fock.unitaryGroup s) :
    fockUnitaryAt Φ w' s (infinitePart E s (ofFockUnitaryAt Φ w s g)) =
      (Pi.mulSingle w g : InfinitePlace E → Fock.unitaryGroup s) w' := by
  rw [ofFockUnitaryAt_apply, infinitePart_ofInfinite, ← fockUnitaryEquiv_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- The finite part of `ofFockUnitaryAt Φ w s g` is `1`. -/
@[simp]
theorem finitePart_ofFockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : Fock.unitaryGroup s) : finitePart E s (ofFockUnitaryAt Φ w s g) = 1 := by
  rw [ofFockUnitaryAt_apply, finitePart_ofInfinite]

end TauCeti.adelicUnitaryGroup
