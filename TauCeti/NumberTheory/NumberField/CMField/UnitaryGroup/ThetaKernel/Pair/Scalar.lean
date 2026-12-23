/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair

/-!
# Scalar pairs in the Weil representation of a pair

For a norm-one finite adele `c`, the pair of scalar matrices `(c · 1, c · 1)` of `U(s)` and
`U(s')` acts trivially on the maps `x ↦ h x g⁻¹`. So it acts in the Weil representation of the
pair by the value of the character of the pair, and it multiplies the theta kernel, and the
theta kernel modulo `𝔪`, by that value.

## Main results

* `TauCeti.adelicUnitaryGroup.onHom_ofFinite_scalar`: a scalar pair acts trivially on maps.
* `TauCeti.WeilData.pairWeilRep_ofFinite_scalar`: it acts by the character of the pair in the
  Weil representation.
* `TauCeti.WeilData.pairTheta_mul_ofFinite_scalar`,
  `TauCeti.WeilData.modKernel_mul_ofFinite_scalar`: translating the theta kernel, or the kernel
  modulo `𝔪`, by a scalar pair multiplies it by the character of the pair there.

## Attribution

Adapted from `New.Seesaw.pairWeilFinite_scalarFin` in `src/New/UpperBound/Objects/Columns.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
scalar pair acts on finite data; here it acts on the full Weil representation of the pair.
-/

public section

open IsDedekindDomain Matrix NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- **A scalar pair acts trivially on maps**: `x ↦ (c · 1) x (c · 1)⁻¹` is the identity. -/
theorem onHom_ofFinite_scalar (c : unitary 𝔸ᶠ[E]) :
    onHom E s s' (ofFinite E s (finiteAdelicUnitaryGroup.scalar E n c),
      ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) = 1 := by
  rw [← ofFinite_finitePart_onHom_ofFinite]
  convert map_one (ofFinite E (pairSigns s' s))
  refine Subtype.ext (Units.ext ?_)
  rw [coe_finitePart_onHom_ofFinite, ← map_inv, finiteAdelicUnitaryGroup.coe_scalar,
    finiteAdelicUnitaryGroup.coe_scalar]
  simp only [GeneralLinearGroup.coe_scalar, Subgroup.coe_one, Units.val_one]
  rw [Matrix.scalar_apply, Matrix.scalar_apply, diagonal_transpose, diagonal_kronecker_diagonal,
    ← diagonal_one]
  congr 1
  funext _
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

end adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **A scalar pair acts by the character of the pair** in the Weil representation. -/
theorem pairWeilRep_ofFinite_scalar (c : unitary 𝔸ᶠ[E]) (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
      adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) f =
      (pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
        adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) : ℂ) • f := by
  rw [pairWeilRep_apply, adelicUnitaryGroup.onHom_ofFinite_scalar, map_one]
  -- The Weil representation of `1` is the identity; the remaining smul is that of the units.
  rfl

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- **A scalar pair multiplies the theta kernel** by the value of the character of the pair. -/
theorem pairTheta_mul_ofFinite_scalar (c : unitary 𝔸ᶠ[E]) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f (p * (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
      adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c))) =
      (pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
        adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) : ℂ) *
        W.pairTheta a b h₄ h₇ θ f p := by
  rw [pairTheta_mul, pairWeilRep_ofFinite_scalar, pairTheta_smul]

variable [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- **A scalar pair multiplies the kernel modulo `𝔪`** by the value of the character of the
pair. -/
theorem modKernel_mul_ofFinite_scalar (c : unitary 𝔸ᶠ[E])
    (Ψ : (n' × n → FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
      FiniteAdeleRing.completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
      adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c))) =
      (pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.scalar E n c),
        adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) : ℂ) *
        W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, pairTheta_mul_ofFinite_scalar, ← modKernel_apply]

end WeilData

end TauCeti
