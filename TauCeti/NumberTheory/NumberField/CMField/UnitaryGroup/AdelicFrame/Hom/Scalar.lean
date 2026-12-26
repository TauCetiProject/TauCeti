/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar

/-!
# Scalar pairs acting on the space of maps

For a norm-one finite adele `c`, the pair of scalar matrices `(c · 1, c · 1)` acts trivially on
the maps `x ↦ h x g⁻¹` (`TauCeti.adelicUnitaryGroup.onHom_ofFinite_scalar`).

## Attribution

Adapted from `New.Seesaw.pairWeilFinite_scalarFin` in `src/New/UpperBound/Objects/Columns.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the
statement is part of the action of scalar pairs on finite data.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- **A scalar pair acts trivially on maps**: `x ↦ (c · 1) x (c · 1)⁻¹` is the identity. -/
theorem onHom_ofFinite_scalar (c : unitary 𝔸ᶠ[E]) :
    onHom E s s' (ofFinite E s (finiteAdelicUnitaryGroup.scalar E n c),
      ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c)) = 1 := by
  have h : finitePart E (pairSigns s' s) (onHom E s s'
      (ofFinite E s (finiteAdelicUnitaryGroup.scalar E n c),
        ofFinite E s' (finiteAdelicUnitaryGroup.scalar E n' c))) = 1 :=
    -- both factors of the Kronecker product are diagonal, with product `c * c⁻¹ = 1`
    Subtype.ext <| Units.ext <| by
      simp [← map_inv, scalar_apply, diagonal_kronecker_diagonal, ← Submonoid.coe_mul]
  rw [← ofFinite_finitePart_onHom_ofFinite, h, map_one]

end adelicUnitaryGroup

end TauCeti
