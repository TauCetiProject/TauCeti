/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.WithLp
public import TauCeti.Algebra.Lie.Prod

/-!
# The product representation on `WithLp p (M × N)`

For representations `ρ : L → End R M` and `σ : L → End R N` of a Lie algebra `L`,
`LieHom.prodRepresentation ρ σ` acts componentwise on `M × N`. This file transports it to the type
synonym `WithLp p (M × N)`, which carries the `Lᵖ` norm and, for `p = 2` and inner product spaces
`M`, `N`, the inner product of the orthogonal sum.

## Main definitions

* `LieHom.prodLpRepresentation`: the componentwise action on `WithLp p (M × N)`.

## Provenance

The orthogonal sum of two `𝔤𝔩_n`-modules is used in `New.IsUnitaryCasimirGe.exists_prodL2` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), where it is
built inside that proof; here it is a definition for any Lie algebra and any `p`.
-/

public section

namespace LieHom

open WithLp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (p : ENNReal)

/-- The componentwise action of two representations `ρ`, `σ` of `L` on `WithLp p (M × N)`:
`LieHom.prodRepresentation ρ σ` transported along `WithLp.linearEquiv`. -/
noncomputable def prodLpRepresentation (ρ : L →ₗ⁅R⁆ Module.End R M)
    (σ : L →ₗ⁅R⁆ Module.End R N) : L →ₗ⁅R⁆ Module.End R (WithLp p (M × N)) :=
  (WithLp.linearEquiv p R (M × N)).symm.lieConj.toLieHom.comp (ρ.prodRepresentation σ)

/-- `LieHom.prodLpRepresentation p ρ σ` acts componentwise. -/
@[simp, grind =]
theorem prodLpRepresentation_apply (ρ : L →ₗ⁅R⁆ Module.End R M) (σ : L →ₗ⁅R⁆ Module.End R N)
    (Y : L) (w : WithLp p (M × N)) :
    prodLpRepresentation p ρ σ Y w = toLp p (ρ Y (ofLp w).1, σ Y (ofLp w).2) := by
  simp [prodLpRepresentation, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply]

end LieHom
