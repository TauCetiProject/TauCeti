/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Galois.Trace

/-!
# The Galois group of a finite field acting on its units

Let `L` be a finite extension of a finite field `k`. The Galois group `Gal(L/k)` acts on `Lˣ`.
A unit fixed by a subgroup `H` of `Gal(L/k)` is a product `∏ σ ∈ H, σ v`, because the norm of the
extension `L / L^H` of finite fields is onto.

## Main results

* `TauCeti.FiniteField.exists_prod_smul_eq_of_forall_smul_eq`: a unit fixed by `H` is a norm
  from `H`.
-/

public section

namespace TauCeti.FiniteField

variable {k L : Type*} [Field k] [Field L] [Finite L] [Algebra k L]

/-- An element of `Lˣ` fixed by a subgroup `H` of the Galois group of the extension `L / k` of
finite fields is a norm from `H`, since the norm of the extension `L / L^H` of finite fields is
onto. -/
theorem exists_prod_smul_eq_of_forall_smul_eq {H : Subgroup Gal(L/k)} [Fintype H] {u : Lˣ}
    (hu : ∀ σ ∈ H, σ • u = u) : ∃ v : Lˣ, ∏ σ : H, (σ : Gal(L/k)) • v = u := by
  simpa only [Subgroup.smul_def] using H.exists_prod_smul_units_eq_of_norm_surjective
    (FiniteField.norm_surjective _ L) u fun σ ↦ hu σ σ.property

end TauCeti.FiniteField
