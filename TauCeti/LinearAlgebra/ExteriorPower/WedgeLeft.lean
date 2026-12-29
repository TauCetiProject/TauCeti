/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Left exterior multiplication of a basis element

A basis product containing a factor vanishes when that factor is repeated.
-/

public section

namespace TauCeti.ExteriorAlgebra

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  {b : Module.Basis ι R M} {i : ι} {n : ℕ} {s : Set.powersetCard ι n}

/-- Wedging on the left by a basis vector already in the product gives zero. -/
theorem wedgeLeft_exteriorPower_basis_of_mem (h : i ∈ s.val) :
    wedgeLeft (b i) n (b.exteriorPower n s) = 0 := by
  apply Subtype.ext
  rw [coe_wedgeLeft_apply, ← _root_.ExteriorAlgebra.basis_eq_coe_basis, ι_mul_basis,
    ite_eq_left h]
  rfl

end TauCeti.ExteriorAlgebra
