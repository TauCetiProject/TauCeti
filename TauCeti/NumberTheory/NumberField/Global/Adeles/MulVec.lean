/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Adelic matrices acting on adelic vectors

Let `E` be a number field, `E_∞` its infinite adele ring and `𝔸_f` its finite adele ring. An
adelic matrix `M = (M_∞, M_f)`, a pair of an `n × m` matrix over `E_∞` and one over `𝔸_f`, acts on
the adelic vectors `𝔸^m = E_∞^m × 𝔸_f^m` componentwise, `u ↦ (M_∞ u_∞, M_f u_f)`: the product
(`ContinuousAddMonoidHom.prodMap`) of the continuous matrix actions `Matrix.smulVecHom` of `M_∞`
and `M_f`.

## Main definitions

* `Prod.adelicMulVec`: the continuous additive map `u ↦ M u` of a pair of adelic matrices.

## Main results

* `Prod.adelicMulVec_apply`: `M u = (M_∞ *ᵥ u_∞, M_f *ᵥ u_f)`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace Prod

variable {E : Type*} [Field E] [NumberField E] {m n : Type*} [Fintype m]

/-- The adelic matrix `M = (M_∞, M_f)` acting on adelic vectors `𝔸^m = E_∞^m × 𝔸_f^m`
componentwise, `u ↦ (M_∞ u_∞, M_f u_f)`, as a continuous additive map. -/
def adelicMulVec (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) :
    ((m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) →ₜ+ ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :=
  (M.1.smulVecHom (InfiniteAdeleRing E)).prodMap (M.2.smulVecHom 𝔸ᶠ[E])

/-- Applying the adelic matrix action is ordinary matrix-vector multiplication in each component:
`M u = (M_∞ *ᵥ u_∞, M_f *ᵥ u_f)`. -/
@[simp]
theorem adelicMulVec_apply (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    M.adelicMulVec u = (M.1 *ᵥ u.1, M.2 *ᵥ u.2) := by
  simp [adelicMulVec]

end Prod
