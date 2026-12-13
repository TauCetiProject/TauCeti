/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix

/-!
# Adelic matrices acting on adelic vectors

Let `E` be a number field, `E_∞` its infinite adele ring and `𝔸_f` its finite adele ring. An
adelic matrix `M = (M_∞, M_f)`, a pair of an `n × m` matrix over `E_∞` and one over `𝔸_f`, acts on
the adelic vectors `𝔸^m = E_∞^m × 𝔸_f^m` componentwise, `u ↦ (M_∞ u_∞, M_f u_f)`.

## Main definitions

* `Prod.adelicMulVec`: the continuous additive map `u ↦ M u` of a pair of adelic matrices.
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
    ((m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) →ₜ+ ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) where
  toFun u := (M.1 *ᵥ u.1, M.2 *ᵥ u.2)
  map_zero' := by simp
  map_add' u v := by simp [mulVec_add]
  continuous_toFun := by fun_prop

@[simp]
theorem adelicMulVec_apply (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    M.adelicMulVec u = (M.1 *ᵥ u.1, M.2 *ᵥ u.2) :=
  (rfl)

end Prod
