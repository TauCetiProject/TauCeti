/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# Extension of scalars of the diagonal Cartan subalgebra of `sl (Fin (m + 1))`

Let `H` be the algebra of diagonal matrices in `sl (Fin (m + 1)) R`
(`TauCeti.specialLinearDiagonalCartan`), and let `B` be a commutative `R`-algebra. An element `u` of
`B ⊗ H` has diagonal entries `u₀, …, uₘ ∈ B`, and its matrix over `B` is the diagonal matrix with
these entries.

## Main definitions

* `TauCeti.slDiagonalEntries`: the diagonal entries of an element of `B ⊗ H`.

## Main results

* `TauCeti.coe_baseChangeEquiv_baseChange_incl`: the matrix of an element of `B ⊗ H`.
* `TauCeti.slDiagonalEntries_map`: the diagonal entries are natural in the coefficient algebra.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {m : ℕ}

variable (R B m) in
/-- **The diagonal entries** `u₀, …, uₘ ∈ B` of an element `u` of `B ⊗ H`, where `H` is the algebra
of diagonal matrices in `sl (Fin (m + 1)) R`. -/
noncomputable def slDiagonalEntries :
    B ⊗[R] specialLinearDiagonalCartan m R →ₗ[B] Fin (m + 1) → B :=
  diagLinearMap (Fin (m + 1)) B B ∘ₗ (sl (Fin (m + 1)) B).incl.toLinearMap ∘ₗ
    (baseChangeEquiv R B (Fin (m + 1))).toLieHom.toLinearMap ∘ₗ
      (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B

/-- The matrix of `u ∈ B ⊗ H` is the diagonal matrix of its diagonal entries. -/
theorem coe_baseChangeEquiv_baseChange_incl (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val =
      diagonal (slDiagonalEntries R B m u) := by
  have hu : (baseChangeEquiv R B (Fin (m + 1))
      ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u)).val.IsDiag := by
    induction u with
    | add u v hu hv =>
      rw [map_add, map_add, AddMemClass.coe_add]
      exact hu.add hv
    | tmul b x =>
      intro i j hij
      simp [(mem_specialLinearDiagonalCartan_iff m R _).1 x.property hij]
  exact hu.diagonal_diag.symm

/-- The diagonal entries of `b ⊗ x` are the products `b xᵢᵢ`. -/
@[simp]
theorem slDiagonalEntries_tmul (b : B) (x : specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B m (b ⊗ₜ x) i = b * algebraMap R B (x.val.val i i) := by
  simp [slDiagonalEntries]

/-- The diagonal entries are natural in the coefficient algebra. -/
theorem slDiagonalEntries_map {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₐ[R] B')
    (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin (m + 1)) :
    slDiagonalEntries R B' m (ExtendScalars.map g LieHom.id u) i =
      g (slDiagonalEntries R B m u i) := by
  induction u with
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  | tmul b x => simp

end TauCeti
