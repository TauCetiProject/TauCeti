/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Factor permutations of a tensor power, as matrices

The symmetric group of a finite type `ι` acts on the tensor power `(R^κ)^{⊗ι}` by permuting the
tensor factors. In the monomial basis, indexed by the functions `ι → κ`, a permutation `σ` acts by
the matrix whose entry at `(p, q)` is `1` if `p ∘ σ = q` and `0` otherwise.

## Main definitions

* `Matrix.factorPermHom κ R`: the monoid homomorphism `Perm ι →* Matrix (ι → κ) (ι → κ) R`.

## Main results

* `Matrix.trace_factorPermHom`: the trace is `|κ| ^ c(σ)`, where `c(σ)` is the number of cycles.

The products of these matrices with Kronecker products, and the traces of those products, are
computed in `TauCeti/LinearAlgebra/Matrix/Kronecker/CyclicTrace.lean`.
-/

public section

open Equiv TauCeti

namespace Matrix

variable {ι : Type*} (κ R : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Semiring R]

/-- The matrices permuting the factors of the tensor power `(R^κ)^{⊗ι}`, as a homomorphism from the
symmetric group of `ι`. -/
def factorPermHom : Perm ι →* Matrix (ι → κ) (ι → κ) R :=
  (permMatrixHom (R := R)).comp (MonoidHom.mk' (Equiv.piCongrLeft' fun _ : ι ↦ κ) fun σ τ ↦ by
    ext p i
    simp [Equiv.piCongrLeft'_apply, Perm.mul_def])

variable {κ R}

/-- The factor permutation `σ` is the permutation matrix of `q ↦ q ∘ σ⁻¹`. -/
theorem factorPermHom_eq_permMatrixHom (σ : Perm ι) :
    factorPermHom κ R σ = permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ) := (rfl)

/-- The entry of the factor permutation `σ` at `(p, q)` is `1` if `p ∘ σ = q`, else `0`. -/
@[simp]
theorem factorPermHom_apply (σ : Perm ι) (p q : ι → κ) :
    factorPermHom κ R σ p q = if p ∘ σ = q then 1 else 0 := by
  have h : (Equiv.piCongrLeft' (fun _ ↦ κ) σ).symm p = p ∘ σ := by
    ext i
    simp
  rw [factorPermHom_eq_permMatrixHom, ← mul_one (permMatrixHom (R := R) _), permMatrixHom_mul,
    submatrix_apply, h, id, Matrix.one_apply]

/-- The adjoint of a factor permutation is the inverse factor permutation. -/
@[simp]
theorem conjTranspose_factorPermHom [StarRing R] (σ : Perm ι) :
    (factorPermHom κ R σ)ᴴ = factorPermHom κ R σ⁻¹ := by
  ext p q
  simp only [conjTranspose_apply, factorPermHom_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro rfl <;> ext <;> simp

/-- The trace of a factor permutation is `|κ|` to the number of its cycles, fixed points
included. -/
theorem trace_factorPermHom (σ : Perm ι) :
    (factorPermHom κ R σ).trace = (Fintype.card κ : R) ^ orbitCount σ := by
  simp only [trace, diag_apply, factorPermHom_apply, Finset.sum_boole]
  rw [← Nat.card_eq_fintype_card, orbitCount_def, ← Equiv.Perm.card_fullCycleType, ← Nat.cast_pow,
    ← Equiv.Perm.card_invariantColouring, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

end Matrix
