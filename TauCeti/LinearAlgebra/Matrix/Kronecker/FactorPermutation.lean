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
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace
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
* `Matrix.factorPermHom_mul_kroneckerPi`: moving a factor permutation past a Kronecker product
  permutes the factors; `Matrix.factorPermHom_mul_kroneckerPi_const`: factor permutations commute
  with the diagonal action.
* `Matrix.trace_factorPermHom_mul_kroneckerPi_eq_sum`: the trace against a Kronecker product.
* `Matrix.trace_factorPermHom_inv_mul_kroneckerPi`: this trace factorizes over the cycles of the
  permutation, as a product of traces of matrix words.
-/

public section

open Equiv TauCeti

namespace Matrix

variable {ι : Type*} (κ R : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Semiring

variable [Semiring R]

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

end Semiring

variable {κ R} [CommSemiring R]

/-- The trace of a factor permutation times a Kronecker product, as a sum over the indices. -/
theorem trace_factorPermHom_mul_kroneckerPi_eq_sum (σ : Perm ι) (A : ι → Matrix κ κ R) :
    (factorPermHom κ R σ * kroneckerPi A).trace = ∑ p : ι → κ, ∏ i, A i (p i) (p (σ⁻¹ i)) := by
  simpa [factorPermHom_eq_permMatrixHom, Perm.inv_def] using
    trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum σ.symm A

/-- The trace of a factor permutation against a Kronecker product is the product, over the cycles of
the permutation, of the traces of the products of the matrices along the cycle. -/
theorem trace_factorPermHom_inv_mul_kroneckerPi (σ : Perm ι) (A : ι → Matrix κ κ R)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι)] :
    (factorPermHom κ R σ⁻¹ * kroneckerPi A).trace =
      ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι,
        (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦
          A ((σ ^ (t : ℕ)) ω.out)).prod.trace := by
  rw [factorPermHom_eq_permMatrixHom, Perm.inv_def]
  convert trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi σ A

/-- The trace of the inverse cyclic permutation of the factors against `⨂ₖ A k` is the trace of the
product `A 0 * A 1 * ⋯`. -/
theorem trace_factorPermHom_inv_finRotate_mul_kroneckerPi {k : ℕ} [NeZero k]
    (A : Fin k → Matrix κ κ R) :
    (factorPermHom κ R (finRotate k)⁻¹ * kroneckerPi A).trace = (List.ofFn A).prod.trace := by
  rw [factorPermHom_eq_permMatrixHom, Perm.inv_def, trace_permMatrixHom_finRotate_mul_kroneckerPi]

/-- If a permutation fixes an index whose matrix has trace zero, its trace against the Kronecker
product vanishes. -/
theorem trace_factorPermHom_mul_kroneckerPi_eq_zero {σ : Perm ι} {i : ι} (hi : σ i = i)
    {A : ι → Matrix κ κ R} (hA : (A i).trace = 0) :
    (factorPermHom κ R σ * kroneckerPi A).trace = 0 := by
  classical
  have hi' : σ⁻¹ i = i := Perm.inv_eq_iff_eq.2 hi.symm
  rw [← inv_inv σ, trace_factorPermHom_inv_mul_kroneckerPi]
  let ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ⁻¹) ι := Quotient.mk'' i
  have hω : ω.out = i := (σ⁻¹.sameCycle_orbitRel_out_iff.2 rfl).eq_of_right hi'
  refine Finset.prod_eq_zero (Finset.mem_univ ω) ?_
  have h1 : Function.minimalPeriod (σ⁻¹ • ·) ω.out = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by simpa [hω, Function.IsFixedPt] using hi')
  rw [List.ofFn_congr h1]
  simpa [hω] using hA

/-- Moving the factor permutation `σ` from the left of a Kronecker product `⨂ᵢ A i` to its right
permutes the factors: the factor at `i` becomes `A (σ⁻¹ i)`. -/
theorem factorPermHom_mul_kroneckerPi (σ : Perm ι) (A : ι → Matrix κ κ R) :
    factorPermHom κ R σ * kroneckerPi A = kroneckerPi (A ∘ ⇑σ⁻¹) * factorPermHom κ R σ := by
  simpa [factorPermHom_eq_permMatrixHom, Perm.inv_def] using
    permMatrixHom_piCongrLeft'_mul_kroneckerPi σ.symm A

/-- Factor permutations commute with the diagonal action. -/
theorem factorPermHom_mul_kroneckerPi_const (σ : Perm ι) (A : Matrix κ κ R) :
    factorPermHom κ R σ * kroneckerPi (fun _ : ι ↦ A) =
      kroneckerPi (fun _ : ι ↦ A) * factorPermHom κ R σ :=
  factorPermHom_mul_kroneckerPi σ fun _ ↦ A

end Matrix
