/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.FactorPermutation
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Trace.CycleContraction
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Permutation intertwiners and cyclic traces of Kronecker products

For a permutation `σ : Equiv.Perm ι` of a finite index set `ι` and a family of square matrices
`A : ι → Matrix κ κ R` over a commutative semiring `R`, the factor-permutation matrix
`P(σ) = Matrix.factorPermHom κ R σ` acts on the Kronecker product `Matrix.kroneckerPi A` by
permuting its tensor factors:

`P(σ) * kroneckerPi A = kroneckerPi (A ∘ σ⁻¹) * P(σ)`.

Taking the trace of `P(σ⁻¹) * kroneckerPi A` expands as `∑ p : ι → κ, ∏ i, A i (p i) (p (σ i))`,
which splits as the product, over the orbits of `σ`, of the traces of the ordered matrix products
along each orbit. When `σ = finRotate k` (`k ≠ 0`) is the cyclic shift on `Fin k`, this yields
the cyclic-shift Kronecker trace identity

`(P((finRotate k)⁻¹) * kroneckerPi A).trace = (List.ofFn A).prod.trace`.

Applying this to the iterates `t ↦ G (ω^[t] δ)` of a monoid endomorphism `ω : H →* H` under a
matrix representation `G : H →* Matrix κ κ R` gives both the cyclic intertwining relation
(when `ω^[k] δ = δ`) and the twisted-norm trace identity

`(P((finRotate k)⁻¹) * kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))).trace =`
`(G (ω.twistedNorm k δ)).trace`.

## Main results

* `Matrix.factorPermHom_mul_kroneckerPi`: moving a factor permutation past a Kronecker product
  permutes the factors; `Matrix.factorPermHom_mul_kroneckerPi_const`: factor permutations commute
  with the diagonal action.
* `Matrix.trace_factorPermHom_mul_kroneckerPi_eq_sum`: the trace against a Kronecker product, as a
  sum over the indices.
* `Matrix.trace_factorPermHom_inv_mul_kroneckerPi`: this trace splits as the product, over the
  orbits of the permutation, of the traces of the ordered products along each orbit.
* `Matrix.trace_factorPermHom_mul_kroneckerPi_eq_zero`: the trace vanishes if the permutation fixes
  an index whose matrix has trace zero.
* `Matrix.trace_factorPermHom_inv_finRotate_mul_kroneckerPi`: the trace of the cyclic-shift matrix
  times `kroneckerPi A` equals `(List.ofFn A).prod.trace`.
* `Matrix.factorPermHom_inv_finRotate_mul_kroneckerPi_iterate`: for a map `ω : H → H` with
  `ω^[k] δ = δ`, the cyclic-shift matrix intertwines `kroneckerPi (fun t ↦ G (ω^[t] δ))` with
  `kroneckerPi (fun t ↦ G (ω^[t] (ω δ)))`.
* `Matrix.trace_factorPermHom_inv_finRotate_mul_kroneckerPi_iterate`: for a monoid endomorphism
  `ω : H →* H` and a matrix homomorphism `G`, the trace of the cyclic-shift matrix times
  `kroneckerPi (fun t ↦ G (ω^[t] δ))` equals `(G (ω.twistedNorm k δ)).trace`.
* `TauCeti.trace_factorPermHom_mul_kroneckerPi_mem`: a subalgebra that contains the traces of a
  multiplicative matrix family over a commutative algebra contains these cyclic traces of the
  family.

## Provenance

Adapted and generalized from `New.trace_mul_twistedNorm_eq_sum` and
`New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from complex weight representations of
unitary groups to arbitrary commutative semirings, general factor permutations, and arbitrary
monoid homomorphisms into matrices via `Matrix.kroneckerPi`, `Matrix.factorPermHom`, and
`MonoidHom.twistedNorm`.
-/

public section

open Equiv

namespace Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Moving the factor permutation `σ` from the left of a Kronecker product `⨂ᵢ A i` to its right
permutes the factors: the factor at `i` becomes `A (σ⁻¹ i)`. -/
theorem factorPermHom_mul_kroneckerPi (σ : Perm ι) (A : ι → Matrix κ κ R) :
    factorPermHom κ R σ * kroneckerPi A = kroneckerPi (A ∘ ⇑σ⁻¹) * factorPermHom κ R σ := by
  ext p q
  rw [factorPermHom_eq_permMatrixHom, permMatrixHom_mul_apply, mul_permMatrixHom_apply,
    kroneckerPi_apply, kroneckerPi_apply]
  refine (Equiv.prod_comp σ⁻¹ _).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [Equiv.piCongrLeft'_apply, Perm.inv_def]

/-- Factor permutations commute with the diagonal action. -/
theorem factorPermHom_mul_kroneckerPi_const (σ : Perm ι) (A : Matrix κ κ R) :
    factorPermHom κ R σ * kroneckerPi (fun _ : ι ↦ A) =
      kroneckerPi (fun _ : ι ↦ A) * factorPermHom κ R σ :=
  factorPermHom_mul_kroneckerPi σ fun _ ↦ A

/-- The trace of a factor permutation times a Kronecker product, as a sum over the indices. -/
theorem trace_factorPermHom_mul_kroneckerPi_eq_sum (σ : Perm ι) (A : ι → Matrix κ κ R) :
    (factorPermHom κ R σ * kroneckerPi A).trace = ∑ p : ι → κ, ∏ i, A i (p i) (p (σ⁻¹ i)) := by
  rw [trace_mul_comm, trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [diag_apply, factorPermHom_eq_permMatrixHom, mul_permMatrixHom_apply, kroneckerPi_apply]
  simp [Equiv.piCongrLeft'_apply, Perm.inv_def]

/-- The trace of a factor permutation against a Kronecker product is the product, over the orbits of
the permutation, of the traces of the ordered matrix products along each orbit. -/
theorem trace_factorPermHom_inv_mul_kroneckerPi (σ : Perm ι) (A : ι → Matrix κ κ R)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι)] :
    (factorPermHom κ R σ⁻¹ * kroneckerPi A).trace =
      ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι,
        (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦
          A ((σ ^ (t : ℕ)) ω.out)).prod.trace := by
  rw [trace_factorPermHom_mul_kroneckerPi_eq_sum, inv_inv]
  convert sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit σ A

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

/-- **Cyclic-shift Kronecker trace identity.** For `k ≠ 0` and `A : Fin k → Matrix κ κ R`, the trace
of the inverse cyclic permutation of the factors against `⨂ₖ A k` equals the trace of the ordered
product `(List.ofFn A).prod`. -/
theorem trace_factorPermHom_inv_finRotate_mul_kroneckerPi {k : ℕ} [NeZero k]
    (A : Fin k → Matrix κ κ R) :
    (factorPermHom κ R (finRotate k)⁻¹ * kroneckerPi A).trace = (List.ofFn A).prod.trace := by
  rw [trace_factorPermHom_mul_kroneckerPi_eq_sum, inv_inv, trace_list_ofFn_prod]

/-- If `ω : H → H` satisfies `ω^[k] δ = δ`, then for any matrix-valued function
`G : H → Matrix κ κ R`, the cyclic-shift matrix intertwines
`kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` with
`kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ)))`. -/
theorem factorPermHom_inv_finRotate_mul_kroneckerPi_iterate {H : Type*} {k : ℕ}
    (ω : H → H) (G : H → Matrix κ κ R) {δ : H} (hω : ω^[k] δ = δ) :
    factorPermHom κ R (finRotate k)⁻¹ * kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ)) =
      kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ))) * factorPermHom κ R (finRotate k)⁻¹ := by
  rw [factorPermHom_mul_kroneckerPi, inv_inv]
  congr 2
  funext t
  cases k with
  | zero => exact t.elim0
  | succ m =>
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [finRotate_last, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last,
        ← Function.iterate_succ_apply, hω]
    · simp [Function.iterate_succ_apply]

/-- **Twisted-norm Kronecker trace identity.** For `k ≠ 0`, a monoid endomorphism `ω : H →* H`,
and a monoid homomorphism `G` into `Matrix κ κ R`, the trace of the cyclic-shift matrix times
`kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` equals the trace of `G (ω.twistedNorm k δ)`. -/
theorem trace_factorPermHom_inv_finRotate_mul_kroneckerPi_iterate {H F : Type*} [Monoid H]
    [FunLike F H (Matrix κ κ R)] [MonoidHomClass F H (Matrix κ κ R)] {k : ℕ} [NeZero k]
    (ω : H →* H) (G : F) (δ : H) :
    (factorPermHom κ R (finRotate k)⁻¹ * kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))).trace =
      (G (ω.twistedNorm k δ)).trace := by
  rw [trace_factorPermHom_inv_finRotate_mul_kroneckerPi, ω.twistedNorm_eq_list_prod_iterate,
    map_list_prod]
  congr 2
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

end Matrix

namespace TauCeti

open Matrix

variable {R A ι κ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Traces of words give the cyclic traces.** Let `Y` be a multiplicative family of matrices over
a commutative `R`-algebra `A`, and let `S` be a subalgebra of `A` that contains the trace of each
member of `Y`. Then `S` contains the trace of each factor permutation times the Kronecker product of
the members `Y (w i)`. -/
theorem trace_factorPermHom_mul_kroneckerPi_mem {H : Type*} [Mul H]
    (Y : H → Matrix κ κ A) (hm : ∀ a b, Y (a * b) = Y a * Y b) (S : Subalgebra R A)
    (ht : ∀ a, (Y a).trace ∈ S) (σ : Perm ι) (w : ι → H) :
    (factorPermHom κ A σ * kroneckerPi fun i ↦ Y (w i)).trace ∈ S := by
  -- Write the trace as a contraction of entries along `σ`.
  have h := sum_prod_apply_perm_mem Y hm S.toSubsemiring ht (fun i ↦ w (σ i)) σ
  rw [Subalgebra.mem_toSubsemiring] at h
  rw [trace_factorPermHom_mul_kroneckerPi_eq_sum]
  refine (congrArg (· ∈ S) (Finset.sum_congr rfl fun p _ ↦ ?_)).mpr h
  exact Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ by simp

end TauCeti
