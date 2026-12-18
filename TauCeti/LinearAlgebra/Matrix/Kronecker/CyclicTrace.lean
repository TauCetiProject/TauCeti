/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Permutation intertwiners and cyclic traces of Kronecker products

For a permutation `σ : Equiv.Perm ι` of a finite index set `ι` and a family of square matrices
`A : ι → Matrix κ κ R` over a commutative semiring `R`, the permutation matrix
`Matrix.permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm)` acts on the Kronecker product
`Matrix.kroneckerPi A` by permuting its tensor factors:

`P(σ) * kroneckerPi A = kroneckerPi (A ∘ σ) * P(σ)`.

Taking the trace of `P(σ) * kroneckerPi A` expands as `∑ p : ι → κ, ∏ i, A i (p i) (p (σ i))`,
which splits as the product, over the orbits of `σ`, of the traces of the ordered matrix products
along each orbit. When `σ = finRotate k` (`k ≠ 0`) is the cyclic shift on `Fin k`, this yields
the cyclic-shift Kronecker trace identity

`(P(finRotate k) * kroneckerPi A).trace = (List.ofFn A).prod.trace`.

Applying this to the iterates `t ↦ G (ω^[t] δ)` of a monoid endomorphism `ω : H →* H` under a
matrix representation `G : H →* Matrix κ κ R` gives both the cyclic intertwining relation
(when `ω^[k] δ = δ`) and the twisted-norm trace identity

`(P(finRotate k) * kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))).trace =`
`(G (ω.twistedNorm k δ)).trace`.

## Main results

* `Matrix.permMatrixHom_piCongrLeft'_mul_kroneckerPi`: the factor-permutation matrix intertwines
  `kroneckerPi A` with `kroneckerPi (A ∘ σ)`.
* `Matrix.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum`: the trace of the
  factor-permutation matrix times `kroneckerPi A` equals `∑ p : ι → κ, ∏ i, A i (p i) (p (σ i))`.
* `Matrix.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi`: the trace of the factor-permutation
  matrix times `kroneckerPi A` splits as the product over orbits of `σ` of the traces of the
  ordered products along each orbit.
* `Matrix.trace_permMatrixHom_finRotate_mul_kroneckerPi`: the trace of the cyclic-shift matrix
  times `kroneckerPi A` equals `(List.ofFn A).prod.trace`.
* `Matrix.permMatrixHom_finRotate_mul_kroneckerPi_iterate`: for a map `ω : H → H` with
  `ω^[k] δ = δ`, the cyclic-shift matrix intertwines `kroneckerPi (fun t ↦ G (ω^[t] δ))` with
  `kroneckerPi (fun t ↦ G (ω^[t] (ω δ)))`.
* `Matrix.trace_permMatrixHom_finRotate_mul_kroneckerPi_iterate`: for a monoid endomorphism
  `ω : H →* H` and a matrix homomorphism `G`, the trace of the cyclic-shift matrix times
  `kroneckerPi (fun t ↦ G (ω^[t] δ))` equals `(G (ω.twistedNorm k δ)).trace`.
* `TauCeti.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem`: a subalgebra of functions that
  contains the traces of a multiplicative matrix family contains these cyclic traces of the
  family.

## Provenance

Adapted and generalized from `New.trace_mul_twistedNorm_eq_sum` and
`New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from complex weight representations of
unitary groups to arbitrary commutative semirings, general factor permutations, and arbitrary
monoid homomorphisms into matrices via `Matrix.kroneckerPi`, `Matrix.permMatrixHom`, and
`MonoidHom.twistedNorm`.
-/

public section

namespace Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The permutation matrix on `ι → κ` induced by `σ : Equiv.Perm ι` intertwines `kroneckerPi A`
with `kroneckerPi (A ∘ σ)`. -/
theorem permMatrixHom_piCongrLeft'_mul_kroneckerPi (σ : Equiv.Perm ι) (A : ι → Matrix κ κ R) :
    permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A =
      kroneckerPi (A ∘ σ) *
        permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) := by
  ext p q
  rw [permMatrixHom_mul_apply, mul_permMatrixHom_apply, kroneckerPi_apply, kroneckerPi_apply]
  refine (Equiv.prod_comp σ _).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Equiv.piCongrLeft'_apply]

/-- The trace of the factor-permutation matrix for `σ : Equiv.Perm ι` times `kroneckerPi A`
expands as the sum over all `p : ι → κ` of `∏ i, A i (p i) (p (σ i))`. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum (σ : Equiv.Perm ι)
    (A : ι → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A).trace =
      ∑ p : ι → κ, ∏ i, A i (p i) (p (σ i)) := by
  rw [trace_mul_comm, trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [diag_apply, mul_permMatrixHom_apply, kroneckerPi_apply]
  simp [Equiv.piCongrLeft'_apply]

open scoped Classical in
/-- The trace of the factor-permutation matrix for `σ : Equiv.Perm ι` times `kroneckerPi A` is
the product, over the orbits of `σ`, of the traces of the ordered matrix products along each
orbit. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi (σ : Equiv.Perm ι)
    (A : ι → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A).trace =
      ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι,
        (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦
          A ((σ ^ (t : ℕ)) ω.out)).prod.trace := by
  rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum]
  convert sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit σ A

/-- **Cyclic-shift Kronecker trace identity.** For `k ≠ 0` and `A : Fin k → Matrix κ κ R`, the
trace of the cyclic-shift permutation matrix times `kroneckerPi A` equals the trace of the
ordered product `(List.ofFn A).prod`. -/
theorem trace_permMatrixHom_finRotate_mul_kroneckerPi {k : ℕ} [NeZero k]
    (A : Fin k → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi A).trace =
      (List.ofFn A).prod.trace := by
  rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum, trace_list_ofFn_prod]

/-- If `ω : H → H` satisfies `ω^[k] δ = δ`, then for any matrix-valued function
`G : H → Matrix κ κ R`, the cyclic-shift permutation matrix intertwines
`kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` with
`kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ)))`. -/
theorem permMatrixHom_finRotate_mul_kroneckerPi_iterate {H : Type*} {k : ℕ}
    (ω : H → H) (G : H → Matrix κ κ R) {δ : H} (hω : ω^[k] δ = δ) :
    permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ)) =
      kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ))) *
        permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) := by
  rw [permMatrixHom_piCongrLeft'_mul_kroneckerPi]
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
and a monoid homomorphism `G` into `Matrix κ κ R`, the trace of the cyclic-shift permutation
matrix times `kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` equals the trace of
`G (ω.twistedNorm k δ)`. -/
theorem trace_permMatrixHom_finRotate_mul_kroneckerPi_iterate {H F : Type*} [Monoid H]
    [FunLike F H (Matrix κ κ R)] [MonoidHomClass F H (Matrix κ κ R)] {k : ℕ} [NeZero k]
    (ω : H →* H) (G : F) (δ : H) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))).trace =
      (G (ω.twistedNorm k δ)).trace := by
  rw [trace_permMatrixHom_finRotate_mul_kroneckerPi, ω.twistedNorm_eq_list_prod_iterate,
    map_list_prod]
  congr 2
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

end Matrix

namespace TauCeti

open Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Traces of words give the cyclic traces.** Let `Y` be a multiplicative family of
matrix-valued functions on `X`, and let `S` be a subalgebra of `X → R` that contains the trace of
each member of `Y`. Then `S` contains the trace of the factor-permutation matrix of `σ` times the
Kronecker product of the members `Y (w i)`. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem {H X : Type*} [Mul H]
    (Y : H → X → Matrix κ κ R) (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x)
    (S : Subalgebra R (X → R)) (ht : ∀ a, (fun x ↦ (Y a x).trace) ∈ S)
    (σ : Equiv.Perm ι) (w : ι → H) :
    (fun x ↦ (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) *
      kroneckerPi fun i ↦ Y (w i) x).trace) ∈ S := by
  classical
  -- A nonempty product of members of the family is again a member.
  have word (l : List H) (hl : l ≠ []) : ∃ a, ∀ x, (l.map fun h ↦ Y h x).prod = Y a x := by
    induction l with
    | nil => exact absurd rfl hl
    | cons h t ih =>
      rcases eq_or_ne t [] with rfl | ht'
      · exact ⟨h, fun x ↦ by simp⟩
      · obtain ⟨a, ha⟩ := ih ht'
        exact ⟨h * a, fun x ↦ by rw [List.map_cons, List.prod_cons, ha, hm]⟩
  -- The trace is a product over the orbits of `σ` of traces of products along each orbit.
  simp_rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi]
  rw [← Finset.prod_fn]
  refine Subalgebra.prod_mem S fun ω _ ↦ ?_
  -- Each orbit is nonempty, because every point is periodic for a permutation of a finite type.
  obtain ⟨a, ha⟩ := word
    (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦ w ((σ ^ (t : ℕ)) ω.out))
    (by rw [Ne, List.ofFn_eq_nil_iff]
        exact (Function.minimalPeriod_pos_of_mem_periodicPts
          ((MulAction.injective (β := ι) σ).mem_periodicPts ω.out)).ne')
  have hw (x : X) : (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦
      Y (w ((σ ^ (t : ℕ)) ω.out)) x).prod = Y a x := by
    simp only [← ha x, List.map_ofFn, Function.comp_def]
  simp only [hw]
  exact ht a

end TauCeti
