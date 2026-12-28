/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.RingTheory.Ideal.Operations.Pi
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Cancelling a power of a projective module over a semilocal ring

Over a semilocal ring, a finitely generated projective module is determined by each of its finite
nonempty powers. Finitely generated projective modules are determined by their radical
quotients. These quotients have finite length, so the Krull-Schmidt theorem applies to them.

## Main results

* `LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv_of_projective`: if `M` is a finitely
  generated projective module over a semilocal ring and `(ι → M) ≃ₗ[R] (ι → N)` for a finite
  nonempty type `ι`, then `M ≃ₗ[R] N`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, §§19, 20 and 24.
-/

public section

open TauCeti

/-- **Cancellation of a finite nonempty power of a projective module.** Let `M` be a finitely
generated projective module over a semilocal ring. If `(ι → M) ≃ₗ[R] (ι → N)` for a finite nonempty
index type `ι`, then `M ≃ₗ[R] N`. -/
theorem LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv_of_projective {R M N ι : Type*}
    [Ring R] [IsSemilocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Finite ι] [Nonempty ι]
    (e : (ι → M) ≃ₗ[R] (ι → N)) : Nonempty (M ≃ₗ[R] N) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- `N` is a direct summand of `ι → M`.
  have : Module.Finite R N := .of_surjective ((LinearMap.proj i).comp e.toLinearMap)
    ((Function.surjective_eval i).comp e.surjective)
  have : Module.Projective R (ι → N) := .of_equiv e
  have : Module.Projective R N := .of_split (LinearMap.single R (fun _ : ι ↦ N) i)
    (LinearMap.proj i) (LinearMap.proj_comp_single_same R (fun _ : ι ↦ N) i)
  -- The radical quotient of `M` has finite length.
  let J := Ring.jacobson R
  have : IsSemisimpleModule R (M ⧸ J • (⊤ : Submodule R M)) :=
    isSemisimpleModule_quotient_smul_top R J M
  exact J.nonempty_linearEquiv_of_quotient_smul_top M N le_rfl <|
    LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv <|
      (J.quotientSMulTopPiEquiv fun _ : ι ↦ M).symm.trans <|
        (e.quotientSMulTopCongr J).trans (J.quotientSMulTopPiEquiv fun _ : ι ↦ N)
