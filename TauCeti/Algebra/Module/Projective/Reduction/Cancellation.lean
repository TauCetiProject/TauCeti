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
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Cancelling a power of a projective module over a semilocal ring

Over a semilocal ring, a finitely generated projective module is determined by each of its finite
nonempty powers. Projective modules are determined by their radical quotients, and these have
finite length, so that the Krull-Schmidt theorem applies to them.

## Main results

* `Ideal.quotientSMulTopPiEquiv`: `(∏ i, M i) ⧸ I (∏ i, M i)` is `∏ i, M i ⧸ I (M i)` for a finite
  product of modules over a ring that can be noncommutative.
* `LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv_of_projective`: if `M` is a finitely
  generated projective module over a semilocal ring and `(ι → M) ≃ₗ[R] (ι → N)` for a finite
  nonempty type `ι`, then `M ≃ₗ[R] N`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, §§19, 20 and 24.
-/

public section

open TauCeti

namespace Ideal

variable {R ι : Type*} [Ring R] [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

variable (M) in
/-- For a finite product of modules, the quotient by the multiples of an ideal `I` is the product
of the quotients of the factors. -/
noncomputable def quotientSMulTopPiEquiv (I : Ideal R) :
    ((∀ i, M i) ⧸ I • (⊤ : Submodule R (∀ i, M i))) ≃ₗ[R]
      ∀ i, M i ⧸ I • (⊤ : Submodule R (M i)) :=
  let f : (∀ i, M i) →ₗ[R] ∀ i, M i ⧸ I • (⊤ : Submodule R (M i)) :=
    LinearMap.piMap fun i ↦ (I • (⊤ : Submodule R (M i))).mkQ
  (Submodule.quotEquivOfEq _ _ (by
    ext v
    simp [f, funext_iff, mem_smul_top_pi_iff])).trans
  (f.quotKerEquivOfSurjective (Function.Surjective.piMap fun _ ↦ Submodule.mkQ_surjective _))

/-- `Ideal.quotientSMulTopPiEquiv` sends the class of a family to the family of the classes. -/
@[simp]
theorem quotientSMulTopPiEquiv_mk (I : Ideal R) (v : ∀ i, M i) (i : ι) :
    quotientSMulTopPiEquiv M I (Submodule.Quotient.mk v) i = Submodule.Quotient.mk (v i) :=
  (rfl)

end Ideal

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
  have : Module.Projective R (ι → N) :=
    .of_equiv ((Finsupp.linearEquivFunOnFinite R M ι).trans e)
  have : Module.Projective R N := .of_split (LinearMap.single R (fun _ : ι ↦ N) i)
    (LinearMap.proj i) (LinearMap.proj_comp_single_same R (fun _ : ι ↦ N) i)
  -- The radical quotient of `M` has finite length.
  let J := Ring.jacobson R
  have : IsSemisimpleModule R (M ⧸ J • (⊤ : Submodule R M)) :=
    isSemisimpleModule_quotient_smul_top R J M
  have hnoeth : Module.Finite R (M ⧸ J • (⊤ : Submodule R M)) ↔
      IsNoetherian R (M ⧸ J • (⊤ : Submodule R M)) := IsSemisimpleModule.finite_tfae.out 1 2
  have hart : Module.Finite R (M ⧸ J • (⊤ : Submodule R M)) ↔
      IsArtinian R (M ⧸ J • (⊤ : Submodule R M)) := IsSemisimpleModule.finite_tfae.out 1 3
  have := hnoeth.1 inferInstance
  have := hart.1 inferInstance
  exact J.nonempty_linearEquiv_of_quotient_smul_top M N le_rfl <|
    LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv <|
      (J.quotientSMulTopPiEquiv fun _ : ι ↦ M).symm.trans <|
        (e.quotientSMulTopCongr J).trans (J.quotientSMulTopPiEquiv fun _ : ι ↦ N)
