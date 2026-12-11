/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Dual.Transfer

import TauCeti.Algebra.Module.LinearMap.Precomp.TorsionFree
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Frobenius functionals of principal ideal domains finite and free over a ring

Let `O` be a principal ideal domain that is an algebra over a commutative ring `A`, finite and
free as an `A`-module. Then `O` carries a linear form `f : O →ₗ[A] A` for which the
multiplication pairing `(a, b) ↦ f (a * b)` on `O` is perfect over `A`. The `A`-dual of `O`,
with `O` acting by precomposition (`TauCeti.Algebra.PrecompLinearMap A O A`), is finitely
generated and torsion-free over `O`, hence free over `O`, of rank one by the tower law; `f` is a
generator.

Through `LinearMap.dualTransfer` and its instance `LinearMap.isPerfPair_dualTransfer`, the same
`f` makes `(φ, x) ↦ f (φ x)` a perfect `A`-pairing between `Hom_O(L, O)` and `L` for every
`O`-module `L` reflexive over `A`. Through `LinearMap.isReflexive_iff_of_perfectTrace` applied to
`f`, reflexivity over `O` and over `A` agree, so this covers every finite projective `O`-module.
For `A = ℤ_ℓ` and `O` the ring of integers of a finite extension of `ℚ_ℓ` (a discrete valuation
ring, free of finite rank over `ℤ_ℓ`) this gives the linear forms `f : O → ℤ_ℓ` through which
`O`-valued pairings of lattices become `ℤ_ℓ`-valued.

## Main results

* `TauCeti.exists_isPerfPair_mul_compr₂`: a principal ideal domain finite and free over `A` has
  an `A`-linear form `f` with `((LinearMap.mul A O).compr₂ f).IsPerfPair`.
* `TauCeti.exists_isPerfPair_dualTransfer`: for every `O`-module `L` reflexive over `A` (for
  instance a finite projective `O`-module) there is such an `f`, and `(φ, x) ↦ f (φ x)` (that is,
  `f.dualTransfer`) is a perfect `A`-pairing between `L →ₗ[O] O` and `L`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter III,
  §§1–3, for the codifferent of an extension of local fields, whose generator gives such a form
  through the trace.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Selmer.exists_perfect_pairing`).
-/

public section

open Function Module LinearMap

namespace TauCeti

variable (A O : Type*) [CommRing A] [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Algebra A O] [Module.Free A O] [Module.Finite A O]

/-- A principal ideal domain `O` that is an algebra over a commutative ring `A`, finite and free
as an `A`-module, has an `A`-linear form `f : O →ₗ[A] A` for which the pairing
`(a, b) ↦ f (a * b)` is perfect over `A`. -/
theorem exists_isPerfPair_mul_compr₂ :
    ∃ f : O →ₗ[A] A, ((mul A O).compr₂ f).IsPerfPair := by
  -- `P` is `Dual A O` with `O` acting by precomposition, `(a • g) x = g (a * x)`.
  let P := TauCeti.Algebra.PrecompLinearMap A O A
  let eP : P ≃ₗ[A] Dual A O :=
    { TauCeti.Algebra.PrecompLinearMap.toLinearMap with
      invFun := TauCeti.Algebra.PrecompLinearMap.ofLinearMap
      left_inv := TauCeti.Algebra.PrecompLinearMap.ofLinearMap_toLinearMap
      right_inv := TauCeti.Algebra.PrecompLinearMap.toLinearMap_ofLinearMap }
  -- `A` embeds in `O`, so it is a domain and `P` is torsion-free over `O`.
  have : IsDomain A :=
    Function.Injective.isDomain (algebraMap A O) (FaithfulSMul.algebraMap_injective A O)
  have : Module.Finite A P := .equiv eP.symm
  have : Module.Finite O P := .of_restrictScalars_finite A O _
  have hrank : finrank O P = 1 := by
    have h := Module.finrank_mul_finrank A O P
    classical
    rw [eP.finrank_eq, ← (Module.Free.chooseBasis A O).toDualEquiv.finrank_eq] at h
    exact (Nat.mul_eq_left (Module.finrank_pos (R := A) (M := O)).ne').mp h
  -- A generator of the free rank-one `O`-module `P` is the required form.
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hrank
  refine ⟨TauCeti.Algebra.PrecompLinearMap.toLinearMap (e 1), .of_bijective _ ?_⟩
  convert eP.bijective.comp e.bijective using 1
  ext a x
  have hea : e a = a • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  -- `eP` forgets the precomposition action, by construction.
  have heP (g : P) : eP g = TauCeti.Algebra.PrecompLinearMap.toLinearMap g := rfl
  simp only [compr₂_apply, mul_apply', comp_apply, hea, heP,
    TauCeti.Algebra.PrecompLinearMap.toLinearMap_apply]
  -- `(a • e 1) x = e 1 (a • x)`, and `a • x` is `a * x` in `O`.
  exact (TauCeti.Algebra.PrecompLinearMap.smul_apply a (e 1) x).symm

/-- Let `O` be a principal ideal domain that is an algebra over a commutative ring `A`, finite and
free as an `A`-module, and `L` an `O`-module with a compatible `A`-action that is reflexive over
`A`. There is an `A`-linear form `f : O →ₗ[A] A` such that `(a, b) ↦ f (a * b)` is a perfect
pairing on `O` and `(φ, x) ↦ f (φ x)` (that is, `f.dualTransfer`) is a perfect `A`-pairing between
`L →ₗ[O] O` and `L`. Finite projective `O`-modules are a special case: they are reflexive over `O`,
hence over `A` by `LinearMap.isReflexive_iff_of_perfectTrace` applied to the `f` of
`exists_isPerfPair_mul_compr₂`. The form `f` depends only on `O`: any `f` making the first pairing
perfect works for every such `L` (`LinearMap.isPerfPair_dualTransfer`). -/
theorem exists_isPerfPair_dualTransfer (L : Type*) [AddCommMonoid L] [Module A L] [Module O L]
    [IsScalarTower A O L] [IsReflexive A L] :
    ∃ f : O →ₗ[A] A, ((mul A O).compr₂ f).IsPerfPair ∧ (f.dualTransfer (M := L)).IsPerfPair := by
  obtain ⟨f, hf⟩ := exists_isPerfPair_mul_compr₂ A O
  exact ⟨f, hf, inferInstance⟩

end TauCeti
