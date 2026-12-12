/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Dual.Transfer

import TauCeti.LinearAlgebra.Dual.RightAction
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Frobenius functionals of principal ideal domains finite and free over a ring

Let `O` be a principal ideal domain that is an algebra over a commutative ring `A`, finite and
free as an `A`-module. Then `O` carries a linear form `f : O →ₗ[A] A` for which the
multiplication pairing `(a, b) ↦ f (a * b)` on `O` is perfect over `A`. The `A`-dual
`Module.Dual A O`, with `O` acting by `(a • λ) x = λ (a * x)`, is finitely generated and
torsion-free over `O` (a nonzero `a` divides a nonzero element of `A`, as `O` is integral over
`A`), hence free over `O`, of rank one by the tower law; `f` is a generator.

Through `LinearMap.dualTransfer` and its instance `LinearMap.isPerfPair_dualTransfer`, the same
`f` makes `(φ, x) ↦ f (φ x)` a perfect `A`-pairing between `Hom_O(L, O)` and `L` for every finite
projective `O`-module `L`. For `A = ℤ_ℓ` and `O` the ring of integers of a finite extension of
`ℚ_ℓ` (a discrete valuation ring, free of finite rank over `ℤ_ℓ`) this gives the linear forms
`f : O → ℤ_ℓ` through which `O`-valued pairings of lattices become `ℤ_ℓ`-valued.

## Main results

* `TauCeti.exists_isPerfPair_mul_compr₂`: a principal ideal domain finite and free over `A` has
  an `A`-linear form `f` with `((LinearMap.mul A O).compr₂ f).IsPerfPair`.
* `TauCeti.exists_isPerfPair_dualTransfer`: for every finite projective `O`-module `L` there is
  such an `f`, and `(φ, x) ↦ f (φ x)` (that is, `f.dualTransfer`) is a perfect `A`-pairing
  between `L →ₗ[O] O` and `L`.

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
  -- `O` acts on its `A`-dual through the domain: `(a • g) x = g (a * x)`.
  let : Module O (Dual A O) := Module.compHom _ (TauCeti.linearMapRightAction A O A)
  have hsmul (a : O) (g : Dual A O) (x : O) : (a • g) x = g (a * x) :=
    (TauCeti.linearMapRightAction_apply_apply A O A a g x).trans
      (by rw [op_smul_eq_mul, mul_comm])
  have : IsScalarTower A O (Dual A O) :=
    ⟨fun c a g => LinearMap.ext fun x => by simp [hsmul]⟩
  have : Module.Finite O (Dual A O) := .of_restrictScalars_finite A O _
  have : IsDomain A :=
    Function.Injective.isDomain (algebraMap A O) (FaithfulSMul.algebraMap_injective A O)
  have : IsTorsionFree O (Dual A O) := by
    refine isTorsionFree_iff_smul_eq_zero.mpr fun a g hag => or_iff_not_imp_left.mpr fun ha => ?_
    -- Some nonzero `c : A` is a multiple `y * a` in `O`, and `c • g x = (a • g) (y * x) = 0`.
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem ha (Ideal.mem_span_singleton_self a)
        (Algebra.IsIntegral.isIntegral (R := A) a))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hc)
    refine LinearMap.ext fun x => (smul_eq_zero.mp ?_).resolve_left hc0
    have h := congr($hag (y * x))
    simpa [hsmul, ← mul_assoc, mul_comm a y, hy, ← Algebra.smul_def] using h
  have hrank : finrank O (Dual A O) = 1 := by
    have h := Module.finrank_mul_finrank A O (Dual A O)
    classical
    rw [← (Module.Free.chooseBasis A O).toDualEquiv.finrank_eq] at h
    exact (Nat.mul_eq_left (Module.finrank_pos (R := A) (M := O)).ne').mp h
  -- A generator of the free rank-one `O`-module `Dual A O` is the required form.
  let e := (Module.basisUnique Unit hrank).equiv (Basis.singleton Unit O) (Equiv.refl _)
  refine ⟨e.symm 1, .of_bijective _ ?_⟩
  convert e.symm.bijective using 1
  ext a x
  simp [← hsmul, ← map_smul]

/-- Let `O` be a principal ideal domain that is an algebra over a commutative ring `A`, finite and
free as an `A`-module, and `L` a finite projective `O`-module with a compatible `A`-action. There
is an `A`-linear form `f : O →ₗ[A] A` such that `(a, b) ↦ f (a * b)` is a perfect pairing on `O`
and `(φ, x) ↦ f (φ x)` (that is, `f.dualTransfer`) is a perfect `A`-pairing between `L →ₗ[O] O`
and `L`. The form `f` depends only on `O`: any `f` making the first pairing perfect works for
every such `L` (`LinearMap.isPerfPair_dualTransfer`). -/
theorem exists_isPerfPair_dualTransfer (L : Type*) [AddCommMonoid L] [Module A L] [Module O L]
    [IsScalarTower A O L] [Module.Finite O L] [Module.Projective O L] :
    ∃ f : O →ₗ[A] A, ((mul A O).compr₂ f).IsPerfPair ∧ (f.dualTransfer (M := L)).IsPerfPair := by
  obtain ⟨f, hf⟩ := exists_isPerfPair_mul_compr₂ A O
  have : Module.Finite A L := .trans O L
  have : Module.Projective A L := .trans A O L
  exact ⟨f, hf, inferInstance⟩

end TauCeti
