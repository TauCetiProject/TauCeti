/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Ideal.Colon

/-!
# Linear maps that become bijective when a scalar is inverted

If a scalar `r` kills the kernel and the cokernel of a linear map `f : M → N`, then `f` has an
inverse up to `r * r` (`LinearMap.scaledInverse`). So `f` becomes bijective after extension of
scalars to every algebra in which `r` is invertible, whether or not that algebra is flat. For
instance, a homomorphism of abelian groups whose kernel and cokernel are killed by two becomes
bijective over `ℤ[1/2]`, over `ℚ` and over `ℤ/n` for odd `n`.

## Main results

* `LinearMap.baseChange_bijective_of_forall_smul_mem_range`: the statement for linear maps.
* `AddMonoidHom.baseChange_toIntLinearMap_bijective_of_forall_nsmul_mem_range`: the case of a
  homomorphism of abelian groups and a natural number.
-/

public section

open LinearMap (ker range)

/-- **Maps whose kernel and cokernel are killed by a scalar.** Let `f : M → N` be a linear map and
let `r` be a scalar with `r • ker f = 0` and `r • N ⊆ range f`. Then `f` becomes bijective after
extension of scalars to every algebra in which `r` is invertible. The algebra need not be flat. -/
theorem LinearMap.baseChange_bijective_of_forall_smul_mem_range {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} {r : R}
    (hker : ∀ m, f m = 0 → r • m = 0) (hrange : ∀ n, r • n ∈ range f)
    (A : Type*) [Semiring A] [Algebra R A] (hr : IsUnit (algebraMap R A r)) :
    Function.Bijective (f.baseChange A) := by
  have hk : r ∈ Module.annihilator R (ker f) :=
    Submodule.mem_annihilator.2 fun m hm ↦ hker m (LinearMap.mem_ker.1 hm)
  have hc : r ∈ Module.annihilator R (N ⧸ range f) :=
    Submodule.mem_annihilator_quotient_iff.2 hrange
  refine LinearMap.baseChange_bijective_of_comp_eq_smul (g := f.scaledInverse hk hc) (r := r * r)
    (s := r * r) (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp) A ?_ ?_ <;>
  simpa using hr.mul hr

/-- **Homomorphisms whose kernel and cokernel are killed by a natural number.** Let `f : M → N` be a
homomorphism of abelian groups and let `n` be a natural number with `n • ker f = 0` and
`n • N ⊆ range f`. Then `f` becomes bijective after extension of scalars from `ℤ` to every ring in
which `n` is invertible. -/
theorem AddMonoidHom.baseChange_toIntLinearMap_bijective_of_forall_nsmul_mem_range
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] {f : M →+ N} {n : ℕ}
    (hker : ∀ m, f m = 0 → n • m = 0) (hrange : ∀ y, n • y ∈ f.range)
    (A : Type*) [Ring A] (hn : IsUnit (n : A)) :
    Function.Bijective (f.toIntLinearMap.baseChange A) := by
  refine LinearMap.baseChange_bijective_of_forall_smul_mem_range (r := (n : ℤ))
    (fun m hm ↦ ?_) (fun y ↦ ?_) A (by simpa using hn)
  · rw [AddMonoidHom.coe_toIntLinearMap] at hm
    rw [natCast_zsmul, hker m hm]
  · obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (hrange y)
    exact LinearMap.mem_range.2 ⟨m, by rw [AddMonoidHom.coe_toIntLinearMap, hm, natCast_zsmul]⟩
