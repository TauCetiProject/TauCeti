/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Vanishing of elements and linear maps modulo a family of ideals with zero intersection

Let `R` be a commutative ring and `S : Set (Ideal R)` a family of ideals with `sInf S = ⊥`
(that is, `⋂_{I ∈ S} I = (0)`). If `M` is a free `R`-module, then an element `x : M` vanishes as
soon as `x ∈ I • ⊤` for every `I ∈ S` (`Module.Free.eq_zero_of_forall_mem_smul_top`).

Consequently, a linear map `f : N →ₗ[R] M` into a free `R`-module vanishes if and only if its
reduction modulo `I` vanishes for every `I ∈ S`
(`Module.Free.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero`). This is the commutative-algebraic
spreading-out step used to deduce vanishing of a Higgs field in characteristic `0` from vanishing
of its reductions modulo a dense set of primes (Katz, Theorem 5.1, (5.1.2.1)).

## Main results

* `Module.Free.eq_zero_of_forall_mem_smul_top`: in a free `R`-module `M`, if `x ∈ I • ⊤` for all
  `I ∈ S` with `sInf S = ⊥`, then `x = 0`.
* `Module.Free.eq_zero_of_forall_mkQ_eq_zero`: quotient formulation of the same criterion.
* `Module.Free.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero`: a linear map into a free `R`-module
  vanishes if its reduction modulo `I` vanishes for all `I ∈ S` with `sInf S = ⊥`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Theorem 5.1, (5.1.2.1).
-/

public section

namespace Module.Free

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [AddCommGroup N] [Module R N]

omit [Module.Free R M] in
/-- In a free `R`-module `M`, if `x ∈ I • ⊤` then every coordinate of `x` in any basis lies in
`I`. -/
theorem basis_repr_mem_of_mem_smul_top {ι : Type*} (b : Module.Basis ι R M) (I : Ideal R)
    {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) (i : ι) : b.repr x i ∈ I := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m _
    rw [map_smul, smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · intro y z hy hz
    rw [map_add, add_apply]
    exact I.add_mem hy hz

/-- **Spreading-out vanishing for elements of a free module.** If `S : Set (Ideal R)` satisfies
`sInf S = ⊥` and `x ∈ I • ⊤` for all `I ∈ S`, then `x = 0`. -/
theorem eq_zero_of_forall_mem_smul_top {S : Set (Ideal R)} (hS : sInf S = ⊥) {x : M}
    (hx : ∀ I ∈ S, x ∈ I • (⊤ : Submodule R M)) : x = 0 := by
  let b := Module.Free.chooseBasis R M
  apply b.repr.injective
  ext i
  have hmem : b.repr x i ∈ sInf S :=
    Submodule.mem_sInf.mpr fun I hI ↦ basis_repr_mem_of_mem_smul_top b I (hx I hI) i
  rw [hS, Submodule.mem_bot] at hmem
  simpa using hmem

/-- Quotient formulation: if `sInf S = ⊥` and `(I • ⊤).mkQ x = 0` for all `I ∈ S`,
then `x = 0`. -/
theorem eq_zero_of_forall_mkQ_eq_zero {S : Set (Ideal R)} (hS : sInf S = ⊥) {x : M}
    (hx : ∀ I ∈ S, (I • (⊤ : Submodule R M)).mkQ x = 0) : x = 0 :=
  eq_zero_of_forall_mem_smul_top hS fun I hI ↦ (Submodule.Quotient.mk_eq_zero _).mp (hx I hI)

/-- **Spreading-out vanishing for linear maps into a free module.** If `sInf S = ⊥` and a linear
map `f : N →ₗ[R] M` into a free `R`-module vanishes modulo `I • ⊤` for all `I ∈ S`, then
`f = 0`. -/
theorem linearMap_eq_zero_of_forall_mkQ_comp_eq_zero {S : Set (Ideal R)} (hS : sInf S = ⊥)
    {f : N →ₗ[R] M} (hf : ∀ I ∈ S, (I • (⊤ : Submodule R M)).mkQ.comp f = 0) : f = 0 :=
  LinearMap.ext fun y ↦
    eq_zero_of_forall_mkQ_eq_zero hS fun I hI ↦ LinearMap.congr_fun (hf I hI) y

end Module.Free
