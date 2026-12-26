/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The integral span of a base

Mathlib's `RootPairing.Base.root_mem_span_int` says that every root of `P` lies in the `ℤ`-span of
the simple roots of a base `b` of `P`. This file extends the statement to any crystallographic
root pairing `Q` on the same root indices whose reflections permute them as those of `P` do, with
the simple indices of `b` (a rescaling of `P`, or its flip, for instance), under the hypotheses of
Mathlib's `RootPairing.Base.induction_reflect` on `P`.

Since the simple roots are linearly independent, a homomorphism from their `ℤ`-span to a
commutative group can take any values on them. It need not extend to all of `M`, but it extends to
a function on `M` that is equivariant for translation by the simple roots.

## Main results

* `RootPairing.Base.root_mem_span_int_of_reflectionPerm_eq`: the roots of `Q` lie in the `ℤ`-span
  of `{Q.root i : i ∈ b.support}`.
* `RootPairing.Base.exists_forall_sub_root_eq_mul`: functions on `M` that are multiplied by
  prescribed elements of a commutative group under subtraction of the simple roots.
-/

public section

namespace RootPairing

/-- **The roots of a crystallographic pairing with the reflection permutations of `P` lie in the
`ℤ`-span of its simple roots for a base of `P`.** This extends Mathlib's
`RootPairing.Base.root_mem_span_int` to pairings `Q` sharing the reflection permutations of `P`,
under the hypotheses of `RootPairing.Base.induction_reflect`. -/
theorem Base.root_mem_span_int_of_reflectionPerm_eq {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {S M' N' : Type*} [CommRing S] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    (Q : RootPairing ι S M' N') [Q.IsCrystallographic]
    (hQ : ∀ i, Q.reflectionPerm i = P.reflectionPerm i) (i : ι) :
    Q.root i ∈ Submodule.span ℤ (Q.root '' b.support) := by
  -- the span contains the simple roots and is stable under negation and simple reflections
  refine b.induction_reflect i (fun k hk ↦ ?_)
    (fun k hk ↦ Submodule.subset_span (Set.mem_image_of_mem Q.root hk)) (fun k j hk hj ↦ ?_)
  · rw [← hQ, root_reflectionPerm, reflection_apply_self]
    exact neg_mem hk
  · rw [← hQ, root_reflectionPerm, Q.reflection_apply_root' ℤ]
    exact sub_mem hk (zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem Q.root hj)) _)

/-- For elements `ψᵢ` of a commutative group, indexed by the simple roots `αᵢ`, there is a function
`s` on `M`, not a homomorphism in general, with `s (μ - αᵢ) = s μ * ψᵢ` for all `μ` and `i`. The
simple roots need not span `M`: choose `s` on each coset of their `ℤ`-span. -/
theorem Base.exists_forall_sub_root_eq_mul {ι R M N G : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [CommGroup G]
    {P : RootPairing ι R M N} (b : P.Base) (ψ : b.support → G) :
    ∃ s : M → G, ∀ μ (i : b.support), s (μ - P.root i) = s μ * ψ i := by
  have hv : LinearIndependent ℤ fun i : b.support ↦ P.root i :=
    b.linearIndepOn_root.restrict_scalars' ℤ
  let Λ := Submodule.span ℤ (Set.range fun i : b.support ↦ P.root i)
  let χ : Λ →ₗ[ℤ] Additive G := (Module.Basis.span hv).constr ℤ fun i ↦ .ofMul (ψ i)⁻¹
  have hmem (μ : M) : μ - (Submodule.Quotient.mk (p := Λ) μ).out ∈ Λ :=
    (Submodule.Quotient.eq Λ).1 (Quotient.out_eq _).symm
  refine ⟨fun μ ↦ (χ ⟨_, hmem μ⟩).toMul, fun μ i ↦ ?_⟩
  have hi : P.root i ∈ Λ := Submodule.subset_span ⟨i, rfl⟩
  have hχ : χ ⟨P.root i, hi⟩ = .ofMul (ψ i)⁻¹ := by
    rw [← (Module.Basis.span hv).constr_basis ℤ (fun i ↦ Additive.ofMul (ψ i)⁻¹) i]
    exact congrArg χ (Module.Basis.span_apply hv i).symm
  have hout : Submodule.Quotient.mk (p := Λ) (μ - P.root i) = Submodule.Quotient.mk μ :=
    (Submodule.Quotient.eq Λ).2 (by simpa using hi)
  have h : (⟨_, hmem (μ - P.root i)⟩ : Λ) = ⟨_, hmem μ⟩ - ⟨P.root i, hi⟩ :=
    Subtype.ext (by simp only [hout, Submodule.coe_sub]; abel)
  dsimp only
  rw [h, map_sub, hχ, toMul_sub, toMul_ofMul, div_inv_eq_mul]

end RootPairing
