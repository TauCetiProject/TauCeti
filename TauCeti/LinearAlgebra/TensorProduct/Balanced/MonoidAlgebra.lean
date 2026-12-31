/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain.RightModule
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Balanced tensor products over monoid algebras

A monoid homomorphism `φ : M → N` makes `k[N]` a right module over `k[M]`
(`MonoidAlgebra.mapDomainRightModule`), so a left `k[M]`-module `V` induces the balanced tensor
product `k[N] ⊗_{k[M]} V`. This file shows that it is spanned by the tensors `s ⊗ v` with `s` in a
subset `S` of `N` that meets every translate of the range of `φ`. For groups, `S` can be a set of
representatives of the left cosets of the range.

When `φ` is injective and `S` is such a set of representatives, `k[N]` is a free right module and
`Module.Basis.balancedTensorProductEquiv` describes the tensor product completely. The spanning
statement needs neither a group structure nor injectivity.

## Main results

* `TauCeti.BalancedTensorProduct.surjective_lsum_mk_single`: every element of `k[N] ⊗_{k[M]} V` is a
  finite sum `∑ s ⊗ v s` over `s ∈ S`, when `S * range φ = N`.
-/

public section

open MulOpposite
open scoped Pointwise

namespace TauCeti.BalancedTensorProduct

variable {k M N V : Type*} [CommRing k] [Monoid M] [Monoid N] [AddCommGroup V] [Module k V]
  [Module (MonoidAlgebra k M) V]

/-- **The induced module is spanned by representatives.** If every element of `N` is a product
`s * φ m` with `s ∈ S`, then every element of `k[N] ⊗_{k[M]} V` is a finite sum `∑ s ⊗ v s` over
`s ∈ S`. -/
theorem surjective_lsum_mk_single (φ : M →* N) {S : Set N} (hS : S * Set.range φ = Set.univ) :
    letI := MonoidAlgebra.mapDomainRightModule k φ
    Function.Surjective (Finsupp.lsum k fun s : S ↦ mk k (MonoidAlgebra k M)
      (M := MonoidAlgebra k N) (N := V) (MonoidAlgebra.single (s : N) 1)) := by
  let _ := MonoidAlgebra.mapDomainRightModule k φ
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  induction z using induction_on with
  | ha x y hx hy => exact add_mem hx hy
  | ht a v =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_tmul]; exact zero_mem _
    | add a a' h h' => rw [add_tmul]; exact add_mem h h'
    | single n c =>
      obtain ⟨s, hs, _, ⟨m, rfl⟩, rfl⟩ : n ∈ S * Set.range φ := hS ▸ Set.mem_univ n
      have h : MonoidAlgebra.single (s * φ m) c =
          op (MonoidAlgebra.single m c) • MonoidAlgebra.single s (1 : k) := by
        simp [MonoidAlgebra.single_mul_single]
      refine ⟨Finsupp.single ⟨s, hs⟩ (MonoidAlgebra.single m c • v), ?_⟩
      rw [Finsupp.lsum_single, mk_apply, ← balance, h]

end TauCeti.BalancedTensorProduct
