/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut

/-!
# The parity of a coweight

Let `P` be a reduced root datum, with character lattice `M` and cocharacter lattice `N`, and let
`b` be a base of `P`, with sum of positive roots `2ρ ∈ M` (`TauCeti.twoWeylVector`). For a
dominant coweight `μ ∈ N` the integer `⟨2ρ, μ⟩` is the dimension of the affine Schubert cell
`Gr_μ`. Its reduction modulo `2` is the **parity** of `μ`,

```text
ε(μ) = ⟨2ρ, μ⟩ mod 2 ∈ ℤ/2,
```

an additive map `N → ℤ/2` (`RootPairing.coweightParity`). Since `⟨2ρ, α^∨⟩ = 2 ht(α^∨)` is even
for every coroot `α^∨` (`TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip`), the parity
vanishes on the coroot lattice `Q^∨ = P.corootSpan ℤ`, so it factors through
`π₁ = N / Q^∨`, the group indexing the connected components of the affine Grassmannian. In
particular two coweights comparable in the coroot order, whose difference is a natural sum of
simple coroots, have the same parity, and so do the coweights of one Weyl group orbit.

For a tuple `μ•` of coweights indexed by a finite set of legs, the parity
`ε(μ•) = ∑ᵢ ε(μᵢ) = ε(∑ᵢ μᵢ)` is additive, so it is unchanged when legs collide and their
coweights are added, and it is the sum of the parities of the two parts of a disjoint union of
legs (`Fintype.sum_sum_type`). Comparable tuples have the same parity
(`RootPairing.sum_coweightParity_eq_of_forall_rootLE`). This is the parity by which the local
Hecke stack splits into an even and an odd part, and by which the commutativity constraint of the
fusion product of geometric Satake is corrected with the sign `(-1) ^ (ε(A) ε(B))` (Mathlib's
`(-1 : ℤˣ) ^ (e * f)` for `e f : ZMod 2`, whose bicharacter laws are `uzpow_add`, `uzpow_zero` and
`uzpow_one`).

Reducedness is needed: in the non-reduced root system `BC₁`, with positive roots `α` and `2α`,
`2ρ = 3α` pairs to `3` with the coroot `(2α)^∨ = α^∨ / 2`.

## Main definitions

* `RootPairing.coweightParity P b`: the parity `μ ↦ ⟨2ρ, μ⟩ mod 2`, an additive map `N →+ ZMod 2`.

## Main results

* `RootPairing.coweightParity_coroot`: every coroot has parity `0`.
* `RootPairing.corootSpan_le_ker_coweightParity`: the parity vanishes on the coroot lattice, so it
  descends to `N / Q^∨`.
* `RootPairing.coweightParity_eq_of_sub_mem_corootSpan`: coweights in the same class modulo the
  coroot lattice have the same parity.
* `RootPairing.coweightParity_eq_of_rootLE`: coweights comparable in the coroot order have the
  same parity.
* `RootPairing.coweightParity_smul`: the parity is invariant under the Weyl group, acting on
  coweights through the dual root datum.
* `RootPairing.coweightParity_coweightMap`: the parity is invariant under all automorphisms of
  `P`.
* `RootPairing.sum_coweightParity_eq_of_forall_rootLE`: legwise comparable tuples of coweights have
  the same total parity.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, Section VI.9,
  for the parity and the modified commutativity constraint of the fusion product.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite ι]
  (P : RootPairing ι ℤ M N) (b : P.Base)

/-- **The parity of a coweight**: `μ ↦ ⟨2ρ, μ⟩ mod 2`, where `2ρ` is the sum of the positive roots
of the base `b`. For a dominant coweight `μ`, `⟨2ρ, μ⟩` is the dimension of the affine Schubert
cell of `μ`. -/
noncomputable def coweightParity : N →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (P.toLinearMap (twoWeylVector P b)).toAddMonoidHom

/-- The parity of `μ` is the reduction modulo `2` of the pairing `⟨2ρ, μ⟩`. -/
theorem coweightParity_apply (μ : N) :
    P.coweightParity b μ = ((P.toLinearMap (twoWeylVector P b) μ : ℤ) : ZMod 2) :=
  (rfl)

/-- A coweight and its negative have the same parity. -/
@[simp]
theorem coweightParity_neg (μ : N) : P.coweightParity b (-μ) = P.coweightParity b μ := by
  rw [map_neg, ZMod.neg_eq_self_mod_two]

variable [P.IsReduced]

/-- **Every coroot has parity `0`**: `⟨2ρ, α^∨⟩ = 2 ht(α^∨)` is even. -/
@[simp]
theorem coweightParity_coroot (i : ι) : P.coweightParity b (P.coroot i) = 0 := by
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b i
  rw [coroot', LinearMap.flip_apply] at h
  rw [coweightParity_apply, h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_mul_right _ _

/-- **The parity vanishes on the coroot lattice**, so it descends to the quotient `N / Q^∨`, the
group `π₁` indexing the connected components of the affine Grassmannian. -/
theorem corootSpan_le_ker_coweightParity :
    (P.corootSpan ℤ).toAddSubgroup ≤ (P.coweightParity b).ker := by
  rw [corootSpan, Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact P.coweightParity_coroot b i

/-- A coweight in the coroot lattice has parity `0`. -/
theorem coweightParity_eq_zero_of_mem_corootSpan {μ : N} (hμ : μ ∈ P.corootSpan ℤ) :
    P.coweightParity b μ = 0 :=
  P.corootSpan_le_ker_coweightParity b hμ

/-- **Coweights in the same class modulo the coroot lattice have the same parity**: the parity is
constant on each connected component of the affine Grassmannian. -/
theorem coweightParity_eq_of_sub_mem_corootSpan {μ ν : N} (h : μ - ν ∈ P.corootSpan ℤ) :
    P.coweightParity b μ = P.coweightParity b ν := by
  rw [← sub_eq_zero, ← map_sub]
  exact P.coweightParity_eq_zero_of_mem_corootSpan b h

/-- **Coweights comparable in the coroot order have the same parity**: if `μ - ν` is a natural
sum of simple coroots, then `ε(ν) = ε(μ)`. In particular all the Schubert cells in the closure of
`Gr_μ` have the parity of `μ`. -/
theorem coweightParity_eq_of_rootLE {ν μ : N} (h : P.flip.rootLE b.flip ν μ) :
    P.coweightParity b ν = P.coweightParity b μ :=
  (P.coweightParity_eq_of_sub_mem_corootSpan b (P.flip.sub_mem_rootSpan_of_rootLE b.flip h)).symm

/-- **The parity is invariant under the Weyl group**, acting on the coweights as the Weyl group
of the dual root datum. -/
@[simp]
theorem coweightParity_smul (w : P.flip.weylGroup) (μ : N) :
    P.coweightParity b (w • μ) = P.coweightParity b μ :=
  P.coweightParity_eq_of_sub_mem_corootSpan b (weylGroup.smul_sub_mem_rootSpan w μ)

omit [P.IsReduced] in
/-- **The parity is invariant under the automorphisms of the root datum**, also under those which do
not preserve the base. -/
@[simp]
theorem coweightParity_coweightMap (g : P.Aut) (μ : N) :
    P.coweightParity b (g.coweightMap μ) = P.coweightParity b μ := by
  have := b.isReduced
  -- An automorphism is the product of an element `w⁻¹` of the Weyl group and of an automorphism `δ`
  -- which preserves the base, and so fixes `2ρ`.
  obtain ⟨w, hw, h⟩ := b.exists_weylGroup_mul_eq_basedPart g
  set δ : P.Aut := (b.basedPart g).val
  have hδ (ν : N) : P.coweightParity b (δ.coweightEquiv ν) = P.coweightParity b ν := by
    have hρ : δ.weightEquiv (twoWeylVector P b) = twoWeylVector P b := by
      rw [← Equiv.weightHom_apply, Equiv.weightHom_apply_eq_smul]
      exact Base.smul_twoWeylVector_of_mem_basedAut (b.basedPart g).property
    rw [coweightParity_apply, ← Equiv.toLinearMap_weightEquiv, hρ, coweightParity_apply]
  have hg : g.coweightEquiv μ = δ.coweightEquiv (weylGroupFlipEquiv P ⟨w, hw⟩ • μ) := by
    rw [weylGroupFlipEquiv_smul, ← h, Equiv.mul_eq_comp, Equiv.coweightEquiv_comp_toLin,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [← Equiv.coweightEquiv_apply, hg, hδ, coweightParity_smul]

/-- The parity is invariant under the reflection `μ ↦ μ - ⟨α, μ⟩ α^∨` in a coroot. -/
@[simp]
theorem coweightParity_coreflection (i : ι) (μ : N) :
    P.coweightParity b (P.coreflection i μ) = P.coweightParity b μ := by
  rw [coreflection_apply, map_sub, map_zsmul, coweightParity_coroot, smul_zero, sub_zero]

/-- **Legwise comparable tuples of coweights have the same parity**: if `νᵢ ≤ μᵢ` in the coroot
order for every leg `i`, then `∑ᵢ ε(νᵢ) = ∑ᵢ ε(μᵢ)`. -/
theorem sum_coweightParity_eq_of_forall_rootLE {I : Type*} [Fintype I] {ν μ : I → N}
    (h : ∀ i, P.flip.rootLE b.flip (ν i) (μ i)) :
    ∑ i, P.coweightParity b (ν i) = ∑ i, P.coweightParity b (μ i) :=
  Finset.sum_congr rfl fun i _ ↦ P.coweightParity_eq_of_rootLE b (h i)

end RootPairing
