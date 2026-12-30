/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Character
public import TauCeti.Algebra.Lie.TensorProduct.LieModule
import TauCeti.Algebra.Lie.Weights.TensorProduct
import TauCeti.LinearAlgebra.Dimension.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.RingTheory.Finiteness.Bilinear

/-!
# Tensor products of Kac–Moody modules in category O

Let `M` and `N` be modules over the Kac–Moody algebra `𝔤` of a realization
(`TauCeti.KacMoody.PresentedLieAlgebra`), with Cartan subalgebra `𝔥`. The Lie algebra acts on
`M ⊗ N` by `x (m ⊗ n) = x m ⊗ n + m ⊗ x n`, so weights add: the image of `M_μ ⊗ N_ν` lies in
`(M ⊗ N)_(μ+ν)`. If `M` and `N` are sums of their weight spaces, then these images span `M ⊗ N`.
Since the weight spaces of `M ⊗ N` are independent, `(M ⊗ N)_ξ` is then the sum of the images of
the `M_μ ⊗ N_(ξ-μ)`. That sum is direct, because the weight spaces of `M` and of `N` are
independent, which gives the dimension of `(M ⊗ N)_ξ`.

Let `M` and `N` belong to Kac's category `O`, with weights in the cones `λ - Q₊` for `λ ∈ S` and
`λ' - Q₊` for `λ' ∈ T`. Over a field of characteristic zero the simple roots are independent over
`ℕ`, so only finitely many `μ` contribute to a given `ξ`. Hence the weight spaces of `M ⊗ N` are
finite-dimensional, its weights lie in the cones `λ + λ' - Q₊`, and `M ⊗ N` belongs to `O`. In
characteristic `p` the cone `Q₊` is a group, since `p αᵢ = 0`, and for infinitely many simple roots
a weight space of `M ⊗ N` can be infinite-dimensional. Over a field of characteristic zero and for
finitely many simple roots, which is when the formal character is defined, counting dimensions
gives the tensor formula

`ch (M ⊗ N) = ch M · ch N`

in the character ring, whose product is the convolution of weight multiplicities. Local nilpotence
of the Chevalley generators also passes to `M ⊗ N`, so integrable modules are closed under tensor
products over any field, and so is the integrable part of `O` in characteristic zero.

The proofs of the dimension formula and of the closure of `O` adapt those for the quantized
enveloping algebra in `TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct` and
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.TensorProduct`.

## Main results

* `TauCeti.KacMoody.tmul_mem_weightSpace`, `TauCeti.KacMoody.map₂_mk_weightSpace_le`: weights add
  on pure tensors.
* `TauCeti.KacMoody.iSup_weightSpace_tensorProduct_eq_top`: a tensor product of weight modules is a
  weight module.
* `TauCeti.KacMoody.weightSpace_tensorProduct_eq_iSup`: for weight modules, `(M ⊗ N)_ξ` is the sum
  of the images of the `M_μ ⊗ N_(ξ-μ)`.
* `TauCeti.KacMoody.finrank_weightSpace_tensorProduct`: for weight modules with finite-dimensional
  weight spaces, `dim (M ⊗ N)_ξ = ∑_μ dim M_μ · dim N_(ξ-μ)`.
* `TauCeti.KacMoody.IsIntegrable.tensorProduct`: integrable modules are closed under tensor
  products.
* `TauCeti.KacMoody.IsCategoryO.tensorProduct`, `TauCeti.KacMoody.IsIntegrableO.tensorProduct`:
  over a field of characteristic zero, `O` and its integrable part are closed under tensor
  products.
* `TauCeti.KacMoody.formalCharacter_tensorProduct`: `ch (M ⊗ N) = ch M · ch N`, over a field of
  characteristic zero and for finitely many simple roots.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§9.1, 9.7 and 10.1.
-/

public section

open Module TauCeti.ConeExponent
open scoped TensorProduct Pointwise

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]
  {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (PresentedLieAlgebra R) N]
  [LieModule K (PresentedLieAlgebra R) N]

/-! ### Weight spaces -/

/-- **Weights add on pure tensors.** If `m` has weight `μ` and `n` has weight `ν`, then `m ⊗ₜ n`
has weight `μ + ν`. -/
theorem tmul_mem_weightSpace {μ ν : Dual K H} {m : M} {n : N} (hm : m ∈ weightSpace R M μ)
    (hn : n ∈ weightSpace R N ν) : m ⊗ₜ[K] n ∈ weightSpace R (M ⊗[K] N) (μ + ν) := by
  rw [weightSpace_def, Submodule.mem_iInf] at hm hn ⊢
  exact fun x ↦ LinearMap.add_apply μ ν x ▸ tmul_mem_eigenspace_add (hm x) (hn x)

/-- The image of `M_μ ⊗ N_ν` in `M ⊗ N` lies in the weight space of weight `μ + ν`. -/
theorem map₂_mk_weightSpace_le (μ ν : Dual K H) :
    Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ) (weightSpace R N ν) ≤
      weightSpace R (M ⊗[K] N) (μ + ν) :=
  Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_weightSpace hm hn

/-- **A tensor product of weight modules is a weight module.** -/
theorem iSup_weightSpace_tensorProduct_eq_top (hM : (⨆ μ, weightSpace R M μ) = ⊤)
    (hN : (⨆ ν, weightSpace R N ν) = ⊤) : (⨆ ξ, weightSpace R (M ⊗[K] N) ξ) = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.iSup_map₂_mk_eq_top hM hN]
  exact iSup_le fun p ↦ le_iSup_of_le (p.1 + p.2) (map₂_mk_weightSpace_le p.1 p.2)

/-- **The weight spaces of a tensor product.** If `M` and `N` are sums of their weight spaces, then
the weight space `(M ⊗ N)_ξ` is the sum of the images of the `M_μ ⊗ N_(ξ-μ)`. -/
theorem weightSpace_tensorProduct_eq_iSup (hM : (⨆ μ, weightSpace R M μ) = ⊤)
    (hN : (⨆ ν, weightSpace R N ν) = ⊤) (ξ : Dual K H) :
    weightSpace R (M ⊗[K] N) ξ = ⨆ μ, Submodule.map₂ (TensorProduct.mk K M N)
      (weightSpace R M μ) (weightSpace R N (ξ - μ)) :=
  (iSupIndep_weightSpace R (M ⊗[K] N)).eq_iSup_map₂_tensorProductMk hM hN map₂_mk_weightSpace_le ξ

/-- **Weight multiplicities of a tensor product.** For modules `M` and `N` that are sums of their
weight spaces, all finite-dimensional, `dim (M ⊗ N)_ξ = ∑_μ dim M_μ · dim N_(ξ-μ)`. If infinitely
many terms are nonzero, then `(M ⊗ N)_ξ` is infinite-dimensional and both sides are zero. -/
theorem finrank_weightSpace_tensorProduct (hM : (⨆ μ, weightSpace R M μ) = ⊤)
    (hN : (⨆ ν, weightSpace R N ν) = ⊤) (hMf : ∀ μ, FiniteDimensional K (weightSpace R M μ))
    (hNf : ∀ ν, FiniteDimensional K (weightSpace R N ν)) (ξ : Dual K H) :
    finrank K (weightSpace R (M ⊗[K] N) ξ) =
      ∑ᶠ μ, finrank K (weightSpace R M μ) * finrank K (weightSpace R N (ξ - μ)) := by
  rw [weightSpace_tensorProduct_eq_iSup hM hN]
  exact Submodule.finrank_iSup_map₂_tensorProductMk (iSupIndep_weightSpace R M) hM
    (iSupIndep_weightSpace R N) hN (ξ - ·)

/-! ### Closure under tensor products -/

/-- **The tensor product of two integrable modules is integrable**, over any field. -/
theorem IsIntegrable.tensorProduct (hM : IsIntegrable R M) (hN : IsIntegrable R N) :
    IsIntegrable R (M ⊗[K] N) := by
  rw [isIntegrable_iff] at hM hN ⊢
  exact ⟨iSup_weightSpace_tensorProduct_eq_top hM.1 hN.1,
    fun i ↦ TensorProduct.LieModule.exists_pow_toEnd_apply_eq_zero (hM.2.1 i) (hN.2.1 i),
    fun i ↦ TensorProduct.LieModule.exists_pow_toEnd_apply_eq_zero (hM.2.2 i) (hN.2.2 i)⟩

variable [CharZero K]

/-- **The tensor product of two modules in Kac's category `O` lies in `O`**, over a field of
characteristic zero. If the weights of `M` lie in the cones `λ - Q₊` for `λ ∈ S` and those of `N`
in the cones `λ' - Q₊` for `λ' ∈ T`, then the weights of `M ⊗ N` lie in the cones `λ + λ' - Q₊`. -/
theorem IsCategoryO.tensorProduct (hM : IsCategoryO R M) (hN : IsCategoryO R N) :
    IsCategoryO R (M ⊗[K] N) := by
  obtain ⟨S, hS, hSw⟩ := hM.exists_finite_forall_rootLE
  obtain ⟨T, hT, hTw⟩ := hN.exists_finite_forall_rootLE
  have hV {ξ μ : Dual K H} (h : Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
      (weightSpace R N (ξ - μ)) ≠ ⊥) :
      ∃ lam ∈ S, ∃ lam' ∈ T, R.RootLE μ lam ∧ R.RootLE (ξ - μ) lam' := by
    obtain ⟨lam, hlam, h₁⟩ := hSw μ fun h0 ↦ h (by rw [h0, Submodule.map₂_bot_left])
    obtain ⟨lam', hlam', h₂⟩ := hTw (ξ - μ) fun h0 ↦ h (by rw [h0, Submodule.map₂_bot_right])
    exact ⟨lam, hlam, lam', hlam', h₁, h₂⟩
  have hsup := weightSpace_tensorProduct_eq_iSup hM.iSup_weightSpace_eq_top
    hN.iSup_weightSpace_eq_top
  refine ⟨iSup_weightSpace_tensorProduct_eq_top hM.iSup_weightSpace_eq_top
    hN.iSup_weightSpace_eq_top, fun ξ ↦ ?_, S + T, hS.add hT, fun ξ hξ ↦ ?_⟩
  · have hfin : {μ | Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
        (weightSpace R N (ξ - μ)) ≠ ⊥}.Finite := by
      refine (hS.biUnion fun lam _ ↦ hT.biUnion fun lam' _ ↦
        (R.linearIndependent_nat_root.finite_pairs_sub_mem_natSpan lam lam' ξ).image
          Prod.fst).subset fun μ hμ ↦ ?_
      obtain ⟨lam, hlam, lam', hlam', h₁, h₂⟩ := hV hμ
      exact Set.mem_biUnion hlam (Set.mem_biUnion hlam' ⟨(μ, ξ - μ),
        ⟨R.posRootCone_def ▸ CartanRealization.rootLE_iff.1 h₁,
          R.posRootCone_def ▸ CartanRealization.rootLE_iff.1 h₂, add_sub_cancel μ ξ⟩, rfl⟩)
    have := hfin.to_subtype
    have := hM.finiteDimensional_weightSpace
    have := hN.finiteDimensional_weightSpace
    rw [hsup, ← iSup_ne_bot_subtype]
    infer_instance
  · obtain ⟨μ, hμ⟩ : ∃ μ, Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
        (weightSpace R N (ξ - μ)) ≠ ⊥ := by
      by_contra! h
      exact hξ ((hsup ξ).trans (iSup_eq_bot.mpr h))
    obtain ⟨lam, hlam, lam', hlam', h₁, h₂⟩ := hV hμ
    refine ⟨lam + lam', Set.add_mem_add hlam hlam', ?_⟩
    rw [CartanRealization.rootLE_iff] at h₁ h₂ ⊢
    simpa only [← add_sub_add_comm, add_sub_cancel] using add_mem h₁ h₂

/-- **The integrable part of Kac's category `O` is closed under tensor products**, over a field of
characteristic zero. -/
theorem IsIntegrableO.tensorProduct (hM : IsIntegrableO R M) (hN : IsIntegrableO R N) :
    IsIntegrableO R (M ⊗[K] N) :=
  ⟨hM.toIsCategoryO.tensorProduct hN.toIsCategoryO, hM.isIntegrable.tensorProduct hN.isIntegrable⟩

/-! ### The tensor formula for characters -/

/-- **The tensor formula for formal characters**: `ch (M ⊗ N) = ch M · ch N` for modules `M` and
`N` in Kac's category `O`, over a field of characteristic zero and for finitely many simple roots,
as the formal character requires. -/
theorem formalCharacter_tensorProduct [Finite I] (hM : IsCategoryO R M) (hN : IsCategoryO R N) :
    formalCharacter (hM.tensorProduct hN) = formalCharacter hM * formalCharacter hN := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = ξ
  rw [coeff_formalCharacter, HahnSeries.coeff_mul_eq_finsum,
    finrank_weightSpace_tensorProduct hM.iSup_weightSpace_eq_top hN.iSup_weightSpace_eq_top
      hM.finiteDimensional_weightSpace hN.finiteDimensional_weightSpace,
    ← Nat.coe_castAddMonoidHom, AddMonoidHom.map_finsum_of_injective _ Nat.cast_injective,
    ← finsum_comp _ (ConeExponent.addEquiv R.isPointed_posRootCone).bijective]
  refine finsum_congr fun μ ↦ ?_
  rw [ConeExponent.addEquiv_apply, ← toConeExponent_sub, coeff_formalCharacter,
    coeff_formalCharacter, Nat.coe_castAddMonoidHom, Nat.cast_mul]

end TauCeti.KacMoody
