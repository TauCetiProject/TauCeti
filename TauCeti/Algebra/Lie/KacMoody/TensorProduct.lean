/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.KacMoody.Character
import Mathlib.RingTheory.Finiteness.Bilinear
import TauCeti.Algebra.Lie.Weights.TensorProduct
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dimension.TensorProduct
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Tensor products in Kac's category O

The Kac–Moody algebra `𝔤` of a realization acts on the tensor product `M ⊗ N` of two of its
modules by `x (m ⊗ n) = x m ⊗ n + m ⊗ x n`. This file computes the weight spaces of `M ⊗ N` and
shows that Kac's category `O` and its integrable part are closed under tensor products, with
multiplicative formal characters.

If `m` has weight `μ` and `n` has weight `ν`, then `m ⊗ n` has weight `μ + ν`. When `M` and `N`
are weight modules, the weight space `(M ⊗ N)_χ` is the sum of the images of the
`M_μ ⊗ N_{χ - μ}`, and these images are independent. Hence
`dim (M ⊗ N)_χ = ∑_μ dim M_μ · dim N_{χ - μ}`, with the convention that both sides are zero when
the weight space is infinite-dimensional. For modules of `O` only finitely many terms are nonzero:
if the weights of `M` lie below `λ` and those of `N` below `λ'`, the pairs `(μ, χ - μ)` lie in two
translated cones with a given sum, and the independence of the simple roots leaves finitely many
of them. The weights of `M ⊗ N` then lie below the sums `λ + λ'`, and the dimension formula reads
`ch (M ⊗ N) = ch M · ch N` in the character ring.

The simple generators act locally nilpotently on `M ⊗ N` as soon as they do on `M` and `N`, so
integrable modules are also closed under tensor products. In particular `L(λ) ⊗ L(μ)` lies in the
integrable part of `O` for dominant integral `λ` and `μ`, the setting of complete reducibility.

## Main results

* `TauCeti.KacMoody.tmul_mem_weightSpace_add`: weights add on pure tensors.
* `TauCeti.KacMoody.weightSpace_tensorProduct_eq_iSup`: the weight spaces of a tensor product of
  weight modules.
* `TauCeti.KacMoody.finrank_weightSpace_tensorProduct`: weight multiplicities of a tensor product
  are the convolution of those of its factors.
* `TauCeti.KacMoody.IsCategoryO.tensorProduct`, `TauCeti.KacMoody.IsIntegrable.tensorProduct`,
  `TauCeti.KacMoody.IsIntegrableO.tensorProduct`: closure under tensor products.
* `TauCeti.KacMoody.formalCharacter_tensorProduct`: `ch (M ⊗ N) = ch M · ch N`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§9.1 and 9.7.
-/

public section

open LieAlgebra LieModule Module TauCeti.ConeExponent
open scoped Pointwise TensorProduct

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]
  {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (PresentedLieAlgebra R) N]
  [LieModule K (PresentedLieAlgebra R) N]

/-! ### Weight spaces of a tensor product -/

/-- **Weights add on pure tensors.** If `m` has weight `μ` and `n` has weight `ν`, then `m ⊗ₜ n`
has weight `μ + ν`. -/
theorem tmul_mem_weightSpace_add {μ ν : Dual K H} {m : M} {n : N}
    (hm : m ∈ weightSpace R M μ) (hn : n ∈ weightSpace R N ν) :
    m ⊗ₜ[K] n ∈ weightSpace R (M ⊗[K] N) (μ + ν) := by
  rw [mem_weightSpace_iff] at hm hn ⊢
  intro x
  rw [TensorProduct.LieModule.lie_tmul_right, hm x, hn x, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', LinearMap.add_apply, add_smul]

/-- The image of `M_μ ⊗ N_ν` in `M ⊗ N` lies in the weight space of `μ + ν`. -/
theorem map₂_mk_weightSpace_le (μ ν : Dual K H) :
    Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ) (weightSpace R N ν) ≤
      weightSpace R (M ⊗[K] N) (μ + ν) :=
  Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_weightSpace_add hm hn

/-- The pure tensors of weight vectors of two weight modules span their tensor product. -/
theorem iSup_map₂_mk_weightSpace_eq_top (hM : ⨆ μ, weightSpace R M μ = ⊤)
    (hN : ⨆ ν, weightSpace R N ν = ⊤) :
    ⨆ (μ) (ν), Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
      (weightSpace R N ν) = ⊤ := by
  simp_rw [← Submodule.map₂_iSup_right]
  rw [← Submodule.map₂_iSup_left, hM, hN, TensorProduct.map₂_mk_top_top_eq_top]

/-- A tensor product of weight modules is a weight module. -/
theorem iSup_weightSpace_tensorProduct_eq_top (hM : ⨆ μ, weightSpace R M μ = ⊤)
    (hN : ⨆ ν, weightSpace R N ν = ⊤) :
    ⨆ χ, weightSpace R (M ⊗[K] N) χ = ⊤ :=
  top_unique <| (iSup_map₂_mk_weightSpace_eq_top hM hN).ge.trans <|
    iSup₂_le fun μ ν ↦ (map₂_mk_weightSpace_le μ ν).trans (le_iSup _ (μ + ν))

/-- **The weight spaces of a tensor product.** For weight modules `M` and `N`, the weight space
`(M ⊗ N)_χ` is the sum over `μ` of the images of `M_μ ⊗ N_{χ - μ}`. -/
theorem weightSpace_tensorProduct_eq_iSup (hM : ⨆ μ, weightSpace R M μ = ⊤)
    (hN : ⨆ ν, weightSpace R N ν = ⊤) (χ : Dual K H) :
    weightSpace R (M ⊗[K] N) χ = ⨆ μ, Submodule.map₂ (TensorProduct.mk K M N)
      (weightSpace R M μ) (weightSpace R N (χ - μ)) := by
  -- The right-hand sides lie in the weight spaces of `M ⊗ N`, which are independent, and together
  -- they span `M ⊗ N`, so they agree with the weight spaces term by term.
  let S : Dual K H → Submodule K (M ⊗[K] N) := fun ξ ↦ ⨆ μ, Submodule.map₂
    (TensorProduct.mk K M N) (weightSpace R M μ) (weightSpace R N (ξ - μ))
  have hle : S ≤ weightSpace R (M ⊗[K] N) := fun ξ ↦
    iSup_le fun μ ↦ (map₂_mk_weightSpace_le _ _).trans_eq (by rw [add_sub_cancel])
  have htop : iSup S = ⊤ :=
    top_unique <| (iSup_map₂_mk_weightSpace_eq_top hM hN).ge.trans <|
      iSup₂_le fun μ ν ↦ le_iSup_of_le (μ + ν) (le_iSup_of_le μ (by rw [add_sub_cancel_left]))
  exact (congrFun (((iSupIndep_weightSpace R _).le_iff_eq_of_iSup_eq_top htop).1 hle) χ).symm

/-- **Weight multiplicities of a tensor product.** For weight modules `M` and `N` with
finite-dimensional weight spaces, `dim (M ⊗ N)_χ = ∑_μ dim M_μ · dim N_{χ - μ}`. If infinitely
many terms are nonzero, then `(M ⊗ N)_χ` is infinite-dimensional and both sides are zero. -/
theorem finrank_weightSpace_tensorProduct (hM : ⨆ μ, weightSpace R M μ = ⊤)
    (hN : ⨆ ν, weightSpace R N ν = ⊤) [∀ μ, FiniteDimensional K (weightSpace R M μ)]
    [∀ ν, FiniteDimensional K (weightSpace R N ν)] (χ : Dual K H) :
    finrank K (weightSpace R (M ⊗[K] N) χ) =
      ∑ᶠ μ, finrank K (weightSpace R M μ) * finrank K (weightSpace R N (χ - μ)) := by
  classical
  have hind : iSupIndep fun μ ↦ Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
      (weightSpace R N (χ - μ)) :=
    (DirectSum.IsInternal.tensorProduct _ _
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace R M) hM)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace R N) hN)
      ).submodule_iSupIndep.comp (f := fun μ ↦ (μ, χ - μ)) fun _ _ h ↦ congrArg Prod.fst h
  have (μ : Dual K H) : Module.Finite K (Submodule.map₂ (TensorProduct.mk K M N)
      (weightSpace R M μ) (weightSpace R N (χ - μ))) :=
    Module.Finite.iff_fg.mpr (.map₂ _ (Module.Finite.iff_fg.mp inferInstance)
      (Module.Finite.iff_fg.mp inferInstance))
  rw [weightSpace_tensorProduct_eq_iSup hM hN, finrank_iSup_eq_finsum_finrank_of_iSupIndep hind]
  exact finsum_congr fun μ ↦ Submodule.finrank_map₂_tensorProductMk _ _

/-! ### Closure of category `O` under tensor products -/

/-- **The tensor product of two modules of `O` lies in `O`.** If the weights of `M` lie below the
weights in `S` and those of `N` below the weights in `T`, then the weights of `M ⊗ N` lie below
the sums `S + T`. -/
theorem IsCategoryO.tensorProduct [CharZero K] (hM : IsCategoryO R M) (hN : IsCategoryO R N) :
    IsCategoryO R (M ⊗[K] N) := by
  obtain ⟨S, hS, hSw⟩ := hM.exists_finite_forall_rootLE
  obtain ⟨T, hT, hTw⟩ := hN.exists_finite_forall_rootLE
  let V (χ μ : Dual K H) := Submodule.map₂ (TensorProduct.mk K M N) (weightSpace R M μ)
    (weightSpace R N (χ - μ))
  have hV {χ μ : Dual K H} (h : V χ μ ≠ ⊥) :
      ∃ lam ∈ S, ∃ lam' ∈ T, R.RootLE μ lam ∧ R.RootLE (χ - μ) lam' := by
    obtain ⟨lam, hlam, h₁⟩ := hSw μ fun h0 ↦ h (by simp [V, h0])
    obtain ⟨lam', hlam', h₂⟩ := hTw (χ - μ) fun h0 ↦ h (by simp [V, h0])
    exact ⟨lam, hlam, lam', hlam', h₁, h₂⟩
  have hW (χ : Dual K H) : weightSpace R (M ⊗[K] N) χ = ⨆ μ, V χ μ :=
    weightSpace_tensorProduct_eq_iSup hM.iSup_weightSpace_eq_top hN.iSup_weightSpace_eq_top χ
  refine ⟨iSup_weightSpace_tensorProduct_eq_top hM.iSup_weightSpace_eq_top
    hN.iSup_weightSpace_eq_top, fun χ ↦ ?_, S + T, hS.add hT, fun χ hχ ↦ ?_⟩
  · -- Only finitely many terms of the decomposition of `(M ⊗ N)_χ` are nonzero, and each is
    -- finite-dimensional.
    have hfin : {μ | V χ μ ≠ ⊥}.Finite := by
      refine (hS.biUnion fun lam _ ↦ hT.biUnion fun lam' _ ↦
        (R.linearIndependent_nat_root.finite_pairs_sub_mem_natSpan lam lam' χ).image
          Prod.fst).subset fun μ hμ ↦ ?_
      obtain ⟨lam, hlam, lam', hlam', h₁, h₂⟩ := hV hμ
      rw [CartanRealization.rootLE_iff, R.posRootCone_def] at h₁ h₂
      exact Set.mem_biUnion hlam (Set.mem_biUnion hlam'
        ⟨(μ, χ - μ), ⟨h₁, h₂, add_sub_cancel μ χ⟩, rfl⟩)
    have := hfin.to_subtype
    have (μ : Dual K H) : Module.Finite K (V χ μ) :=
      Module.Finite.iff_fg.mpr (.map₂ _ (Module.Finite.iff_fg.mp
        (hM.finiteDimensional_weightSpace μ)) (Module.Finite.iff_fg.mp
        (hN.finiteDimensional_weightSpace _)))
    rw [hW, ← iSup_ne_bot_subtype]
    infer_instance
  · obtain ⟨μ, hμ⟩ : ∃ μ, V χ μ ≠ ⊥ := by
      by_contra! h
      exact hχ (by rw [hW, iSup_eq_bot.mpr h])
    obtain ⟨lam, hlam, lam', hlam', h₁, h₂⟩ := hV hμ
    refine ⟨lam + lam', Set.add_mem_add hlam hlam', ?_⟩
    rw [CartanRealization.rootLE_iff] at h₁ h₂ ⊢
    simpa only [← add_sub_add_comm, add_sub_cancel] using add_mem h₁ h₂

/-- **Tensor products of integrable modules are integrable.** -/
theorem IsIntegrable.tensorProduct (hM : IsIntegrable R M) (hN : IsIntegrable R N) :
    IsIntegrable R (M ⊗[K] N) := by
  obtain ⟨hMw, hMe, hMf⟩ := isIntegrable_iff.1 hM
  obtain ⟨hNw, hNe, hNf⟩ := isIntegrable_iff.1 hN
  exact isIntegrable_iff.2 ⟨iSup_weightSpace_tensorProduct_eq_top hMw hNw,
    fun i ↦ exists_pow_toEnd_tensorProduct_eq_zero (hMe i) (hNe i),
    fun i ↦ exists_pow_toEnd_tensorProduct_eq_zero (hMf i) (hNf i)⟩

/-- **The integrable part of `O` is closed under tensor products.** -/
theorem IsIntegrableO.tensorProduct [CharZero K] (hM : IsIntegrableO R M)
    (hN : IsIntegrableO R N) : IsIntegrableO R (M ⊗[K] N) :=
  ⟨hM.toIsCategoryO.tensorProduct hN.toIsCategoryO, hM.isIntegrable.tensorProduct hN.isIntegrable⟩

/-! ### Characters of tensor products -/

/-- **Characters are multiplicative**: `ch (M ⊗ N) = ch M · ch N` for modules `M` and `N` of
Kac's category `O`. -/
@[simp]
theorem formalCharacter_tensorProduct [CharZero K] [Finite I] (hM : IsCategoryO R M)
    (hN : IsCategoryO R N) :
    formalCharacter (hM.tensorProduct hN) = formalCharacter hM * formalCharacter hN := by
  have := hM.finiteDimensional_weightSpace
  have := hN.finiteDimensional_weightSpace
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = χ
  rw [coeff_formalCharacter, finrank_weightSpace_tensorProduct hM.iSup_weightSpace_eq_top
    hN.iSup_weightSpace_eq_top, HahnSeries.coeff_mul_eq_finsum]
  -- The cast to `ℤ` is injective, so it commutes with sums of possibly infinite support.
  rw [show ((∑ᶠ μ, finrank K (weightSpace R M μ) * finrank K (weightSpace R N (χ - μ)) : ℕ) : ℤ) =
      ∑ᶠ μ, ((finrank K (weightSpace R M μ) * finrank K (weightSpace R N (χ - μ)) : ℕ) : ℤ) from
    (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _,
    ← finsum_comp_equiv (ConeExponent.addEquiv R.isPointed_posRootCone).toEquiv]
  refine finsum_congr fun μ ↦ ?_
  simp [← toConeExponent_sub]

end TauCeti.KacMoody
