/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Contraction.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# The contraction of a tensor product

Let `M` and `N` be graded by an additive monoid `ι`, and let `f : κ →+ ι` be a homomorphism from an
additive group. If the degrees of `N` lie in the range of `f`, the contraction of `M ⊗ N` along `f`
is the tensor product of the contraction of `M` with `N`. If `ι` is commutative, the same holds for
`N ⊗ M`. For injective `f` both isomorphisms preserve degrees. Without the hypothesis on the degrees
of `N` they fail: the sum of two degrees outside the range of `f` can lie in it.

## Main definitions

* `TauCeti.InternalGrading.contractTensorEquiv`, `TauCeti.InternalGrading.tensorContractEquiv`: the
  contraction of `M ⊗ N` and of `N ⊗ M`.

## Main results

* `TauCeti.InternalGrading.range_rTensor_subtype_contractSubmodule`: the contraction of `M ⊗ N` as a
  submodule.
* `TauCeti.InternalGrading.contractTensorEquiv_tmul_mem_piece`,
  `TauCeti.InternalGrading.tensorContractEquiv_tmul_mem_piece`: the effect on degrees.

## References

* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6,
  Lemme 6.8: for modules over a quantum group at a root of unity, the contraction of the tensor
  product of `V` with the Frobenius pullback of `M` is the tensor product of the contraction of `V`
  with `M`, and the same with the factors exchanged. This file has the statement for the underlying
  graded modules, along a general homomorphism `f`.
-/

public section

open TensorProduct

namespace TauCeti.InternalGrading

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι]

section AddMonoid

variable [AddMonoid ι] [AddGroup κ] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
  (f : κ →+ ι)

/-- If the degrees of `N` lie in the range of `f`, the contraction of `M ⊗ N` along `f` is the image
of the tensor product of the contraction of `M` with `N`. -/
theorem range_rTensor_subtype_contractSubmodule (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    LinearMap.range ((G.contractSubmodule f).subtype.rTensor N) =
      (G.tensorProduct H).contractSubmodule f := by
  refine le_antisymm ?_ ((contractSubmodule_eq_iSup _ _).trans_le
    (iSup_le fun j => G.tensorProduct_piece_le_of_add_eq H ?_))
  · rintro _ ⟨z, rfl⟩
    induction z with
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
    | tmul x y =>
      have hx : (x : M) ∈ ⨆ j, G.piece (f j) := contractSubmodule_eq_iSup G f ▸ x.property
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      generalize (x : M) = x at hx ⊢
      induction y using DirectSum.Decomposition.inductionOn H.piece with
      | zero => rw [tmul_zero]; exact zero_mem _
      | add y z hy hz => rw [tmul_add]; exact add_mem hy hz
      | @homogeneous q y =>
        by_cases hq : q ∈ Set.range f
        · obtain ⟨q, rfl⟩ := hq
          induction hx using Submodule.iSup_induction' with
          | mem p x hx =>
            refine (G.tensorProduct H).piece_le_contractSubmodule f (p + q) ?_
            rw [map_add]
            exact tmul_mem_tensorProduct G H hx y.property
          | zero => rw [zero_tmul]; exact zero_mem _
          | add x x' _ _ hx hx' => rw [add_tmul]; exact add_mem hx hx'
        · have hy : (y : N) = 0 := by simpa [hH q hq] using y.property
          rw [hy, tmul_zero]
          exact zero_mem _
  · intro p q hpq x hx y hy
    by_cases hq : q ∈ Set.range f
    · obtain ⟨q, rfl⟩ := hq
      have hp : p = f (j + -q) := by
        rw [map_add, ← hpq, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      exact ⟨⟨x, G.piece_le_contractSubmodule f (j + -q) (hp ▸ hx)⟩ ⊗ₜ y, by simp⟩
    · rw [hH q hq, Submodule.mem_bot] at hy
      rw [hy, tmul_zero]
      exact zero_mem _

/-- **The contraction of a tensor product**: if the degrees of `N` lie in the range of `f`, the
contraction of `M ⊗ N` along `f` is the tensor product of the contraction of `M` with `N`. -/
noncomputable def contractTensorEquiv (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    G.contractSubmodule f ⊗[R] N ≃ₗ[R] (G.tensorProduct H).contractSubmodule f :=
  (LinearEquiv.ofLeftInverse (f := (G.contractSubmodule f).subtype.rTensor N)
    (g := (G.contractProj f).rTensor N) fun z => by
      have h : G.contractProj f ∘ₗ (G.contractSubmodule f).subtype = LinearMap.id :=
        LinearMap.ext (G.contractProj_coe f)
      rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_id, LinearMap.id_apply]).trans
    (LinearEquiv.ofEq _ _ (range_rTensor_subtype_contractSubmodule G H f hH))

@[simp]
theorem coe_contractTensorEquiv_tmul (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (x : G.contractSubmodule f) (y : N) :
    (contractTensorEquiv G H f hH (x ⊗ₜ y) : M ⊗[R] N) = (x : M) ⊗ₜ y :=
  (rfl)

/-- The inverse isomorphism is induced by the projection of `M` onto its contraction. -/
@[simp]
theorem contractTensorEquiv_symm_apply (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (z : (G.tensorProduct H).contractSubmodule f) :
    (contractTensorEquiv G H f hH).symm z = (G.contractProj f).rTensor N (z : M ⊗[R] N) :=
  (rfl)

/-- For injective `f`, the isomorphism from the tensor product of the contraction of `M` with `N` to
the contraction of `M ⊗ N` adds degrees. -/
theorem contractTensorEquiv_tmul_mem_piece [DecidableEq κ] (hf : Function.Injective f)
    (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) {j j' : κ} {x : G.contractSubmodule f} {y : N}
    (hx : x ∈ (G.contract hf).piece j) (hy : y ∈ H.piece (f j')) :
    contractTensorEquiv G H f hH (x ⊗ₜ y) ∈ ((G.tensorProduct H).contract hf).piece (j + j') := by
  rw [mem_contract_piece, coe_contractTensorEquiv_tmul, map_add]
  exact tmul_mem_tensorProduct G H ((G.mem_contract_piece hf).1 hx) hy

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid ι] [AddGroup κ] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
  (f : κ →+ ι)

/-- **The contraction of a tensor product**, with the factors exchanged: if the degrees of `N` lie
in the range of `f`, the contraction of `N ⊗ M` along `f` is the tensor product of `N` with the
contraction of `M`. -/
noncomputable def tensorContractEquiv (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    N ⊗[R] G.contractSubmodule f ≃ₗ[R] (H.tensorProduct G).contractSubmodule f :=
  (TensorProduct.comm R N _).trans <| (contractTensorEquiv G H f hH).trans <|
    (TensorProduct.comm R M N).ofSubmodules _ _ <| by
      rw [← contractSubmodule_map]
      simp only [contractSubmodule_eq_iSup, tensorProduct_piece_eq_map_comm G H]

@[simp]
theorem coe_tensorContractEquiv_tmul (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (y : N) (x : G.contractSubmodule f) :
    (tensorContractEquiv G H f hH (y ⊗ₜ x) : N ⊗[R] M) = y ⊗ₜ (x : M) := by
  simp [tensorContractEquiv]

/-- The inverse isomorphism is induced by the projection of `M` onto its contraction. -/
@[simp]
theorem tensorContractEquiv_symm_apply (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (z : (H.tensorProduct G).contractSubmodule f) :
    (tensorContractEquiv G H f hH).symm z = (G.contractProj f).lTensor N (z : N ⊗[R] M) := by
  rw [← LinearMap.comm_comp_rTensor_comp_comm_eq]
  simp [tensorContractEquiv]

/-- For injective `f`, the isomorphism from the tensor product of `N` with the contraction of `M` to
the contraction of `N ⊗ M` adds degrees. -/
theorem tensorContractEquiv_tmul_mem_piece [DecidableEq κ] (hf : Function.Injective f)
    (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) {j j' : κ} {x : G.contractSubmodule f} {y : N}
    (hx : x ∈ (G.contract hf).piece j) (hy : y ∈ H.piece (f j')) :
    tensorContractEquiv G H f hH (y ⊗ₜ x) ∈ ((H.tensorProduct G).contract hf).piece (j' + j) := by
  rw [mem_contract_piece, coe_tensorContractEquiv_tmul, map_add]
  exact tmul_mem_tensorProduct H G hy ((G.mem_contract_piece hf).1 hx)

end AddCommMonoid

end TauCeti.InternalGrading
