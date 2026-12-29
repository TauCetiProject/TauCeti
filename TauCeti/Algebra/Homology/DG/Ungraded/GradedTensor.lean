/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Ungraded
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.BalancedProduct

/-!
# The tensor differential of modules graded by `G`-sets

Let `A` be an algebra with an ungraded differential, `M` a differential right module graded by a
`G`-set `S` and `N` a differential left module graded by a `G`-set `T`. The balanced tensor product
`M ⊗_A N` is graded by the balanced product `S ×_G T`
(`TauCeti.BalancedTensorProduct.gradedPart`) and carries the differential `dM ⊗ 1 + 1 ⊗ dN`
(`TauCeti.BalancedTensorProduct.ungradedDifferential`). This file shows that the tensor differential
has degree `l` when `dM` and `dN` do, for a central element `l` of `G`.

## Main results

* `TauCeti.BalancedTensorProduct.ungradedDifferential_mem_gradedPart`: if the differentials of `M`
  and of `N` have central degree `l`, so has the differential of `M ⊗_A N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (tensor products of modules graded by `G`-sets).
-/

public section

open MulOpposite

namespace TauCeti.BalancedTensorProduct

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N] {G : Type*} [Group G] {S T : Type*}
  [MulAction G S] [MulAction G T] {d : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
  {Mg : S → Submodule R M} {Ng : T → Submodule R N}

/-- **The tensor differential of graded modules.** If the differentials of a right module `M` and of
a left module `N` have central degree `l`, that is `dM (Mg s) ⊆ Mg (l⁻¹ • s)` and
`dN (Ng t) ⊆ Ng (l • t)`, so has the differential `dM ⊗ 1 + 1 ⊗ dN` of `M ⊗_A N`. -/
theorem ungradedDifferential_mem_gradedPart
    (hM : ∀ (a : A) (m : M), dM (op a • m) = op a • dM m + op (d a) • m)
    (hN : ∀ (a : A) (n : N), dN (a • n) = d a • n + a • dN n) {l : Subgroup.center G}
    (hdM : ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg ((l : G)⁻¹ • s))
    (hdN : ∀ {t : T} {n : N}, n ∈ Ng t → dN n ∈ Ng ((l : G) • t)) {u : BalancedProduct G S T}
    {z : BalancedTensorProduct R A M N} (hz : z ∈ gradedPart A Mg Ng u) :
    ungradedDifferential hM hN z ∈ gradedPart A Mg Ng (l • u) := by
  refine (gradedPart_le_iff (W := (gradedPart A Mg Ng (l • u)).comap
    (ungradedDifferential hM hN))).2 (fun s t m n hu hm hn ↦ ?_) hz
  rw [Submodule.mem_comap, ungradedDifferential_tmul, ← hu, BalancedProduct.center_smul_mk]
  refine add_mem ?_ (tmul_mem_gradedPart hm (hdN hn))
  rw [BalancedProduct.mk_smul_right]
  exact tmul_mem_gradedPart (hdM hm) hn

end TauCeti.BalancedTensorProduct
