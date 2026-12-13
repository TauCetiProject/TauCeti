/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# The weight filtration of a tensor product

Let `h` be an element of a Lie algebra `L` over `K`, acting on two `L`-modules `M` and `N`, and on
their tensor product `M ⊗[K] N` by `h ⊗ 1 + 1 ⊗ h`. Eigenvalues add under this action, so the
image of `M_a ⊗ N_b` lies in `(M ⊗ N)_(a + b)`, and the image of `W_a(M) ⊗ W_b(N)` lies in
`W_(a + b)(M ⊗ N)` for the increasing weight filtration `TauCeti.weightFiltration`. Here the image
of `P ⊗ Q` for subspaces `P ≤ M` and `Q ≤ N` is written
`Submodule.map₂ (TensorProduct.mk K M N) P Q`, the span of the pure tensors `p ⊗ₜ q`.

When the integer eigenspaces of `h` span both factors, these inclusions are exhausting:

`(M ⊗ N)_j = ∑_a M_a ⊗ N_(j - a)`  and  `W_i(M ⊗ N) = ∑_a W_a(M) ⊗ W_(i - a)(N)`.

This holds in particular for the neutral element of a zero-inclusive `sl₂` triple acting on
finite-dimensional modules over a field of characteristic zero, the zero triple included. So the
weight filtration is compatible with tensor products, which, with exactness
(`LieModuleHom.map_weightFiltration_eq_range_inf`) and duality
(`TauCeti.IsSl2TripleOrZero.weightFiltration_dual_eq_dualAnnihilator`), is the monoidal behaviour
of the filtration used by Ciubotaru–Harris.

For example, for the standard module `V(1)` of `sl₂`, with weights `1` and `-1`, the weights of
`V(1) ⊗ V(1)` are `2, 0, 0, -2`, and the steps `W_(-2), …, W_2` have dimensions `1, 1, 3, 3, 4`.

## Main results

* `TauCeti.tmul_mem_eigenspace_add`: a tensor of eigenvectors at `μ` and `ν` is an eigenvector at
  `μ + ν`.
* `TauCeti.map₂_mk_weightFiltration_le`: `W_a(M) ⊗ W_b(N) ≤ W_(a + b)(M ⊗ N)`, for any element.
* `TauCeti.eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top` and
  `TauCeti.weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top`: the eigenspaces and the
  filtration steps of `M ⊗ N` when the integer eigenspaces span both factors.
* `TauCeti.IsSl2TripleOrZero.eigenspace_tensorProduct_eq_iSup_map₂` and
  `TauCeti.IsSl2TripleOrZero.weightFiltration_tensorProduct_eq_iSup_map₂`: the same for the neutral
  element of a zero-inclusive triple on finite-dimensional modules.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open LieModule Module TensorProduct

namespace TauCeti

section CommRing

variable {K L M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- **Eigenvalues add on tensor products.** If `m` is an eigenvector of `h` at `μ` and `n` one
at `ν`, then `m ⊗ₜ n` is an eigenvector of `h` at `μ + ν` on `M ⊗[K] N`. -/
theorem tmul_mem_eigenspace_add {μ ν : K} {m : M} {n : N}
    (hm : m ∈ (toEnd K L M h).eigenspace μ) (hn : n ∈ (toEnd K L N h).eigenspace ν) :
    m ⊗ₜ[K] n ∈ (toEnd K L (M ⊗[K] N) h).eigenspace (μ + ν) := by
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hm hn ⊢
  rw [LieModule.lie_tmul_right, hm, hn, tmul_smul, ← smul_tmul', add_smul]

/-- The image of `M_μ ⊗ N_ν` in `M ⊗[K] N` lies in the eigenspace at `μ + ν`. -/
theorem map₂_mk_eigenspace_le (μ ν : K) :
    Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace μ)
        ((toEnd K L N h).eigenspace ν) ≤
      (toEnd K L (M ⊗[K] N) h).eigenspace (μ + ν) :=
  Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_eigenspace_add hm hn

/-- **The filtration is submultiplicative.** The image of `W_a(M) ⊗ W_b(N)` in `M ⊗[K] N` lies in
`W_(a + b)(M ⊗ N)`. This holds for every element, without a triple or a dimension hypothesis. -/
theorem map₂_mk_weightFiltration_le (a b : ℤ) :
    Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N b) ≤
      weightFiltration K h (M ⊗[K] N) (a + b) := by
  rw [weightFiltration_def (M := M), weightFiltration_def (M := N)]
  simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, iSup_le_iff]
  intro d hd c hc
  refine (map₂_mk_eigenspace_le (c : K) (d : K)).trans ?_
  rw [← Int.cast_add]
  exact eigenspace_le_weightFiltration (by omega)

end CommRing

section Field

variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- **Eigenspaces of a tensor product.** If the eigenspaces of `h` at the integers span `M` and
`N`, then the eigenspace of `h` on `M ⊗[K] N` at an integer `j` is the sum over `a` of the images
of `M_a ⊗ N_(j - a)`. -/
theorem eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    (hM : ⨆ a : ℤ, (toEnd K L M h).eigenspace (a : K) = ⊤)
    (hN : ⨆ b : ℤ, (toEnd K L N h).eigenspace (b : K) = ⊤) (j : ℤ) :
    (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace (a : K))
        ((toEnd K L N h).eigenspace ((j - a : ℤ) : K)) := by
  -- The candidate sums lie in the eigenspaces, the eigenspaces are independent, and the
  -- candidate sums together span the tensor product.
  set S : ℤ → Submodule K (M ⊗[K] N) := fun j ↦ ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N)
    ((toEnd K L M h).eigenspace (a : K)) ((toEnd K L N h).eigenspace ((j - a : ℤ) : K))
  have hle : S ≤ fun j : ℤ ↦ (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) := fun j ↦
    iSup_le fun a ↦ (map₂_mk_eigenspace_le _ _).trans_eq (by rw [← Int.cast_add, add_sub_cancel])
  have htop : iSup S = ⊤ := by
    refine top_unique ?_
    rw [← map₂_mk_top_top_eq_top, ← hM, ← hN, Submodule.map₂_iSup_left]
    refine iSup_le fun a ↦ ?_
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun b ↦ le_iSup_of_le (a + b) (le_iSup_of_le a ?_)
    simp
  have hind : iSupIndep fun j : ℤ ↦ (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) :=
    (toEnd K L (M ⊗[K] N) h).eigenspaces_iSupIndep.comp Int.cast_injective
  exact (congrFun ((hind.le_iff_eq_of_iSup_eq_top htop).1 hle) j).symm

/-- **The filtration of a tensor product.** If the eigenspaces of `h` at the integers span `M` and
`N`, then `W_i(M ⊗ N)` is the sum over `a` of the images of `W_a(M) ⊗ W_(i - a)(N)`. -/
theorem weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    (hM : ⨆ a : ℤ, (toEnd K L M h).eigenspace (a : K) = ⊤)
    (hN : ⨆ b : ℤ, (toEnd K L N h).eigenspace (b : K) = ⊤) (i : ℤ) :
    weightFiltration K h (M ⊗[K] N) i =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N (i - a)) := by
  refine le_antisymm (weightFiltration_le_iff.2 fun j hj ↦ ?_)
    (iSup_le fun a ↦ (map₂_mk_weightFiltration_le a (i - a)).trans_eq (by rw [add_sub_cancel]))
  rw [eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top hM hN j]
  exact iSup_mono fun a ↦ Submodule.map₂_le_map₂ (eigenspace_le_weightFiltration le_rfl)
    (eigenspace_le_weightFiltration (by omega))

variable [FiniteDimensional K M] [FiniteDimensional K N] {e f : L}

/-- **Eigenspaces of a tensor product along a triple.** For the neutral element of a
zero-inclusive triple on finite-dimensional modules, the eigenspace on `M ⊗[K] N` at an integer
`j` is the sum over `a` of the images of `M_a ⊗ N_(j - a)`. -/
theorem IsSl2TripleOrZero.eigenspace_tensorProduct_eq_iSup_map₂ (t : IsSl2TripleOrZero h e f)
    (j : ℤ) :
    (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace (a : K))
        ((toEnd K L N h).eigenspace ((j - a : ℤ) : K)) :=
  eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top t.iSup_eigenspace_toEnd_intCast_eq_top
    t.iSup_eigenspace_toEnd_intCast_eq_top j

/-- **The filtration of a tensor product along a triple.** For the neutral element of a
zero-inclusive triple on finite-dimensional modules over a field of characteristic zero,
`W_i(M ⊗ N)` is the sum over `a` of the images of `W_a(M) ⊗ W_(i - a)(N)`. This includes the
zero triple and requires no algebraic closure of the field. -/
theorem IsSl2TripleOrZero.weightFiltration_tensorProduct_eq_iSup_map₂
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    weightFiltration K h (M ⊗[K] N) i =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N (i - a)) :=
  weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    t.iSup_eigenspace_toEnd_intCast_eq_top t.iSup_eigenspace_toEnd_intCast_eq_top i

end Field

end TauCeti
