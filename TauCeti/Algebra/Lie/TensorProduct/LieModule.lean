/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct

/-!
# Tensor products of Lie modules

For Lie modules `M` and `N` over a Lie algebra `L`, the swap `m ⊗ n ↦ n ⊗ m` commutes with the
diagonal actions of `L`, so `TensorProduct.comm` is an isomorphism of Lie modules.

The tensor-hom adjunction `TensorProduct.LieModule.liftLie` identifies the homomorphisms of Lie
modules `M → Hom(N, P)` with the homomorphisms `M ⊗ N → P`. Its inverse is currying. Composed with
the swap, it also identifies the homomorphisms `N → Hom(M, P)` with the homomorphisms `M ⊗ N → P`.

## Main definitions

* `TensorProduct.LieModule.comm`: the isomorphism of Lie modules `M ⊗ N ≃ N ⊗ M`.

## Main results

* `TensorProduct.LieModule.liftLie_symm_apply`: the inverse of the tensor-hom adjunction sends a
  homomorphism `g` to `m ↦ (n ↦ g (m ⊗ n))`.
* `TensorProduct.LieModule.lieSpan_image2_tmul_eq_top`: if `s` generates `M` as a Lie module and
  `t` spans `N` linearly, then the pure tensors `m ⊗ n`, `m ∈ s`, `n ∈ t`, generate `M ⊗ N` as a
  Lie module.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §3, nos. 2 and 3.
-/

public section

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R L M N P : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- If the second module has trivial action, the diagonal Lie action on
a pure tensor acts on the first factor alone. -/
@[simp high] -- Simplify before lie_tmul_right expands the diagonal action into a sum.
theorem lie_tmul_of_isTrivial_right [_root_.LieModule.IsTrivial L N] (x : L) (m : M) (n : N) :
    ⁅x, m ⊗ₜ[R] n⁆ = ⁅x, m⁆ ⊗ₜ[R] n := by
  rw [lie_tmul_right, trivial_lie_zero L N, TensorProduct.tmul_zero, add_zero]

variable (R L M N) in
/-- **The swap of the tensor factors of two Lie modules** is an isomorphism of Lie modules
`M ⊗ N ≃ N ⊗ M`. The underlying linear equivalence is `TensorProduct.comm`. -/
def comm : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M :=
  { TensorProduct.comm R M N with
    map_lie' := fun {x t} ↦ by
      induction t with
      | tmul m n => simp [add_comm]
      | add s t hs ht => simp_all }

@[simp]
theorem toLinearEquiv_comm : (comm R L M N).toLinearEquiv = TensorProduct.comm R M N :=
  (rfl)

@[simp]
theorem comm_tmul (m : M) (n : N) : comm R L M N (m ⊗ₜ n) = n ⊗ₜ m :=
  (rfl)

@[simp]
theorem comm_symm : (comm R L M N).symm = comm R L N M :=
  (rfl)

@[simp]
theorem comm_comm (t : M ⊗[R] N) : comm R L N M (comm R L M N t) = t :=
  (comm R L M N).symm_apply_apply t

/-- The inverse of the tensor-hom adjunction is currying: a homomorphism `g : M ⊗ N → P` of Lie
modules corresponds to `m ↦ (n ↦ g (m ⊗ n))`. -/
@[simp]
theorem liftLie_symm_apply (g : M ⊗[R] N →ₗ⁅R,L⁆ P) (m : M) (n : N) :
    (liftLie R L M N P).symm g m n = g (m ⊗ₜ n) := by
  rw [← liftLie_apply, LinearEquiv.apply_symm_apply]

/-- **Generators of a tensor product of Lie modules.** If `s` generates `M` as a Lie module and
`t` spans `N` as an `R`-module, then the pure tensors `m ⊗ₜ n` with `m ∈ s` and `n ∈ t` generate
`M ⊗ N` as a Lie module. In particular the tensor product of a finitely generated Lie module with a
finitely generated `R`-module is a finitely generated Lie module.

Only `N` needs to be spanned linearly: the identity `⁅x, m⁆ ⊗ₜ n = ⁅x, m ⊗ₜ n⁆ - m ⊗ₜ ⁅x, n⁆`
moves the action of `L` from the first factor onto the tensor product. -/
theorem lieSpan_image2_tmul_eq_top {s : Set M} {t : Set N}
    (hs : LieSubmodule.lieSpan R L s = ⊤) (ht : Submodule.span R t = ⊤) :
    LieSubmodule.lieSpan R L (Set.image2 (· ⊗ₜ[R] ·) s t) = ⊤ := by
  set P := LieSubmodule.lieSpan R L (Set.image2 (· ⊗ₜ[R] ·) s t)
  -- The vectors `m` with `m ⊗ₜ n ∈ P` for every `n` form a Lie submodule of `M` containing `s`.
  let Q : LieSubmodule R L M :=
    { carrier := {m | ∀ n : N, m ⊗ₜ[R] n ∈ P}
      add_mem' := fun ha hb n ↦ by rw [TensorProduct.add_tmul]; exact add_mem (ha n) (hb n)
      zero_mem' := fun n ↦ by rw [TensorProduct.zero_tmul]; exact zero_mem P
      smul_mem' := fun c _ hm n ↦ by rw [← TensorProduct.smul_tmul']; exact P.smul_mem c (hm n)
      lie_mem := fun {x m} hm n ↦ by
        rw [← add_sub_cancel_right (⁅x, m⁆ ⊗ₜ[R] n) (m ⊗ₜ[R] ⁅x, n⁆), ← lie_tmul_right]
        exact sub_mem (P.lie_mem (hm n)) (hm _) }
  have hsQ : s ⊆ Q := fun m hm n ↦ by
    induction (ht ▸ Submodule.mem_top : n ∈ Submodule.span R t) using Submodule.span_induction with
    | mem n hn => exact LieSubmodule.subset_lieSpan (Set.mem_image2_of_mem hm hn)
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem P
    | add _ _ _ _ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂
    | smul c _ _ h => rw [TensorProduct.tmul_smul]; exact P.smul_mem c h
  have hQ : Q = ⊤ := eq_top_iff.2 (hs ▸ LieSubmodule.lieSpan_le.2 hsQ)
  rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top,
    Submodule.span_le]
  rintro _ ⟨m, n, rfl⟩
  exact (hQ ▸ LieSubmodule.mem_top m : m ∈ Q) n

end TensorProduct.LieModule
