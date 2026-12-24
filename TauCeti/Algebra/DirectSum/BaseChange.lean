/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.IsCompl

/-!
# Homogeneous components after extension of scalars

Mathlib's `DirectSum.Decomposition.baseChange` extends an internal decomposition
without flatness assumptions. Homogeneous projection of a pure tensor is the
tensor of its homogeneous projection. This formula computes homogeneous components
after scalar extension from the original components.

Scalar extension preserves complementary pairs of submodules (`IsCompl.baseChange`).

Conversely, along a faithfully flat extension a family of submodules is an internal direct sum
decomposition as soon as its scalar extensions are (`DirectSum.IsInternal.of_baseChange`). Without
flatness, an independent family containing the scalar extensions of a family with supremum `⊤`
consists of these scalar extensions (`iSupIndep.baseChange_eq_of_le`).

A tensor in `M ⊗ N` is a sum of pure tensors whose right factors are homogeneous for a given family
of submodules spanning `N` (`TensorProduct.inductionOn_iSup`).

Adapted from `Mei/Algebra/DirectSum/BaseChange.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `68536122a97fed8e87bc6870b9427151971b9ab2` (Apache 2.0).
-/

public section

open TensorProduct

namespace DirectSum

variable {R S M ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- Homogeneous projection commutes with tensoring a vector by a scalar. -/
@[simp]
theorem coe_decompose_baseChange_tmul (s : S) (x : M) (i : ι) :
    (decompose (fun i => (ℳ i).baseChange S) (s ⊗ₜ[R] x) i : S ⊗[R] M) =
      s ⊗ₜ[R] (decompose ℳ x i : M) :=
  (map_decompose_shift ℳ (fun i => (ℳ i).baseChange S)
    (TensorProduct.mk R S M s).toAddMonoidHom id Function.injective_id
    (fun _ _ h => Submodule.tmul_mem_baseChange_of_mem s h) i x).symm

end DirectSum

/-- **Induction on homogeneous pure tensors.** If the submodules `p i` span `N`, then a property of
elements of `M ⊗ N` holds for all of them as soon as it holds for `0` and for the pure tensors
`m ⊗ n` with `n` in one of the `p i`, and is stable under addition. -/
@[elab_as_elim]
theorem TensorProduct.inductionOn_iSup {R M N : Type*} {ι : Sort*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {p : ι → Submodule R N}
    (hp : ⨆ i, p i = ⊤) {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N) (zero : motive 0)
    (tmul : ∀ (i : ι) (m : M), ∀ n ∈ p i, motive (m ⊗ₜ n))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive z := by
  induction z with
  | add y z hy hz => exact add y z hy hz
  | tmul m n =>
    have hn : n ∈ ⨆ i, p i := hp ▸ Submodule.mem_top
    induction hn using Submodule.iSup_induction' with
    | mem i n hn => exact tmul i m n hn
    | zero => simpa using zero
    | add n n' _ _ h h' => simpa only [tmul_add] using add _ _ h h'

section Ring

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

/-- If the scalar extensions of a family `A` of submodules with supremum `⊤` lie in an independent
family `W`, then `W` is the family of scalar extensions of `A`. No flatness is needed. -/
theorem iSupIndep.baseChange_eq_of_le {A : ι → Submodule R M} {W : ι → Submodule S (S ⊗[R] M)}
    (hW : iSupIndep W) (hA : ⨆ i, A i = ⊤) (hle : ∀ i, (A i).baseChange S ≤ W i) (i : ι) :
    (A i).baseChange S = W i := by
  have htop : ⨆ i, (A i).baseChange S = ⊤ := by
    rw [← Submodule.baseChange_iSup, hA, Submodule.baseChange_top]
  exact congrFun ((hW.le_iff_eq_of_iSup_eq_top htop).mp hle) i

variable (S) in
/-- The scalar extensions of complementary submodules are complementary. No flatness is needed. -/
theorem IsCompl.baseChange {P Q : Submodule R M} (h : IsCompl P Q) :
    IsCompl (P.baseChange S) (Q.baseChange S) :=
  (DirectSum.IsInternal.baseChange (S := S) _ h.isInternal_pair).isCompl_fin_two

variable [Module.FaithfullyFlat R S]

/-- Along a faithfully flat extension, for instance a field extension, a family of submodules is
an internal direct sum decomposition as soon as its scalar extensions are. This is the converse
of `DirectSum.IsInternal.baseChange`. -/
theorem DirectSum.IsInternal.of_baseChange [DecidableEq ι] {U : ι → Submodule R M}
    (hU : DirectSum.IsInternal fun i ↦ (U i).baseChange S) : DirectSum.IsInternal U := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hU ⊢
  refine ⟨fun i ↦ ?_, Submodule.baseChange_injective (A := S) ?_⟩
  · rw [disjoint_iff, ← le_bot_iff, ← Submodule.baseChange_le_iff (A := S),
      Submodule.baseChange_bot]
    refine (le_inf (Submodule.baseChange_mono S inf_le_left)
      ((Submodule.baseChange_mono S inf_le_right).trans ?_)).trans (disjoint_iff.mp (hU.1 i)).le
    simp only [Submodule.baseChange_iSup, le_rfl]
  · rw [Submodule.baseChange_iSup, hU.2, Submodule.baseChange_top]

end Ring
