/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Basic submodule lemmas

Membership in a submodule splits into membership of the parts scaled by `r` and `1 - r`, without
requiring `r` to be idempotent. If membership in `V` of a nonzero element of `W ≠ ⊥` does not depend
on the element, it decides whether `W ≤ V` (`Submodule.le_iff_of_forall_mem_iff`). Over a finite
semiring, a finite module has finitely many submodules (`Submodule.finite_of_finite`), so finitely
many submodules lie below a given finite one (`Submodule.finite_subtype_of_le`), and conversely a
module with finitely many submodules is finite (`TauCeti.finite_of_finite_submodule`). Over an
infinite division ring, a vector space with finitely many subspaces is spanned by one vector
(`TauCeti.exists_span_singleton_eq_top_of_finite_submodule`).
-/

public section

namespace Submodule

/-- A vector belongs to a submodule exactly when both complementary scalar parts do. -/
theorem mem_iff_smul_mem_and_one_sub_smul_mem {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] (L : Submodule R M) (r : R) {y : M} :
    y ∈ L ↔ r • y ∈ L ∧ (1 - r) • y ∈ L := by
  refine ⟨fun hy ↦ ⟨L.smul_mem r hy, L.smul_mem (1 - r) hy⟩, fun h ↦ ?_⟩
  simpa only [smul_add_one_sub_smul] using L.add_mem h.1 h.2

/-- If all nonzero elements of a nonzero submodule `W` lie in a submodule `V` under the same
condition `q`, then `W ≤ V` if and only if `q` holds. -/
theorem le_iff_of_forall_mem_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {W V : Submodule R M} {q : Prop} (hW : W ≠ ⊥) (h : ∀ z ∈ W, z ≠ 0 → (z ∈ V ↔ q)) :
    W ≤ V ↔ q := by
  obtain ⟨z, hz, hz0⟩ := W.ne_bot_iff.1 hW
  refine ⟨fun hle ↦ (h z hz hz0).1 (hle hz), fun hq y hy ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · exact zero_mem _
  · exact (h y hy hy0).2 hq

/-- A finite module over a finite semiring has finitely many submodules. -/
instance finite_of_finite {R M : Type*} [Semiring R] [Finite R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] : Finite (Submodule R M) :=
  have : Finite M := Module.finite_of_finite R
  inferInstance

/-- If `Y` has finitely many submodules, for instance if `Y` is a finite module over a finite
semiring, then finitely many submodules have a given property that forces them to lie in `Y`. -/
theorem finite_subtype_of_le {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (Y : Submodule R M) [Finite (Submodule R Y)] {P : Submodule R M → Prop}
    (hP : ∀ W, P W → W ≤ Y) : Finite {W // P W} := by
  have : Finite (Set.Iic Y) := .of_equiv _ Y.mapIic.toEquiv
  exact .of_injective _ (Subtype.impEmbedding P (· ∈ Set.Iic Y) hP).injective

end Submodule

namespace TauCeti

/-- A module with finitely many submodules over a finite semiring is finite. -/
theorem finite_of_finite_submodule {K V : Type*} [Semiring K] [Finite K]
    [AddCommMonoid V] [Module K V] [Finite (Submodule K V)] : Finite V := by
  have : IsNoetherian K V := isNoetherian_mk Finite.to_wellFoundedGT
  exact Module.finite_of_finite K

/-- A vector space with finitely many subspaces over an infinite division ring is spanned by one
vector, since it is not a finite union of proper subspaces. -/
theorem exists_span_singleton_eq_top_of_finite_submodule (K V : Type*) [DivisionRing K]
    [Infinite K] [AddCommGroup V] [Module K V] [Finite (Submodule K V)] :
    ∃ v : V, Submodule.span K {v} = ⊤ := by
  obtain ⟨⟨_, v, rfl⟩, hv⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun U : Set.range fun v : V ↦ Submodule.span K {v} ↦ U.val)
    (Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2
      ⟨⟨_, v, rfl⟩, Submodule.mem_span_singleton_self v⟩)
  exact ⟨v, hv⟩

end TauCeti
