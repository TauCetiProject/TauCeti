/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SymmetricSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Essential self-adjointness and deficiency subspaces

A densely defined symmetric partial linear map `S` on a Hilbert space is *essentially
self-adjoint* when its closure is self-adjoint. This file proves von Neumann's criterion in that
form: `S` is essentially self-adjoint exactly when its deficiency subspaces
`N_z(S) = ker (S† - z)` (`LinearPMap.deficiencySubspace`) vanish at one point `z` of the open upper
half-plane and one point `w` of the open lower half-plane. Over `ℂ`, with `z = i` and `w = -i`,
these are the classical deficiency spaces `N₊` and `N₋`, and the criterion says that the
deficiency indices of `S` are `(0, 0)`.

The closed case is von Neumann's criterion in `LinearPMap.IsFormalAdjoint`,
`isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot`. Taking closures
preserves formal adjointness (`LinearPMap.IsFormalAdjoint.closure`), so the closure of a symmetric
operator is symmetric, and does not change deficiency subspaces
(`LinearPMap.deficiencySubspace_closure`), so the closed criterion applies to the closure. Both
facts hold because the graph of the closure lies in the closure of the graph, and the identities
involved are closed conditions on graph points.

An essentially self-adjoint operator has exactly one self-adjoint extension, its closure
(`LinearPMap.eq_closure_of_le_of_isSelfAdjoint`). The existence of some self-adjoint extension
does not suffice: different extensions can differ.

## Main results

* `LinearPMap.IsFormalAdjoint.isClosable`: an operator with a densely defined formal adjoint, in
  particular a densely defined symmetric operator, is closable.
* `LinearPMap.IsFormalAdjoint.mono`: restrictions of formally adjoint operators are formally
  adjoint.
* `LinearPMap.IsFormalAdjoint.closure`: closures of formally adjoint operators are formally
  adjoint; in particular the closure of a symmetric operator is symmetric.
* `LinearPMap.deficiencySubspace_closure`: closing an operator does not change its deficiency
  subspaces.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_iff`: a densely defined symmetric operator is
  essentially self-adjoint exactly when its deficiency subspaces at one point of each open
  half-plane vanish.
* `LinearPMap.eq_closure_of_le_of_isSelfAdjoint`: an essentially self-adjoint operator has its
  closure as its only self-adjoint extension.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VIII.2, corollary to Theorem VIII.3.
-/

public section

open scoped ComplexConjugate

namespace LinearPMap

section InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Restricting preserves formal adjointness.** If `T` is a formal adjoint of `R`, then every
restriction of `T` is a formal adjoint of every restriction of `R`. In particular a restriction of a
symmetric operator is symmetric. -/
theorem IsFormalAdjoint.mono {T T' : E →ₗ.[𝕜] F} {R R' : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint R)
    (hT : T' ≤ T) (hR : R' ≤ R) : T'.IsFormalAdjoint R' := fun x y => by
  rw [apply_comp_inclusion hT x, apply_comp_inclusion hR y]
  exact h (Submodule.inclusion hT.1 x) (Submodule.inclusion hR.1 y)

/-- **Closing preserves formal adjointness.** If `T` is a formal adjoint of `R`, then the closure
of `T` is a formal adjoint of the closure of `R`. In particular the closure of a symmetric operator
is symmetric. -/
theorem IsFormalAdjoint.closure {T : E →ₗ.[𝕜] F} {R : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint R) :
    T.closure.IsFormalAdjoint R.closure := by
  -- `⟪b, c⟫ = ⟪a, d⟫` is a closed condition on pairs `((a, b), (c, d))` of graph points.
  let Φ : (E × F) × (F × E) → 𝕜 := fun p => inner 𝕜 p.1.2 p.2.1 - inner 𝕜 p.1.1 p.2.2
  have hΦ : Continuous Φ := by fun_prop
  have h0 : Set.EqOn Φ 0 ((T.graph : Set (E × F)) ×ˢ (R.graph : Set (F × E))) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hp, hq⟩
    obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.mp hp
    obtain ⟨y, rfl, rfl⟩ := R.mem_graph_iff.mp hq
    exact sub_eq_zero.mpr (h x y)
  intro x y
  have hmem : (((x : E), T.closure x), ((y : F), R.closure y)) ∈
      _root_.closure ((T.graph : Set (E × F)) ×ˢ (R.graph : Set (F × E))) := by
    rw [closure_prod_eq]
    exact ⟨T.graph_closure_subset_closure_graph (T.closure.mem_graph x),
      R.graph_closure_subset_closure_graph (R.closure.mem_graph y)⟩
  exact sub_eq_zero.mp (h0.closure hΦ continuous_const hmem)

/-- **Closing does not change the deficiency subspaces**: `N_z(closure S) = N_z(S)`. The range of
`conj z - closure S` lies between the range of `conj z - S` and its closure, so both ranges have
the same orthogonal complement. -/
@[simp]
theorem deficiencySubspace_closure (S : E →ₗ.[𝕜] E) (z : 𝕜) :
    S.closure.deficiencySubspace z = S.deficiencySubspace z := by
  refine le_antisymm (fun y hy => ?_) (fun y hy => ?_) <;>
    rw [mem_deficiencySubspace_iff] at hy ⊢ <;> intro x
  · rw [apply_comp_inclusion S.le_closure x]
    exact hy (Submodule.inclusion S.le_closure.1 x)
  · -- `⟪y, conj z • a - b⟫ = 0` is a closed condition on graph points `(a, b)`.
    let Φ : E × E → 𝕜 := fun p => inner 𝕜 y (conj z • p.1 - p.2)
    have hΦ : Continuous Φ := by fun_prop
    have h0 : Set.EqOn Φ 0 (S.graph : Set (E × E)) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨x, rfl, rfl⟩ := S.mem_graph_iff.mp hp
      exact hy x
    exact h0.closure hΦ continuous_const
      (S.graph_closure_subset_closure_graph (S.closure.mem_graph x))

/-- **An operator with a densely defined formal adjoint is closable.** If `(0, e)` lies in the
closure of the graph of `R`, then `⟪x, e⟫ = ⟪T x, 0⟫ = 0` for every `x` in the dense domain of `T`,
so `e = 0`. In particular a densely defined symmetric operator is closable. No completeness is
needed. -/
theorem IsFormalAdjoint.isClosable {T : E →ₗ.[𝕜] F} {R : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint R)
    (hd : Dense (T.domain : Set E)) : R.IsClosable := by
  have hg : ∀ p ∈ R.graph.topologicalClosure, p.1 = 0 → p.2 = 0 := by
    rintro ⟨a, e⟩ hp (ha : a = 0)
    subst ha
    refine hd.eq_zero_of_inner_right 𝕜 fun x hx => ?_
    -- `⟪x, d⟫ = ⟪T x, c⟫` is a closed condition on graph points `(c, d)`.
    let Φ : F × E → 𝕜 := fun q => inner 𝕜 x q.2 - inner 𝕜 (T ⟨x, hx⟩) q.1
    have hΦ : Continuous Φ := by fun_prop
    have h0 : Set.EqOn Φ 0 (R.graph : Set (F × E)) := by
      rintro ⟨c, d⟩ hq
      obtain ⟨y, rfl, rfl⟩ := R.mem_graph_iff.mp hq
      exact sub_eq_zero.mpr (h ⟨x, hx⟩ y).symm
    have := h0.closure hΦ continuous_const
      (by rwa [← Submodule.topologicalClosure_coe] : ((0 : F), e) ∈ _)
    simpa [Φ] using this
  exact ⟨_, (R.graph.topologicalClosure.toLinearPMap_graph_eq hg).symm⟩

end InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {S : E →ₗ.[𝕜] E}

/-- **Von Neumann's criterion for essential self-adjointness.** A densely defined symmetric
operator `S` on a Hilbert space has self-adjoint closure exactly when its deficiency subspaces
`N_z(S)` and `N_w(S)` vanish, for any `z` in the open upper half-plane and `w` in the open lower
half-plane. Over `ℂ`, for `z = i` and `w = -i`, this says that the deficiency indices of `S` are
`(0, 0)`. -/
theorem IsFormalAdjoint.isSelfAdjoint_closure_iff (hS : S.IsFormalAdjoint S)
    (hd : Dense (S.domain : Set E)) {z w : 𝕜} (hz : 0 < RCLike.im z) (hw : RCLike.im w < 0) :
    IsSelfAdjoint S.closure ↔ S.deficiencySubspace z = ⊥ ∧ S.deficiencySubspace w = ⊥ := by
  rw [hS.closure.isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot
    (hS.isClosable hd).closure_isClosed hz hw, deficiencySubspace_closure,
    deficiencySubspace_closure]

/-- **An essentially self-adjoint operator has a unique self-adjoint extension.** If the closure
of `S` is self-adjoint, then every self-adjoint extension of `S` is that closure: a self-adjoint
extension is closed, so it contains the closure, and a self-adjoint operator has no proper
self-adjoint extension. -/
theorem eq_closure_of_le_of_isSelfAdjoint {B : E →ₗ.[𝕜] E} (hS : IsSelfAdjoint S.closure)
    (hSB : S ≤ B) (hB : IsSelfAdjoint B) : B = S.closure := by
  refine (eq_of_le_of_isSelfAdjoint hS hB ?_).symm
  rw [← hB.isClosed.closure_eq]
  exact hB.isClosed.isClosable.closure_mono hSB

end LinearPMap
