/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Indecomposable generalized Cartan matrices and connected diagrams

`Matrix.IsIndecomposable` is a condition on the zero pattern of a matrix, and the diagram
`TauCeti.diagramGraph` joins two distinct indices when both entries of the transposed pair are
nonzero. For a generalized Cartan matrix one of these entries is zero exactly when the other is, so
on a nonempty finite index type the matrix is indecomposable exactly when its diagram is connected.

For a positive definite integer matrix with even diagonal, read as the Gram matrix of an even
lattice, connectedness can also be read off a single short vector. Two vectors supported on
different unions of connected components of the diagram are orthogonal, and every nonzero vector
has norm at least two, so a vector with no zero coordinate whose norm is less than four cannot be
split across two components. In particular a root of a simply laced root lattice, a vector of norm
two, with no zero coordinate in simple-root coordinates forces the diagram to be connected.

## Main results

* `Matrix.IsGeneralizedCartan.connected_diagramGraph_iff`: on a finite index type, the diagram of a
  generalized Cartan matrix is connected if and only if the index type is nonempty and the matrix is
  indecomposable.
* `Matrix.PosDef.preconnected_diagramGraph_of_dotProduct_mulVec_lt_four`: for a positive definite
  integer matrix with even diagonal, a vector with no zero coordinate and norm less than four makes
  the diagram preconnected.
-/

public section

open scoped Matrix

namespace TauCeti

variable {B : Type*} {M : Matrix B B ℤ}

/-- On a finite index type, the diagram of a generalized Cartan matrix is connected if and only if
the index type is nonempty and the matrix is indecomposable. -/
theorem _root_.Matrix.IsGeneralizedCartan.connected_diagramGraph_iff [Finite B]
    (hM : M.IsGeneralizedCartan) :
    (diagramGraph M).Connected ↔ Nonempty B ∧ M.IsIndecomposable := by
  rw [SimpleGraph.connected_iff, and_comm, Matrix.isIndecomposable_iff_reflTransGen]
  refine and_congr_right fun _ ↦ ⟨fun hpre i j ↦ ?_, fun hind i j ↦ ?_⟩
  · obtain ⟨w⟩ := hpre i j
    induction w with
    | nil => exact .refl
    | @cons u v z hadj _ ih =>
      exact Relation.ReflTransGen.head (diagramGraph_adj.mp hadj).2.1 ih
  · induction hind i j with
    | refl => exact .refl _
    | @tail k l _ hkl ih =>
      rcases eq_or_ne k l with rfl | hne
      · exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          (diagramGraph_adj.mpr ⟨hne, hkl, (hM.zero_comm k l).not.mp hkl⟩))

/-- **A short vector with no zero coordinate connects the diagram.** Let `M` be a positive
definite integer matrix with even diagonal entries, the Gram matrix of an even lattice. If some
vector `a` with no zero coordinate has norm `a ⬝ᵥ M *ᵥ a < 4`, then the diagram of `M` is
preconnected. For the Cartan matrix of a simply laced diagram this applies to a root, a vector of
norm two, with no zero coordinate in simple-root coordinates. -/
theorem _root_.Matrix.PosDef.preconnected_diagramGraph_of_dotProduct_mulVec_lt_four [Fintype B]
    (hM : M.PosDef) (hev : ∀ i, Even (M i i)) {a : B → ℤ} (ha : ∀ i, a i ≠ 0)
    (h4 : a ⬝ᵥ M *ᵥ a < 4) : (diagramGraph M).Preconnected := by
  classical
  intro i j
  by_contra hij
  -- Split `a` into its part `y` on the component of `i` and the rest `z`, which contains `j`.
  set R : B → Prop := (diagramGraph M).Reachable i
  set y : B → ℤ := fun k ↦ if R k then a k else 0
  set z : B → ℤ := fun k ↦ if R k then 0 else a k
  have hsymm : M.IsSymm := hM.isHermitian.isSymm
  have hyz : y + z = a := funext fun k ↦ by by_cases hk : R k <;> simp [y, z, hk]
  -- No edge of the diagram leaves the component of `i`, so `y` and `z` are orthogonal.
  have hcross : y ⬝ᵥ M *ᵥ z = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : R k
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
      by_cases hl : R l
      · simp [z, hl]
      · by_contra hkl
        have hMkl : M k l ≠ 0 := left_ne_zero_of_mul hkl
        exact hl (hk.trans (SimpleGraph.Adj.reachable (diagramGraph_adj.mpr
          ⟨fun h ↦ hl (h ▸ hk), hMkl, by rwa [hsymm.apply k l]⟩)))
    · simp [y, hk]
  have hy : y ≠ 0 := fun h ↦ ha i (by simpa [y, R] using congrFun h i)
  have hz : z ≠ 0 := fun h ↦ ha j (by simpa [z, R, hij] using congrFun h j)
  have hny := hM.two_le_dotProduct_mulVec_self hev hy
  have hnz := hM.two_le_dotProduct_mulVec_self hev hz
  rw [← hyz, hsymm.add_dotProduct_mulVec_add, hcross] at h4
  omega

end TauCeti
