/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Connected-component decomposition of finite-type Cartan matrices

A generalized Cartan matrix with a symmetric vanishing pattern decomposes into independent blocks
along the connected components of its diagram `TauCeti.diagramGraph A`, and more generally any
matrix vanishing between distinct fibres of a map `b : B → ι` decomposes along those fibres.
Consequently, a finite matrix is of finite type if and only if its vanishing pattern is symmetric
and the restriction of `A` to each connected component of `diagramGraph A` is of finite type.

## Main results

* `TauCeti.isFiniteType_of_forall_fiber`: if `A` vanishes between distinct fibres of `b` and every
  fibre restriction of `A` is of finite type, then `A` is of finite type.
* `TauCeti.isFiniteType_of_forall_connectedComponent`: if `A` has a symmetric vanishing pattern and
  every connected component restriction of `A` is of finite type, then `A` is of finite type.
* `TauCeti.isFiniteType_iff_forall_connectedComponent`: a finite matrix is of finite type if and
  only if its vanishing pattern is symmetric and every connected component restriction is of finite
  type.
-/

public section

open scoped Matrix

namespace TauCeti

section Components

variable {B : Type*}

private theorem apply_eq_zero_of_connectedComponentMk_ne {A : Matrix B B ℤ}
    (hzero : ∀ i j, A i j = 0 → A j i = 0) {i j : B}
    (hne : (diagramGraph A).connectedComponentMk i ≠ (diagramGraph A).connectedComponentMk j) :
    A i j = 0 := by
  by_contra hA
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hadj : (diagramGraph A).Adj i j :=
    diagramGraph_adj.mpr ⟨hij, hA, fun hji ↦ hA (hzero j i hji)⟩
  exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)

/-- **Block-diagonal assembly for finite type.** A matrix over a finite index type that vanishes
between distinct fibres of `b` is of finite type whenever its restriction to every fibre is of
finite type. -/
theorem isFiniteType_of_forall_fiber [Finite B] {ι : Type*} {A : Matrix B B ℤ} (b : B → ι)
    (hA : ∀ i j, b i ≠ b j → A i j = 0)
    (h : ∀ c, IsFiniteType (A.submatrix (Subtype.val : {i // b i = c} → B) Subtype.val)) :
    IsFiniteType A := by
  choose dC hdC_pos hdC_pd using fun c ↦ (h c).exists_symmetrizer
  have hdiag : ∀ i, A i i = 2 := fun i ↦ by
    simpa using (h (b i)).isGeneralizedCartan.diag ⟨i, rfl⟩
  have hle : ∀ i j, i ≠ j → A i j ≤ 0 := fun i j hij ↦ by
    by_cases hbij : b i = b j
    · simpa using (h (b j)).isGeneralizedCartan.offDiag_nonpos (i := ⟨i, hbij⟩) (j := ⟨j, rfl⟩)
        (ne_of_apply_ne Subtype.val hij)
    · exact (hA i j hbij).le
  refine isFiniteType_of hdiag hle (d := fun i ↦ dC (b i) ⟨i, rfl⟩) (fun i ↦ hdC_pos _ _)
    ((Matrix.posDef_iff_forall_fiber b (fun i j hij ↦ by simp [hA i j hij])).2 fun c ↦ ?_)
  convert hdC_pd c using 1
  ext ⟨i, hi⟩ ⟨j, hj⟩
  subst hi
  simp

/-- **Connected-component assembly for finite type.** A matrix over a finite index type with a
symmetric vanishing pattern is of finite type whenever its restriction to every connected component
of `diagramGraph A` is of finite type. -/
theorem isFiniteType_of_forall_connectedComponent [Finite B] {A : Matrix B B ℤ}
    (hzero : ∀ i j, A i j = 0 → A j i = 0)
    (hcomp : ∀ C : (diagramGraph A).ConnectedComponent,
      IsFiniteType (A.submatrix (Subtype.val : C.supp → B) Subtype.val)) :
    IsFiniteType A :=
  isFiniteType_of_forall_fiber (diagramGraph A).connectedComponentMk
    (fun _ _ ↦ apply_eq_zero_of_connectedComponentMk_ne hzero) hcomp

/-- **Characterization of finite type via connected components.** Over a finite index type, a
matrix is of finite type if and only if its vanishing pattern is symmetric and its restriction to
each connected component of `diagramGraph A` is of finite type. -/
theorem isFiniteType_iff_forall_connectedComponent [Finite B] {A : Matrix B B ℤ} :
    IsFiniteType A ↔
      (∀ i j, A i j = 0 → A j i = 0) ∧
        ∀ C : (diagramGraph A).ConnectedComponent,
          IsFiniteType (A.submatrix (Subtype.val : C.supp → B) Subtype.val) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ (h.isGeneralizedCartan.zero_comm _ _).mp,
      fun _ ↦ h.submatrix Subtype.val_injective⟩,
    fun ⟨hzero, hcomp⟩ ↦ isFiniteType_of_forall_connectedComponent hzero hcomp⟩

end Components

end TauCeti
