/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import Mathlib.Algebra.Order.Star.Rat

/-!
# Connected-component decomposition of finite-type Cartan matrices

A generalized Cartan matrix with a symmetric vanishing pattern decomposes into independent blocks
along the connected components of its diagram `TauCeti.diagramGraph A`. Consequently, a finite
matrix is of finite type if and only if its vanishing pattern is symmetric and the restriction of
`A` to each connected component of `diagramGraph A` is of finite type.

## Main results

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

private theorem dotProduct_mulVec_eq_sum_connectedComponent [Fintype B]
    {G : SimpleGraph B} {M : Matrix B B ℚ}
    (hzero : ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j → M i j = 0)
    (x : B → ℚ)
    [∀ C : G.ConnectedComponent, Fintype C.supp] [Fintype G.ConnectedComponent] :
    star x ⬝ᵥ (M *ᵥ x) =
      ∑ C : G.ConnectedComponent,
        star (fun y : C.supp ↦ x y.val) ⬝ᵥ
          ((M.submatrix Subtype.val Subtype.val) *ᵥ (fun y : C.supp ↦ x y.val)) := by
  let e : (Σ C : G.ConnectedComponent, C.supp) ≃ B :=
    Equiv.sigmaFiberEquiv G.connectedComponentMk
  have hrow (C : G.ConnectedComponent) (y : C.supp) :
      (M *ᵥ x) y.val =
        ((M.submatrix Subtype.val Subtype.val) *ᵥ (fun z : C.supp ↦ x z.val)) y := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← e.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_eq_single C (fun C' _ hC' ↦ Finset.sum_eq_zero fun z _ ↦ ?_)
      (fun hmem ↦ (hmem (Finset.mem_univ C)).elim)
    have hyC : G.connectedComponentMk y.val = C := y.property
    have hzC : G.connectedComponentMk z.val = C' := z.property
    have hmk : G.connectedComponentMk y.val ≠ G.connectedComponentMk z.val := by
      rw [hyC, hzC]
      exact hC'.symm
    have hez : e ⟨C', z⟩ = z.val := rfl
    rw [hez, hzero y.val z.val hmk, zero_mul]
  simp only [dotProduct, star_trivial, Pi.star_apply]
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hey : e ⟨C, y⟩ = y.val := rfl
  rw [hey, hrow C y]

private theorem apply_eq_zero_of_connectedComponentMk_ne {A : Matrix B B ℤ}
    (hzero : ∀ i j, A i j = 0 → A j i = 0) {i j : B}
    (hne : (diagramGraph A).connectedComponentMk i ≠ (diagramGraph A).connectedComponentMk j) :
    A i j = 0 := by
  by_contra hA
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hadj : (diagramGraph A).Adj i j :=
    diagramGraph_adj.mpr ⟨hij, hA, fun hji ↦ hA (hzero j i hji)⟩
  exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)

/-- **Connected-component assembly for finite type.** A matrix over a finite index type with a
symmetric vanishing pattern is of finite type whenever its restriction to every connected component
of `diagramGraph A` is of finite type. -/
theorem isFiniteType_of_forall_connectedComponent [Finite B] {A : Matrix B B ℤ}
    (hzero : ∀ i j, A i j = 0 → A j i = 0)
    (hcomp : ∀ C : (diagramGraph A).ConnectedComponent,
      IsFiniteType (A.submatrix (Subtype.val : C.supp → B) Subtype.val)) :
    IsFiniteType A := by
  classical
  let : Fintype B := Fintype.ofFinite B
  choose dC hdC_pos hdC_pd using fun C ↦ (hcomp C).exists_symmetrizer
  let d : B → ℚ := fun i ↦ dC ((diagramGraph A).connectedComponentMk i) ⟨i, rfl⟩
  have hd_eq (C : (diagramGraph A).ConnectedComponent) (y : C.supp) : d y.val = dC C y := by
    rcases y with ⟨yv, rfl⟩; rfl
  have hdiag : ∀ i, A i i = 2 := fun i ↦
    (hcomp ((diagramGraph A).connectedComponentMk i)).apply_self ⟨i, rfl⟩
  have hle : ∀ i j, i ≠ j → A i j ≤ 0 := fun i j hij ↦ by
    by_cases hA : A i j = 0
    · exact hA.le
    · have hadj : (diagramGraph A).Adj i j :=
        diagramGraph_adj.mpr ⟨hij, hA, fun hji ↦ hA (hzero j i hji)⟩
      exact (hcomp _).apply_le_zero_of_ne (i := ⟨i, rfl⟩)
        (j := ⟨j, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩)
        (ne_of_apply_ne Subtype.val hij)
  let M : Matrix B B ℚ := Matrix.of fun i j ↦ d i * (A i j : ℚ)
  have hM_zero : ∀ i j, (diagramGraph A).connectedComponentMk i ≠
      (diagramGraph A).connectedComponentMk j → M i j = 0 := fun i j hne ↦ by
    simp [M, apply_eq_zero_of_connectedComponentMk_ne hzero hne]
  have hM_sub (C : (diagramGraph A).ConnectedComponent) :
      M.submatrix (Subtype.val : C.supp → B) Subtype.val =
        Matrix.of fun y z : C.supp ↦
          dC C y * ((A.submatrix Subtype.val Subtype.val y z : ℤ) : ℚ) := by
    ext y z; simp [M, hd_eq C y]
  have hM_symm : M.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    by_cases hij : (diagramGraph A).connectedComponentMk i =
        (diagramGraph A).connectedComponentMk j
    · simpa [M, hd_eq _ ⟨j, hij.symm⟩, hd_eq _ ⟨i, rfl⟩] using
        ((hdC_pd _).isHermitian.apply ⟨j, hij.symm⟩ ⟨i, rfl⟩).symm
    · rw [hM_zero j i (Ne.symm hij), hM_zero i j hij]
  refine isFiniteType_of hdiag hle (fun i ↦ hdC_pos _ _)
    (Matrix.PosDef.of_dotProduct_mulVec_pos hM_symm fun x hx ↦ ?_)
  rw [dotProduct_mulVec_eq_sum_connectedComponent hM_zero x]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  let C₀ := (diagramGraph A).connectedComponentMk i₀
  refine Finset.sum_pos'
    (fun C _ ↦ by rw [hM_sub C]; exact (hdC_pd C).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨C₀, Finset.mem_univ _, by
      rw [hM_sub C₀]
      exact (hdC_pd C₀).dotProduct_mulVec_pos (Function.ne_iff.mpr ⟨⟨i₀, rfl⟩, hi₀⟩)⟩

/-- **Characterization of finite type via connected components.** Over a finite index type, a
matrix is of finite type if and only if its vanishing pattern is symmetric and its restriction to
each connected component of `diagramGraph A` is of finite type. -/
theorem isFiniteType_iff_forall_connectedComponent [Finite B] {A : Matrix B B ℤ} :
    IsFiniteType A ↔
      (∀ i j, A i j = 0 → A j i = 0) ∧
        ∀ C : (diagramGraph A).ConnectedComponent,
          IsFiniteType (A.submatrix (Subtype.val : C.supp → B) Subtype.val) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h.apply_eq_zero_symm, fun _ ↦ h.submatrix Subtype.val_injective⟩,
    fun ⟨hzero, hcomp⟩ ↦ isFiniteType_of_forall_connectedComponent hzero hcomp⟩

end Components

end TauCeti
