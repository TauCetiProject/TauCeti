/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.OMinimal
public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Partition
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Stack
import TauCeti.ModelTheory.OMinimal.Semialgebraic

/-!
# Cylindrical algebraic decompositions as cell decompositions

Let `S` be an o-minimal structure on `ℝ` in which the graphs of addition and multiplication are
definable. Semialgebraic sets are definable in `S`, so the functions of a semialgebraic stack are
continuous definable functions, and every cylindrical algebraic decomposition of `ℝⁿ` is a cell
decomposition for `S`.

For the smallest such structure, that of the semialgebraic sets, the converse holds as well: a cell
decomposition of `ℝⁿ⁺¹` consists of the graphs and bands of definable stacks over the cells of a
decomposition of `ℝⁿ`, and these stacks are semialgebraic. So the two notions of decomposition
agree, although a cell decomposition only asks for each cell to be a graph or a band by itself.

## Main results

* `TauCeti.OMinimalStructure.isCellDecomposition_of_isCAD`: a cylindrical algebraic decomposition is
  a cell decomposition in every o-minimal expansion of the real field.
* `TauCeti.OMinimalStructure.isCellDecomposition_semialgebraic_iff`: for the semialgebraic sets,
  cell decompositions and cylindrical algebraic decompositions are the same.
* `TauCeti.IsSemialgebraicStack.exists_isDefinableStack`: the functions of a semialgebraic stack are
  continuous and definable.

## References

* L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
  Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 5.1.
-/

public section

open Set

namespace TauCeti

variable {n k : ℕ} {C : Set (Fin n → ℝ)}

/-- In an o-minimal structure on `ℝ` with definable addition and multiplication, a semialgebraic
stack is the restriction of a definable stack. -/
theorem IsSemialgebraicStack.exists_isDefinableStack {θ : Fin k → C → ℝ}
    (h : IsSemialgebraicStack C θ) (S : OMinimalStructure ℝ)
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) :
    ∃ θ' : Fin k → (Fin n → ℝ) → ℝ, S.IsDefinableStack C θ' ∧
      ∀ i, C.domRestrict (θ' i) = θ i := by
  have hθ (i : Fin k) : C.domRestrict (Function.extend Subtype.val (θ i) 0) = θ i :=
    funext fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨fun i => Function.extend Subtype.val (θ i) 0, ⟨fun i => ?_, fun i => ?_, fun x hx => ?_⟩,
    hθ⟩
  · rw [OMinimalStructure.definableFunOn_iff_tail,
      ← image_cylinder_sectionSet_domRestrict C (fun i => Function.extend Subtype.val (θ i) 0)]
    simp_rw [hθ]
    exact S.definable_of_isSemialgebraic hadd hmul (h.isSemialgebraic_sectionSet i)
  · rw [continuousOn_iff_continuous_domRestrict, hθ]
    exact h.continuous i
  · convert h.strictMono ⟨x, hx⟩ using 2 with i
    exact congrFun (hθ i) ⟨x, hx⟩

namespace OMinimalStructure

/-- **Cylindrical algebraic decompositions are cell decompositions.** In every o-minimal structure
on `ℝ` with definable addition and multiplication, a cylindrical algebraic decomposition of `ℝⁿ` is
a cell decomposition. -/
theorem isCellDecomposition_of_isCAD (S : OMinimalStructure ℝ)
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞) : S.IsCellDecomposition n 𝒞 := by
  induction h with
  | zero => exact .zero
  | succ k θ _ hθ ih =>
    choose! θ' hθ' hθθ' using fun C hC => (hθ C hC).exists_isDefinableStack S hadd hmul
    convert ih.biUnion_stackCells hθ' using 1
    exact iUnion₂_congr fun C hC => by simp_rw [hθθ' C hC]

/-- The cylindrical algebraic decompositions of `ℝⁿ` are exactly the cell decompositions for the
o-minimal structure of the semialgebraic sets. -/
theorem isCellDecomposition_semialgebraic_iff {𝒞 : Set (Set (Fin n → ℝ))} :
    (semialgebraic ℝ).IsCellDecomposition n 𝒞 ↔ IsCAD n 𝒞 := by
  refine ⟨fun h => ?_, isCellDecomposition_of_isCAD _ ?_ ?_⟩
  · induction n with
    | zero => rwa [isCAD_zero_iff, ← isCellDecomposition_zero_iff]
    | succ n ih =>
      refine isCAD_succ_iff_exists_isSemialgebraicStack.2 ⟨ih h.image_tail, fun C hC => ?_⟩
      obtain ⟨k, θ, hθ, hθ𝒞⟩ := h.exists_isDefinableStack hC
      have hcell {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C fun i => C.domRestrict (θ i)) :
          IsSemialgebraic E := definable_semialgebraic_iff.1 (h.definable (hθ𝒞.superset hE).1)
      exact ⟨k, _, ⟨fun i => (hθ.continuousOn i).domRestrict, fun x => hθ.strictMono x x.property,
        fun i => hcell (image_cylinder_sectionSet_mem_stackCells i),
        fun j => hcell (image_cylinder_sectorSet_mem_stackCells j)⟩, hθ𝒞⟩
  · simpa using isSemialgebraic_eval_eq (.X 2 : MvPolynomial (Fin 3) ℝ) (.X 0 + .X 1)
  · simpa using isSemialgebraic_eval_eq (.X 2 : MvPolynomial (Fin 3) ℝ) (.X 0 * .X 1)

end OMinimalStructure

end TauCeti
