/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Basic
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.OpenCover
import TauCeti.Topology.Homotopy.HomotopyPullback.OpenCover
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting
import TauCeti.Topology.UnitInterval.Basic

/-!
# The cube theorem for double mapping cylinders

A commutative diagram

```
A <--f-- C --g--> B
|        |        |
φA       φC       φB
v        v        v
A' <-f'- C' -g'-> B'
```

induces a morphism `TauCeti.GraphOfSpaces.segmentHom` of graphs of spaces, and so a map from the
double mapping cylinder `D` of the upper row to the double mapping cylinder `D'` of the lower row.
We prove **Mather's second cube theorem** in this form: if both squares of the diagram are
homotopy-cartesian, then so are the squares

```
A ----> D <---- B
|       |       |
φA      |       φB
v       v       v
A' ---> D' <--- B'
```

(`TauCeti.GraphOfSpaces.isHomotopyCartesian_totalMap_segmentHom_segmentInl` and
`TauCeti.GraphOfSpaces.isHomotopyCartesian_totalMap_segmentHom_segmentInr`).

The proof uses the height function `D → [0, 1]` (`TauCeti.GraphOfSpaces.segmentHeight`), which the
map `D → D'` preserves. The part of `D` below height `2/3` deforms to `A`, the part above `1/3` to
`B`, and the part between these heights to the slice `C` at height `1/2`
(`TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.OpenCover`). The same holds in `D'`. So the
hypotheses say that the restrictions of `D → D'` to the two open sets `{height < 2/3}` and
`{1/3 < height}` of `D'` and to their intersection form homotopy-cartesian squares, and the
criterion for open covers applies.

## References

* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263, Theorem 25.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
-/

public section

open Set Topology unitInterval

namespace TauCeti

namespace GraphOfSpaces

universe u v u' v'

/-! ### Maps of double mapping cylinders -/

section Map

variable {A B : Type u} {C : Type v} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] {A' B' : Type u'} {C' : Type v'} [TopologicalSpace A']
  [TopologicalSpace B'] [TopologicalSpace C']
  {f : C(C, A)} {g : C(C, B)} {f' : C(C', A')} {g' : C(C', B')}
  {φA : C(A, A')} {φB : C(B, B')} {φC : C(C, C')}

variable {hf : φA.comp f = f'.comp φC} {hg : φB.comp g = g'.comp φC}

private theorem isHomotopyCartesian_totalMap_segmentHom (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) :
    IsHomotopyCartesian (totalMap_segmentHom_comp_segmentInl hf hg) ∧
      IsHomotopyCartesian (totalMap_segmentHom_comp_segmentInr hf hg) := by
  have hpre (J : Set I) : (segmentHom hf hg).totalMap ⁻¹' (segmentHeight f' g' ⁻¹' J) =
      segmentHeight f g ⁻¹' J := by ext; simp
  have hU : IsOpen (segmentHeight f' g' ⁻¹' lowerHeights) :=
    isOpen_lowerHeights.preimage (by fun_prop)
  have hV : IsOpen (segmentHeight f' g' ⁻¹' upperHeights) :=
    isOpen_upperHeights.preimage (by fun_prop)
  have hUV := segmentHeight_preimage_lowerHeights_union_upperHeights f' g'
  have wA := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f) (g := g) (hpre _)
    (by simp)
  have wA' := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f') (g := g') rfl
    (by simp)
  have wB := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f) (g := g) (hpre _)
    (by norm_num)
  have wB' := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f') (g := g') rfl
    (by norm_num)
  have wC := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f) (g := g)
    (U := (segmentHom hf hg).totalMap ⁻¹'
      (segmentHeight f' g' ⁻¹' lowerHeights ∩ segmentHeight f' g' ⁻¹' upperHeights))
    (hpre (lowerHeights ∩ upperHeights))
    (by norm_num [segmentMid_apply])
  have wC' := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f') (g := g')
    (U := segmentHeight f' g' ⁻¹' lowerHeights ∩ segmentHeight f' g' ⁻¹' upperHeights) rfl
    (by norm_num [segmentMid_apply])
  have h₁ := (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy hf
    (totalMap_segmentHom_comp_segmentInl hf hg) inter_subset_left wA wA' wC wC'
    (segmentInlHomotopy f g) (segmentInlHomotopy f' g')
    (fun x ↦ by simp) segmentInlHomotopy_mem_lowerHeights).2 hA
  have h₂ := (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy hg
    (totalMap_segmentHom_comp_segmentInr hf hg) inter_subset_right wB wB' wC wC'
    (segmentInrHomotopy f g) (segmentInrHomotopy f' g')
    (fun x ↦ by simp) segmentInrHomotopy_mem_upperHeights).2 hB
  exact ⟨(isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ _ _ hUV wA wA').1
      (isHomotopyCartesian_restrictPreimage_comp_inclusion_union_left hU hV h₁ h₂),
    (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ _ _ hUV wB wB').1
      (isHomotopyCartesian_restrictPreimage_comp_inclusion_union_right hU hV h₁ h₂)⟩

/-- **Mather's second cube theorem for double mapping cylinders, first vertex space.** If both
squares of a map of spans are homotopy-cartesian, then so is the square formed by the inclusions of
the first vertex spaces into the double mapping cylinders. -/
theorem isHomotopyCartesian_totalMap_segmentHom_segmentInl (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) :
    IsHomotopyCartesian (totalMap_segmentHom_comp_segmentInl hf hg) :=
  (isHomotopyCartesian_totalMap_segmentHom hA hB).1

/-- **Mather's second cube theorem for double mapping cylinders, second vertex space.** If both
squares of a map of spans are homotopy-cartesian, then so is the square formed by the inclusions of
the second vertex spaces into the double mapping cylinders. -/
theorem isHomotopyCartesian_totalMap_segmentHom_segmentInr (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) :
    IsHomotopyCartesian (totalMap_segmentHom_comp_segmentInr hf hg) :=
  (isHomotopyCartesian_totalMap_segmentHom hA hB).2

end Map

end GraphOfSpaces

end TauCeti
