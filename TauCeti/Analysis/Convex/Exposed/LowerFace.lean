/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull

/-!
# Lower faces of sets in `K → ℝ`

An integer weight vector `ν : K → ℤ` gives each point `y` of `K → ℝ` the weight
`∑ᵢ νᵢ yᵢ`. The **lower face** `TauCeti.lowerFace ν S` of a set `S ⊆ K → ℝ` is the set of points of
`S` of least weight; it is empty when the least weight is not attained. It is the exposed subset of
`S` cut out by the functional `y ↦ -∑ᵢ νᵢ yᵢ` (`TauCeti.isExposed_lowerFace`), so for a polytope
it is the face of the polytope with inner normal `ν`, and for `ν = 0` it is `S` itself.

Lower faces commute with the two operations out of which polytopes are built: the lower face of a
Minkowski sum is the sum of the lower faces (`TauCeti.lowerFace_add`,
`TauCeti.lowerFace_finsetSum`), and the lower face of a convex hull is the convex hull of the lower
face (`TauCeti.lowerFace_convexHull`). For `ν ≠ 0` a lower face lies in a hyperplane, so its
dimension is less than the number of coordinates (`TauCeti.finrank_vectorSpan_lowerFace_lt`).

## Main definitions

* `TauCeti.lowerFace ν S`: the points of `S` at which `y ↦ ∑ᵢ νᵢ yᵢ` is least.
* `TauCeti.negWeight ν`: the continuous linear functional `y ↦ -∑ᵢ νᵢ yᵢ`.

## Main results

* `TauCeti.lowerFace_eq_toExposed`: the lower face is the exposed subset cut out by
  `TauCeti.negWeight ν`.
* `TauCeti.isExposed_lowerFace`: the lower face is an exposed subset.
* `Convex.lowerFace`: the lower face of a convex set is convex.
* `TauCeti.lowerFace_add`, `TauCeti.lowerFace_finsetSum`: lower faces of Minkowski sums.
* `TauCeti.lowerFace_convexHull`: the lower face of a convex hull.
* `TauCeti.finrank_vectorSpan_lowerFace_lt`: for `ν ≠ 0`, a lower face has dimension less than
  the number of coordinates.
* `TauCeti.ker_negWeight_eq_vectorSpan`: a set of codimension one in a level set of the weight for
  `ν ≠ 0` has the kernel of `TauCeti.negWeight ν` as its direction.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  §2.4, where the lower face for `ν` is written `In_ν`.
-/

public section

open Module
open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Fintype K]

/-- The **lower face** of a set `S ⊆ K → ℝ` for the integer weight vector `ν`: the points of `S` at
which the weight `y ↦ ∑ᵢ νᵢ yᵢ` attains its least value on `S`. It is empty when the least value is
not attained. -/
def lowerFace (ν : K → ℤ) (S : Set (K → ℝ)) : Set (K → ℝ) :=
  {y | y ∈ S ∧ ∀ z ∈ S, ∑ i, (ν i : ℝ) * y i ≤ ∑ i, (ν i : ℝ) * z i}

variable {ν : K → ℤ} {S T : Set (K → ℝ)} {y : K → ℝ}

theorem mem_lowerFace :
    y ∈ lowerFace ν S ↔ y ∈ S ∧ ∀ z ∈ S, ∑ i, (ν i : ℝ) * y i ≤ ∑ i, (ν i : ℝ) * z i :=
  Iff.rfl

theorem lowerFace_subset : lowerFace ν S ⊆ S :=
  fun _ hy ↦ hy.1

/-- The negated weight functional `y ↦ -∑ᵢ νᵢ yᵢ` on `K → ℝ`, whose maximizers on a set are its
lower face (`TauCeti.lowerFace_eq_toExposed`). -/
noncomputable def negWeight (ν : K → ℤ) : StrongDual ℝ (K → ℝ) :=
  -∑ i, (ν i : ℝ) • ContinuousLinearMap.proj i

@[simp]
theorem negWeight_apply (ν : K → ℤ) (y : K → ℝ) :
    negWeight ν y = -∑ i, (ν i : ℝ) * y i := by
  simp [negWeight]

/-- The weight functional of `ν` vanishes only for `ν = 0`. -/
@[simp]
theorem negWeight_eq_zero_iff {ν : K → ℤ} : negWeight ν = 0 ↔ ν = 0 := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by ext; simp [h]⟩
  simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single i 1)

/-- The lower face for `ν` is the exposed subset cut out by the negated weight functional
`TauCeti.negWeight ν`, so the `ContinuousLinearMap.toExposed` API applies to lower faces. -/
theorem lowerFace_eq_toExposed (ν : K → ℤ) (S : Set (K → ℝ)) :
    lowerFace ν S = (negWeight ν).toExposed S := by
  ext y
  simp [lowerFace, ContinuousLinearMap.toExposed, negWeight_apply]

/-- The lower face is an exposed subset: it is cut out by the functional `y ↦ -∑ᵢ νᵢ yᵢ`. -/
theorem isExposed_lowerFace (ν : K → ℤ) (S : Set (K → ℝ)) : IsExposed ℝ S (lowerFace ν S) := by
  rw [lowerFace_eq_toExposed]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The lower face of a convex set is convex. -/
protected theorem _root_.Convex.lowerFace (hS : Convex ℝ S) : Convex ℝ (lowerFace ν S) :=
  (isExposed_lowerFace ν S).convex hS

/-- For the zero weight every point has least weight. -/
@[simp]
theorem lowerFace_zero_left (S : Set (K → ℝ)) : lowerFace 0 S = S := by
  ext y
  simp [mem_lowerFace]

@[simp]
theorem lowerFace_empty (ν : K → ℤ) : lowerFace ν (∅ : Set (K → ℝ)) = ∅ := by
  simp [lowerFace_eq_toExposed]

@[simp]
theorem lowerFace_singleton (ν : K → ℤ) (y : K → ℝ) : lowerFace ν {y} = {y} := by
  simp [lowerFace_eq_toExposed]

@[simp]
theorem lowerFace_zero_right (ν : K → ℤ) : lowerFace ν (0 : Set (K → ℝ)) = 0 := by
  rw [← Set.singleton_zero, lowerFace_singleton]

/-- The lower face of a Minkowski sum is the sum of the lower faces. -/
@[simp]
theorem lowerFace_add (ν : K → ℤ) (S T : Set (K → ℝ)) :
    lowerFace ν (S + T) = lowerFace ν S + lowerFace ν T := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_add]

/-- The lower face of a finite Minkowski sum is the sum of the lower faces. -/
@[simp]
theorem lowerFace_finsetSum {ι : Type*} (ν : K → ℤ) (s : Finset ι) (S : ι → Set (K → ℝ)) :
    lowerFace ν (∑ j ∈ s, S j) = ∑ j ∈ s, lowerFace ν (S j) := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_finsetSum]

/-- The lower face of the convex hull of a set is the convex hull of its lower face. -/
@[simp]
theorem lowerFace_convexHull (ν : K → ℤ) (S : Set (K → ℝ)) :
    lowerFace ν (convexHull ℝ S) = convexHull ℝ (lowerFace ν S) := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_convexHull]

/-- For a nonzero weight, a lower face lies in a hyperplane, so its dimension is less than the
number of variables. -/
theorem finrank_vectorSpan_lowerFace_lt (hν : ν ≠ 0) (S : Set (K → ℝ)) :
    finrank ℝ (vectorSpan ℝ (lowerFace ν S)) < Fintype.card K := by
  have hle := (negWeight ν).direction_affineSpan_le_ker_of_eq_toExposed
    (lowerFace_eq_toExposed ν S)
  rw [direction_affineSpan] at hle
  have hne : LinearMap.ker (negWeight ν).toLinearMap ≠ ⊤ := fun h ↦
    hν (negWeight_eq_zero_iff.1 (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h)))
  calc finrank ℝ (vectorSpan ℝ (lowerFace ν S))
      ≤ finrank ℝ (LinearMap.ker (negWeight ν).toLinearMap) := Submodule.finrank_mono hle
    _ < finrank ℝ (K → ℝ) := Submodule.finrank_lt hne
    _ = Fintype.card K := Module.finrank_fintype_fun_eq_card ℝ

/-- If the weight for a nonzero vector `ν` is constant on a set `F` of codimension one, then the
direction of `F` is the kernel of the weight. -/
theorem ker_negWeight_eq_vectorSpan (hν : ν ≠ 0) {F : Set (K → ℝ)}
    (hF : finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card K) {c : ℝ}
    (hc : ∀ y ∈ F, ∑ i, (ν i : ℝ) * y i = c) :
    LinearMap.ker (negWeight ν).toLinearMap = vectorSpan ℝ F := by
  have hle : vectorSpan ℝ F ≤ LinearMap.ker (negWeight ν).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    beta_reduce
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero,
      ContinuousLinearMap.coe_coe, negWeight_apply, negWeight_apply, hc x hx, hc y hy]
  have hne : (negWeight ν).toLinearMap ≠ 0 := fun h ↦
    hν (negWeight_eq_zero_iff.1 (ContinuousLinearMap.coe_injective h))
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

end TauCeti
