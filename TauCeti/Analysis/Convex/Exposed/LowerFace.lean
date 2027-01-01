/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.LinearAlgebra.Matrix.Integer
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull
import TauCeti.LinearAlgebra.AffineSpace.Codimension
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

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

For an integer matrix `A` acting on column vectors, the lower face for `μ` of the image of `S` is
the image of the lower face of `S` for the pulled-back weight `μ * A`
(`TauCeti.lowerFace_image_realLatticeMap`). If `A` completes `ν` to a nonsingular matrix, it
preserves the dimension of the subsets of lower faces for `ν`
(`TauCeti.finrank_vectorSpan_image_realLatticeMap`).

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
* `TauCeti.lowerFace_image_realLatticeMap`: lower faces of the image under an integer matrix.
* `TauCeti.finrank_vectorSpan_image_realLatticeMap`: completing `ν` to a nonsingular matrix, the
  further rows preserve the dimension of every subset of a lower face for `ν`.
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
open scoped Matrix Pointwise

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

/-- The lower face for `μ` of the image of a set under the real linear map of an integer matrix `A`
is the image of the lower face for the row vector `μ * A`. -/
@[simp]
theorem lowerFace_image_realLatticeMap {K' : Type*} [Fintype K'] (A : K' → K → ℤ) (μ : K' → ℤ)
    (S : Set (K → ℝ)) :
    lowerFace μ (realLatticeMap A '' S) =
      realLatticeMap A '' lowerFace (μ ᵥ* Matrix.of A) S := by
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, fun w hw ↦ ?_⟩, rfl⟩
    simpa only [sum_mul_realLatticeMap] using h _ (Set.mem_image_of_mem _ hw)
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨Set.mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa only [sum_mul_realLatticeMap] using h w hw

/-- If `ν` is completed by the rows `A` to a nonsingular matrix, the map of `A` preserves the
dimension of every subset of a lower face for `ν`. -/
theorem finrank_vectorSpan_image_realLatticeMap {n : ℕ} {ν : Fin (n + 1) → ℤ}
    {A : Fin n → Fin (n + 1) → ℤ}
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0)
    {F S : Set (Fin (n + 1) → ℝ)} (hF : F ⊆ lowerFace ν S) :
    finrank ℝ (vectorSpan ℝ (realLatticeMap A '' F)) = finrank ℝ (vectorSpan ℝ F) := by
  have hker : vectorSpan ℝ F ≤ LinearMap.ker (negWeight ν).toLinearMap := by
    rw [← direction_affineSpan]
    exact (AffineSubspace.direction_le (affineSpan_mono ℝ hF)).trans
      ((negWeight ν).direction_affineSpan_le_ker_of_eq_toExposed (lowerFace_eq_toExposed ν S))
  have hinj : Function.Injective ((realLatticeMap A).submoduleMap (vectorSpan ℝ F)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext ?_
    refine funext fun i ↦ (smul_eq_zero.1 <|
      Matrix.det_smul_eq_zero_of_sum_smul_eq_zero _ (Fin.cases ?_ fun l ↦ ?_) i).resolve_left hA
    · simpa using hker v.property
    · simpa using congrFun (congrArg Subtype.val hv) l
  have himage : vectorSpan ℝ (realLatticeMap A '' F) =
      (vectorSpan ℝ F).map (realLatticeMap A) := by
    simpa only [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear] using
      ((realLatticeMap A).toAffineMap.map_vectorSpan (s := F)).symm
  rw [himage]
  exact (LinearEquiv.ofBijective _ ⟨hinj, LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm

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
  have hne : (negWeight ν).toLinearMap ≠ 0 := fun h ↦
    hν (negWeight_eq_zero_iff.1 (ContinuousLinearMap.coe_injective h))
  have h := ((negWeight ν).toLinearMap.toAffineMap +
    AffineMap.const ℝ (K → ℝ) c).direction_affineSpan_eq_ker_linear (P := F) (by simpa using hne)
    (fun y hy ↦ by simp [hc y hy])
    (by rw [direction_affineSpan, hF, finrank_fintype_fun_eq_card])
  simpa [direction_affineSpan] using h.symm

end TauCeti
