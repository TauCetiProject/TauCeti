/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Algebra.MvPolynomial.Laurent.InitialForm
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Ostrowski
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull

/-!
# Lower faces of sets and of Newton polytopes

An integer weight vector `ν : K → ℤ` gives each point `y` of `K → ℝ` the weight
`∑ᵢ νᵢ yᵢ`. The **lower face** `TauCeti.lowerFace ν S` of a set `S ⊆ K → ℝ` is the set of points of
`S` of least weight; it is empty when the least weight is not attained. It is the exposed subset of
`S` cut out by the functional `y ↦ -∑ᵢ νᵢ yᵢ` (`TauCeti.isExposed_lowerFace`), so for a polytope
it is the face of the polytope with inner normal `ν`, and for `ν = 0` it is `S` itself.

Lower faces commute with the two operations out of which Newton polytopes are built: the lower face
of a Minkowski sum is the sum of the lower faces (`TauCeti.lowerFace_add`,
`TauCeti.lowerFace_finsetSum`), and the lower face of a convex hull is the convex hull of the lower
face (`TauCeti.lowerFace_convexHull`). For `ν ≠ 0` a lower face lies in a hyperplane, so its
dimension is less than the number of variables (`TauCeti.finrank_vectorSpan_lowerFace_lt`).

For a Laurent polynomial `f`, the weight of the lattice point of an exponent `α` is the weight
`Finsupp.weight ν α` used by initial forms (`TauCeti.LaurentRing.sum_mul_latticePoint`). Hence the
lower face of the Newton polytope of `f` is the Newton polytope of its initial form
(`TauCeti.LaurentRing.lowerFace_newtonPolytope`): the initial form keeps exactly the terms whose
exponents lie on the face. This is how the faces of Newton polytopes in Bernstein's theorem are
read off from initial systems, and conversely.

## Main definitions

* `TauCeti.lowerFace ν S`: the points of `S` at which `y ↦ ∑ᵢ νᵢ yᵢ` is least.

## Main results

* `TauCeti.isExposed_lowerFace`: the lower face is an exposed subset.
* `TauCeti.lowerFace_add`, `TauCeti.lowerFace_finsetSum`: lower faces of Minkowski sums.
* `TauCeti.lowerFace_convexHull`: the lower face of a convex hull.
* `TauCeti.finrank_vectorSpan_lowerFace_lt`: for `ν ≠ 0`, a lower face has dimension less than
  the number of variables.
* `TauCeti.LaurentRing.lowerFace_newtonPolytope`: the lower face of the Newton polytope of `f` is
  the Newton polytope of the initial form of `f`.
* `TauCeti.LaurentRing.lowerFace_finsetSum_newtonPolytope`: the lower face of a Minkowski sum of
  Newton polytopes is the Minkowski sum of the Newton polytopes of the initial forms.

## References

* D. N. Bernstein, *The number of roots of a system of equations*, Funct. Anal. Appl. 9 (1975),
  §3.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  §2.4 and §3.4, where the lower face for `ν` is written `In_ν`.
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

/-- The negated weight functional `y ↦ -∑ᵢ νᵢ yᵢ`, whose maximizers are the lower face. -/
private noncomputable def negWeight (ν : K → ℤ) : StrongDual ℝ (K → ℝ) :=
  -∑ i, (ν i : ℝ) • ContinuousLinearMap.proj i

private theorem negWeight_apply (ν : K → ℤ) (y : K → ℝ) :
    negWeight ν y = -∑ i, (ν i : ℝ) * y i := by
  simp [negWeight]

private theorem lowerFace_eq_toExposed (ν : K → ℤ) (S : Set (K → ℝ)) :
    lowerFace ν S = (negWeight ν).toExposed S := by
  ext y
  simp [lowerFace, ContinuousLinearMap.toExposed, negWeight_apply]

/-- The lower face is an exposed subset: it is cut out by the functional `y ↦ -∑ᵢ νᵢ yᵢ`. -/
theorem isExposed_lowerFace (ν : K → ℤ) (S : Set (K → ℝ)) : IsExposed ℝ S (lowerFace ν S) := by
  rw [lowerFace_eq_toExposed]
  exact ContinuousLinearMap.toExposed.isExposed

theorem convex_lowerFace (hS : Convex ℝ S) : Convex ℝ (lowerFace ν S) :=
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
theorem lowerFace_zero (ν : K → ℤ) : lowerFace ν (0 : Set (K → ℝ)) = 0 := by
  rw [← Set.singleton_zero, lowerFace_singleton]

/-- The lower face of a Minkowski sum is the sum of the lower faces. -/
theorem lowerFace_add (ν : K → ℤ) (S T : Set (K → ℝ)) :
    lowerFace ν (S + T) = lowerFace ν S + lowerFace ν T := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_add]

/-- The lower face of a finite Minkowski sum is the sum of the lower faces. -/
theorem lowerFace_finsetSum {ι : Type*} (ν : K → ℤ) (s : Finset ι) (S : ι → Set (K → ℝ)) :
    lowerFace ν (∑ j ∈ s, S j) = ∑ j ∈ s, lowerFace ν (S j) := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_finsetSum]

/-- The lower face of the convex hull of a set is the convex hull of its lower face. -/
theorem lowerFace_convexHull (ν : K → ℤ) (S : Set (K → ℝ)) :
    lowerFace ν (convexHull ℝ S) = convexHull ℝ (lowerFace ν S) := by
  simp only [lowerFace_eq_toExposed, ContinuousLinearMap.toExposed_convexHull]

/-- For a nonzero weight, a lower face lies in a hyperplane, so its dimension is less than the
number of variables. -/
theorem finrank_vectorSpan_lowerFace_lt (hν : ν ≠ 0) (S : Set (K → ℝ)) :
    finrank ℝ (vectorSpan ℝ (lowerFace ν S)) < Fintype.card K := by
  classical
  have hle := (negWeight ν).direction_affineSpan_le_ker_of_eq_toExposed
    (lowerFace_eq_toExposed ν S)
  rw [direction_affineSpan] at hle
  have hne : LinearMap.ker (negWeight ν).toLinearMap ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
    intro h
    have hmem : (Pi.single i 1 : K → ℝ) ∈ LinearMap.ker (negWeight ν).toLinearMap :=
      h ▸ Submodule.mem_top
    exact hi (by simpa [negWeight_apply, Pi.single_apply] using hmem)
  calc finrank ℝ (vectorSpan ℝ (lowerFace ν S))
      ≤ finrank ℝ (LinearMap.ker (negWeight ν).toLinearMap) := Submodule.finrank_mono hle
    _ < finrank ℝ (K → ℝ) := Submodule.finrank_lt hne
    _ = Fintype.card K := Module.finrank_fintype_fun_eq_card ℝ

namespace LaurentRing

/-- The weight of the lattice point of an exponent `α` is the weight `Finsupp.weight ν α` of `α`. -/
theorem sum_mul_latticePoint (ν : K → ℤ) (α : K →₀ ℤ) :
    ∑ i, (ν i : ℝ) * latticePoint α i = Finsupp.weight ν α := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  push_cast
  simp [mul_comm]

variable {R : Type*} [CommSemiring R]

/-- The lower face of the set of exponents of `f` is the set of exponents of its initial form. -/
theorem lowerFace_image_latticePoint (ν : K → ℤ) (f : LaurentRing R K) :
    lowerFace ν (latticePoint '' (f.coeff.support : Set (K →₀ ℤ))) =
      latticePoint '' ((initialForm ν f).coeff.support : Set (K →₀ ℤ)) := by
  ext y
  constructor
  · rintro ⟨⟨α, hα, rfl⟩, h⟩
    refine ⟨α, mem_support_initialForm_iff.2 ⟨Finset.mem_coe.1 hα, fun β hβ ↦ ?_⟩, rfl⟩
    have := h _ ⟨β, Finset.mem_coe.2 hβ, rfl⟩
    rwa [sum_mul_latticePoint, sum_mul_latticePoint, Int.cast_le] at this
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨hα, h⟩ := mem_support_initialForm_iff.1 (Finset.mem_coe.1 hα)
    refine ⟨⟨α, Finset.mem_coe.2 hα, rfl⟩, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    rw [sum_mul_latticePoint, sum_mul_latticePoint, Int.cast_le]
    exact h β (Finset.mem_coe.1 hβ)

/-- The lower face of the Newton polytope of `f` for the weight `ν` is the Newton polytope of the
initial form of `f` for `ν`. -/
theorem lowerFace_newtonPolytope (ν : K → ℤ) (f : LaurentRing R K) :
    lowerFace ν (AddMonoidAlgebra.newtonPolytope f) =
      AddMonoidAlgebra.newtonPolytope (initialForm ν f) := by
  rw [AddMonoidAlgebra.newtonPolytope_def, AddMonoidAlgebra.newtonPolytope_def,
    lowerFace_convexHull, lowerFace_image_latticePoint]

/-- The lower face of a Minkowski sum of Newton polytopes is the Minkowski sum of the Newton
polytopes of the initial forms. -/
theorem lowerFace_finsetSum_newtonPolytope {ι : Type*} (ν : K → ℤ) (s : Finset ι)
    (f : ι → LaurentRing R K) :
    lowerFace ν (∑ j ∈ s, AddMonoidAlgebra.newtonPolytope (f j)) =
      ∑ j ∈ s, AddMonoidAlgebra.newtonPolytope (initialForm ν (f j)) := by
  simp only [lowerFace_finsetSum, lowerFace_newtonPolytope]

end LaurentRing

end TauCeti
