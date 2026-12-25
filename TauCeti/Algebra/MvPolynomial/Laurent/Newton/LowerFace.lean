/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.InitialForm
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Ostrowski
public import TauCeti.Analysis.Convex.Exposed.LowerFace

/-!
# Lower faces of Newton polytopes

For an integer weight vector `ν : K → ℤ`, the lower face `TauCeti.lowerFace ν S` of a set
`S ⊆ K → ℝ` is the set of points of `S` of least weight `∑ᵢ νᵢ yᵢ`. For a Laurent polynomial `f`,
the weight of the lattice point of an exponent `α` is the weight `Finsupp.weight ν α` used by
initial forms (`TauCeti.LaurentRing.sum_mul_latticePoint`). Hence the lower face of the Newton
polytope of `f` is the Newton polytope of its initial form
(`TauCeti.LaurentRing.lowerFace_newtonPolytope`): the initial form keeps exactly the terms whose
exponents lie on the face. This is how the faces of Newton polytopes in Bernstein's theorem are
read off from initial systems, and conversely.

## Main results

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

open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Fintype K]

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
  rw [mem_lowerFace]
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
@[simp]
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
