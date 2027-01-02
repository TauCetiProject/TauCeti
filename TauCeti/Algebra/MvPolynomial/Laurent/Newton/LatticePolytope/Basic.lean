/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LowerFace
public import TauCeti.Data.Finsupp.Weight.Min
import Mathlib.Analysis.Convex.Topology
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Lattice polytopes of finite sets of exponents

A finite set `S` of exponents `α ∈ ℤ^(K)` spans the **lattice polytope**
`Finset.latticePolytope S`, the convex hull in `K → ℝ` of its lattice points. The Newton polytope
of a Laurent polynomial is the lattice polytope of its support
(`AddMonoidAlgebra.newtonPolytope_eq_latticePolytope`), and a system of Laurent polynomials with
prescribed supports `S j` has its Newton polytopes inside the `(S j).latticePolytope`.

For an integer weight vector `ν : K → ℤ`, the least weight `TauCeti.minWeight ν S` of the exponents
in `S` is also the least value of `y ↦ ∑ᵢ νᵢ yᵢ` on the lattice polytope
(`TauCeti.minWeight_le_sum_mul`), attained exactly on the lower face for `ν`
(`TauCeti.mem_lowerFace_latticePolytope_iff`). In these terms the volume of a full-dimensional
lattice polytope is a sum over its facets, the facet with inner normal `ν` being weighted by
`-minWeight ν S`. Under suitable non-degeneracy hypotheses, so is the number of zeros on the torus,
counted with multiplicity, of a system of Laurent polynomials.

## Main definitions

* `Finset.latticePolytope S`: the convex hull of the lattice points of `S`.

## Main results

* `Finset.mem_latticePolytope_iff`, `Convex.latticePolytope_subset_iff`: the lattice polytope is the
  least convex set containing the lattice points of `S`.
* `Finset.latticePolytope_mono`: the lattice polytope is monotone in `S`.
* `Finset.latticePolytope_add`: the lattice polytope of `S + T` is the Minkowski sum of those of `S`
  and `T`.
* `TauCeti.minWeight_le_sum_mul`, `TauCeti.mem_lowerFace_latticePolytope_iff`: the least weight is
  the least value of `y ↦ ∑ᵢ νᵢ yᵢ` on the lattice polytope, and the lower face is where it is
  attained.
* `TauCeti.finrank_span_sub_le_finrank_vectorSpan_sum_latticePolytope`: the differences of the
  exponents within each of finitely many nonempty finite sets generate a group of rank at most the
  dimension of the Minkowski sum of the lattice polytopes.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346).
-/

public section

open TauCeti.LaurentRing (latticePoint sum_mul_latticePoint)
open scoped Pointwise

namespace TauCeti

variable {K : Type*} {ν : K → ℤ} {S : Finset (K →₀ ℤ)}

/-! ### The lattice polytope -/

/-- The **lattice polytope** of a finite set `S` of exponents: the convex hull in `K → ℝ` of its
lattice points. It is empty for `S = ∅`. -/
noncomputable def _root_.Finset.latticePolytope (S : Finset (K →₀ ℤ)) : Set (K → ℝ) :=
  convexHull ℝ (latticePoint '' (S : Set (K →₀ ℤ)))

/-- Unfolds `Finset.latticePolytope` to the convex hull of the lattice points. -/
theorem _root_.Finset.latticePolytope_def (S : Finset (K →₀ ℤ)) :
    S.latticePolytope = convexHull ℝ (latticePoint '' (S : Set (K →₀ ℤ))) :=
  (rfl)

theorem _root_.Finset.convex_latticePolytope (S : Finset (K →₀ ℤ)) : Convex ℝ S.latticePolytope :=
  convex_convexHull ℝ _

theorem _root_.Finset.isCompact_latticePolytope (S : Finset (K →₀ ℤ)) :
    IsCompact S.latticePolytope :=
  (S.finite_toSet.image _).isCompact_convexHull ℝ

theorem _root_.Finset.latticePoint_mem_latticePolytope {α : K →₀ ℤ} (hα : α ∈ S) :
    latticePoint α ∈ S.latticePolytope :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hα)

/-- A point lies in the lattice polytope of `S` exactly when it lies in every convex set containing
the lattice points of `S`. -/
theorem _root_.Finset.mem_latticePolytope_iff {y : K → ℝ} :
    y ∈ S.latticePolytope ↔
      ∀ C : Set (K → ℝ), (∀ α ∈ S, latticePoint α ∈ C) → Convex ℝ C → y ∈ C := by
  simp [Finset.latticePolytope_def, mem_convexHull_iff, Set.subset_def]

/-- A convex set contains the lattice polytope of `S` exactly when it contains the lattice points
of `S`. -/
theorem _root_.Convex.latticePolytope_subset_iff {C : Set (K → ℝ)} (hC : Convex ℝ C) :
    S.latticePolytope ⊆ C ↔ ∀ α ∈ S, latticePoint α ∈ C := by
  simp [Finset.latticePolytope_def, hC.convexHull_subset_iff, Set.subset_def]

/-- The lattice polytope is monotone in the set of exponents. -/
@[gcongr]
theorem _root_.Finset.latticePolytope_mono {T : Finset (K →₀ ℤ)} (h : S ⊆ T) :
    S.latticePolytope ⊆ T.latticePolytope :=
  S.latticePolytope_def ▸ T.latticePolytope_def ▸ convexHull_mono (Set.image_mono (mod_cast h))

@[simp]
theorem _root_.Finset.latticePolytope_empty : (∅ : Finset (K →₀ ℤ)).latticePolytope = ∅ := by
  simp [Finset.latticePolytope_def]

@[simp]
theorem _root_.Finset.latticePolytope_singleton (α : K →₀ ℤ) :
    ({α} : Finset (K →₀ ℤ)).latticePolytope = {latticePoint α} := by
  simp [Finset.latticePolytope_def]

@[simp]
theorem _root_.Finset.latticePolytope_nonempty_iff : S.latticePolytope.Nonempty ↔ S.Nonempty := by
  simp [Finset.latticePolytope_def]

@[simp]
theorem _root_.Finset.latticePolytope_zero : (0 : Finset (K →₀ ℤ)).latticePolytope = 0 := by
  rw [← Finset.singleton_zero, Finset.latticePolytope_singleton, map_zero, Set.singleton_zero]

/-- The lattice polytope of a sum of two sets of exponents is the Minkowski sum of their lattice
polytopes. -/
@[simp]
theorem _root_.Finset.latticePolytope_add [DecidableEq (K →₀ ℤ)] (S T : Finset (K →₀ ℤ)) :
    (S + T).latticePolytope = S.latticePolytope + T.latticePolytope := by
  simp only [Finset.latticePolytope_def, Finset.coe_add, Set.image_add, convexHull_add]

/-- The Newton polytope of a Laurent polynomial is the lattice polytope of its support. -/
theorem _root_.AddMonoidAlgebra.newtonPolytope_eq_latticePolytope {R : Type*} [Semiring R]
    (f : AddMonoidAlgebra R (K →₀ ℤ)) :
    AddMonoidAlgebra.newtonPolytope f = f.coeff.support.latticePolytope :=
  AddMonoidAlgebra.newtonPolytope_def f

/-! ### The dimension of a Minkowski sum of lattice polytopes -/

/-- Let `A j` be finitely many finite sets of exponents in finitely many variables, and choose
`a j ∈ A j`. The rank of the group generated by the differences `α - a j`, `α ∈ A j`, for all `j`,
is at most the dimension of the Minkowski sum of the lattice polytopes of the `A j`. -/
theorem finrank_span_sub_le_finrank_vectorSpan_sum_latticePolytope {ι : Type*} [Fintype ι]
    [Finite K] {A : ι → Finset (K →₀ ℤ)} {a : ι → K →₀ ℤ} (ha : ∀ j, a j ∈ A j) :
    Module.finrank ℤ (Submodule.span ℤ {β | ∃ j, ∃ α ∈ A j, α - a j = β}) ≤
      Module.finrank ℝ (vectorSpan ℝ (∑ j, (A j).latticePolytope)) := by
  classical
  have := Fintype.ofFinite K
  rw [← Set.finrank_span_image_latticePoint]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨j, α, hα, rfl⟩, rfl⟩
  have hmem {i : ι} {β : K →₀ ℤ} (hβ : β ∈ A i) : latticePoint β ∈ (A i).latticePolytope :=
    Finset.latticePoint_mem_latticePolytope hβ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), vectorSpan_add ⟨_, hmem hα⟩
    ⟨_, Set.finsetSum_mem_finsetSum _ _ _ fun i _ ↦ hmem (ha i)⟩, map_sub]
  exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ (hmem hα) (hmem (ha j)))

/-! ### The least weight on the lattice polytope -/

variable [Fintype K]

/-- On the lattice polytope of `S`, the weight `y ↦ ∑ᵢ νᵢ yᵢ` is at least the least weight
of `S`. -/
theorem minWeight_le_sum_mul {y : K → ℝ} (hy : y ∈ S.latticePolytope) :
    (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i := by
  have hC : Convex ℝ {y : K → ℝ | (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i} := by
    have h := convex_halfSpace_le (𝕜 := ℝ) (negWeight ν).isLinear (-(minWeight ν S : ℝ))
    simpa using h
  refine hC.latticePolytope_subset_iff.2 (fun α hα ↦ ?_) hy
  rw [Set.mem_ofPred_eq, sum_mul_latticePoint]
  exact_mod_cast minWeight_le hα

/-- The lower face of the lattice polytope of `S` for `ν` is where the weight `y ↦ ∑ᵢ νᵢ yᵢ`
equals the least weight of `S`. -/
theorem mem_lowerFace_latticePolytope_iff {y : K → ℝ} :
    y ∈ lowerFace ν S.latticePolytope ↔
      y ∈ S.latticePolytope ∧ ∑ i, (ν i : ℝ) * y i = minWeight ν S := by
  rw [mem_lowerFace]
  refine and_congr_right fun hy ↦ ⟨fun h ↦ ?_, fun h z hz ↦ h ▸ minWeight_le_sum_mul hz⟩
  obtain ⟨α, hα, hαm⟩ := exists_weight_eq_minWeight ν
    (Finset.latticePolytope_nonempty_iff.1 ⟨y, hy⟩)
  refine le_antisymm ?_ (minWeight_le_sum_mul hy)
  have := h _ (Finset.latticePoint_mem_latticePolytope hα)
  rwa [sum_mul_latticePoint, hαm] at this

theorem isCompact_lowerFace_latticePolytope (ν : K → ℤ) (S : Finset (K →₀ ℤ)) :
    IsCompact (lowerFace ν S.latticePolytope) :=
  (isExposed_lowerFace ν _).isCompact S.isCompact_latticePolytope

end TauCeti
