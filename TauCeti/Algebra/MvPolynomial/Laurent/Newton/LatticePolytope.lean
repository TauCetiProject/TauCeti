/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LowerFace
import Mathlib.Analysis.Convex.Topology

/-!
# Lattice polytopes of finite sets of exponents

A finite set `S` of exponents `α ∈ ℤ^(K)` spans the **lattice polytope**
`TauCeti.latticePolytope S`, the convex hull in `K → ℝ` of its lattice points. The Newton polytope
of a Laurent polynomial is the lattice polytope of its support
(`AddMonoidAlgebra.newtonPolytope_eq_latticePolytope`), and a system of Laurent polynomials with
prescribed supports `S j` has its Newton polytopes inside the `latticePolytope (S j)`.

For an integer weight vector `ν : K → ℤ`, the **least weight** `TauCeti.minWeight ν S` is the
minimum of the weights `⟨ν, α⟩ = ∑ᵢ νᵢ αᵢ`, `α ∈ S`. It is also the least value of
`y ↦ ∑ᵢ νᵢ yᵢ` on the lattice polytope (`TauCeti.minWeight_le_sum_mul`), attained exactly on the
lower face for `ν` (`TauCeti.mem_lowerFace_latticePolytope_iff`), and the initial form of a Laurent
polynomial collects the terms of least weight
(`TauCeti.LaurentRing.mem_support_initialForm_iff_weight_eq_minWeight`). In these terms the volume
of a lattice polytope and the number of zeros of a system of Laurent polynomials are sums over the
facets, the facet with inner normal `ν` being weighted by `-minWeight ν S`.

## Main definitions

* `TauCeti.latticePolytope S`: the convex hull of the lattice points of `S`.
* `TauCeti.minWeight ν S`: the least weight for `ν` of the exponents in `S`; it is `0` for `S = ∅`.

## Main results

* `TauCeti.minWeight_le_sum_mul`, `TauCeti.mem_lowerFace_latticePolytope_iff`: the least weight is
  the least value of `y ↦ ∑ᵢ νᵢ yᵢ` on the lattice polytope, and the lower face is where it is
  attained.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346).
-/

public section

open TauCeti.LaurentRing (latticePoint sum_mul_latticePoint)

namespace TauCeti

variable {K : Type*} {ν : K → ℤ} {S : Finset (K →₀ ℤ)}

/-! ### The lattice polytope -/

/-- The **lattice polytope** of a finite set `S` of exponents: the convex hull in `K → ℝ` of its
lattice points. It is empty for `S = ∅`. -/
noncomputable def latticePolytope (S : Finset (K →₀ ℤ)) : Set (K → ℝ) :=
  convexHull ℝ (latticePoint '' (S : Set (K →₀ ℤ)))

/-- Unfolds `TauCeti.latticePolytope` to the convex hull of the lattice points. -/
theorem latticePolytope_def (S : Finset (K →₀ ℤ)) :
    latticePolytope S = convexHull ℝ (latticePoint '' (S : Set (K →₀ ℤ))) :=
  (rfl)

theorem convex_latticePolytope (S : Finset (K →₀ ℤ)) : Convex ℝ (latticePolytope S) :=
  convex_convexHull ℝ _

theorem isCompact_latticePolytope (S : Finset (K →₀ ℤ)) : IsCompact (latticePolytope S) :=
  (S.finite_toSet.image _).isCompact_convexHull ℝ

theorem latticePoint_mem_latticePolytope {α : K →₀ ℤ} (hα : α ∈ S) :
    latticePoint α ∈ latticePolytope S :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hα)

/-- A convex set contains the lattice polytope of `S` exactly when it contains the lattice points
of `S`. -/
theorem latticePolytope_subset_iff {C : Set (K → ℝ)} (hC : Convex ℝ C) :
    latticePolytope S ⊆ C ↔ ∀ α ∈ S, latticePoint α ∈ C := by
  simp [latticePolytope_def, hC.convexHull_subset_iff, Set.subset_def]

@[simp]
theorem latticePolytope_empty : latticePolytope (∅ : Finset (K →₀ ℤ)) = ∅ := by
  simp [latticePolytope_def]

@[simp]
theorem latticePolytope_singleton (α : K →₀ ℤ) : latticePolytope {α} = {latticePoint α} := by
  simp [latticePolytope_def]

@[simp]
theorem latticePolytope_nonempty_iff : (latticePolytope S).Nonempty ↔ S.Nonempty := by
  simp [latticePolytope_def]

/-- The Newton polytope of a Laurent polynomial is the lattice polytope of its support. -/
theorem _root_.AddMonoidAlgebra.newtonPolytope_eq_latticePolytope {R : Type*} [Semiring R]
    (f : AddMonoidAlgebra R (K →₀ ℤ)) :
    AddMonoidAlgebra.newtonPolytope f = latticePolytope f.coeff.support :=
  AddMonoidAlgebra.newtonPolytope_def f

/-! ### The least weight -/

/-- The **least weight** `min_{α ∈ S} ⟨ν, α⟩` of a finite set `S` of exponents for the integer
weight vector `ν`, where `⟨ν, α⟩ = Finsupp.weight ν α`. It is `0` for `S = ∅`. -/
noncomputable def minWeight (ν : K → ℤ) (S : Finset (K →₀ ℤ)) : ℤ :=
  sInf (Finsupp.weight ν '' (S : Set (K →₀ ℤ)))

theorem minWeight_def (ν : K → ℤ) (S : Finset (K →₀ ℤ)) :
    minWeight ν S = sInf (Finsupp.weight ν '' (S : Set (K →₀ ℤ))) :=
  (rfl)

@[simp]
theorem minWeight_empty (ν : K → ℤ) : minWeight ν ∅ = 0 := by
  simp [minWeight_def]

@[simp]
theorem minWeight_singleton (ν : K → ℤ) (α : K →₀ ℤ) :
    minWeight ν {α} = Finsupp.weight ν α := by
  simp [minWeight_def]

/-- No exponent in `S` has smaller weight than `minWeight ν S`. -/
theorem minWeight_le {α : K →₀ ℤ} (hα : α ∈ S) : minWeight ν S ≤ Finsupp.weight ν α :=
  csInf_le (S.finite_toSet.image _).bddBelow (Set.mem_image_of_mem _ hα)

/-- The least weight of a nonempty set is attained. -/
theorem exists_weight_eq_minWeight (ν : K → ℤ) (hS : S.Nonempty) :
    ∃ α ∈ S, Finsupp.weight ν α = minWeight ν S :=
  (S.coe_nonempty.2 hS |>.image _).csInf_mem (S.finite_toSet.image _)

/-- The least weight is the greatest lower bound of the weights. -/
theorem le_minWeight_iff (hS : S.Nonempty) {m : ℤ} :
    m ≤ minWeight ν S ↔ ∀ α ∈ S, m ≤ Finsupp.weight ν α := by
  refine ⟨fun h α hα ↦ h.trans (minWeight_le hα), fun h ↦ ?_⟩
  obtain ⟨α, hα, hαm⟩ := exists_weight_eq_minWeight ν hS
  exact hαm ▸ h α hα

/-- The exponents of the initial form are the exponents of least weight. -/
theorem LaurentRing.mem_support_initialForm_iff_weight_eq_minWeight {R : Type*} [CommSemiring R]
    {f : LaurentRing R K} {α : K →₀ ℤ} :
    α ∈ (initialForm ν f).coeff.support ↔
      α ∈ f.coeff.support ∧ Finsupp.weight ν α = minWeight ν f.coeff.support := by
  rw [mem_support_initialForm_iff]
  refine and_congr_right fun hα ↦ ?_
  rw [← le_minWeight_iff ⟨α, hα⟩]
  exact (minWeight_le hα).ge_iff_eq'

variable [Fintype K]

/-- On the lattice polytope of `S`, the weight `y ↦ ∑ᵢ νᵢ yᵢ` is at least the least weight
of `S`. -/
theorem minWeight_le_sum_mul {y : K → ℝ} (hy : y ∈ latticePolytope S) :
    (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i := by
  have hC : Convex ℝ {y : K → ℝ | (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i} := by
    have h := convex_halfSpace_le (𝕜 := ℝ) (negWeight ν).isLinear (-(minWeight ν S : ℝ))
    simpa using h
  refine (latticePolytope_subset_iff hC).2 (fun α hα ↦ ?_) hy
  rw [Set.mem_ofPred_eq, sum_mul_latticePoint]
  exact_mod_cast minWeight_le hα

/-- The lower face of the lattice polytope of `S` for `ν` is where the weight `y ↦ ∑ᵢ νᵢ yᵢ`
equals the least weight of `S`. -/
theorem mem_lowerFace_latticePolytope_iff {y : K → ℝ} :
    y ∈ lowerFace ν (latticePolytope S) ↔
      y ∈ latticePolytope S ∧ ∑ i, (ν i : ℝ) * y i = minWeight ν S := by
  rw [mem_lowerFace]
  refine and_congr_right fun hy ↦ ⟨fun h ↦ ?_, fun h z hz ↦ h ▸ minWeight_le_sum_mul hz⟩
  obtain ⟨α, hα, hαm⟩ := exists_weight_eq_minWeight ν (latticePolytope_nonempty_iff.1 ⟨y, hy⟩)
  refine le_antisymm ?_ (minWeight_le_sum_mul hy)
  have := h _ (latticePoint_mem_latticePolytope hα)
  rwa [sum_mul_latticePoint, hαm] at this

theorem isCompact_lowerFace_latticePolytope (ν : K → ℤ) (S : Finset (K →₀ ℤ)) :
    IsCompact (lowerFace ν (latticePolytope S)) :=
  (isExposed_lowerFace ν _).isCompact (isCompact_latticePolytope S)

end TauCeti
