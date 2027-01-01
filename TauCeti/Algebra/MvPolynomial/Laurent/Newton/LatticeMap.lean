/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LowerFace
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Analysis.Convex.Exposed

/-!
# Laurent polynomials under integer matrices

An integer matrix with rows `A l`, `l ∈ K'`, and columns indexed by `K` acts on exponents by
`TauCeti.latticeMap A : ℤ^(K) → ℤ^(K')`, and so on Laurent polynomials by
`AddMonoidAlgebra.mapDomain (latticeMap A)`, the substitution of the monomial `∏ₗ yₗ ^ A l i` for
the variable `xᵢ`. This file describes the values, the initial forms and the Newton polytopes of
the polynomials so obtained. The weight of an exponent for a row vector `μ` after the substitution
is its weight for `μ * A` before it, so the last two are as expected as long as the substitution
does not identify two exponents of the polynomial.

This is so for the initial form `initialForm ν f` of a Laurent polynomial in `n + 1` variables when
the matrix with first row `ν` and further rows `A` is nonsingular: the exponents of the initial form
all have the same weight for `ν`, hence are told apart by `A`. So the initial system of a Laurent
system for `ν` can be written as a Laurent system in one variable less, whose Newton polytopes are
the images of the lower faces for `ν`.

## Main results

* `TauCeti.LaurentRing.aeval_mapDomain_latticeMap`: evaluation after the substitution.
* `TauCeti.LaurentRing.initialForm_mapDomain_latticeMap`: initial forms after the substitution.
* `TauCeti.LaurentRing.newtonPolytope_mapDomain_latticeMap`: Newton polytopes after the
  substitution.
* `TauCeti.LaurentRing.injOn_latticeMap_support_initialForm`: completing `ν` to a nonsingular
  matrix, the further rows tell the exponents of an initial form for `ν` apart.
* `TauCeti.LaurentRing.newtonPolytope_mapDomain_latticeMap_initialForm`: the Newton polytope of the
  initial form of `f` for `ν`, in the variables of such a completion, is the image of the lower face
  for `ν` of the Newton polytope of `f`.
* `TauCeti.finrank_vectorSpan_image_realLatticeMap`: that map preserves the dimension of every
  subset of a lower face for `ν`.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  §3.4.
-/

public section

open AddMonoidAlgebra Matrix Module

namespace TauCeti

variable {K K' : Type*} [Fintype K]

namespace LaurentRing

/-- The lattice point of the image of an exponent under an integer matrix is the image of its
lattice point. -/
@[simp]
theorem latticePoint_latticeMap [Finite K'] (A : K' → K → ℤ) (α : K →₀ ℤ) :
    latticePoint (latticeMap A α) = realLatticeMap A (latticePoint α) := by
  ext l
  simp

/-- The weight for `μ` of the image of an exponent under an integer matrix `A` is the weight of the
exponent for the row vector `μ * A`. -/
theorem weight_latticeMap [Fintype K'] (A : K' → K → ℤ) (μ : K' → ℤ) (α : K →₀ ℤ) :
    Finsupp.weight μ (latticeMap A α) = Finsupp.weight (μ ᵥ* Matrix.of A) α := by
  have h := sum_mul_realLatticeMap A μ (latticePoint α)
  rw [← latticePoint_latticeMap, sum_mul_latticePoint, sum_mul_latticePoint] at h
  exact_mod_cast h

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation at `x` after the substitution `xᵢ ↦ ∏ₗ yₗ ^ A l i` is evaluation at the point with
coordinates `∏ₗ xₗ ^ A l i`. -/
theorem aeval_mapDomain_latticeMap [Fintype K'] {S : Type*} [CommSemiring S] [Algebra R S]
    (A : K' → K → ℤ) (x : K' → Sˣ) (f : LaurentRing R K) :
    aeval x (mapDomain (latticeMap A) f) = aeval (fun i ↦ ∏ l, x l ^ A l i) f := by
  classical
  refine DFunLike.congr_fun (aeval_unique
    ((aeval (R := R) x).comp (mapDomainAlgHom R R (latticeMap A))) _ fun i ↦ ?_) f
  have h : (latticeMap A (Finsupp.single i 1)).prod (fun l n ↦ x l ^ n) = ∏ l, x l ^ A l i := by
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp [Finsupp.single_apply]
  simp [X_def, h]

variable {f : LaurentRing R K} {A : K' → K → ℤ}

/-- If an integer matrix `A` tells the exponents of `f` apart, the initial form for `μ` of the
Laurent polynomial `f(∏ₗ yₗ ^ A l i)` is obtained in the same way from the initial form of `f` for
the row vector `μ * A`. -/
theorem initialForm_mapDomain_latticeMap [Fintype K']
    (hA : Set.InjOn (latticeMap A) f.coeff.support) (μ : K' → ℤ) :
    initialForm μ (mapDomain (latticeMap A) f) =
      mapDomain (latticeMap A) (initialForm (μ ᵥ* Matrix.of A) f) := by
  classical
  have hsupp : (mapDomain (latticeMap A) f).coeff.support =
      f.coeff.support.image (latticeMap A) := by
    rw [coeff_mapDomain, Finsupp.mapDomain_support_of_injOn _ hA]
  ext β
  by_cases hβ : β ∈ f.coeff.support.image (latticeMap A)
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    have hsub : ((initialForm (μ ᵥ* Matrix.of A) f).coeff.support : Set (K →₀ ℤ)) ⊆
        f.coeff.support := mod_cast support_initialForm_subset
    rw [coeff_initialForm, hsupp, coeff_mapDomain, coeff_mapDomain,
      Finsupp.mapDomain_apply' _ _ subset_rfl hA hα, Finsupp.mapDomain_apply' _ _ hsub hA hα,
      coeff_initialForm]
    simp only [Finset.forall_mem_image, weight_latticeMap]
  · rw [Finsupp.notMem_support_iff.1 fun h ↦ hβ (hsupp ▸ support_initialForm_subset h),
      coeff_mapDomain, Finsupp.notMem_support_iff.1 fun h ↦
        hβ (Finset.image_mono _ support_initialForm_subset (Finsupp.mapDomain_support h))]

/-- If an integer matrix `A` tells the exponents of `f` apart, the Newton polytope of the Laurent
polynomial `f(∏ₗ yₗ ^ A l i)` is the image under `A` of the Newton polytope of `f`. -/
theorem newtonPolytope_mapDomain_latticeMap [Finite K']
    (hA : Set.InjOn (latticeMap A) f.coeff.support) :
    AddMonoidAlgebra.newtonPolytope (mapDomain (latticeMap A) f) =
      realLatticeMap A '' AddMonoidAlgebra.newtonPolytope f := by
  classical
  rw [AddMonoidAlgebra.newtonPolytope_def, AddMonoidAlgebra.newtonPolytope_def,
    LinearMap.image_convexHull, coeff_mapDomain, Finsupp.mapDomain_support_of_injOn _ hA,
    Finset.coe_image, Set.image_image, Set.image_image]
  simp

end CommSemiring

end LaurentRing

/-! ### Completions of a weight vector -/

section Completion

variable {n : ℕ} {ν : Fin (n + 1) → ℤ} {A : Fin n → Fin (n + 1) → ℤ}

/-- If `ν` is completed by the rows `A` to a nonsingular matrix, a vector on which `ν` and all the
rows `A l` vanish is zero. -/
private theorem eq_zero_of_forall_sum_mul_eq_zero {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0) {y : Fin (n + 1) → S}
    (hν : ∑ i, (ν i : S) * y i = 0) (hy : ∀ l, ∑ i, (A l i : S) * y i = 0) : y = 0 := by
  have hdet : ((Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).map
      (Int.castRingHom S)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using hA
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun l ↦ ?_)
  refine Fin.cases ?_ (fun l ↦ ?_) l
  · simpa [Matrix.mulVec, dotProduct] using hν
  · simpa [Matrix.mulVec, dotProduct] using hy l

/-- If `ν` is completed by the rows `A` to a nonsingular matrix, then `A` tells the exponents of the
initial form for `ν` of a Laurent polynomial apart, all of them having the same weight for `ν`. -/
theorem LaurentRing.injOn_latticeMap_support_initialForm {R : Type*} [CommSemiring R]
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0)
    (f : LaurentRing R (Fin (n + 1))) :
    Set.InjOn (latticeMap A) (initialForm ν f).coeff.support := by
  intro α hα β hβ h
  have hw := weight_eq_of_mem_support_initialForm (Finset.mem_coe.1 hα) (Finset.mem_coe.1 hβ)
  rw [← sub_eq_zero, ← map_sub] at hw h
  refine sub_eq_zero.1 (DFunLike.coe_injective ?_)
  refine eq_zero_of_forall_sum_mul_eq_zero (S := ℤ) hA ?_ fun l ↦ ?_
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
    simpa [mul_comm] using hw
  · simpa [mul_sub] using DFunLike.congr_fun h l

/-- Let `ν` be completed by the rows `A` to a nonsingular matrix. The Newton polytope of the initial
form of `f` for `ν`, written in `n` variables through `A`, is the image under `A` of the lower face
for `ν` of the Newton polytope of `f`. -/
theorem LaurentRing.newtonPolytope_mapDomain_latticeMap_initialForm {R : Type*} [CommSemiring R]
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0)
    (f : LaurentRing R (Fin (n + 1))) :
    AddMonoidAlgebra.newtonPolytope (mapDomain (latticeMap A) (initialForm ν f)) =
      realLatticeMap A '' lowerFace ν (AddMonoidAlgebra.newtonPolytope f) := by
  rw [newtonPolytope_mapDomain_latticeMap (injOn_latticeMap_support_initialForm hA f),
    lowerFace_newtonPolytope]

/-- If `ν` is completed by the rows `A` to a nonsingular matrix, the map of `A` preserves the
dimension of every subset of a lower face for `ν`. -/
theorem finrank_vectorSpan_image_realLatticeMap
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0)
    {F S : Set (Fin (n + 1) → ℝ)} (hF : F ⊆ lowerFace ν S) :
    finrank ℝ (vectorSpan ℝ (realLatticeMap A '' F)) = finrank ℝ (vectorSpan ℝ F) := by
  have hker : vectorSpan ℝ F ≤ LinearMap.ker (negWeight ν).toLinearMap := by
    rw [← direction_affineSpan]
    exact (AffineSubspace.direction_le (affineSpan_mono ℝ hF)).trans
      ((negWeight ν).direction_affineSpan_le_ker_of_eq_toExposed (lowerFace_eq_toExposed ν S))
  have hinj : Function.Injective ((realLatticeMap A).submoduleMap (vectorSpan ℝ F)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext ?_
    refine eq_zero_of_forall_sum_mul_eq_zero hA ?_ fun l ↦ ?_
    · simpa using hker v.property
    · simpa using congrFun (congrArg Subtype.val hv) l
  have himage : vectorSpan ℝ (realLatticeMap A '' F) =
      (vectorSpan ℝ F).map (realLatticeMap A) :=
    ((realLatticeMap A).toAffineMap.map_vectorSpan (s := F)).symm
  rw [himage]
  exact (LinearEquiv.ofBijective _ ⟨hinj, LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm

end Completion

end TauCeti
