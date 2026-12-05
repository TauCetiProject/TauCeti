/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strata
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Intersection weights of a strict normal crossings boundary

For an indexed family of prime divisors forming a strict normal crossings boundary on a
locally factorial projective surface, the off-diagonal entries of `Chow.primeIntersectionMatrix`
are the sums of residue degrees of the crossing points. Over an algebraically closed field they
count the crossing points, so two components meeting at several points give the corresponding
edge multiplicity in the boundary graph. The diagonal entries record the self-intersections.
If a boundary divisor is orthogonal to its components, the crossing numbers and the vertex
multiplicities determine these self-intersections.

## References

* Adapted from [QPainleve's calculation of the intersection numbers of nodal divisor components
  (Apache-2.0)](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/NodalIntersection.lean).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] {C : X.SNCData}

local notation "I(" q ")" => vanishingIdeal (Closeds.mk (closure {(q : X)}) isClosed_closure)

section Pair

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  (p : C.ι → CodimensionOnePoint X)

omit [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [IsLocallyNoetherian X]
  [∀ x : X, IsDomain (X.presheaf.stalk x)] in
/-- Prime components of a transverse datum with distinct indices have distinct generic points. -/
private theorem ne_of_isTransverse (hC : C.IsTransverse) {i j : C.ι} (hij : i ≠ j)
    (hi : C.comp i = I(p i)) (hj : C.comp j = I(p j)) : p i ≠ p j := fun h ↦ by
  have hbot := hC.support_eq_bot_of_comp_eq hij (by rw [hi, hj, h])
  have hmem : (p i : X) ∈ ((C.comp i).support : Set X) := by
    simpa only [hi, coe_support_vanishingIdeal, Closeds.coe_mk] using subset_closure rfl
  simp [hbot] at hmem

/-- Each crossing of two distinct prime components of a strict normal crossings datum on a
projective surface contributes its residue degree to their intersection number. -/
theorem primeIntersectionMatrix_eq_finsum_residueDegree_of_isTransverse
    (hdim : topologicalKrullDim X ≤ 2) (hC : C.IsTransverse)
    {i j : C.ι} (hij : i ≠ j) (hi : C.comp i = I(p i)) (hj : C.comp j = I(p j)) :
    primeIntersectionMatrix k p i j =
      ∑ᶠ x ∈ closure {(p i : X)} ∩ closure {(p j : X)},
        ((X ↘ Spec (.of k)).residueDegree x : ℤ) := by
  have hI := isEffectiveCartier_vanishingIdeal_closure_singleton (p i).property
  have hJ := isEffectiveCartier_vanishingIdeal_closure_singleton (p j).property
  have hIJ := hI.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne
    (ne_of_isTransverse p hC hij hi hj).symm
  rw [primeIntersectionMatrix_apply, LineBundleClass.primeDivisorClass_def,
    LineBundleClass.primeDivisorClass_def,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_stalkIdeal_sup_eq_maximalIdeal
      k hI hJ (hJ.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hdim)) hIJ]
  · simp only [support_sup, Closeds.coe_inf, coe_support_vanishingIdeal, Closeds.coe_mk]
  · intro x
    simpa only [hi, hj] using hC.stalkIdeal_sup_eq_maximalIdeal hdim hij (x := x)

/-- Over an algebraically closed field the off-diagonal entries of the intersection matrix of
strict normal crossings prime components count their crossing points. -/
theorem primeIntersectionMatrix_eq_ncard_of_isTransverse [IsAlgClosed k]
    (hdim : topologicalKrullDim X ≤ 2) (hC : C.IsTransverse)
    {i j : C.ι} (hij : i ≠ j) (hi : C.comp i = I(p i)) (hj : C.comp j = I(p j)) :
    primeIntersectionMatrix k p i j =
      ((closure {(p i : X)} ∩ closure {(p j : X)}).ncard : ℤ) := by
  have hI := isEffectiveCartier_vanishingIdeal_closure_singleton (p i).property
  have hJ := isEffectiveCartier_vanishingIdeal_closure_singleton (p j).property
  rw [primeIntersectionMatrix_eq_finsum_residueDegree_of_isTransverse k p hdim hC hij hi hj]
  refine (X ↘ Spec (.of k)).finsum_mem_natCast_residueDegree_eq_ncard fun x hx ↦
    isClosed_singleton_of_mem_support_sup
      (hJ.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hdim))
      (hI.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne
        (ne_of_isTransverse p hC hij hi hj).symm) ?_
  simpa only [support_sup, ← SetLike.mem_coe, Closeds.coe_inf, coe_support_vanishingIdeal,
    Closeds.coe_mk] using hx

end Pair

open scoped Classical in
/-- If a divisor meets each of its components with intersection number zero, the self-intersection
of a component multiplied by its coefficient is minus the residue-degree-weighted sum of its
crossings with the other components. -/
theorem primeIntersectionMatrix_apply_self_mul_eq_neg_sum_finsum_residueDegree [IsIntegral X]
    [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (hC : C.IsTransverse) {Y : SchemeWeilDivisor X}
    (e : C.ι ≃ Y.support) (hp : ∀ i, C.comp i = I((e i).val))
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) (i : C.ι) :
    primeIntersectionMatrix k (fun j ↦ (e j).val) i i * Y (e i).val =
      - ∑ j ∈ Finset.univ.erase i,
        (∑ᶠ x ∈ closure {((e i).val : X)} ∩ closure {((e j).val : X)},
          ((X ↘ Spec (.of k)).residueDegree x : ℤ)) * Y (e j).val := by
  classical
  have hrow := congrFun (primeIntersectionMatrix_mulVec_eq_zero k hdim hY) (e i)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  have hsum : ∑ j : C.ι,
      primeIntersectionMatrix k (fun j ↦ (e j).val) i j * Y (e j).val = 0 := by
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).trans hrow
    simp only [primeIntersectionMatrix_apply]
  have hoff : ∑ j ∈ Finset.univ.erase i,
      primeIntersectionMatrix k (fun j ↦ (e j).val) i j * Y (e j).val =
      ∑ j ∈ Finset.univ.erase i,
        (∑ᶠ x ∈ closure {((e i).val : X)} ∩ closure {((e j).val : X)},
          ((X ↘ Spec (.of k)).residueDegree x : ℤ)) * Y (e j).val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h := primeIntersectionMatrix_eq_finsum_residueDegree_of_isTransverse k
      (fun j ↦ (e j).val) hdim hC (Finset.ne_of_mem_erase hj).symm (hp i) (hp j)
    exact congrArg (· * Y (e j).val) h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hoff] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

open scoped Classical in
/-- Over an algebraically closed field, if a divisor meets each of its components with
intersection number zero, the self-intersection of a component multiplied by its coefficient is
minus the crossing-number-weighted sum with the other components. -/
theorem primeIntersectionMatrix_apply_self_mul_eq_neg_sum_ncard [IsAlgClosed k] [IsIntegral X]
    [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (hC : C.IsTransverse) {Y : SchemeWeilDivisor X}
    (e : C.ι ≃ Y.support) (hp : ∀ i, C.comp i = I((e i).val))
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) (i : C.ι) :
    primeIntersectionMatrix k (fun j ↦ (e j).val) i i * Y (e i).val =
      - ∑ j ∈ Finset.univ.erase i,
        ((closure {((e i).val : X)} ∩ closure {((e j).val : X)}).ncard : ℤ) * Y (e j).val := by
  rw [primeIntersectionMatrix_apply_self_mul_eq_neg_sum_finsum_residueDegree k hdim hC e hp hY i]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij := (Finset.ne_of_mem_erase hj).symm
  rw [← primeIntersectionMatrix_eq_finsum_residueDegree_of_isTransverse k
    (fun j ↦ (e j).val) hdim hC hij (hp i) (hp j),
    primeIntersectionMatrix_eq_ncard_of_isTransverse k
      (fun j ↦ (e j).val) hdim hC hij (hp i) (hp j)]

end TauCeti.AlgebraicGeometry.Chow
