/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Reduced unions cut out by products

For a finite family of locally principal ideals defining integral closed subschemes, the
product cuts out the reduced union if no member contains another. This applies to sums of
integral Cartier divisors with pairwise incomparable ideals even where their supports meet.
The key step is that
taking the colon by the next factor fixes the intersection of the preceding ideals.

## References

* Hartshorne, *Algebraic Geometry*, Chapter II, §§3 and 6.
-/

public section

open AlgebraicGeometry
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {X : Scheme} {ι : Type*}

/-- A product vanishes on an integral closed subscheme precisely when one factor does. -/
theorem mul_le_iff_of_isIntegral (I J K : X.IdealSheafData) [IsIntegral I.subscheme] :
    J * K ≤ I ↔ J ≤ I ∨ K ≤ I := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hir : IsPreirreducible (I.support : Set X) := by
      rw [← range_subschemeι, ← Set.image_univ]
      exact PreirreducibleSpace.isPreirreducible_univ.image _ I.subschemeι.continuous.continuousOn
    have hs := support_antitone h
    rw [support_mul] at hs
    have hor : I.support ≤ J.support ∨ I.support ≤ K.support :=
      isPreirreducible_iff_isClosed_union_isClosed.mp hir _ _ J.support.isClosed
        K.support.isClosed hs
    rwa [le_support_iff_le_vanishingIdeal, le_support_iff_le_vanishingIdeal,
      I.vanishingIdeal_support_of_isReduced] at hor
  · rintro (h | h)
    · exact le_trans mul_le_left h
    · exact le_trans mul_le_right h

/-- The residual to a closed subscheme in an integral scheme is the whole integral scheme
if the closed subscheme does not contain it. -/
theorem colon_eq_self_of_not_le (I J : X.IdealSheafData) [IsIntegral I.subscheme]
    (h : ¬ J ≤ I) : I.colon J = I :=
  le_antisymm (((I.mul_le_iff_of_isIntegral _ _).mp (I.colon_mul_le J)).resolve_right h)
    (le_colon I J)

section
variable [Fintype ι] (J : ι → X.IdealSheafData)

/-- The factors cover the scheme cut out by their product. -/
theorem exists_mem_range_inclusion_prod (x : (∏ j, J j).subscheme) :
    ∃ i, x ∈ Set.range (inclusion (finset_prod_le_of_mem J (Finset.mem_univ i))) := by
  let D := ∏ j, J j
  have hx : D.subschemeι x ∈ (D.support : Set X) := by
    rw [← range_subschemeι]
    exact Set.mem_range_self x
  rw [coe_support_prod] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  rw [← range_subschemeι] at hi
  obtain ⟨y, hy⟩ := hi
  refine ⟨i, y, D.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]
  exact hy

end

variable (J : ι → X.IdealSheafData) (s : Finset ι)
    (hJ : ∀ i ∈ s, IsIntegral (J i).subscheme)
    (hc : ∀ i ∈ s, ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), (J i).ideal U = Ideal.span {a})
    (hn : (s : Set ι).Pairwise fun i j ↦ ¬ J i ≤ J j)

include hJ hc hn in
/-- The product of incomparable locally principal ideals of integral subschemes is their
intersection. No disjointness of the subschemes is needed. -/
theorem prod_eq_iInf_of_isIntegral :
    ∏ i ∈ s, J i = ⨅ i ∈ s, J i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsub : (s : Set ι) ⊆ ↑(insert i s : Finset ι) := fun _ h ↦ Finset.mem_insert_of_mem h
    have ih' := ih (fun j hj ↦ hJ j (hsub hj)) (fun j hj ↦ hc j (hsub hj)) (hn.mono hsub)
    have he : (⨅ j ∈ s, J j).colon (J i) = ⨅ j ∈ s, J j := by
      simp only [iInf_colon]
      refine iInf_congr fun j ↦ iInf_congr fun hj ↦ ?_
      have := hJ j (hsub hj)
      exact colon_eq_self_of_not_le _ _
        (hn (Finset.mem_insert_self i s) (hsub hj) (by rintro rfl; contradiction))
    rw [Finset.prod_insert hi, ih', Finset.iInf_insert, inf_comm,
      inf_eq_colon_mul _ _ (hc i (Finset.mem_insert_self i s)), he, mul_comm]

include hJ hc hn in
/-- A sum of integral locally principal closed subschemes with incomparable ideals is reduced. -/
theorem isReduced_subscheme_prod :
    IsReduced (∏ i ∈ s, J i).subscheme := by
  rw [isReduced_subscheme_iff_radical_eq, prod_eq_iInf_of_isIntegral J s hJ hc hn]
  refine le_antisymm (le_iInf₂ fun i hi ↦ ?_) (le_radical _)
  have := hJ i hi
  rw [← vanishingIdeal_support, ← (J i).vanishingIdeal_support_of_isReduced]
  exact vanishingIdeal_antimono (support_antitone (iInf₂_le i hi))

end AlgebraicGeometry.Scheme.IdealSheafData
