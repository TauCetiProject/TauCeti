/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Basic
public import TauCeti.NumberTheory.WeilNumber.GradedPure
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer

/-!
# Global weight patterns

Let `G = Spec H` be an affine group over an algebraically closed field `k` of characteristic zero,
and let `γ, γ' ∈ G(k)`. In the motivating example, `γ` and `γ'` are the images of Frobenius elements
at two places of a global function field, with residue fields of `q` and `q'` elements, under a
parameter with values in `G`. A representation of `G` then defines a lisse sheaf on a curve. If the
sheaf is mixed with integral weights, it has a finite increasing filtration by subsheaves, the
weight filtration, whose graded pieces are punctually pure: the Frobenius elements at all places are
pure on the graded piece of index `a`, of the same weight `w + a`.

Assume that this holds for the sheaf of **one** faithful representation `V`: there is a finite
increasing filtration `F` of `V` with both `γ`, relative to `q`, and `γ'`, relative to `q'`, pure of
weight `w` on its graded pieces (`TauCeti.IsGradedPure`). Then the same is true on **every**
finite-dimensional representation `M` of `G`, for the filtration of `M` by the weights of `γ`. This
filtration is also the one by the weights of `γ'`, and it is preserved by every point of `G(k)` that
preserves `F`, such as the image of the Weil group of the curve. In particular `γ` and `γ'` have the
same weights on `M`, with the same multiplicities: these multiplicities, the ranks of the graded
pieces, form the **global weight pattern**.

The proof does not use the sheaves of the other representations. The increasing filtration by the
weights of `γ` is the filtration of the opposite of the weight cocharacter of `γ`
(`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`), and the filtration of a cocharacter on one
faithful representation determines its filtrations and its weight multiplicities on all
representations, and its dynamic parabolic.

## Main results

* `TauCeti.HopfAlgebra.biSup_weightPart_eq_of_isGradedPure`: the filtrations by the weights of `γ`
  and of `γ'` agree on every representation.
* `TauCeti.HopfAlgebra.isGradedPure_biSup_weightPart_of_isGradedPure`: `γ'` is pure on the graded
  pieces of the filtration by the weights of `γ`.
* `TauCeti.HopfAlgebra.mapsTo_biSup_weightPart_of_isGradedPure`: a point that preserves `F`
  preserves the filtration by the weights of `γ` on every representation.
* `TauCeti.HopfAlgebra.weightMultiset_eq_of_isGradedPure`: `γ` and `γ'` have the same weights on
  every representation.
* `TauCeti.HopfAlgebra.exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure`: the weight
  cocharacters of `γ` and `γ'` are conjugate by a rational point.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.4, Proposition 2.7, and §10.1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.2 and 3.4.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Module

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V] {q q' : ℝ}
  {γ γ' : WithConv (H →ₐ[k] k)}

variable [FiniteDimensional k V] {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V}

/-- If `γ` is pure of weight `w` on the graded pieces of a finite increasing filtration `F` of a
representation, then the opposite of its weight cocharacter has the filtration `F` there, up to the
sign and a shift of the index. -/
theorem IsMixedPoint.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure
    (hγ : IsMixedPoint q γ) (hF : Monotone F) (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ)) (a : ℤ) :
    hγ.weightCocharacter.oppositeCocharacter.weightFiltration V a = F (-a - w) := by
  rw [hγ.weightFiltration_oppositeCocharacter_weightCocharacter,
    h.eq_biSup_weightPart hF ha₀ hb₀, add_sub_cancel]

variable (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
  (hb₀ : F b₀ = ⊤)
  (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
include hV hF ha₀ hb₀ h

/-- **The points that preserve the weight filtration of a faithful representation preserve that of
every representation.** Let `γ` be pure of weight `w` on the graded pieces of a finite increasing
filtration `F` of a faithful representation, and let `g` preserve `F`. Then `g` preserves the
filtration of every finite-dimensional representation by the weights of `γ`. -/
theorem mapsTo_biSup_weightPart_of_isGradedPure {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ a, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g) (F a) (F a))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (a : ℤ) :
    Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) M g)
      ↑(⨆ n ≤ a, weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ))
      ↑(⨆ n ≤ a, weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ)) := by
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, and the identity preserves everything.
    have := hV.subsingleton_points k
    simp [Subsingleton.elim g 1, Set.MapsTo]
  have hγ := h.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hP : g ∈ parabolic k hγ.weightCocharacter.oppositeCocharacter := by
    rw [hV.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration]
    intro b
    rw [hγ.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure hF ha₀ hb₀ h]
    exact hg _
  have hM := map_weightFiltration_basePointsRepresentation_of_mem_parabolic _ M hP (-a)
  rw [hγ.weightFiltration_oppositeCocharacter_weightCocharacter, neg_neg] at hM
  exact Submodule.map_le_iff_le_comap.mp hM.le

variable
  (h' : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ'))
include h'

omit hV in
/-- Points pure of the same weight on the graded pieces of one finite increasing filtration of a
representation have weight cocharacters whose opposites have the same filtration there. -/
private theorem weightFiltration_oppositeCocharacter_weightCocharacter_eq
    (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ') (a : ℤ) :
    hγ.weightCocharacter.oppositeCocharacter.weightFiltration V a =
      hγ'.weightCocharacter.oppositeCocharacter.weightFiltration V a := by
  rw [hγ.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure hF ha₀ hb₀ h,
    hγ'.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure hF ha₀ hb₀ h']

/-- **The weight cocharacters at two places are conjugate.** If `γ` and `γ'` are pure of the same
weight on the graded pieces of one finite increasing filtration of a faithful representation,
relative to `q` and `q'` respectively, then a rational point conjugates the weight cocharacter of
`γ` to that of `γ'`. -/
theorem exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure
    (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ') :
    ∃ x, hγ.weightCocharacter.conjCocharacter x = hγ'.weightCocharacter := by
  obtain ⟨x, -, hx⟩ := (hV.exists_mem_parabolic_conjCocharacter_eq_iff_weightFiltration_eq _ _).mpr
    (weightFiltration_oppositeCocharacter_weightCocharacter_eq hF ha₀ hb₀ h h' hγ hγ')
  rw [← oppositeCocharacter_conjCocharacter] at hx
  exact ⟨x, by simpa using congrArg oppositeCocharacter hx⟩

/-- **The weight filtration is the same at all places.** If `γ` and `γ'` are pure of the same weight
`w` on the graded pieces of one finite increasing filtration of a faithful representation, relative
to `q > 1` and `q' > 1` respectively, then the filtrations of every finite-dimensional
representation by the weights of `γ` and by the weights of `γ'` agree. -/
theorem biSup_weightPart_eq_of_isGradedPure (hq : 1 < q) (hq' : 1 < q') (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (a : ℤ) :
    ⨆ n ≤ a, weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) =
      ⨆ n ≤ a, weightPart q' n (Comodule.basePointsRepresentation (R := k) (H := H) M γ') := by
  have hγ := h.isMixedPoint_of_isFaithful_of_monotone hV hq hF ha₀ hb₀
  have hγ' := h'.isMixedPoint_of_isFaithful_of_monotone hV hq' hF ha₀ hb₀
  have hM := hV.weightFiltration_eq_of_forall_weightFiltration_eq
    (weightFiltration_oppositeCocharacter_weightCocharacter_eq hF ha₀ hb₀ h h' hγ hγ') M (-a)
  rwa [hγ.weightFiltration_oppositeCocharacter_weightCocharacter,
    hγ'.weightFiltration_oppositeCocharacter_weightCocharacter, neg_neg] at hM

/-- **One faithful representation with a weight filtration gives all of them one.** If `γ` and `γ'`
are pure of the same weight on the graded pieces of one finite increasing filtration of a faithful
representation, then on every finite-dimensional representation `γ'` is pure on the graded pieces of
the filtration by the weights of `γ`: it has weight `a` on the piece of index `a`. -/
theorem isGradedPure_biSup_weightPart_of_isGradedPure (hq : 1 < q) (hq' : 1 < q') (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsGradedPure q' 0
      (fun a ↦ ⨆ n ≤ a, weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ))
      (Comodule.basePointsRepresentation (R := k) (H := H) M γ') := by
  simp only [biSup_weightPart_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hq hq' M]
  simpa only [zero_add] using
    isGradedPure_biSup_le (w := 0) (fun _ ↦ weightPart_le_comap) fun _ ↦ isPure_restrict_weightPart

/-- **The global weight pattern.** If `γ` and `γ'` are pure of the same weight on the graded pieces
of one finite increasing filtration of a faithful representation, relative to `q` and `q'`
respectively, then `γ` and `γ'` have the same weights, with multiplicity, on every
finite-dimensional representation. -/
theorem weightMultiset_eq_of_isGradedPure (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M] :
    weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ) =
      weightMultiset q' (Comodule.basePointsRepresentation (R := k) (H := H) M γ') := by
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, and all weights of the identity are zero.
    have := hV.subsingleton_points k
    rw [Subsingleton.elim γ 1, Subsingleton.elim γ' 1, map_one, weightMultiset_one,
      weightMultiset_one]
  have hγ := h.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hγ' := h'.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  ext n
  have hn := hV.finrank_cocharacterWeightSpace_eq_of_forall_weightFiltration_eq
    (weightFiltration_oppositeCocharacter_weightCocharacter_eq hF ha₀ hb₀ h h' hγ hγ') M (-n)
  rwa [cocharacterWeightSpace_oppositeCocharacter, cocharacterWeightSpace_oppositeCocharacter,
    neg_neg, ← hγ.count_weightMultiset_eq_finrank, ← hγ'.count_weightMultiset_eq_finrank] at hn

end HopfAlgebra

end TauCeti
