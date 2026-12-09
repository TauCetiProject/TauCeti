/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Coordinates

/-!
# Frobenius-fixed points of the unipotent and Borel subgroups of a Chevalley datum

Let `D` be a Chevalley datum, `A` a commutative ring of exponential characteristic `p`, and
`f : B →+* A` a ring homomorphism whose range is the subring of `A` fixed by `x ↦ x ^ p ^ k`.
The points of `D` over `B` map onto the points over `A` fixed by the `p ^ k`-Frobenius
(`TauCeti.DynkinType.ChevalleyDatum.pointsMulEquivFixedSubgroupFrobenius`). This file shows
that the identification respects the positive unipotent subgroup `U` and the Borel subgroup
`B = U T`: the Frobenius-fixed points of `U(A)` and of `B(A)` are the images of `U(B)` and of
`B(B)`.

For `A` an algebraic closure of `ZMod p` and `B` the field with `q = p ^ k` elements these are
the equalities `U^F = U(𝔽_q)` and `B^F = B(𝔽_q)` for the Frobenius `F`: the unipotent and Borel
subgroups of the finite group of fixed points are those of the Chevalley datum over `𝔽_q`.

Both statements rest on uniqueness of coordinates. An element of `U(A)` is a product of positive
root elements in a fixed order with unique parameters, and the Frobenius raises each parameter
to its `p ^ k`-th power; an element of `B(A)` factors uniquely as `u T(s)`, and the Frobenius
preserves both factors.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_positivePoints_eq_inf_fixedSubgroup_frobenius`:
  the image of `U(B)` is the group of Frobenius-fixed points of `U(A)`.
* `TauCeti.DynkinType.ChevalleyDatum.map_borelSubgroup_eq_inf_fixedSubgroup_frobenius`:
  the image of `B(B)` is the group of Frobenius-fixed points of `B(A)`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapters 5 and 8.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {p k : ℕ} {A : Type v} [CommRing A] [ExpChar A p]
variable {B : Type w} [CommRing B] {f : B →+* A}

/-- **The fixed points of the unipotent subgroup are the unipotent subgroup over the fixed
ring.** If the range of `f : B →+* A` is the Frobenius-fixed subring of `A`, the image of the
positive unipotent subgroup `U(B)` is the group of Frobenius-fixed points of `U(A)`. -/
theorem map_positivePoints_eq_inf_fixedSubgroup_frobenius
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.positivePoints B).map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      D.positivePoints A ⊓ fixedSubgroup (D.frobenius p k A) := by
  classical
  refine le_antisymm (le_inf (D.map_positivePoints_le f) ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact D.map_mem_fixedSubgroup_frobenius hf.le g
  · rintro x ⟨hx, hfix⟩
    -- Write `x` as an ordered product over all positive roots; its parameters are unique.
    let l := (Finset.univ : Finset {γ // γ ∈ posRoots (t.rationalRootSystem ht)
      (t.rationalBase ht)}).toList
    have hl : l.Nodup := Finset.nodup_toList _
    have hall : ∀ γ, γ ∈ l := fun γ => Finset.mem_toList.mpr (Finset.mem_univ γ)
    obtain ⟨c, rfl⟩ := (D.mem_positivePoints_iff_exists_prod A hl hall x).mp hx
    -- The Frobenius raises each parameter to its `p ^ k`-th power, so each parameter is fixed.
    have hpow : D.positiveRootProduct l A (fun γ => c γ ^ p ^ k) =
        D.positiveRootProduct l A c := Subtype.ext <| by
      rw [coe_positiveRootProduct, coe_positiveRootProduct]
      refine Eq.trans ?_ (mem_fixedSubgroup.mp hfix)
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun γ _ =>
        (D.frobenius_rootSubgroupPoints p k A γ.val (c γ)).symm)
    have hc : ∀ γ, ∃ b : B, f b = c γ := fun γ => hf.ge
      (mem_frobeniusFixedSubring.mpr ((D.positiveRootProduct_inj l hl A).mp hpow γ (hall γ)))
    choose b hb using hc
    refine ⟨D.positiveRootProduct l B b, (D.positiveRootProduct l B b).property, ?_⟩
    rw [← coe_mapPositivePoints_apply, map_positiveRootProduct, coe_positiveRootProduct]
    exact congrArg List.prod (List.map_congr_left fun γ _ => by rw [Function.comp_apply, hb γ])

/-- **The fixed points of the Borel subgroup are the Borel subgroup over the fixed ring.** If
`f : B →+* A` is injective with range the Frobenius-fixed subring of `A`, the image of the Borel
subgroup of the points over `B` is the group of Frobenius-fixed points of the Borel subgroup of
the points over `A`. -/
theorem map_borelSubgroup_eq_inf_fixedSubgroup_frobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.borelSubgroup B).map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      D.borelSubgroup A ⊓ fixedSubgroup (D.frobenius p k A) := by
  refine le_antisymm (le_inf (D.map_borelSubgroup_le B f) ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact D.map_mem_fixedSubgroup_frobenius hf.le g
  · rintro x ⟨hx, hfix⟩
    obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff A).mp hx
    -- The Frobenius preserves both factors of `u T(s)`, and the factorization is unique.
    have hmul : D.frobenius p k A u * D.torusPoints A (s ^ p ^ k) = u * D.torusPoints A s := by
      rw [← frobenius_torusPoints, ← map_mul]
      exact mem_fixedSubgroup.mp hfix
    have hFu : D.frobenius p k A u ∈ D.positivePoints A := by
      rw [frobenius_def]
      exact D.map_positivePoints_le (iterateFrobenius A p k) ⟨u, hu, rfl⟩
    obtain ⟨hu', hs'⟩ := eq_and_eq_of_mul_torusPoints_eq hFu hu hmul
    -- Each fixed factor comes from the points over `B`.
    obtain ⟨u₀, hu₀, rfl⟩ : u ∈ (D.positivePoints B).map
        ((D.pointsPresentation B).map (D.pointsPresentation A) f) := by
      rw [D.map_positivePoints_eq_inf_fixedSubgroup_frobenius hf]
      exact ⟨hu, mem_fixedSubgroup.mpr hu'⟩
    obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ : D.torusPoints A s ∈ (D.torusPoints B).range.map
        ((D.pointsPresentation B).map (D.pointsPresentation A) f) := by
      rw [D.map_range_torusPoints_eq_inf_fixedSubgroup_frobenius hinj hf]
      exact ⟨⟨s, rfl⟩, (D.torusPoints_mem_fixedSubgroup_frobenius_iff p k A).mpr hs'⟩
    exact ⟨u₀ * D.torusPoints B s₀, (D.mem_borelSubgroup_iff B).mpr ⟨u₀, hu₀, s₀, rfl⟩,
      by rw [map_mul, hs₀]⟩

end TauCeti.DynkinType.ChevalleyDatum
