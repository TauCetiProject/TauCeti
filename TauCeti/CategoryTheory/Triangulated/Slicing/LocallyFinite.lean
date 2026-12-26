/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.StrictSubobject
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure

/-!
# Locally finite slicings

A slicing `s` of a triangulated category is *locally finite* (Bridgeland, Definition 5.7) when there
is `η` with `0 < η < 1/2` such that for every real `t` the subcategory `P((t - η, t + η))` is of
finite length. Here lengths are taken in the abelian heart `P((t - 1/2, t + 1/2])` of the
t-structure `s.tStructure (t - 1/2)`, with respect to its short exact sequences whose three terms
all lie in `P((t - η, t + η))`. For `E` in `P((t - η, t + η))` these sequences give the strict
subobjects of `E`, the subobjects `A` with `A` and `E / A` in `P((t - η, t + η))`
(`CategoryTheory.ObjectProperty.strictSubobjects`), and `E` has finite length when they satisfy both
chain conditions (`CategoryTheory.ObjectProperty.strictFiniteLength`).

For strict subobjects `A ≤ B` of `E`, the quotient `B / A` is again in `P((t - η, t + η))`
(`TauCeti.Slicing.interval_cokernel_ofLE`). So each step `A ⟶ B ⟶ B / A` of a chain of strict
subobjects is itself one of these short exact sequences.

If the condition holds for `η`, it holds for every smaller `η`
(`TauCeti.Slicing.IsLocallyFinite.exists_forall_le_strictFiniteLength`), and the objects of each
slice `P(φ)` have finite length with respect to the short exact sequences of the heart with terms in
`P(φ)` (`TauCeti.Slicing.IsLocallyFinite.strictFiniteLength_P`).

## Main definitions

* `TauCeti.Slicing.IsLocallyFinite`: locally finite slicings.

## Main results

* `TauCeti.Slicing.IsLocallyFinite.exists_forall_le_strictFiniteLength`: the condition for all
  small `η`.
* `TauCeti.Slicing.IsLocallyFinite.strictFiniteLength_P`: finite length in the slices.

## Implementation notes

Bridgeland's definition speaks of the quasi-abelian category `P((t - η, t + η))` and its strict
short exact sequences. By his Lemma 4.3 these are the short exact sequences of the heart
`P((t - 1/2, t + 1/2])` with all terms in `P((t - η, t + η))`. The definition here is stated through
the heart, so that it does not need the quasi-abelian structure. It asks for `η < 1/2`, so that
`P((t - η, t + η))` lies in the heart `P((t - 1/2, t + 1/2])`; how small `η` is does not matter,
since the condition passes to every smaller `η`
(`TauCeti.Slicing.IsLocallyFinite.exists_forall_le_strictFiniteLength`).

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §4 and Definition 5.7.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C)

/-- A slicing `s` is locally finite (Bridgeland, Definition 5.7) when there is `η ∈ (0, 1/2)` such
that for every real `t`, every object `E` of `P((t - η, t + η))` has finite length with respect to
the short exact sequences of the abelian heart `P((t - 1/2, t + 1/2])` of `s.tStructure (t - 1/2)`
with all terms in `P((t - η, t + η))`: the subobjects `A` of `E` in the heart with `A` and `E / A`
in `P((t - η, t + η))` satisfy both chain conditions. -/
def IsLocallyFinite : Prop :=
  ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ (t : ℝ) (E : (s.tStructure (t - 1 / 2)).heart.FullSubcategory),
    s.interval (Ioo (t - η) (t + η)) E.obj →
      ((s.interval (Ioo (t - η) (t + η))).inverseImage
        (s.tStructure (t - 1 / 2)).heart.ι).strictFiniteLength E

variable {s}

/-- The definition of a locally finite slicing. -/
lemma isLocallyFinite_iff :
    s.IsLocallyFinite ↔ ∃ η ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ (t : ℝ) (E : (s.tStructure (t - 1 / 2)).heart.FullSubcategory),
        s.interval (Ioo (t - η) (t + η)) E.obj →
          ((s.interval (Ioo (t - η) (t + η))).inverseImage
            (s.tStructure (t - 1 / 2)).heart.ι).strictFiniteLength E :=
  Iff.rfl

/-- In the heart of `s.tStructure a`, for sets of phases `I ⊆ J`, an object of finite length with
respect to the short exact sequences with terms in `P(J)` has finite length with respect to those
with terms in `P(I)`. -/
theorem strictFiniteLength_interval_of_subset {I J : Set ℝ} (h : I ⊆ J) {a : ℝ}
    {E : (s.tStructure a).heart.FullSubcategory}
    (hE : ((s.interval J).inverseImage (s.tStructure a).heart.ι).strictFiniteLength E) :
    ((s.interval I).inverseImage (s.tStructure a).heart.ι).strictFiniteLength E :=
  strictFiniteLength_antitone (inverseImage_monotone (s.interval_mono h) _) _ hE

namespace IsLocallyFinite

/-- For a locally finite slicing the finite length condition holds for all sufficiently small `η`,
and for all objects of the hearts. -/
theorem exists_forall_le_strictFiniteLength (h : s.IsLocallyFinite) :
    ∃ η₀ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ≤ η₀,
      ∀ (t : ℝ) (E : (s.tStructure (t - 1 / 2)).heart.FullSubcategory),
        ((s.interval (Ioo (t - η) (t + η))).inverseImage
          (s.tStructure (t - 1 / 2)).heart.ι).strictFiniteLength E := by
  obtain ⟨η₀, hη₀, h⟩ := h
  refine ⟨η₀, hη₀, fun η hη t E ↦ strictFiniteLength_interval_of_subset
    (Ioo_subset_Ioo (sub_le_sub_left hη t) (add_le_add_right hη t)) ?_⟩
  by_cases hE : s.interval (Ioo (t - η₀) (t + η₀)) E.obj
  · exact h t E hE
  · exact strictFiniteLength_of_not_prop (by simpa using hE)

/-- For a locally finite slicing, every object of the slice `P(φ)` has finite length with respect to
the short exact sequences of the heart `P((φ - 1/2, φ + 1/2])` with all terms in `P(φ)`. The same
holds for the other objects of the heart, which are in no such sequence as the middle term. -/
theorem strictFiniteLength_P (h : s.IsLocallyFinite) (φ : ℝ)
    (E : (s.tStructure (φ - 1 / 2)).heart.FullSubcategory) :
    ((s.P φ).inverseImage (s.tStructure (φ - 1 / 2)).heart.ι).strictFiniteLength E := by
  obtain ⟨η, ⟨hη, -⟩, h⟩ := h.exists_forall_le_strictFiniteLength
  have hφ : φ ∈ Ioo (φ - η) (φ + η) := ⟨sub_lt_self φ hη, lt_add_of_pos_right φ hη⟩
  rw [← s.interval_singleton φ]
  exact strictFiniteLength_interval_of_subset (singleton_subset_iff.2 hφ) (h η le_rfl φ E)

end IsLocallyFinite

end TauCeti.Slicing
