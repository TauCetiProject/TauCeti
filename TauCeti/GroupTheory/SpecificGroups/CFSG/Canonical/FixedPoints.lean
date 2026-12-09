/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.GraphFixedPoints
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Graph.Points
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius

/-!
# Fixed points of the Frobenius and Steinberg maps on the canonical ambient group

For a valid Lie-type index `d` with Dynkin type `t`, characteristic `p` and field order
`q = p ^ e`, the canonical ambient group is the group of points of the simply connected Chevalley
group scheme `G_sc(t)` over the algebraic closure `K` of the prime field. This file identifies
the fixed points of its Frobenius and Steinberg maps with groups of points over finite fields.

For the `q`-power Frobenius the fixed points are the rational points: the chosen embedding of
the field with `q` elements into `K` induces an isomorphism `G_sc(t)(𝔽_q) ≃* G_sc(t)(K)^{Frob_q}`.
This is the finite-field model of the fixed points of an ordinary index on the canonical carrier.

For an ordinary or graph-twisted index with twist order `r`, the canonical Steinberg map is
`F = γ_σ ∘ Frob_q` and `F ^ r = Frob_{q ^ r}`. Its fixed points are therefore points over the
field with `q ^ r` elements, and they are the fixed points of the same graph–Frobenius map on
`G_sc(t)(B)` for every ring `B` embedded in `K` whose image contains that field. For `B` the
field with `q ^ r` elements this is the model of the twisted group inside the finite group
`G_sc(t)(𝔽_{q ^ r})`, as `SU_n(q)` sits in `SL_n(𝔽_{q²})`. In both cases the fixed points form a
finite group.

No comparison with the represented family carriers is made here, and no generation theorem
for the canonical ambient group is used.

## Main definitions

* `TauCeti.ValidLieTypeIndex.chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius`: the
  isomorphism `G_sc(t)(𝔽_q) ≃* G_sc(t)(K)^{Frob_q}`.
* `TauCeti.GraphTwistedIndex.canonicalSteinbergFixedMulEquiv`: the isomorphism from the fixed
  points of the graph–Frobenius map over a ring containing `𝔽_{q ^ r}` onto the fixed points of
  the canonical Steinberg map.

## Main results

* `TauCeti.ValidLieTypeIndex.finite_fixedSubgroup_canonicalFrobenius`: the fixed points of every
  nontrivial canonical Frobenius form a finite group.
* `TauCeti.GraphTwistedIndex.fixedSubgroup_canonicalSteinberg_le`: the fixed points of the
  canonical Steinberg map are fixed by the `q ^ r`-Frobenius.
* `TauCeti.GraphTwistedIndex.finite_fixedSubgroup_canonicalSteinberg`: the fixed points of the
  canonical Steinberg map form a finite group.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.17–1.19.
-/

public section

namespace TauCeti.ValidLieTypeIndex

open DynkinType

noncomputable section

variable (d : ValidLieTypeIndex)

/-- **The fixed points of a nontrivial canonical Frobenius form a finite group.** -/
theorem finite_fixedSubgroup_canonicalFrobenius {k : ℕ} (hk : k ≠ 0) :
    Finite ↥(fixedSubgroup (d.canonicalFrobenius k)) := by
  rw [canonicalFrobenius_def]
  exact (d.dynkinType.scChevalleyDatum d.dynkinType_valid).finite_fixedSubgroup_frobenius_of_charP
    d.characteristic k d.Closure hk

/-- **The rational points are the Frobenius-fixed points of the canonical ambient group.** The
chosen embedding of the field with `q` elements into the closure induces an isomorphism from
`G_sc(t)(𝔽_q)` onto the subgroup of the canonical ambient group fixed by the `q`-power
Frobenius. -/
def chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius :
    d.dynkinType.chevalleyGroup d.dynkinType_valid
        (GaloisField d.characteristic d.fieldExponent) ≃*
      ↥(fixedSubgroup (d.canonicalFrobenius d.fieldExponent)) :=
  ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsMulEquivFixedSubgroupFrobenius
      d.galoisFieldEmbedding.injective d.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (MulEquiv.subgroupCongr
      (congrArg fixedSubgroup (d.canonicalFrobenius_def d.fieldExponent).symm))

/-- The isomorphism onto the Frobenius-fixed points applies the chosen embedding of the field
with `q` elements to every matrix entry. -/
@[simp]
theorem coe_chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius_apply
    (g : d.dynkinType.chevalleyGroup d.dynkinType_valid
      (GaloisField d.characteristic d.fieldExponent)) :
    (d.chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius g : d.CanonicalAmbientGroup) =
      ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation
          (GaloisField d.characteristic d.fieldExponent)).map
        ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation d.Closure)
        d.galoisFieldEmbedding g :=
  -- The canonical map is the datum isomorphism followed by a relabelling of the fixed subgroup,
  -- which does not change the underlying point.
  (d.dynkinType.scChevalleyDatum d.dynkinType_valid).coe_pointsMulEquivFixedSubgroupFrobenius_apply
    d.galoisFieldEmbedding.injective d.range_galoisFieldEmbedding_eq_frobeniusFixedSubring g

end

end TauCeti.ValidLieTypeIndex

namespace TauCeti.GraphTwistedIndex

open DynkinType

universe w

noncomputable section

variable (d : GraphTwistedIndex)

/-- **The fixed points of the canonical Steinberg map are fixed by a Frobenius**: for an index
of field order `q` and twist order `r`, by the `q ^ r`-power Frobenius. -/
theorem fixedSubgroup_canonicalSteinberg_le :
    fixedSubgroup d.canonicalSteinberg ≤
      fixedSubgroup (d.val.canonicalFrobenius (d.val.fieldExponent * d.twistOrder)) := by
  -- Read the Steinberg map as an element of the monoid of endomorphisms under composition.
  have h := fixedSubgroup_le_fixedSubgroup_pow
    (show _root_.Monoid.End d.val.CanonicalAmbientGroup from d.canonicalSteinberg) d.twistOrder
  rw [d.canonicalSteinberg_pow_twistOrder] at h
  rw [ValidLieTypeIndex.canonicalFrobenius_def]
  exact h

/-- **The fixed points of the canonical Steinberg map form a finite group.** -/
theorem finite_fixedSubgroup_canonicalSteinberg : Finite ↥(fixedSubgroup d.canonicalSteinberg) :=
  have := d.val.finite_fixedSubgroup_canonicalFrobenius
    (mul_ne_zero d.val.fieldExponent_pos.ne' d.twistOrder_pos.ne')
  Finite.of_injective _ (Subgroup.inclusion_injective d.fixedSubgroup_canonicalSteinberg_le)

/-- The canonical Steinberg map as a graph–Frobenius map of the full-weight Chevalley datum. -/
private theorem canonicalSteinberg_eq_comp_frobenius :
    d.canonicalSteinberg =
      (d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
          d.diagramPerm_mem_diagramSymmetry d.val.Closure :
          (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points d.val.Closure →*
            (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points d.val.Closure).comp
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
          d.val.characteristic d.val.fieldExponent d.val.Closure) := by
  rw [d.canonicalSteinberg_eq_chevalleyGraphAut_comp_canonicalFrobenius,
    ValidLieTypeIndex.canonicalFrobenius_def]
  -- The two sides differ only in writing the canonical ambient group as the datum points.
  rfl

variable {B : Type w} [CommRing B] [ExpChar B d.val.characteristic] {f : B →+* d.val.Closure}

/-- **The fixed points of the canonical Steinberg map are fixed points over a finite field.**
Let `f : B →+* K` be an injective homomorphism into the closure whose range contains the field
with `q ^ r` elements, for `q` the field order and `r` the twist order of the index. Then `f`
induces an isomorphism from the fixed points of the graph–Frobenius map `γ_σ ∘ Frob_q` on
`G_sc(t)(B)` onto the fixed points of the canonical Steinberg map. -/
def canonicalSteinbergFixedMulEquiv (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring d.val.Closure d.val.characteristic
      (d.val.fieldExponent * d.twistOrder) ≤ f.range) :
    ↥(fixedSubgroup ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
        d.diagramPerm_mem_diagramSymmetry B : _ →* _).comp
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
        d.val.characteristic d.val.fieldExponent B))) ≃*
      ↥(fixedSubgroup d.canonicalSteinberg) :=
  (d.val.dynkinType.graphFrobeniusFixedMulEquiv d.val.dynkinType_valid
      d.diagramPerm_mem_diagramSymmetry hinj d.diagramPerm_pow_twistOrder hf).trans
    (MulEquiv.subgroupCongr (congrArg fixedSubgroup d.canonicalSteinberg_eq_comp_frobenius.symm))

/-- The isomorphism onto the fixed points of the canonical Steinberg map applies `f` to every
matrix entry. -/
@[simp]
theorem coe_canonicalSteinbergFixedMulEquiv_apply (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring d.val.Closure d.val.characteristic
      (d.val.fieldExponent * d.twistOrder) ≤ f.range)
    (x : ↥(fixedSubgroup ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
        d.diagramPerm_mem_diagramSymmetry B : _ →* _).comp
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
        d.val.characteristic d.val.fieldExponent B)))) :
    (d.canonicalSteinbergFixedMulEquiv hinj hf x : d.val.CanonicalAmbientGroup) =
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation B).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure) f x :=
  -- The canonical map is the datum isomorphism followed by a relabelling of the fixed subgroup,
  -- which does not change the underlying point.
  d.val.dynkinType.coe_graphFrobeniusFixedMulEquiv_apply d.val.dynkinType_valid
    d.diagramPerm_mem_diagramSymmetry hinj d.diagramPerm_pow_twistOrder hf x

/-- The inverse of the isomorphism reads a fixed point of the canonical Steinberg map as a
point over `B`: mapping it back along `f` returns the point one started from. -/
@[simp]
theorem map_canonicalSteinbergFixedMulEquiv_symm_apply (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring d.val.Closure d.val.characteristic
      (d.val.fieldExponent * d.twistOrder) ≤ f.range)
    (y : ↥(fixedSubgroup d.canonicalSteinberg)) :
    ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation B).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure) f
        ((d.canonicalSteinbergFixedMulEquiv hinj hf).symm y :
          (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points B) =
      (y : d.val.CanonicalAmbientGroup) := by
  rw [← d.coe_canonicalSteinbergFixedMulEquiv_apply hinj hf, MulEquiv.apply_symm_apply]

end

end TauCeti.GraphTwistedIndex
