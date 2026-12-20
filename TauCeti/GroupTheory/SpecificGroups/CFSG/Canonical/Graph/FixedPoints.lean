/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Graph.FixedPoints
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Graph.Points
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius

/-!
# Fixed points of the Steinberg map on the canonical ambient group

For a graph-twisted index `d` with Dynkin type `t`, characteristic `p`, field order `q = p ^ e`
and twist order `r`, the canonical ambient group is the group of points of the simply connected
Chevalley group scheme `G_sc(t)` over the algebraic closure `K` of the prime field, and the
canonical Steinberg map is `F = γ_σ ∘ Frob_q`, with `F ^ r = Frob_{q ^ r}`.

The fixed points of `F` are therefore fixed by the `q ^ r`-power Frobenius, so they form a finite
group and are points over the subfield of `K` with `q ^ r` elements. Consequently they are the
fixed points of the same graph–Frobenius map on `G_sc(t)(B)` for every ring `B` embedded in `K`
whose image contains that subfield; the ring `B` itself may be infinite. For `B` the field with
`q ^ r` elements, embedded by the chosen embedding, this is the model of the twisted group inside
the finite group `G_sc(t)(𝔽_{q ^ r})`, as `SU_n(q)` sits in `SL_n(𝔽_{q²})`.

No comparison with the represented family carriers is made here, and no generation theorem
for the canonical ambient group is used.

## Main definitions

* `TauCeti.GraphTwistedIndex.canonicalSteinbergFixedMulEquiv`: the isomorphism from the fixed
  points of the graph–Frobenius map over a ring embedded in `K` whose image contains the subfield
  with `q ^ r` elements onto the fixed points of the canonical Steinberg map.
* `TauCeti.GraphTwistedIndex.galoisFieldCanonicalSteinbergFixedMulEquiv`: its specialization to
  the field with `q ^ r` elements and its chosen embedding.

## Main results

* `TauCeti.GraphTwistedIndex.fixedSubgroup_canonicalSteinberg_le_fixedSubgroup_canonicalFrobenius`:
  the fixed points of the canonical Steinberg map are fixed by the `q ^ r`-Frobenius.
* `TauCeti.GraphTwistedIndex.finite_fixedSubgroup_canonicalSteinberg`: the fixed points of the
  canonical Steinberg map form a finite group.
* `TauCeti.GraphTwistedIndex.fixedSubgroup_canonicalSteinberg_le_range_map`: every fixed point of
  the canonical Steinberg map is the image of a point over the smaller ring.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.17–1.19.
-/

public section

namespace TauCeti.GraphTwistedIndex

open DynkinType

universe w

noncomputable section

variable (d : GraphTwistedIndex)

/-- **The fixed points of the canonical Steinberg map are fixed by a Frobenius**: for an index
of field order `q` and twist order `r`, by the `q ^ r`-power Frobenius. -/
theorem fixedSubgroup_canonicalSteinberg_le_fixedSubgroup_canonicalFrobenius :
    fixedSubgroup d.canonicalSteinberg ≤
      fixedSubgroup (d.val.canonicalFrobenius (d.val.fieldExponent * d.twistOrder)) := by
  rw [d.canonicalSteinberg_eq_chevalleyGraphAut_comp_canonicalFrobenius,
    ValidLieTypeIndex.canonicalFrobenius_def, ValidLieTypeIndex.canonicalFrobenius_def,
    MulEquiv.toMonoidHom_eq_coe]
  exact d.val.dynkinType.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius
    d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry d.val.characteristic
    d.val.fieldExponent d.val.Closure d.diagramPerm_pow_twistOrder

/-- **The fixed points of the canonical Steinberg map form a finite group.** -/
theorem finite_fixedSubgroup_canonicalSteinberg :
    Finite ↥(fixedSubgroup d.canonicalSteinberg) := by
  rw [d.canonicalSteinberg_eq_chevalleyGraphAut_comp_canonicalFrobenius,
    ValidLieTypeIndex.canonicalFrobenius_def, MulEquiv.toMonoidHom_eq_coe]
  exact d.val.dynkinType.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain
    d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry d.val.characteristic
    d.val.fieldExponent d.val.Closure d.val.characteristic_prime.ne_one
    d.val.fieldExponent_pos.ne'

/-! ## Descent to a ring containing the field with `q ^ r` elements -/

variable {B : Type w} [CommRing B] {f : B →+* d.val.Closure}

/-- **Every fixed point of the canonical Steinberg map comes from the smaller ring.** If
`f : B →+* K` is an injective homomorphism into the closure whose range contains the subfield
with `q ^ r` elements, for `q` the field order and `r` the twist order of the index, then every
fixed point of the canonical Steinberg map is the image of a point of `G_sc(t)(B)`. -/
theorem fixedSubgroup_canonicalSteinberg_le_range_map (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring d.val.Closure d.val.characteristic
      (d.val.fieldExponent * d.twistOrder) ≤ f.range) :
    fixedSubgroup d.canonicalSteinberg ≤
      (((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation B).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure) f).range := by
  refine d.fixedSubgroup_canonicalSteinberg_le_fixedSubgroup_canonicalFrobenius.trans ?_
  rw [ValidLieTypeIndex.canonicalFrobenius_def]
  exact (d.val.dynkinType.scChevalleyDatum
    d.val.dynkinType_valid).fixedSubgroup_frobenius_le_range_map hinj hf

variable [ExpChar B d.val.characteristic]

/-- A homomorphism from a ring `B` to the closure intertwines the graph–Frobenius map
`γ_σ ∘ Frob_q` of `G_sc(t)(B)` with the canonical Steinberg map. -/
theorem map_comp_chevalleyGraphAut_comp_frobenius_eq_canonicalSteinberg_comp_map
    (f : B →+* d.val.Closure) :
    (((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation B).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure) f).comp
      ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
          d.diagramPerm_mem_diagramSymmetry B : _ →* _).comp
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
          d.val.characteristic d.val.fieldExponent B)) =
    d.canonicalSteinberg.comp
      (((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation B).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure) f) := by
  rw [d.canonicalSteinberg_eq_chevalleyGraphAut_comp_canonicalFrobenius,
    ValidLieTypeIndex.canonicalFrobenius_def, MulEquiv.toMonoidHom_eq_coe]
  exact d.val.dynkinType.map_comp_chevalleyGraphAut_comp_frobenius d.val.dynkinType_valid
    d.diagramPerm_mem_diagramSymmetry f

/-- **The fixed points of the canonical Steinberg map descend to a ring containing the field
with `q ^ r` elements.** Let `f : B →+* K` be an injective homomorphism into the closure whose
range contains the subfield with `q ^ r` elements, for `q` the field order and `r` the twist
order of the index. Then `f` induces an isomorphism from the fixed points of the graph–Frobenius
map `γ_σ ∘ Frob_q` on `G_sc(t)(B)` onto the fixed points of the canonical Steinberg map. The
ring `B` need not be finite. The finite-field model is the specialization to the field with
`q ^ r` elements, `TauCeti.GraphTwistedIndex.galoisFieldCanonicalSteinbergFixedMulEquiv`. -/
def canonicalSteinbergFixedMulEquiv (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring d.val.Closure d.val.characteristic
      (d.val.fieldExponent * d.twistOrder) ≤ f.range) :
    ↥(fixedSubgroup ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
        d.diagramPerm_mem_diagramSymmetry B : _ →* _).comp
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
        d.val.characteristic d.val.fieldExponent B))) ≃*
      ↥(fixedSubgroup d.canonicalSteinberg) :=
  MonoidHom.fixedSubgroupCongrOfInjective _
    (d.map_comp_chevalleyGraphAut_comp_frobenius_eq_canonicalSteinberg_comp_map f)
    (((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
      B).map_injective _ hinj)
    (d.fixedSubgroup_canonicalSteinberg_le_range_map hinj hf)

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
          d.val.Closure) f x := by
  rw [canonicalSteinbergFixedMulEquiv]
  exact MonoidHom.coe_fixedSubgroupCongrOfInjective_apply _ _ _ _ x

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
  rw [canonicalSteinbergFixedMulEquiv]
  exact MonoidHom.map_fixedSubgroupCongrOfInjective_symm_apply _ _ _ _ y

/-! ## The model over the field with `q ^ r` elements -/

/-- **The fixed points of the canonical Steinberg map are the fixed points of the
graph–Frobenius map over the field with `q ^ r` elements.** The chosen embedding of the field
with `q ^ r` elements into the closure, for `q` the field order and `r` the twist order of the
index, induces an isomorphism from the fixed points of the graph–Frobenius map `γ_σ ∘ Frob_q`
on the finite group `G_sc(t)(𝔽_{q ^ r})` onto the fixed points of the canonical Steinberg map.
This is the finite-field model of a graph-twisted group on the canonical carrier. -/
def galoisFieldCanonicalSteinbergFixedMulEquiv :
    ↥(fixedSubgroup ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
        d.diagramPerm_mem_diagramSymmetry
        (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder)) : _ →* _).comp
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
        d.val.characteristic d.val.fieldExponent
        (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder))))) ≃*
      ↥(fixedSubgroup d.canonicalSteinberg) :=
  d.canonicalSteinbergFixedMulEquiv
    (d.val.extensionGaloisFieldEmbedding d.twistOrder d.twistOrder_pos.ne').injective
    (d.val.range_extensionGaloisFieldEmbedding_eq_frobeniusFixedSubring d.twistOrder_pos.ne').ge

/-- The isomorphism from the fixed points over the field with `q ^ r` elements applies the
chosen embedding of that field to every matrix entry. -/
@[simp]
theorem coe_galoisFieldCanonicalSteinbergFixedMulEquiv_apply
    (x : ↥(fixedSubgroup ((d.val.dynkinType.chevalleyGraphAut d.val.dynkinType_valid
        d.diagramPerm_mem_diagramSymmetry
        (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder)) : _ →* _).comp
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).frobenius
        d.val.characteristic d.val.fieldExponent
        (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder)))))) :
    (d.galoisFieldCanonicalSteinbergFixedMulEquiv x : d.val.CanonicalAmbientGroup) =
      ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder))).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure)
        (d.val.extensionGaloisFieldEmbedding d.twistOrder d.twistOrder_pos.ne') x := by
  rw [galoisFieldCanonicalSteinbergFixedMulEquiv, coe_canonicalSteinbergFixedMulEquiv_apply]

/-- The inverse of the isomorphism reads a fixed point of the canonical Steinberg map as a
point over the field with `q ^ r` elements: applying the chosen embedding of that field to its
matrix entries returns the point one started from. -/
@[simp]
theorem map_galoisFieldCanonicalSteinbergFixedMulEquiv_symm_apply
    (y : ↥(fixedSubgroup d.canonicalSteinberg)) :
    ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder))).map
        ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).pointsPresentation
          d.val.Closure)
        (d.val.extensionGaloisFieldEmbedding d.twistOrder d.twistOrder_pos.ne')
        (d.galoisFieldCanonicalSteinbergFixedMulEquiv.symm y :
          (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points
            (GaloisField d.val.characteristic (d.val.fieldExponent * d.twistOrder))) =
      (y : d.val.CanonicalAmbientGroup) := by
  rw [galoisFieldCanonicalSteinbergFixedMulEquiv, map_canonicalSteinbergFixedMulEquiv_symm_apply]

end

end TauCeti.GraphTwistedIndex
