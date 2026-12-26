/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.ZariskiRiemann
public import TauCeti.RingTheory.Valuation.Composite.Basic

/-!
# Composite valuations and the valuation spectrum of a residue field

Let `A` be a valuation subring of a field `K` with residue field `κ(A)`. A valuation subring `U`
of `κ(A)` has a composite with `A`, the valuation subring of `K` of the elements of `A` whose
residue lies in `U` (`ValuationSubring.comapResidue`). On points this is a map

```text
composite A : Spv κ(A) → Spv K.
```

An element `a` of `A` is at most `1` at the composite point exactly when its residue is at most
`1` at the given point, and an element outside `A` is never at most `1` there. So the map is a
homeomorphism onto its image, which consists of the points whose valuation subring is contained in
`A`. These are the specializations of the point of `A`, so the image is the closure of that point,
and `composite A` is a closed embedding.

If a ring `R` acts on `A`, the composite point lies in the Zariski–Riemann space `ZR(K/R)` exactly
when the given point lies in `ZR(κ(A)/R)`. For an extension of valued fields `L/K`, restricting a
composite point of `L` to `K` is the same as restricting the given point to the residue field of
`K` and then forming the composite.

For a field with a rank-one valuation this describes the continuous valuations: see
`TauCeti.AlgebraicGeometry.AdicSpace.Cont.NormedField`.

## Main definitions

* `TauCeti.ValuationSpectrum.composite`: the map `Spv κ(A) → Spv K` of composite valuations.

## Main results

* `TauCeti.ValuationSpectrum.range_composite`: its image is the set of points whose valuation
  subring is contained in `A`.
* `TauCeti.ValuationSpectrum.range_composite_eq_closure`: its image is the closure of the point
  of `A`.
* `TauCeti.ValuationSpectrum.isClosedEmbedding_composite`: it is a closed embedding.
* `TauCeti.ValuationSpectrum.composite_mem_zariskiRiemann_iff`: compatibility with
  Zariski–Riemann spaces.
* `TauCeti.ValuationSpectrum.comap_algebraMap_composite`: naturality in extensions of valued
  fields.

## References

* O. Zariski, P. Samuel, *Commutative Algebra*, Vol. II, Chapter VI, §10, for composite
  valuations.
-/

public section

open Topology TopologicalSpace IsLocalRing

namespace TauCeti.ValuationSpectrum

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- The **composite** of a valuation subring `A` of `K` with a point `u` of the valuation spectrum
of its residue field: the point of `Spv K` whose valuation subring consists of the elements of `A`
with residue in the valuation subring of `u`
(`TauCeti.ValuationSpectrum.valuationSubring_valuation_composite`). -/
noncomputable def composite (u : Spv (ResidueField A)) : Spv K :=
  ofValuation (A.comapResidue u.valuation.valuationSubring).valuation

variable {A}

/-- The valuation subring of a composite point is the composite valuation subring. -/
@[simp]
theorem valuationSubring_valuation_composite (u : Spv (ResidueField A)) :
    (composite A u).valuation.valuationSubring = A.comapResidue u.valuation.valuationSubring :=
  ValuationSubring.valuationSubring_valuation_ofValuation _

/-- An element of `A` is at most `1` at a composite point exactly when its residue is at most `1`
at the given point of the residue field. -/
@[simp]
theorem composite_vle_one_iff {u : Spv (ResidueField A)} {a : A} :
    (composite A u).toValuativeRel.vle (a : K) 1 ↔ u.toValuativeRel.vle (residue A a) 1 := by
  rw [← mem_valuationSubring_iff_vle, valuationSubring_valuation_composite,
    ValuationSubring.coe_mem_comapResidue_iff, mem_valuationSubring_iff_vle]

/-- The composite of `A` with the trivial valuation of its residue field is the point of `A`. -/
@[simp]
theorem composite_ofValuation_top :
    composite A (ofValuation (⊤ : ValuationSubring (ResidueField A)).valuation) =
      ofValuation A.valuation := by
  rw [composite, ValuationSubring.valuationSubring_valuation_ofValuation,
    ValuationSubring.comapResidue_top]

/-- A point of the residue field is determined by its composite with `A`. -/
theorem composite_injective : Function.Injective (composite A) := fun u u' h ↦ by
  refine valuationSubring_valuation_injective (ValuationSubring.comapResidue_injective ?_)
  simpa using congrArg (fun w ↦ w.valuation.valuationSubring) h

/-- The composite points are the points of `Spv K` whose valuation subring is contained in `A`. -/
theorem range_composite :
    Set.range (composite A) = {w : Spv K | w.valuation.valuationSubring ≤ A} := by
  refine Set.Subset.antisymm ?_ fun w hw ↦
    ⟨ofValuation (A.mapResidue hw).valuation, valuationSubring_valuation_injective ?_⟩
  · rintro _ ⟨u, rfl⟩
    simpa using ValuationSubring.comapResidue_le
  · simp [ValuationSubring.valuationSubring_valuation_ofValuation]

/-- The composite points are the specializations of the point of `A`. -/
theorem range_composite_eq_closure :
    Set.range (composite A) = closure {ofValuation A.valuation} := by
  ext w
  rw [range_composite, ← specializes_iff_mem_closure, specializes_iff_valuationSubring_le,
    ValuationSubring.valuationSubring_valuation_ofValuation, Set.mem_ofPred_eq]

/-- **Composite valuations embed the valuation spectrum of the residue field.** The map
`Spv κ(A) → Spv K` is a homeomorphism onto the closure of the point of `A`. -/
theorem isClosedEmbedding_composite : IsClosedEmbedding (composite A) := by
  classical
  refine ⟨⟨⟨le_antisymm ?_ ?_⟩, composite_injective⟩,
    by rw [range_composite_eq_closure]; exact isClosed_closure⟩
  · -- continuity: elements outside `A` impose an empty condition, the others one on the residue
    refine continuous_iff_le_induced.mp <|
      (isTopologicalBasis_setOf_subset_valuationSubring (K := K)).continuous_iff.mpr ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : (s : Set K) ⊆ A
    · convert (isTopologicalBasis_setOf_subset_valuationSubring (K := ResidueField A)).isOpen
        ⟨s.attach.image fun x : s ↦ residue A ⟨x, hs x.property⟩, rfl⟩ using 1
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, valuationSubring_valuation_composite,
        Finset.coe_image, Set.image_subset_iff]
      exact ⟨fun h x _ ↦ (ValuationSubring.mem_comapResidue_iff.mp (h x.property)).2,
        fun h x hx ↦ ValuationSubring.mem_comapResidue_iff.mpr
          ⟨hs hx, h (Finset.mem_coe.mpr (Finset.mem_attach s ⟨x, hx⟩))⟩⟩
    · convert isOpen_empty
      refine Set.eq_empty_of_forall_notMem fun u hu ↦ hs ?_
      rw [Set.mem_preimage, Set.mem_ofPred_eq, valuationSubring_valuation_composite] at hu
      exact hu.trans ValuationSubring.comapResidue_le
  · -- every basic open of `Spv κ(A)` is the preimage of the one given by lifts to `A`
    rw [(isTopologicalBasis_setOf_subset_valuationSubring (K := ResidueField A)).eq_generateFrom]
    refine le_generateFrom ?_
    rintro _ ⟨s, rfl⟩
    let g := Function.surjInv (residue_surjective (R := A))
    refine isOpen_induced_iff.mpr
      ⟨_, (isTopologicalBasis_setOf_subset_valuationSubring (K := K)).isOpen
        ⟨s.image fun y ↦ (g y : K), rfl⟩, ?_⟩
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, valuationSubring_valuation_composite,
      Finset.coe_image, Set.image_subset_iff]
    refine forall₂_congr fun y _ ↦ ?_
    rw [Set.mem_preimage, SetLike.mem_coe, ValuationSubring.coe_mem_comapResidue_iff,
      Function.surjInv_eq residue_surjective y, SetLike.mem_coe]

/-- If a ring `R` acts on `A`, a composite point lies in the Zariski–Riemann space `ZR(K/R)`
exactly when the given point of the residue field lies in `ZR(κ(A)/R)`. Not `@[simp]`:
`mem_zariskiRiemann_iff` rewrites the left side. -/
theorem composite_mem_zariskiRiemann_iff {R : Type*} [CommRing R] [Algebra R A] [Algebra R K]
    [IsScalarTower R A K] {u : Spv (ResidueField A)} :
    composite A u ∈ zariskiRiemann R K ↔ u ∈ zariskiRiemann R (ResidueField A) := by
  simp_rw [mem_zariskiRiemann_iff, valuationSubring_valuation_composite]
  refine forall_congr' fun r ↦ ?_
  rw [IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R A (ResidueField A)]
  exact ValuationSubring.coe_mem_comapResidue_iff

/-- **Composites are natural in extensions of valued fields.** Let `L/K` be a field extension and
`vL` a valuation on `L` extending `vK`. Restricting to `K` the composite of the valuation ring of
`vL` with a point `u` of its residue field gives the composite of the valuation ring of `vK` with
the restriction of `u` to the residue field of `vK`. -/
theorem comap_algebraMap_composite {L Γ₀ Γ₁ : Type*} [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁] {vK : Valuation K Γ₀}
    {vL : Valuation L Γ₁} [vK.HasExtension vL] (u : Spv (ResidueField vL.valuationSubring)) :
    comap (algebraMap K L) (composite vL.valuationSubring u) =
      composite vK.valuationSubring (comap (algebraMap (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)) u) := by
  refine valuationSubring_valuation_injective (ValuationSubring.ext _ _ fun x ↦ ?_)
  simp only [valuationSubring_valuation_comap, valuationSubring_valuation_composite,
    ValuationSubring.mem_comap, ValuationSubring.mem_comapResidue_iff]
  -- the inclusion `𝒪_K → 𝒪_L` is the restriction of `K → L`
  have key (hK : x ∈ vK.valuationSubring) (hL : algebraMap K L x ∈ vL.valuationSubring) :
      algebraMap (ResidueField vK.valuationSubring) (ResidueField vL.valuationSubring)
        (residue _ ⟨x, hK⟩) = residue _ ⟨algebraMap K L x, hL⟩ := by
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
    exact congrArg _ (Subtype.ext
      (Valuation.HasExtension.coe_algebraMap_valuationSubring_eq vK vL ⟨x, hK⟩).symm)
  have hmem : algebraMap K L x ∈ vL.valuationSubring ↔ x ∈ vK.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff,
      Valuation.HasExtension.val_map_le_one_iff vK vL]
  exact ⟨fun ⟨hL, h⟩ ↦ ⟨hmem.mp hL, by rwa [key (hmem.mp hL) hL]⟩,
    fun ⟨hK, h⟩ ↦ ⟨hmem.mpr hK, by rwa [key hK (hmem.mpr hK)] at h⟩⟩

end TauCeti.ValuationSpectrum
