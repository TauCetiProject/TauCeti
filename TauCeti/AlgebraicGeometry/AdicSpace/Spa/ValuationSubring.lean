/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.Topology.Spectral.SpectralMap

/-!
# Valuation subrings on adic spectra of fields

For a field map `ι : K →+* L`, a valuation subring `V` of `K` and discrete `L`,
`spaEquivValuationSubring` identifies points of `Spa(L, ι(V))` with valuation subrings
of `L` whose contraction contains `V`. This describes the points used to form the
special fibre of the relative Zariski–Riemann space.

For any field with a topology with a chosen subring, the opens requiring a finite
set to lie in the valuation subring form a basis
(`isTopologicalBasis_spaBasicOpen_one`, `mem_spaBasicOpen_one_iff`).
For a continuous map from the field to a Huber ring respecting the chosen subrings,
`isSpectralMap_spaComap_of_field` gives spectrality without a condition on open ideals.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4 and its proof, p. 110.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

variable {K L : Type*} [Field K] [Field L]

section Discrete

variable [TopologicalSpace L] [DiscreteTopology L] (ι : K →+* L) (V : ValuationSubring K)

/-- A valuation on a discrete field is bounded on the image of a valuation subring
exactly when its contraction contains that subring. -/
theorem mem_spa_map_iff_le_comap (w : Spv L) :
    w ∈ spa (V.toSubring.map ι) ↔ V ≤ w.valuation.valuationSubring.comap ι := by
  rw [mem_spa_iff_of_discreteTopology]
  simp only [Subring.mem_map, ← mem_valuationSubring_iff_vle, IsMemLE.le_iff_mem_imp_mem,
    ValuationSubring.mem_comap]
  constructor
  · exact fun h x hx ↦ h (ι x) ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

/-- Points over the image of a valuation subring in a discrete field correspond to
valuation subrings containing the image. -/
noncomputable def spaEquivValuationSubring :
    spa (V.toSubring.map ι) ≃ {W : ValuationSubring L // V ≤ W.comap ι} where
  toFun w := ⟨w.val.valuation.valuationSubring, (mem_spa_map_iff_le_comap ι V _).mp w.property⟩
  invFun W := ⟨ofValuation W.val.valuation, by
    rw [mem_spa_map_iff_le_comap, ValuationSubring.valuationSubring_valuation_ofValuation]
    exact W.property⟩
  left_inv w := Subtype.ext (ofValuation_valuationSubring_valuation w.val)
  right_inv W := Subtype.ext W.val.valuationSubring_valuation_ofValuation

/-- The forward map takes the valuation subring of the point. -/
@[simp]
theorem spaEquivValuationSubring_apply (w : spa (V.toSubring.map ι)) :
    (spaEquivValuationSubring ι V w).val = w.val.valuation.valuationSubring := (rfl)

/-- The inverse map takes the point of the canonical valuation. -/
@[simp]
theorem spaEquivValuationSubring_symm_apply (W : {W : ValuationSubring L // V ≤ W.comap ι}) :
    ((spaEquivValuationSubring ι V).symm W).val = ofValuation W.val.valuation := (rfl)

end Discrete

variable [TopologicalSpace K] {R : Subring K}

/-- The rational open with denominator one requires every numerator to lie in the
valuation subring of the point. -/
-- `mem_spaBasicOpen` already simplifies the left side.
theorem mem_spaBasicOpen_one_iff {w : spa R} {s : Finset K} :
    w ∈ spaBasicOpen R s 1 ↔ (s : Set K) ⊆ w.val.valuation.valuationSubring := by
  simp only [mem_spaBasicOpen_iff_vle, w.val.toValuativeRel.not_vle_one_zero,
    not_false_eq_true, and_true, Set.subset_def, SetLike.mem_coe,
    mem_valuationSubring_iff_vle]

/-- Over a field the rational opens with denominator one already form a basis. -/
theorem isTopologicalBasis_spaBasicOpen_one (R : Subring K) :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun s : Finset K ↦ (spaBasicOpen R s 1 : Set (spa R))) := by
  have h := isTopologicalBasis_setOf_subset_valuationSubring.induced
    (Subtype.val : spa R → Spv K)
  rw [← Set.range_comp'] at h
  have heq : (fun s : Finset K ↦ (spaBasicOpen R s 1 : Set (spa R))) =
      fun s : Finset K ↦ (Subtype.val : spa R → Spv K) ⁻¹'
        {w : Spv K | (s : Set K) ⊆ w.valuation.valuationSubring} :=
    funext fun s ↦ Set.ext fun w ↦ mem_spaBasicOpen_one_iff (w := w) (s := s)
  rwa [heq]

/-- Restriction to a field is spectral for a continuous ring map into a Huber ring
sending the chosen subring into the chosen subring. -/
theorem isSpectralMap_spaComap_of_field {B : Type*} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] (φ : K →+* B) (hφ : Continuous φ)
    (R : Subring K) (S : Subring B) (hplus : ∀ a ∈ R, φ a ∈ S) :
    IsSpectralMap (spaComap φ hφ R S hplus) := by
  apply TauCeti.isSpectralMap_of_isTopologicalBasis (isTopologicalBasis_spaBasicOpen_one R)
    (continuous_spaComap φ hφ R S hplus)
  rintro _ ⟨s, rfl⟩
  have heq : (spaBasicOpen R s 1 : Set (spa R)) = Subtype.val ⁻¹' rationalSubset R s 1 :=
    Set.ext fun _ ↦ mem_spaBasicOpen
  dsimp only
  rw [heq, spaComap_preimage_rationalSubset, map_one]
  exact isCompact_of_mem_spaRationalFamily
    (val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit S _ isUnit_one)

end TauCeti.ValuationSpectrum
