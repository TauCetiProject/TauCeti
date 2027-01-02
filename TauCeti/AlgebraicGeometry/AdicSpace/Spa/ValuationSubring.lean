/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic

/-!
# Points of the adic spectrum of a discrete field

For a discrete field `L` and any subring `R`, `spaEquivValuationSubring` identifies
the points of `Spa(L, R)` with the valuation subrings of `L` containing `R`.

For a field map `ι : K →+* L` and a subring `S` of `K`, `mem_spa_map_iff_le_comap`
expresses the condition on points of `Spa(L, ι(S))` in terms of contraction to `K`.
This describes the relative Zariski–Riemann space when `S` is a valuation ring.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4 and its proof, p. 110.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {L : Type*} [Field L] [TopologicalSpace L] [DiscreteTopology L] (R : Subring L)

/-- Over a discrete field a point belongs to the adic spectrum exactly when its
valuation subring contains the chosen subring. -/
theorem mem_spa_iff_le_valuationSubring (w : Spv L) :
    w ∈ spa R ↔ R ≤ w.valuation.valuationSubring.toSubring := by
  rw [mem_spa_iff_of_discreteTopology]
  simp only [← mem_valuationSubring_iff_vle, IsMemLE.le_iff_mem_imp_mem]
  exact ⟨fun h x hx ↦ h x hx, fun h _ hx ↦ h hx⟩

/-- Points of the adic spectrum of a discrete field correspond to valuation subrings
containing the chosen subring. -/
noncomputable def spaEquivValuationSubring :
    spa R ≃ {W : ValuationSubring L // R ≤ W.toSubring} :=
  let e : Spv L ≃ ValuationSubring L :=
    ⟨fun w ↦ w.valuation.valuationSubring, fun W ↦ ofValuation W.valuation,
      ofValuation_valuationSubring_valuation,
      ValuationSubring.valuationSubring_valuation_ofValuation⟩
  e.subtypeEquiv (mem_spa_iff_le_valuationSubring R)

/-- The forward map takes the valuation subring of the point. -/
@[simp]
theorem spaEquivValuationSubring_apply_val (w : spa R) :
    (spaEquivValuationSubring R w).val = w.val.valuation.valuationSubring := (rfl)

/-- The inverse map takes the point of the canonical valuation. -/
@[simp]
theorem spaEquivValuationSubring_symm_apply_val (W : {W : ValuationSubring L // R ≤ W.toSubring}) :
    ((spaEquivValuationSubring R).symm W).val = ofValuation W.val.valuation := (rfl)

/-- For a field map into a discrete field, boundedness on the image of a subring
means that its elements belong to the contracted valuation subring. -/
theorem mem_spa_map_iff_le_comap {K : Type*} [Field K] (ι : K →+* L) (S : Subring K)
    (w : Spv L) :
    w ∈ spa (S.map ι) ↔ S ≤ (w.valuation.valuationSubring.comap ι).toSubring := by
  rw [mem_spa_iff_le_valuationSubring]
  exact Subring.map_le_iff_le_comap

end TauCeti.ValuationSpectrum
