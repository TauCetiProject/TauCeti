/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.Embeddings
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.Polynomial.Eisenstein.Minpoly

/-!
# Ramification polygon slopes and lower ramification orbits

For an Eisenstein generator of `L/K` in a Galois overfield `M/K`, the lower ramification
orbits count the roots of the ramification polynomial at each valuation threshold. The
threshold is obtained from the lower parameter of `M/K` by the Herbrand function of `M/L`.
The zero root corresponds to the inclusion `L → M` and contributes one to the orbit size.

## References

* C. Greve and S. Pauli, *Ramification polygons, splitting fields, and Galois groups of Eisenstein
  polynomials*, author preprint, §4, p. 5, for the Galois case.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
-/

public section

noncomputable section

open Polynomial ValuativeRel IsLocalRing IntermediateField TauCeti.LocalFieldsRamification

namespace TauCeti

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [Module.Finite K M] [IsGalois K M]

open scoped Classical in
/-- **Polygon-to-break count.** The number of finite Newton slopes at most `-φ_{M/L}(t)`,
counted with multiplicity, plus one for the zero root, is the size `[G_t : G_t ∩ Gal(M/L)]`
of the orbit of the inclusion under the lower ramification group `G_t` of `M/K`. This holds for
Eisenstein extensions `L/K` inside any finite Galois overfield `M/K`. The slope-to-break
comparison is `TauCeti.newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks`. -/
theorem _root_.Polynomial.IsEisensteinAt.one_add_card_filter_newtonSlopes_eq_relIndex
    {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : RamificationIndexDomain) :
    letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
    letI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    1 + (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
      (realAddValuation L)).filter fun s ↦ s ≤ -(herbrand L M t : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  obtain ⟨hα, hroot', -, -, -, -⟩ :=
    irreducible_and_realAddValuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  let y : 𝒪[L] := ⟨α, hα⟩
  have hy : Algebra.adjoin 𝒪[K] {y} = ⊤ :=
    algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hφ hroot' hgen
  have hmin : (minpoly 𝒪[K] y).map (algebraMap 𝒪[K] K) = minpoly K α := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      (minpoly.isIntegrallyClosed_eq_field_fractions K L (IsIntegral.of_finite 𝒪[K] y)).symm
  have hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits := by
    obtain ⟨u, hu⟩ := hφ.associated_minpoly hφ.isUnit_leadingCoeff hroot'
    rw [← hu, Polynomial.map_mul, Polynomial.map_mul, hmin,
      ← minpoly.algebraMap_eq (algebraMap L M).injective α]
    exact (IsGalois.splits K (algebraMap L M α)).mul
      ((u.isUnit.map (Polynomial.mapRingHom (algebraMap 𝒪[K] K))).map
        (Polynomial.mapRingHom (algebraMap K M))).splits
  rw [newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks hφ hroot hgen hsplit,
    Multiset.filter_map, Multiset.card_map]
  simpa only [Function.comp_apply, neg_le_neg_iff] using
    one_add_card_filter_conjugateBreaks_eq_relIndex (M := M) hy t

end TauCeti
