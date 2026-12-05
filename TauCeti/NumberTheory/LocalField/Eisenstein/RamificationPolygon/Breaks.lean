/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.Embeddings
import TauCeti.FieldTheory.Normal.Embeddings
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
  [IsGalois K M]

open scoped Classical in
/-- **Polygon-to-break count.** For `t ≥ -1`, count the finite Newton slopes of the ramification
polynomial at the chosen Eisenstein root that are at most `-φ_{M/L}(t)`, using the additive
valuation on `L` giving a uniformizer value one. This count with multiplicity, plus one for the
zero root, is the size `[G_t : G_t ∩ Gal(M/L)]` of the orbit of the inclusion under the lower
ramification group `G_t` of `M/K`. -/
theorem _root_.Polynomial.IsEisensteinAt.one_add_card_filter_newtonSlopes_eq_relIndex
    {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : RamificationIndexDomain) :
    letI : Module.Finite K M := finite_of_valuativeExtension K M
    letI : Module.Finite L M := finite_of_valuativeExtension L M
    letI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    1 + (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
      (valuation L).normalizedRealAddVal).filter fun s ↦ s ≤ -(herbrand L M t : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  let _ : Module.Finite K M := finite_of_valuativeExtension K M
  let _ : Module.Finite L M := finite_of_valuativeExtension L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  obtain ⟨hα, hroot', -, -, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  let y : 𝒪[L] := ⟨α, hα⟩
  have hy : Algebra.adjoin 𝒪[K] {y} = ⊤ :=
    algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hφ hroot' hgen
  have hassoc : Associated (minpoly K α) (φ.map (algebraMap 𝒪[K] K)) := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      hφ.associated_map_minpoly_of_isFractionRing (K := K) (L := L)
        (ξ := y) hφ.isUnit_leadingCoeff hroot'
  have hmin := (IsScalarTower.toAlgHom K L M).splits_map_minpoly α
  have hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits :=
    hmin.of_dvd (map_monic_ne_zero (minpoly.monic (Algebra.IsIntegral.isIntegral α)))
      (associated_map_map (algebraMap K M) hassoc).dvd'
  rw [newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks hφ hroot hgen hsplit,
    Multiset.filter_map, Multiset.card_map]
  simpa only [Function.comp_apply, neg_le_neg_iff] using
    one_add_card_filter_conjugateBreaks_eq_relIndex (M := M) hy t

end TauCeti
