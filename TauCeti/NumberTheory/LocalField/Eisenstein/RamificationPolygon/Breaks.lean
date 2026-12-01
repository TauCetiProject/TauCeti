/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.Embeddings
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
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
  [Module.Finite K L] [Module.Finite K M] [Module.Finite L M] [IsGalois K M] [IsGalois L M]

open scoped Classical in
/-- One plus the number of conjugate breaks at least `φ_{M/L}(t)` is the size of the inclusion's
orbit under the lower ramification group of `M/K` at `t`. -/
theorem one_add_card_filter_conjugateBreaks_eq_relIndex {y : 𝒪[L]}
    (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (t : RamificationIndexDomain) :
    1 + ((conjugateBreaks K L M (y : L)).filter fun q : ℚ ↦ (herbrand L M t : ℝ) ≤ (q : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  let incl := IsScalarTower.toAlgHom K L M
  let G := lowerRamificationGroupReal K M t
  let orbit := Finset.univ.filter (· ∈ MulAction.orbit G incl)
  have hcard : orbit.card = (embeddingSubgroup K L M).relIndex
      (lowerRamificationGroupReal K M t) := by
    have horbit : (orbit : Set (L →ₐ[K] M)) = MulAction.orbit G incl := by
      ext f
      simp [orbit]
    rw [← Set.ncard_coe_finset, horbit, ← MulAction.index_stabilizer,
      ← MulAction.stabilizer_subgroupOf, FieldTheory.stabilizer_algHom_eq_fixingSubgroup,
      ← embeddingSubgroup_def, Subgroup.relIndex]
  have hgen : K⟮(y : L)⟯ = ⊤ := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top (K := K) (L := L) hy
  have he : 0 < (ramificationIndex L M : ℝ) := Nat.cast_pos.mpr ramificationIndex_pos
  let conjugateBreak (f : L →ₐ[K] M) : ℚ :=
    let v : ℤ := WithZero.log (normalizedValuationWithZero M (f (y : L) - algebraMap L M (y : L)))
    (v : ℚ) / ramificationIndex L M - 1
  have hmem (f : L →ₐ[K] M) (hf : f ≠ incl) :
      (herbrand L M t : ℝ) ≤ (conjugateBreak f : ℝ) ↔ f ∈ MulAction.orbit G incl := by
    have hne : f (y : L) - algebraMap L M (y : L) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hf (IntermediateField.algHom_ext_of_adjoin_eq_top hgen fun x hx ↦ by
        simpa [incl, Set.mem_singleton_iff.mp hx] using h)
    rw [mem_orbit_lowerRamificationGroupReal_iff hy, realAddValuation_of_ne_zero hne,
      WithTop.coe_le_coe]
    simp only [conjugateBreak, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_one]
    rw [le_sub_iff_add_le, le_div_iff₀ he, mul_comm]
  have hfilter : ((Finset.univ.filter (· ≠ incl)).filter fun f : L →ₐ[K] M ↦
      (herbrand L M t : ℝ) ≤ (conjugateBreak f : ℝ)) = orbit.erase incl := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, orbit]
    exact and_congr_right (hmem f)
  have hi : incl ∈ orbit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulAction.mem_orbit_self incl⟩
  rw [conjugateBreaks_def, Multiset.filter_map, Multiset.card_map]
  simp only [← Finset.filter_val, Function.comp_apply]
  rw [hfilter, ← Finset.card, Finset.card_erase_of_mem hi, ← hcard]
  have hpos := Finset.card_pos.mpr ⟨incl, hi⟩
  omega

omit [Module.Finite K L] in
open scoped Classical in
/-- **Polygon-to-break count.** The number of finite Newton slopes at most `-φ_{M/L}(t)`,
plus the zero root, is the size `[G_t : G_t ∩ Gal(M/L)]` of the orbit of the inclusion under
the lower ramification group `G_t` of `M/K`. This holds for Eisenstein extensions `L/K`
inside any finite Galois overfield `M/K`. -/
theorem one_add_card_filter_newtonSlopes_eq_relIndex {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : RamificationIndexDomain) :
    1 + (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
      (realAddValuation L)).filter fun s ↦ s ≤ -(herbrand L M t : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  obtain ⟨hα, hroot', -, -, -, -⟩ :=
    irreducible_and_realAddValuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  let y : 𝒪[L] := ⟨α, hα⟩
  have hy : Algebra.adjoin 𝒪[K] {y} = ⊤ :=
    algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hφ hroot' hgen
  have hmin : (minpoly 𝒪[K] y).map (algebraMap 𝒪[K] K) = minpoly K α :=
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
