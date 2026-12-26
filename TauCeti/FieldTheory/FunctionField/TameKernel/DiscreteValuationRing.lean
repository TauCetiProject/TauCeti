/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup

/-!
# The tame symbol of a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K` and residue field `κ`. The tame symbol
of the normalized valuation of `R` is a homomorphism `K₂ᴹ(K) → κˣ`
(`TauCeti.IsDiscreteValuationRing.tameHom`), written additively. Its value on `{f, g}` is the
residue of any unit `a` of `R` whose image in `K` is the tame unit
`(-1) ^ (ord f * ord g) * f ^ ord g * g ^ (-ord f)`
(`TauCeti.IsDiscreteValuationRing.tameHom_toK2_single_of_algebraMap_eq`).

## Main definitions

* `TauCeti.IsDiscreteValuationRing.tameHom R K`: the tame symbol of `R` on `K₂ᴹ(K)`.

## Main results

* `TauCeti.IsDiscreteValuationRing.tameHom_toK2_eq_zero_of_forall_ord_eq_zero`: the tame symbol
  kills the class of a symbol candidate all of whose functions have order zero.
* `TauCeti.IsDiscreteValuationRing.tameHom_degreeMap`: the ramification formula along a local
  homomorphism of discrete valuation rings.
* `TauCeti.IsDiscreteValuationRing.tameHom_eq_zero_iff`: its kernel is that of the tame symbol of
  the valuation.

## References

* C. Weibel, *The K-book*, Lemma III.6.3 and Remark III.6.3.1.
-/

public section

open IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.IsDiscreteValuationRing

open SymbolCandidate

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The normalized valuation on `K`. -/
local notation "v" => valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R)

/-- The **tame symbol of a discrete valuation ring** `R` with fraction field `K`, as a homomorphism
from `K₂ᴹ(K)` to the units of the residue field of `R`, written additively. -/
noncomputable def tameHom :
    MilnorK.degree K 2 →+ Additive (IsLocalRing.ResidueField R)ˣ :=
  (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv
    (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm :
      _ ≃* IsLocalRing.ResidueField R)).toAdditive.toAddMonoidHom.comp
    ((v).tameSymbolHom.comp (MilnorK.degreeTwoEquiv K).toLinearMap.toAddMonoidHom)

variable {R K}

/-- The tame symbol of `R` vanishes on a class exactly when the tame symbol of the normalized
valuation of `R` does. -/
theorem tameHom_eq_zero_iff (x : MilnorK.degree K 2) :
    tameHom R K x = 0 ↔ (v).tameSymbolHom (MilnorK.degreeTwoEquiv K x) = 0 := by
  simp [tameHom]

/-- **The tame symbol of `R` at `{f, g}` is the residue of the tame unit of `f` and `g`**, that is,
of any unit `a` of `R` whose image in `K` is that tame unit. -/
theorem tameHom_toK2_single_of_algebraMap_eq {f g : Kˣ} {a : Rˣ}
    (h : algebraMap R K a = (v).tameUnit f g) (n : ℤ) :
    tameHom R K (toK2 (Finsupp.single (f, g) n)) =
      n • Additive.ofMul (Units.map (IsLocalRing.residue R : R →* _) a) := by
  have ha : (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm
      ((v).valuationSubring.unitGroupMulEquiv ⟨_, (v).tameUnit_mem_unitGroup f g⟩) = a := by
    rw [RingEquiv.symm_apply_eq]
    ext
    simp [h]
  have hres : Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv
      (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm :
        _ ≃* IsLocalRing.ResidueField R)
        ((v).tameSymbol f g) = Units.map (IsLocalRing.residue R : R →* _) a := by
    ext
    simp only [Units.coe_mapEquiv, Units.coe_map, MonoidHom.coe_ofClass, Valuation.tameSymbol_def,
      ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← ha]
    exact IsLocalRing.ResidueField.map_residue _ _
  simp [tameHom, hres]

/-- The tame unit of two elements of `Kˣ` is the image of a unit of `R`. -/
theorem exists_algebraMap_eq_tameUnit (f g : Kˣ) :
    ∃ a : Rˣ, algebraMap R K a = (v).tameUnit f g := by
  refine ⟨Units.map (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R)
    (K := K)).symm.toMonoidHom
      ((v).valuationSubring.unitGroupMulEquiv ⟨_, (v).tameUnit_mem_unitGroup f g⟩), ?_⟩
  simp [← _root_.IsDiscreteValuationRing.coe_equivValuationSubring]

/-- **The tame symbol of `R` kills the class of a candidate all of whose functions have order
zero.** -/
theorem tameHom_toK2_eq_zero_of_forall_ord_eq_zero {α : SymbolCandidate K}
    (h : ∀ fg ∈ α.support, (v).ord (fg.1 : K) = 0 ∧ (v).ord (fg.2 : K) = 0) :
    tameHom R K (toK2 α) = 0 := by
  rw [← α.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun fg hfg ↦ ?_
  rw [tameHom_eq_zero_iff, degreeTwoEquiv_toK2_single, map_zsmul, Valuation.tameSymbolHom_symbol,
    Valuation.tameSymbol_of_ord_eq_zero _ (h fg hfg).1 (h fg hfg).2, ofMul_one, smul_zero]

/-- **The ramification formula for the tame symbol of discrete valuation rings.** Let `φ : R → R'`
be a local homomorphism of discrete valuation rings and let `τ : K → K'` be a compatible map of
fraction fields which multiplies orders by `e`. Then the tame symbol of `R'` on the image of a class
of `K₂ᴹ(K)` is the `e`-th power of the image of its tame symbol under the map of residue fields. -/
theorem tameHom_degreeMap {R' K' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R') [IsLocalHom φ] (τ : K →+* K')
    (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a)) {e : ℤ}
    (he : ∀ f, (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).ord (τ f) =
      e * (v).ord f) (x : MilnorK.degree K 2) :
    tameHom R' K' (MilnorK.degreeMap τ 2 x) =
      e • (Units.map (IsLocalRing.ResidueField.map φ : _ →* _)).toAdditive (tameHom R K x) := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => simp only [map_add, zsmul_add, hα, hβ]
  | single fg n =>
    obtain ⟨f, g⟩ := fg
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_tameUnit (R := R) f g
    let _ := τ.toAlgebra
    have hu := congrArg Units.val ((v).tameUnit_map_algebraMap
      (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')) he f g)
    have hae : algebraMap R' K' ((Units.map (φ : R →* R') a ^ e : R'ˣ) : R') =
        (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).tameUnit
          (Units.map (τ : K →* K') f) (Units.map (τ : K →* K') g) := by
      have hφ : Units.map (algebraMap R' K' : R' →* K') (Units.map (φ : R →* R') a) =
          Units.map (τ : K →* K') ((v).tameUnit f g) := by
        ext
        simp [← h, ha]
      refine Eq.trans ?_ hu.symm
      rw [← MonoidHom.coe_ofClass (algebraMap R' K'), ← Units.coe_map, map_zpow, hφ]
      rfl
    rw [degreeMap_toK2_single, tameHom_toK2_single_of_algebraMap_eq hae,
      tameHom_toK2_single_of_algebraMap_eq ha]
    simp only [map_zpow, map_zsmul, ofMul_zpow, smul_comm e n]
    congr 2

end TauCeti.IsDiscreteValuationRing
