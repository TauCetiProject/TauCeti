/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Unramified.ProductFormula
import TauCeti.Data.Nat.ModEq
import TauCeti.NumberTheory.Cyclotomic.Place.Translates
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.AboveLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Valuation.CharZero

/-!
# The product formula over a cyclotomic field at a split prime

Let `Ω` be the algebraic closure of `ℚ`, `μ ∈ Ω` a primitive `M`-th root of unity and
`q ≡ 1 mod M` a prime, which splits completely in `ℚ(μ)`. Let `𝔅` be a place of `Ω` above `q`. For
elements `s u` of `Gal(Ω/ℚ)` acting on `μ` by the units `u` mod `M`, the places of `ℚ(μ)` above `q`
are the places below the `(s u)⁻¹ • 𝔅`, each exactly once
(`ValuationSubring.LiesOver.eq_iff_localModularCyclotomicCharacter_eq`,
`ValuationSubring.LiesOver.mem_range_iff_comap_eq`). If `φ` is an arithmetic Frobenius at `𝔅`, then
`(s u)⁻¹ φ (s u)` is one at `(s u)⁻¹ • 𝔅`, and `y ∈ ℚ(μ)` has there the order of `s u y` at `𝔅`.
This turns the product formula on valuations over `ℚ(μ)`
(`TauCeti.GaloisRep.unramifiedProductFormula`) into a sum over the units mod `M`.

The formula is for a locally constant character `χ` of `Gal(Ω/ℚ(μ))` that is unramified at every
finite place, and an element `y ∈ ℚ(μ)` that is a unit at every finite place not above `q` where
`χ` is nontrivial on the decomposition group. Moreover `χ` has to be trivial at every element acting
as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0`.

## Main results

* `TauCeti.GaloisRep.unramifiedProductFormula_adjoin_of_modEq_one`: the product formula on
  valuations over `ℚ(μ)`, at a prime `q ≡ 1 mod M`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise ComplexConjugate

namespace TauCeti.GaloisRep

open _root_.IntermediateField

local notation "Ω" => AlgebraicClosure ℚ

/-- **The product formula over `ℚ(μ_M)` at a split prime.** Let `q ≡ 1 mod M` be a prime, `φ` an
arithmetic Frobenius element at a place `𝔅` of `Ω` above `q`, and `φ' u` automorphisms over
`ℚ(μ)` restricting to `(s u)⁻¹ φ (s u)`, with `s u` acting on `μ_M` by `u`. Let `χ` be a locally
constant character of `Gal(Ω/ℚ(μ))` and `y ∈ ℚ(μ)`. Suppose that `χ` is trivial at every
element acting as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0` and on the
inertia groups above `q`, and at every place `B ≠ Ω` of `Ω` not above `q` trivial on the
decomposition group, or on the inertia group with `y` a unit there. If `s u y` has the valuation of
`q ^ k u` at `𝔅`, then `∑_u k u • χ (φ' u) = 0`. -/
theorem unramifiedProductFormula_adjoin_of_modEq_one {M : ℕ} [NeZero M] {μ : Ω}
    (hμ : IsPrimitiveRoot μ M) {q : ℕ} (hq : q.Prime) (hqM : q ≡ 1 [MOD M])
    {𝔅 : ValuationSubring Ω} (h𝔅 : 𝔅.valuation (q : Ω) < 1) {φ : Gal(Ω/ℚ)}
    (hφ : 𝔅.IsFrob Gal(Ω/ℚ) q φ) {s : (ZMod M)ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u, localModularCyclotomicCharacter ℚ M (s u) = u) {φ' : (ZMod M)ˣ → Ω ≃ₐ[ℚ⟮μ⟯] Ω}
    (hφ' : ∀ u, (φ' u).restrictScalars ℚ = (s u)⁻¹ * φ * s u) {V : Type*} [AddCommGroup V]
    (χ : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V) (hχ : IsLocallyConstant χ) {y : ℚ⟮μ⟯}
    (hreal : ∀ g : Ω ≃ₐ[ℚ⟮μ⟯] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) →
      (σ (y : Ω)).re < 0 → χ g = 1)
    (hI : ∀ B : ValuationSubring Ω, B.valuation (q : Ω) < 1 →
      ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ g = 1)
    (hoff : ∀ B : ValuationSubring Ω, B ≠ ⊤ → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ g = 1) ∧ B.valuation (y : Ω) = 1))
    {k : (ZMod M)ˣ → ℤ} (hk : ∀ u, 𝔅.valuation (s u y) = 𝔅.valuation (q : Ω) ^ k u) :
    ∑ u, k u • (χ (φ' u)).toAdd = 0 := by
  have : IsCyclotomicExtension {M} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField ℚ⟮μ⟯ := IsCyclotomicExtension.numberField {M} ℚ _
  have : Fact q.Prime := ⟨hq⟩
  -- `y` is nonzero, as its conjugates have the valuation of a power of `q`
  have hy : y ≠ 0 := fun h ↦ zpow_ne_zero (k 1)
    (𝔅.valuation.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)) (by simp [← hk 1, h])
  have hsinv u : localModularCyclotomicCharacter ℚ M ((s u)⁻¹ : Gal(Ω/ℚ)) = u⁻¹ := by simp [hs]
  -- the places `w u` of `ℚ(μ)` below `(s u)⁻¹ • 𝔅` are distinct, with residue fields of order `q`
  have hAq : ∀ u, ((s u)⁻¹ • 𝔅).valuation (q : Ω) < 1 := fun u ↦
    isAboveLevel_iff.mp ((isAboveLevel_smul_iff _).mpr (isAboveLevel_iff.mpr h𝔅))
  choose w hw hwq using fun u ↦
    ((s u)⁻¹ • 𝔅).exists_liesOver_of_valuation_natCast_lt_one (K := ℚ⟮μ⟯) hq.ne_zero (hAq u)
  have hwL : ∀ u, (w u).asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := fun u ↦
    (NumberField.liesOver_span_natCast_iff (w u).isPrime.ne_top).mpr (hwq u)
  have hcard : ∀ u, Nat.card (𝓞 ℚ⟮μ⟯ ⧸ (w u).asIdeal) = q := fun u ↦ by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      TauCeti.NumberField.absNorm_eq_of_modEq_one hqM]
  have hwinj : Function.Injective w := fun u u' h ↦ by
    rwa [ValuationSubring.LiesOver.eq_iff_localModularCyclotomicCharacter_eq hμ hq h𝔅
      ((Nat.modEq_iff_dvd' hq.one_le).mp hqM.symm) (hw u) (hw u'), hsinv, hsinv, inv_inj] at h
  -- the Frobenius elements
  have hFrob : ∀ u, ((s u)⁻¹ • 𝔅).IsFrob (Ω ≃ₐ[ℚ⟮μ⟯] Ω) (Nat.card (𝓞 ℚ⟮μ⟯ ⧸ (w u).asIdeal))
      (φ' u) := fun u ↦ ValuationSubring.isFrob_restrictScalars_iff (R := ℚ) |>.mp <| by
    have h := ValuationSubring.IsFrob.conj _ _ hφ (s u)⁻¹
    rwa [inv_inv, ← hφ' u, ← hcard u] at h
  -- they are all the places above `q`
  have hplaces : ∀ v ∉ Set.range w, ∀ B : ValuationSubring Ω, B.LiesOver v →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ g = 1) ∧ v.valuation ℚ⟮μ⟯ y = 1) := by
    intro v hv B hB
    rcases ((B.valuation_le_one_iff _).mpr (natCast_mem B q)).lt_or_eq with hqB | hqB
    · exact absurd ((ValuationSubring.LiesOver.mem_range_iff_comap_eq hμ
        (fun g ↦ ⟨(localModularCyclotomicCharacter ℚ M g)⁻¹, by rw [hsinv, inv_inv]⟩) hw hB).mpr
          (ValuationSubring.comap_algebraMap_rat_eq_of_natCast_mem_nonunits hq
            (B.mem_nonunits_iff.mpr hqB) (𝔅.mem_nonunits_iff.mpr h𝔅))) hv
    · exact (hoff B (hB.ne_top_of_ne_bot (FaithfulSMul.algebraMap_injective _ _) v.ne_bot)
        hqB).imp_right fun h ↦
          ⟨h.1, (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff B hB y).mp h.2⟩
  have key := unramifiedProductFormula w (fun u ↦ (s u)⁻¹ • 𝔅) φ' χ hχ hreal hwinj hw
    (fun u ↦ hI _ (hAq u)) hFrob hplaces
  -- the orders of `y` at the places `w u`
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) key
  rw [(ValuationSubring.LiesOver.ord_eq_iff_valuation_eq_zpow _ (hw u) hy
    (IsCyclotomicExtension.Rat.valuation_natCast_eq_exp_neg_one
      (Nat.not_dvd_of_modEq_one hq.ne_one hqM) (w u))).mpr]
  have h := (ValuationSubring.valuation_pointwise_smul_smul_eq_iff 𝔅 (s u)⁻¹
    (a := s u • (y : Ω)) (b := (q : Ω) ^ k u)).mpr (by rw [AlgEquiv.smul_def, hk, map_zpow₀])
  rw [inv_smul_smul] at h
  simpa only [IntermediateField.algebraMap_apply, AlgEquiv.smul_def, map_zpow₀, map_natCast] using h

end TauCeti.GaloisRep
