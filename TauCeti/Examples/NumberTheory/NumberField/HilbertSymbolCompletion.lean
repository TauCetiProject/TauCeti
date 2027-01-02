/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Completion
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Quadratic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Classes of `K₂(ℚ)` in the completions of `ℚ`

The norm-residue maps at the places of `ℚ` are evaluated on classes of `K₂(ℚ)`.

* The class `{-1, -1}` has order two in `K₂` of the completion at `2`, where the quadratic symbol
  detects it, and it vanishes in `K₂` of the completion at every odd prime. So completion is not
  injective on `K₂`, although `ℚˣ → ℚ_pˣ` is injective.
* At `5` the symbols of degree four `(5, 2)` and `(2, 5)` are the fourth roots of unity with
  residues `2` and `3`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField
  Rat.HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields TauCeti.SymbolGroup

open scoped ValuativeRel WithZero

-- A completion of `ℚ` is an algebra over `ℚ` as a completion and as a field of characteristic zero.
-- The results on completions use the first structure, and instance search finds the second.
attribute [-instance] DivisionRing.toRatAlgebra

namespace TauCeti.HilbertSymbolCompletionExamples

/-! ### The class `{-1, -1}` -/

/-- The class `{-1, -1}` of `K₂(ℚ)` has order two in `K₂(ℚ₂)`. -/
theorem addOrderOf_map_symbol_neg_one_neg_one {p : Nat.Primes} (hp : (p : ℕ) = 2) :
    addOrderOf (SymbolGroup.map
      (algebraMap ℚ (((primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ))
        (symbol (-1) (-1))) = 2 := by
  refine addOrderOf_eq_prime (by rw [← map_nsmul, two_nsmul_symbol_neg_one, map_zero]) fun h ↦ ?_
  have h2 : normResidueHomAt (.inl (primesEquiv.symm p)) 2 (symbol (-1 : ℚˣ) (-1)) = 0 :=
    normResidueHomAt_inl_eq_zero_of_normResidueHomAdicCompletion_eq_zero _
      (by rw [normResidueHomAdicCompletion_apply, h, map_zero])
  have h1 {A : Type} [Ring A] (f : ℚ →+* A) : Units.map f.toMonoidHom (-1) = -1 := by ext; simp
  rw [normResidueHomAt_symbol, normResidueSymbolAt_inl, normResidueSymbolAtFinitePlace_two_eq,
    ofMul_eq_zero, EmbeddingLike.map_eq_one_iff, hilbertSymbol_unitAtFinitePlace_rat, h1] at h2
  obtain ⟨p, hp'⟩ := p
  obtain rfl : p = 2 := hp
  exact absurd (hilbertSymbol_neg_one_neg_one_padicTwo.symm.trans h2) (by decide)

/-- The class `{-1, -1}` of `K₂(ℚ)` vanishes in `K₂(ℚ_p)` for every odd prime `p`. -/
theorem map_symbol_neg_one_neg_one_eq_zero {p : Nat.Primes} (hp : (p : ℕ) ≠ 2) :
    SymbolGroup.map (algebraMap ℚ (((primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ))
      (symbol (-1) (-1)) = 0 := by
  refine map_algebraMap_symbol_neg_one_eq_zero _ (fun h ↦ hp ?_)
    (by rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one])
  have := (natCast_mem_iff_absNorm_asIdeal_dvd (primesEquiv.symm p) (n := 2)).1
    (by exact_mod_cast h)
  rw [absNorm_asIdeal, natGenerator_primesEquiv_symm] at this
  exact (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).1 this

/-- The map `K₂(ℚ) → K₂(ℚ_p)` is not injective for odd `p`. -/
example {p : Nat.Primes} (hp : (p : ℕ) ≠ 2) : ¬ Function.Injective
    (SymbolGroup.map (algebraMap ℚ (((primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ))) :=
  fun h ↦ by
    have h0 : symbol (-1 : ℚˣ) (-1) = 0 :=
      h ((map_symbol_neg_one_neg_one_eq_zero hp).trans (map_zero _).symm)
    simpa [h0] using addOrderOf_map_symbol_neg_one_neg_one (p := ⟨2, Nat.prime_two⟩) rfl

/-! ### The symbols of degree four of `2` and `5` at `5` -/

variable {v : HeightOneSpectrum (𝓞 ℚ)} (hv : Ideal.absNorm v.asIdeal = 5)
include hv

/-- The completion of `ℚ` at `5` contains the fourth roots of unity. -/
theorem hasEnoughRootsOfUnity_four : HasEnoughRootsOfUnity (v.adicCompletion ℚ) 4 := by
  have h := hasEnoughRootsOfUnity_natCard_residueField_sub_one (K := v.adicCompletion ℚ)
  rwa [natCard_residueField_adicCompletion_eq_absNorm, hv] at h

/-- The tame symbol of `{2, 5}` at `5` is the residue of `2`. -/
theorem coe_tameSymbolHom_symbol_two_five :
    (((v.valuation ℚ).tameSymbolHom
      (symbol (Units.mk0 2 two_ne_zero) (Units.mk0 5 (by norm_num)))).toMul :
        ResidueField (v.valuation ℚ).valuationSubring) = 2 := by
  have h2 : v.valuation ℚ 2 = 1 := by
    have h := v.valuation_eq_one_iff_notMem (K := ℚ) |>.2
      (natCast_notMem_asIdeal_of_absNorm_eq 2 hv (by decide))
    rwa [map_natCast, Nat.cast_ofNat] at h
  have h5 : v.valuation ℚ 5 = WithZero.exp (-1) := by
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 5, v.valuation_of_algebraMap]
    exact v.intValuation_singleton (by norm_num) (asIdeal_eq_span_of_natCast_mem Nat.prime_five
      ((natCast_mem_iff_absNorm_asIdeal_dvd v).2 hv.dvd))
  have := (v.valuation ℚ).tameSymbolHom_symbol_coe_of_ord_eq_one
    ⟨Units.mk0 2 two_ne_zero, (Valuation.mem_unitGroup_iff ..).2 h2⟩
    (t := Units.mk0 5 (by norm_num)) (by simp [Valuation.ord_def, h5])
  rw [this, toMul_ofMul, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  exact map_ofNat (residue (v.valuation ℚ).valuationSubring) 2

/-- The value of the norm-residue map of degree four at `5` is the image of a unit whose residue is
the inverse of the tame symbol. -/
theorem exists_residue_eq_and_coe_normResidueHom_eq [HasEnoughRootsOfUnity (v.adicCompletion ℚ) 4]
    (x : SymbolGroup ℚ) : ∃ ω : 𝒪[v.adicCompletion ℚ]ˣ,
      residue _ (ω : 𝒪[v.adicCompletion ℚ]) = (v.residueFieldValuationEquivAdicCompletion ℚ
        ((v.valuation ℚ).tameSymbolHom x).toMul)⁻¹ ∧
      ((normResidueHom (v.adicCompletion ℚ) 4
        (SymbolGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) x)).toMul : (v.adicCompletion ℚ)ˣ) =
          Units.map (algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) : _ →* _) ω := by
  have h4 : ((4 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := natCast_notMem_asIdeal_of_absNorm_eq 4 hv (by decide)
  refine ⟨teichmuller _ (Units.map (v.residueFieldValuationEquivAdicCompletion ℚ : _ →* _)
    ((v.valuation ℚ).tameSymbolHom x).toMul)⁻¹, ?_, ?_⟩
  · simp
  · rw [v.coe_normResidueHom_map_algebraMap_eq_zpow_neg h4, hv, map_inv, map_inv]
    simp

/-- The symbol of degree four `(2, 5)` at `5` is the fourth root of unity with residue `3`. -/
example [HasEnoughRootsOfUnity (v.adicCompletion ℚ) 4] : ∃ ω : 𝒪[v.adicCompletion ℚ]ˣ,
    residue _ (ω : 𝒪[v.adicCompletion ℚ]) = 3 ∧
    ((normResidueHom (v.adicCompletion ℚ) 4 (SymbolGroup.map (algebraMap ℚ (v.adicCompletion ℚ))
      (symbol (Units.mk0 2 two_ne_zero) (Units.mk0 5 (by norm_num))))).toMul :
        (v.adicCompletion ℚ)ˣ) =
      Units.map (algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) : _ →* _) ω := by
  obtain ⟨ω, h, hω⟩ := exists_residue_eq_and_coe_normResidueHom_eq hv
    (symbol (Units.mk0 2 two_ne_zero) (Units.mk0 5 (by norm_num)))
  refine ⟨ω, h.trans ?_, hω⟩
  have h5 : (5 : 𝓀[v.adicCompletion ℚ]) = 0 := by
    exact_mod_cast (natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ) v (n := 5)).2
      ((natCast_mem_iff_absNorm_asIdeal_dvd v).2 hv.dvd)
  rw [coe_tameSymbolHom_symbol_two_five hv, map_ofNat]
  exact inv_eq_of_mul_eq_one_right (by linear_combination h5)

/-- The symbol of degree four `(5, 2)` at `5` is the fourth root of unity with residue `2`. -/
example [HasEnoughRootsOfUnity (v.adicCompletion ℚ) 4] : ∃ ω : 𝒪[v.adicCompletion ℚ]ˣ,
    residue _ (ω : 𝒪[v.adicCompletion ℚ]) = 2 ∧
    ((normResidueHom (v.adicCompletion ℚ) 4 (SymbolGroup.map (algebraMap ℚ (v.adicCompletion ℚ))
      (symbol (Units.mk0 5 (by norm_num)) (Units.mk0 2 two_ne_zero)))).toMul :
        (v.adicCompletion ℚ)ˣ) =
      Units.map (algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) : _ →* _) ω := by
  obtain ⟨ω, h, hω⟩ := exists_residue_eq_and_coe_normResidueHom_eq hv
    (symbol (Units.mk0 5 (by norm_num)) (Units.mk0 2 two_ne_zero))
  refine ⟨ω, h.trans ?_, hω⟩
  rw [symbol_swap, map_neg, toMul_neg, Units.val_inv_eq_inv_val,
    coe_tameSymbolHom_symbol_two_five hv, map_inv₀, inv_inv, map_ofNat]

end TauCeti.HilbertSymbolCompletionExamples
