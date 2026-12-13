/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.FormMeasure
import TauCeti.NumberTheory.LFunctions.Mertens.ConvergenceFactor
import TauCeti.Order.Northcott.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The form `dx/x` and the normalized idele measure

Over a number field the local form measures on the multiplicative groups give the integral
unit box a vanishing product of masses. This holds for the net over **all** finite sets of
places: Mertens' product (`TauCeti.LFunctions.tendsto_prod_one_sub_inv_absNorm_nhds_zero`)
gives the limit along norm cutoffs, and each additional place only decreases the product.

In contrast, inserting the convergence factors `(1 - (N v)⁻¹)⁻¹` gives the box formula for
`TauCeti.GlobalNumberFields.ideleHaar`. The calculation uses the restricted Haar product
`IsDedekindDomain.FiniteAdeleRing.haarMeasure_preimage_box` and the local identity
`TauCeti.unitsHaar_eq_smul_unitsFormMeasure`.
For the convergence factors see Z. Rosengarten, *Tamagawa numbers and other invariants of
pseudo-reductive groups over global function fields*, §1, p. 2.
-/

public section

open Filter NumberField IsDedekindDomain
open scoped ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]
  [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]

/-- The product over the finite places of the `|dx/x|`-masses of `𝒪_vˣ` converges to zero.
Here `dx` is normalized by giving `𝒪_v` volume one. -/
theorem hasProd_unitsFormMeasure_units_adicCompletionIntegers :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K))
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) 0 := by
  simp only [HeightOneSpectrum.unitsFormMeasure_units_adicCompletionIntegers]
  let N := fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal
  have hle (v) : 1 - (N v : ℝ≥0∞)⁻¹ ≤ 1 := tsub_le_self
  obtain ⟨a, ha⟩ := ENNReal.multipliable_of_le_one hle
  suffices a = 0 by rwa [← this]
  have hfin : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha.le_one hle)
  -- Identify the real value of the limit on the cofinal family of norm cutoffs.
  have hlim := (ENNReal.tendsto_toReal hfin).comp (ha.comp (tendsto_normLE_atTop N))
  refine ((ENNReal.toReal_eq_zero_iff a).mp (tendsto_nhds_unique hlim ?_)).resolve_right hfin
  refine (LFunctions.tendsto_prod_one_sub_inv_absNorm_nhds_zero K).congr fun x ↦ ?_
  rw [finprod_ite_le_eq_prod_normLE N (fun v ↦ 1 - (N v : ℝ)⁻¹)]
  simp only [Function.comp_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hN : 1 ≤ (N v : ℝ≥0∞) := by exact_mod_cast v.one_lt_absNorm.le
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hN) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

variable {K}

/-- The normalized idele measure of an archimedean set times a finite-idele box is its
archimedean mass times the product of the corrected local form masses. Each factor in the
`finprod` is one wherever the box prescribes just `𝒪_vˣ`. -/
theorem ideleHaar_preimage_prod_box (s : Set (InfiniteAdeleRing K)ˣ)
    {C : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ
        (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K ⁻¹' RestrictedProduct.box C)) =
      infiniteIdeleHaar K s * ∏ᶠ v, (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ *
        unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)) (C v) := by
  rw [ideleHaar_preimage_prod, FiniteAdeleRing.haarMeasure_preimage_box _ K hC]
  refine congrArg (infiniteIdeleHaar K s * ·) (finprod_congr fun v ↦ ?_)
  rw [unitsHaar_eq_smul_unitsFormMeasure _ (localAddHaar_integer _),
    v.natCard_residueField_adicCompletion_eq_absNorm, smul_apply, smul_eq_mul]

end TauCeti.GlobalNumberFields
