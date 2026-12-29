/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Congruences for integral unit ideles

An integral adelic unit extended by one at infinity belongs to the idele congruence subgroup
exactly when it reduces to one modulo the finite part. If a nonzero algebraic integer has the same
residue as the unit and is positive at the prescribed real places, its principal idele divided
by the unit idele is congruent to one at the places of the modulus.
-/

public section

open IsDedekindDomain FiniteAdeleRing NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)

/-- For an integral unit idele only the residue at the finite part needs to be tested. -/
theorem integralUnitIdele_mem_ideleCongruenceSubgroup_iff (u : (integralAdeles (𝓞 K) K)ˣ) :
    integralUnitIdele (𝓞 K) K u ∈ ideleCongruenceSubgroup 𝔪 ↔
      Units.map (integralAdelesToQuotient K 𝔪.finitePart_ne_bot).toMonoidHom u = 1 := by
  rw [← MonoidHom.mem_ker, ← Ideal.principalUnitGroup_ker,
    ker_integralAdelesToQuotient, Ideal.mem_principalUnitGroup]
  refine ⟨fun hu ↦ mem_completedIdeal_iff_forall_valued_le.mpr fun v k _ hk ↦ ?_,
    fun hu ↦ mem_ideleCongruenceSubgroup_iff.mpr
      ⟨fun v _ ↦ u.valued_ideleFiniteCoord_integralUnitIdele_eq_one v, fun v _ ↦ ?_, by simp⟩⟩
  · simpa [← HeightOneSpectrum.coe_ideleFiniteCoord] using
      ideleCongruenceSubgroup.valued_snd_sub_one_le_of_pow_dvd hu (Ideal.dvd_iff_le.mpr hk)
  · simpa using valued_le_of_mem_completedIdeal
      (Ideal.le_of_dvd (𝔪.pow_exponent_dvd_finitePart v)) hu

/-- Let `x : Kˣ` be the image of `a : 𝓞 K`. If `a` and the integral adelic unit `u` have the same
residue modulo the finite part of `𝔪`, and `a` is positive at the real places of `𝔪`, then the
principal idele of `x` divided by the idele of `u` is congruent to one modulo `𝔪`. -/
theorem unitEmbedding_div_integralUnitIdele_mem_ideleCongrOneSubgroup {x : Kˣ} {a : 𝓞 K}
    (hx : (x : K) = a) {u : (integralAdeles (𝓞 K) K)ˣ}
    (hu : Ideal.Quotient.mk 𝔪.finitePart a = integralAdelesToQuotient K 𝔪.finitePart_ne_bot u)
    (hpos : ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (a : K)) :
    IdeleGroup.unitEmbedding (𝓞 K) K x / integralUnitIdele (𝓞 K) K u ∈ ideleCongrOneSubgroup 𝔪 := by
  rw [← integralAdelesToQuotient_algebraMap (K := K) 𝔪.finitePart_ne_bot,
    integralAdelesToQuotient_eq_iff] at hu
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun w hw ↦ by simpa [hx] using hpos w hw⟩
  have hv := valued_le_of_mem_completedIdeal (Ideal.le_of_dvd (𝔪.pow_exponent_dvd_finitePart v)) hu
  rw [Subalgebra.coe_sub, coe_algebraMap_integralAdeles] at hv
  simp only [map_div, Units.val_div_eq_div_val,
    div_sub_one (v.ideleFiniteCoord (integralUnitIdele (𝓞 K) K u)).ne_zero,
    Valuation.map_div, Units.valued_ideleFiniteCoord_integralUnitIdele_eq_one, div_one]
  simpa [hx, HeightOneSpectrum.algebraMap_adicCompletion] using hv

end TauCeti.GlobalNumberFields
