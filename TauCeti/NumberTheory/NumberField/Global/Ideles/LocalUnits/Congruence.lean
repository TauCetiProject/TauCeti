/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.IntegralUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product

/-!
# Congruences for local units at a product modulus

Extending units above `p` by one gives an idele congruent to one at any base modulus
`𝔣` prime to `(p)`. For any base modulus and nonzero `p`, removing the components above `p` from
a base congruence idele gives a congruence idele for `pⁿ 𝔣`.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.LocalUnitsAt

namespace IsCoprime

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {𝔣 : Modulus K}

/-- Local units satisfy all congruences and signs at a modulus prime to `(p)`. -/
theorem toIdele_mem_ideleCongruenceSubgroup
    (h : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    (u : LocalUnitsAt (𝓞 K) K p) : toIdele (𝓞 K) K p u ∈ ideleCongruenceSubgroup 𝔣 := by
  rw [toIdele_apply, integralUnitIdele_mem_ideleCongruenceSubgroup_iff]
  apply Units.ext
  simp [integralAdelesToQuotient_toIntegralAdelesUnits_eq_one_of_isCoprime K p _ h.symm]

end IsCoprime

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [NeZero p] {𝔣 : Modulus K}

/-- If the tuple agrees with a base congruence idele at the places above `p`, dividing out
the tuple gives a congruence idele for `pⁿ 𝔣`, even when `(p)` and `𝔣` share factors. -/
theorem inv_toIdele_mul_mem_ideleCongruenceSubgroup
    (u : LocalUnitsAt (𝓞 K) K p) (n : ℕ)
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ ideleCongruenceSubgroup 𝔣)
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} →
      v.ideleFiniteCoord (toIdele (𝓞 K) K p u) = v.ideleFiniteCoord x) :
    (toIdele (𝓞 K) K p u)⁻¹ * x ∈ ideleCongruenceSubgroup (Modulus.spanNat K (p ^ n) * 𝔣) := by
  refine ideleCongruenceSubgroup.inv_mul_mem_of_forall_eq
    (S := {v | v.asIdeal ∣ Ideal.span {(p : 𝓞 K)}}) (fun v hv ↦ ?_)
    (by simp [Finset.union_subset_iff]) hx hu
    (fun v hv ↦ by simp [ideleFiniteCoord_toIdele_of_not_dvd u v hv]) (by simp)
  rw [Modulus.exponent_mul, Modulus.exponent_eq_zero_of_notMem_support (by
    rw [Modulus.mem_support_iff, Modulus.spanNat_pow_finitePart]
    exact fun hd ↦ hv (v.prime.dvd_of_dvd_pow hd)), zero_add]

/-- For a global unit congruent to one modulo `𝔣`, dividing a tuple by its diagonal image
or dividing the extended idele by the principal idele gives the same congruence test
modulo `pⁿ 𝔣`. -/
theorem toIdele_mul_diagonal_inv_mem_ideleCongruenceSubgroup_iff
    (u : LocalUnitsAt (𝓞 K) K p) (n : ℕ)
    {ε : (𝓞 K)ˣ} (hε : ε ∈ unitsCongruenceSubgroup 𝔣) :
    toIdele (𝓞 K) K p (u * (diagonal (𝓞 K) K p ε)⁻¹) ∈
        ideleCongruenceSubgroup (Modulus.spanNat K (p ^ n) * 𝔣) ↔
      toIdele (𝓞 K) K p u * (IdeleGroup.unitEmbedding (𝓞 K) K
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε))⁻¹ ∈
          ideleCongruenceSubgroup (Modulus.spanNat K (p ^ n) * 𝔣) := by
  have h := inv_toIdele_mul_mem_ideleCongruenceSubgroup (diagonal (𝓞 K) K p ε) n
    (unitEmbedding_mem_ideleCongruenceSubgroup_iff.mpr (Subgroup.mem_map_of_mem _ hε))
    (fun v hv ↦ by
      rw [ideleFiniteCoord_toIdele_of_dvd _ _ hv, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
      exact Units.ext (by simp [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]))
  rw [map_mul, map_inv, ← mul_mem_cancel_right (inv_mem h)]
  simp [mul_assoc]

end TauCeti.GlobalNumberFields.LocalUnitsAt
