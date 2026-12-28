/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import TauCeti.Algebra.Algebra.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.WeightSpace
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# Kashiwara's projection from the negative half

Kashiwara's projection `π_λ : f → V(λ)` acts on the highest vector by the embedding
`θᵢ ↦ FᵢKᵢ`. For nonzero `q`, it is surjective and on degree `ν` it differs from the action by
`θᵢ ↦ Fᵢ` by a nonzero power of `q`. For generic `q`, the degreewise images are the corresponding
weight spaces. For dominant `λ` and nonzero `q`, the kernel is the sum of the left ideals generated
by the powers `θᵢ^(⟨λ, hᵢ⟩ + 1)`. The divided powers give the same kernel when the corresponding
quantum factorials are nonzero.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, §8.1.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "Hₖ" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒢ₖ" => halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "V" => IrreducibleIntegrable D q lam
local notation "u" => highestVector D q lam
local notation "θₖ" => halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "φ(" h ")" => halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding_inv_mul_cancel D h)

variable (lam) in
/-- Kashiwara's projection `π_λ`, sending `P` to `κ(P) u_λ`. -/
def kashiwaraProjection (hq : q ≠ 0) : Hₖ →ₗ[K] V :=
  ((LinearMap.toSpanSingleton (QuantizedEnvelopingAlgebra D q) V u).restrictScalars K) ∘ₗ
    (kashiwaraEmbedding D hq).toLinearMap

theorem kashiwaraProjection_apply (hq : q ≠ 0) (x : Hₖ) :
    kashiwaraProjection lam hq x = kashiwaraEmbedding D hq x • u := (rfl)

@[simp]
theorem kashiwaraProjection_one (hq : q ≠ 0) :
    kashiwaraProjection lam hq 1 = u := by
  rw [kashiwaraProjection_apply, map_one, one_smul]

@[simp]
theorem kashiwaraProjection_generator (hq : q ≠ 0) (i : ι) :
    kashiwaraProjection lam hq (θₖ i) = normalizedF D q i • u := by
  rw [kashiwaraProjection_apply, kashiwaraEmbedding_generator]

/-- Acting on a product in the negative half amounts to applying its left factor via `κ`
after projecting its right factor. -/
theorem kashiwaraProjection_mul (hq : q ≠ 0) (x y : Hₖ) :
    kashiwaraProjection lam hq (x * y) =
      kashiwaraEmbedding D hq x • kashiwaraProjection lam hq y := by
  simp only [kashiwaraProjection_apply, map_mul, mul_smul]

/-- On a homogeneous element the two normalizations of the projection differ by one power of
the quantum parameter. -/
theorem kashiwaraProjection_of_mem_halfGradedPiece (hq : q ≠ 0) {ν : ι →₀ ℕ} {x : Hₖ}
    (hx : x ∈ 𝒢ₖ ν) :
    kashiwaraProjection lam hq x =
      q ^ (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν)) •
        (negativeHalfInv D hq x • u) := by
  rw [kashiwaraProjection_apply, kashiwaraEmbedding_apply, negativeHalfInv_apply]
  exact kashiwaraEquiv_negativeHalf_smul D hq highestVector_mem_weightSpace
    (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)

private theorem map_kashiwaraProjection_halfGradedPiece_eq_map_negativeHalfSmul
    (hq : q ≠ 0) (ν : ι →₀ ℕ) :
    (𝒢ₖ ν).map (kashiwaraProjection lam hq) = (𝒢 ν).map (negativeHalfSmul u) := by
  let e : H ≃ₐ[K] Hₖ := φ(hq)
  let c : K := q ^ (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν))
  rw [← Submodule.map_smul (negativeHalfSmul u) (𝒢 ν) c (zpow_ne_zero _ hq)]
  ext m
  simp only [Submodule.mem_map, LinearMap.smul_apply, negativeHalfSmul_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e.symm x, halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx, ?_⟩
    rw [kashiwaraProjection_of_mem_halfGradedPiece hq hx, negativeHalfInv_apply]
  · rintro ⟨x, hx, rfl⟩
    have hx' : e x ∈ 𝒢ₖ ν := halfEquivInv_mem_halfGradedPiece _ _ _ hx
    refine ⟨e x, hx', ?_⟩
    rw [kashiwaraProjection_of_mem_halfGradedPiece hq hx', negativeHalfInv_apply,
      e.symm_apply_apply]

/-- For generic `q`, the image of the degree-`ν` piece under `π_λ` is the weight space of
weight `λ - ν`. -/
theorem map_kashiwaraProjection_halfGradedPiece (hq : IsGenericQuantumParameter q) (ν : ι →₀ ℕ) :
    (𝒢ₖ ν).map (kashiwaraProjection lam hq.ne_zero) =
      weightSpace D q V (lam - D.degreeWeight ν) := by
  rw [map_kashiwaraProjection_halfGradedPiece_eq_map_negativeHalfSmul,
    weightSpace_eq_map_negativeHalfSmul hq highestVector_mem_weightSpace e_smul_highestVector
      span_highestVector (sub_add_cancel lam _)]

/-- Kashiwara's projection onto `V(λ)` is surjective for nonzero `q`. -/
theorem kashiwaraProjection_surjective (hq : q ≠ 0) :
    Function.Surjective (kashiwaraProjection (D := D) lam hq) := by
  rw [← LinearMap.range_eq_top, ← Submodule.map_top,
    ← (DirectSum.Decomposition.isInternal 𝒢ₖ).submodule_iSup_eq_top, Submodule.map_iSup]
  simp_rw [map_kashiwaraProjection_halfGradedPiece_eq_map_negativeHalfSmul hq]
  rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal 𝒢).submodule_iSup_eq_top,
    Submodule.map_top, LinearMap.range_eq_top]
  exact negativeHalfSmul_surjective highestVector_mem_weightSpace e_smul_highestVector
    span_highestVector

/-- For nonzero `q`, transporting the source by the inverse-braiding equivalence gives the same
vanishing condition as the action by Lusztig's negative half. -/
theorem kashiwaraProjection_eq_zero_iff (hq : q ≠ 0) (x : Hₖ) :
    kashiwaraProjection lam hq x = 0 ↔ negativeHalfInv D hq x • u = 0 := by
  let U := QuantizedEnvelopingAlgebra D q
  -- The torus factors in the images of the relations act by scalars on the highest vector.
  have hpres (a : U ≃ₐ[K] U) (hk : ∀ y, a (k D q y) = k D q y)
      (he : ∀ i, a (e D q i) • u = 0)
      (hf : ∀ i, a (f D q i) ^ ((D.coweight lam i).toNat + 1) • u = 0)
      {v : U} (hv : v • u = 0) : a v • u = 0 := by
    rw [smul_highestVector_eq_zero_iff] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases mem_integrableRelations_iff.mp hv with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [map_sub, hk, AlgEquiv.commutes, sub_smul, k_smul_highestVector, algebraMap_smul,
          sub_self]
      · exact he i
      · rw [map_pow, hf]
    | zero => rw [map_zero, zero_smul]
    | add v w _ _ hv hw => rw [map_add, add_smul, hv, hw, add_zero]
    | smul b v _ hv => rw [smul_eq_mul, map_mul, mul_smul, hv, smul_zero]
  rw [kashiwaraProjection_apply, kashiwaraEmbedding_apply, negativeHalfInv_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hinv := hpres (kashiwaraEquiv D q).symm (kashiwaraEquiv_symm_k D q)
        (fun i => by rw [kashiwaraEquiv_symm_e, mul_smul, e_smul_highestVector, smul_zero]) ?_ h
    · simpa only [AlgEquiv.symm_apply_apply] using hinv
    · intro i
      have hc := simpleKInv_mul_f D q i i
      rw [D.cartan_apply_self, zpow_two, ← pow_two] at hc
      rw [kashiwaraEquiv_symm_f, mul_pow_of_mul_eq_sq_smul_mul hc, smul_assoc, mul_smul,
        simpleKInv_pow, k_smul_highestVector, smul_comm _ (_ : K),
        f_pow_toNat_succ_smul_highestVector_eq_zero, smul_zero, smul_zero]
  · refine hpres (kashiwaraEquiv D q) (kashiwaraEquiv_k D q)
      (fun i => by rw [kashiwaraEquiv_e, normalizedE_def, mul_smul, e_smul_highestVector,
        smul_zero]) ?_ h
    intro i
    have hc := simpleK_mul_f D q i i
    rw [D.cartan_apply_self, zpow_neg, zpow_two, ← pow_two, ← inv_pow] at hc
    rw [kashiwaraEquiv_f, normalizedF_def, mul_pow_of_mul_eq_sq_smul_mul hc, smul_assoc, mul_smul,
      simpleK_pow, k_smul_highestVector, smul_comm _ (_ : K),
      f_pow_toNat_succ_smul_highestVector_eq_zero, smul_zero, smul_zero]

/-- For dominant `λ` and nonzero `q`, the kernel of `π_λ` is the left ideal generated by the
simple powers `θᵢ^(⟨λ, hᵢ⟩ + 1)` in the inverse-braiding half. -/
theorem ker_kashiwaraProjection_eq_integrableKernel (hq : q ≠ 0) (hlam : D.IsDominant lam) :
    LinearMap.ker (kashiwaraProjection lam hq) =
      (integrableKernel D q⁻¹ lam).restrictScalars K := by
  let e : H ≃ₐ[K] Hₖ := φ(hq)
  let eᵣ := e.toRingEquiv
  have := RingHomInvPair.of_ringEquiv eᵣ
  have := RingHomInvPair.symm (eᵣ : H →+* Hₖ) (eᵣ.symm : Hₖ →+* H)
  let eₛ := eᵣ.toSemilinearEquiv
  have he (y : H) : eₛ y = e y := rfl
  have hmap : (integrableKernel D q lam).map eₛ.toLinearMap = integrableKernel D q⁻¹ lam := by
    rw [integrableKernel_def, integrableKernel_def, Submodule.map_iSup]
    congr 1
    funext i
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, he, map_pow,
      halfEquivInv_generator]
  ext x
  rw [LinearMap.mem_ker, kashiwaraProjection_eq_zero_iff hq, negativeHalfInv_apply,
    negativeHalf_smul_highestVector_eq_zero_iff hq hlam, ← hmap]
  rw [Submodule.restrictScalars_mem, Submodule.mem_map_equiv]
  rfl

/-- For dominant `λ` and nonzero `q`, the kernel of `π_λ` is generated by the simple divided
powers `θᵢ^(⟨λ, hᵢ⟩ + 1)` when the corresponding quantum factorials are nonzero. -/
theorem ker_kashiwaraProjection (hq : q ≠ 0) (hlam : D.IsDominant lam)
    (hfactorial : ∀ i, quantumFactorial (q ^ D.symmetrizer i) ((D.coweight lam i).toNat + 1) ≠ 0) :
    LinearMap.ker (kashiwaraProjection lam hq) =
      (⨆ i, Submodule.span Hₖ
        {quantumDividedPower (q ^ D.symmetrizer i) (θₖ i)
          ((D.coweight lam i).toNat + 1)}).restrictScalars K := by
  rw [ker_kashiwaraProjection_eq_integrableKernel hq hlam, integrableKernel_def]
  congr 1
  congr 1
  funext i
  have hunit : IsUnit (algebraMap K Hₖ
      (quantumFactorial (q ^ D.symmetrizer i) ((D.coweight lam i).toNat + 1))⁻¹) :=
    (inv_ne_zero (hfactorial i)).isUnit.map _
  rw [quantumDividedPower_def, ← algebraMap_smul Hₖ, Submodule.span_singleton_smul_eq hunit]

/-- In the stable range `νᵢ ≤ ⟨λ, hᵢ⟩`, the projection is injective on the degree-`ν` piece. -/
theorem injOn_kashiwaraProjection_halfGradedPiece (hq : q ≠ 0)
    {ν : ι →₀ ℕ} (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) :
    Set.InjOn (kashiwaraProjection (D := D) lam hq) (𝒢ₖ ν : Set Hₖ) := by
  rw [Set.injOn_iff_map_eq_zero]
  intro x hx h0
  rw [kashiwaraProjection_of_mem_halfGradedPiece hq hx,
    smul_eq_zero_iff_right (zpow_ne_zero _ hq), negativeHalfInv_apply] at h0
  let e : H ≃ₐ[K] Hₖ := φ(hq)
  have hz : e.symm x ∈ 𝒢 ν := halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx
  have hz0 : e.symm x = 0 :=
    eq_zero_of_negativeHalf_smul_highestVector_eq_zero hq (fun μ hμ => by
      have h : μ = ν := by
        by_contra hne
        exact hμ (by rw [DirectSum.decompose_of_mem_ne 𝒢 hz (Ne.symm hne)])
      exact h ▸ hν) h0
  exact e.symm.injective (hz0.trans e.symm.map_zero.symm)

end TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable
