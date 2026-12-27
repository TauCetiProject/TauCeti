/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.Basic

/-!
# Kashiwara's lowering generators on weight vectors

The automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ` of the quantized enveloping algebra `U` multiplies `x⁻`, for `x`
of degree `ν` in the half algebra, by a power of `q` and a torus element. So on a weight vector of a
`U`-module, `x⁻` and its image under the automorphism differ by a power of `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_negativeHalf_smul`: the exponent is
  `c(ν) + ⟨μ, κ_ν⟩` on vectors of weight `μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbeddingSmul`: evaluation of Kashiwara's half
  algebra on a module vector. On a highest-weight generator it is surjective, and for generic
  `q` its degree pieces map onto the corresponding weight spaces.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K M : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- For `x` of degree `ν`, let `y` be the image of `x⁻` under the automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ`.
Then `y m = q^(c(ν) + ⟨μ, κ_ν⟩) x⁻ m` for every vector `m` of weight `μ`, where
`c(ν) = Σ νᵢ dᵢ - (ν, ν) / 2` and `κ_ν = Σ νᵢ dᵢ hᵢ`. -/
theorem kashiwaraEquiv_negativeHalf_smul (hq : q ≠ 0) {mu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    kashiwaraEquiv D q (negativeHalf D q x) • m =
      q ^ (D.kashiwaraExponent ν + D.pairing mu (D.degreeTorus ν)) • negativeHalf D q x • m := by
  rw [kashiwaraEquiv_negativeHalf_of_mem_halfGradedPiece D hx, smul_assoc, mul_smul,
    mem_weightSpace.1 hm, smul_comm (negativeHalf D q x) (_ : K), smul_smul, zpow_add₀ hq]

variable {D} {lam : X} {v : M}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "H'" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)
local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒢'" => halfGradedPiece (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)

variable (hq : q ≠ 0)

variable (D) in
/-- The linear map from Kashiwara's half algebra given by acting on `v` via the embedding. -/
noncomputable def kashiwaraEmbeddingSmul (v : M) : H' →ₗ[K] M :=
  (kashiwaraEmbedding D hq).toLinearMap.smulRight v

/-- Evaluating `kashiwaraEmbeddingSmul` amounts to acting by the embedded element. -/
theorem kashiwaraEmbeddingSmul_apply (v : M) (x : H') :
    kashiwaraEmbeddingSmul D hq v x = kashiwaraEmbedding D hq x • v := (rfl)

/-- The unit of the half algebra evaluates to the given vector. -/
@[simp]
theorem kashiwaraEmbeddingSmul_one (v : M) : kashiwaraEmbeddingSmul D hq v 1 = v := by
  simp [kashiwaraEmbeddingSmul_apply]

/-- Evaluation intertwines left multiplication with the action through Kashiwara's
embedding. -/
@[simp]
theorem kashiwaraEmbeddingSmul_mul (v : M) (x y : H') :
    kashiwaraEmbeddingSmul D hq v (x * y) =
      kashiwaraEmbedding D hq x • kashiwaraEmbeddingSmul D hq v y := by
  simp only [kashiwaraEmbeddingSmul_apply, map_mul, mul_smul]

/-- A simple generator evaluates to the action of `fᵢ = Fᵢ Kᵢ` on the given vector. -/
@[simp]
theorem kashiwaraEmbeddingSmul_generator (v : M) (i : ι) :
    kashiwaraEmbeddingSmul D hq v (halfGenerator _ (cartanBraiding_symm D q⁻¹) i) =
      normalizedF D q i • v := by
  rw [kashiwaraEmbeddingSmul_apply, kashiwaraEmbedding_generator]

/-- On a vector of weight `λ`, evaluation of degree `ν` in Kashiwara's half algebra is
Lusztig's evaluation multiplied by `q^(c(ν) + ⟨λ, κ_ν⟩)`. -/
theorem kashiwaraEmbeddingSmul_eq_smul_of_mem_halfGradedPiece
    (hv : v ∈ weightSpace D q M lam) {ν : ι →₀ ℕ} {x : H'} (hx : x ∈ 𝒢' ν) :
    kashiwaraEmbeddingSmul D hq v x =
      q ^ (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν)) •
        (negativeHalfInv D hq x • v) := by
  rw [kashiwaraEmbeddingSmul_apply, ← kashiwaraEquiv_negativeHalfInv, negativeHalfInv_apply]
  exact kashiwaraEquiv_negativeHalf_smul D hq hv
    (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)

/-- Degree `ν` of Kashiwara's half algebra sends weight `λ` to weight `λ - wt(ν)`. -/
theorem kashiwaraEmbeddingSmul_mem_weightSpace (hv : v ∈ weightSpace D q M lam)
    {ν : ι →₀ ℕ} {x : H'} (hx : x ∈ 𝒢' ν) :
    kashiwaraEmbeddingSmul D hq v x ∈ weightSpace D q M (lam - D.degreeWeight ν) := by
  rw [kashiwaraEmbeddingSmul_eq_smul_of_mem_halfGradedPiece hq hv hx, negativeHalfInv_apply]
  exact Submodule.smul_mem _ _ (negativeHalf_smul_mem_weightSpace hv
    (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx) (sub_add_cancel _ _))

/-- An evaluation in Lusztig's normalization has a preimage of the same degree in
Kashiwara's normalization. -/
private theorem exists_kashiwaraEmbeddingSmul_eq (hv : v ∈ weightSpace D q M lam)
    {ν : ι →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
    ∃ y ∈ 𝒢' ν, kashiwaraEmbeddingSmul D hq v y = negativeHalfSmul v x := by
  let c := q ^ (D.kashiwaraExponent ν + D.pairing lam (D.degreeTorus ν))
  let φ := halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)
  have hy : φ x ∈ 𝒢' ν := halfEquivInv_mem_halfGradedPiece _ _ _ hx
  refine ⟨c⁻¹ • φ x, Submodule.smul_mem _ _ hy, ?_⟩
  rw [map_smul, kashiwaraEmbeddingSmul_eq_smul_of_mem_halfGradedPiece hq hv hy,
    negativeHalfInv_apply, φ.symm_apply_apply, inv_smul_smul₀ (zpow_ne_zero _ hq),
    negativeHalfSmul_apply]

/-- Evaluating Kashiwara's half algebra on a highest-weight generator is surjective. -/
theorem kashiwaraEmbeddingSmul_surjective (hv : v ∈ weightSpace D q M lam)
    (he : ∀ i, e D q i • v = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {v} = ⊤) :
    Function.Surjective (kashiwaraEmbeddingSmul D hq v) := by
  classical
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_iff'.mpr fun m => ?_
  obtain ⟨x, rfl⟩ := negativeHalfSmul_surjective (D := D) hv he hspan m
  rw [← DirectSum.sum_support_decompose 𝒢 x, map_sum]
  refine sum_mem fun ν _ => ?_
  obtain ⟨y, _, hy⟩ := exists_kashiwaraEmbeddingSmul_eq hq hv (SetLike.coe_mem
    (DirectSum.decompose 𝒢 x ν))
  exact LinearMap.mem_range.mpr ⟨y, hy⟩

/-- For generic `q`, evaluating degree `ν` on a highest-weight generator of weight `λ`
surjects onto the weight space of weight `λ - wt(ν)`. -/
theorem weightSpace_eq_map_kashiwaraEmbeddingSmul (hgen : IsGenericQuantumParameter q)
    (hv : v ∈ weightSpace D q M lam) (he : ∀ i, e D q i • v = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {v} = ⊤) (ν : ι →₀ ℕ) :
    weightSpace D q M (lam - D.degreeWeight ν) =
      (𝒢' ν).map (kashiwaraEmbeddingSmul D hgen.ne_zero v) := by
  symm
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr
    fun _ hx => kashiwaraEmbeddingSmul_mem_weightSpace hgen.ne_zero hv hx) ?_
  rw [weightSpace_eq_map_negativeHalfSmul hgen hv he hspan (sub_add_cancel lam _)]
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
  exact Submodule.mem_map.mpr (exists_kashiwaraEmbeddingSmul_eq hgen.ne_zero hv hx)

end TauCeti.QuantizedEnvelopingAlgebra
