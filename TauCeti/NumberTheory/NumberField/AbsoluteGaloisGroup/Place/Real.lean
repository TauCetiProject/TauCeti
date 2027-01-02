/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The decomposition map at a real place

Let `K` be a field with separable closure `Kˢ`, for example a number field, and let `τ : Kˢ → ℂ` be
a complex embedding that is real on `K`. Every automorphism of `ℂ` over `ℝ` fixes the image of `K`
and maps the image of the normal extension `Kˢ` of `K` to itself. Restriction along `τ` is therefore
a homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)`, the decomposition map at the real place of `τ`. It is
injective, and its image is the decomposition group of the place of `τ`. At a finite place the
corresponding homomorphism is `IsDedekindDomain.HeightOneSpectrum.decompositionMap`.

## Main definitions

* `NumberField.ComplexEmbedding.IsReal.decompositionMap`: the continuous homomorphism
  `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` of a complex embedding `τ` of `Kˢ` that is real on `K`.

## Main results

* `NumberField.ComplexEmbedding.IsReal.apply_decompositionMap`: the characterization of the
  decomposition map by `τ`.
* `NumberField.ComplexEmbedding.IsReal.isConj_decompositionMap_conjAe`: the image of complex
  conjugation is the complex conjugation of `τ`.
* `NumberField.ComplexEmbedding.IsReal.map_range_decompositionMap`: the image of the decomposition
  map is the decomposition group.
* `NumberField.ComplexEmbedding.IsReal.decompositionMap_comp`: the change of `τ` by an element of
  the absolute Galois group.
* `NumberField.ComplexEmbedding.IsReal.decompositionMap_injective`: the decomposition map is
  injective.
-/

public section

noncomputable section

open TauCeti

namespace NumberField.ComplexEmbedding.IsReal

variable {K : Type*} [Field K] {τ : SeparableClosure K →+* ℂ}
  (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K))))

/-- The embedding `τ` as a homomorphism over `K`, for the real embedding of `K` given by `τ`. -/
private def algHom : letI := hτ.embedding.toAlgebra; SeparableClosure K →ₐ[K] ℂ :=
  letI := hτ.embedding.toAlgebra
  { τ with commutes' := fun x ↦ (hτ.coe_embedding_apply x).symm }

/-- **The decomposition map at a real place** of a field `K`, such as a number field: the
continuous homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` given by restriction along a complex embedding
`τ` of `Kˢ` that is real on `K`. It maps an automorphism of `ℂ` to the automorphism that it induces
through `τ` (`NumberField.ComplexEmbedding.IsReal.apply_decompositionMap`). -/
def decompositionMap : Gal(ℂ/ℝ) →ₜ* Field.absoluteGaloisGroup K :=
  letI := hτ.embedding.toAlgebra
  (absoluteGaloisGroupRestrictEquiv K).symm.toContinuousMonoidHom.comp
    { hτ.algHom.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K) with
      continuous_toFun := continuous_of_discreteTopology }

/-- **The characterization of the decomposition map**: the embedding `τ` intertwines the image of
`σ` in the absolute Galois group of `K` with `σ`. -/
@[simp]
theorem apply_decompositionMap (σ : Gal(ℂ/ℝ)) (y : SeparableClosure K) :
    τ (absoluteGaloisGroupRestrictEquiv K (hτ.decompositionMap σ) y) = σ (τ y) := by
  let := hτ.embedding.toAlgebra
  have h : absoluteGaloisGroupRestrictEquiv K (hτ.decompositionMap σ) =
      hτ.algHom.restrictNormalHom (AlgEquiv.restrictScalarsHom K σ) :=
    (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _
  rw [h]
  -- The underlying function of `hτ.algHom` is `τ`.
  exact hτ.algHom.restrictNormalHom_commutes _ y

/-- The image of complex conjugation under the decomposition map is the complex conjugation of the
embedding `τ`. -/
theorem isConj_decompositionMap_conjAe :
    IsConj τ (absoluteGaloisGroupRestrictEquiv K (hτ.decompositionMap Complex.conjAe)) :=
  RingHom.ext fun y ↦ by simp

/-- **The image of the decomposition map is the decomposition group** of the place of `τ`, in the
Galois group of the separable closure. -/
theorem map_range_decompositionMap :
    (hτ.decompositionMap : Gal(ℂ/ℝ) →* Field.absoluteGaloisGroup K).range.map
        (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom =
      MulAction.stabilizer Gal(SeparableClosure K/K) (InfinitePlace.mk τ) := by
  rw [← hτ.isConj_decompositionMap_conjAe.zpowers_eq_stabilizer_mk, MonoidHom.range_eq_map,
    ← zpowers_conjAe_eq_top, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
  simp

/-- **Changing the embedding conjugates the decomposition map**: precomposing `τ` with the
restriction of `g ∈ Gal(Kᵃˡᵍ/K)` to `Kˢ` replaces `hτ.decompositionMap σ` by `g⁻¹ * _ * g`. -/
theorem decompositionMap_comp (g : Field.absoluteGaloisGroup K)
    (hτ' : ComplexEmbedding.IsReal ((τ.comp (absoluteGaloisGroupRestrictEquiv K g :
      SeparableClosure K →+* SeparableClosure K)).comp (algebraMap K (SeparableClosure K))))
    (σ : Gal(ℂ/ℝ)) : hτ'.decompositionMap σ = g⁻¹ * hτ.decompositionMap σ * g := by
  refine (absoluteGaloisGroupRestrictEquiv K).injective ?_
  rw [map_mul, map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
  refine AlgEquiv.ext fun y ↦ τ.injective ?_
  have h := hτ'.apply_decompositionMap σ y
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe] at h
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, hτ.apply_decompositionMap]

/-- The decomposition map at a real place is injective. -/
theorem decompositionMap_injective : Function.Injective hτ.decompositionMap := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_
  obtain h | h := Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ)
  · exact AlgEquiv.ext fun x ↦ congr($h x)
  · -- Otherwise `τ` is a real embedding of the algebraically closed field `Kˢ`.
    have : CharZero K := (τ.comp (algebraMap K _)).charZero
    have h' := hτ.isConj_decompositionMap_conjAe
    rw [← AlgEquiv.coe_toAlgHom_injective h, hσ, map_one, isConj_one_iff] at h'
    exact absurd h' (IsTotallyComplex.complexEmbedding_not_isReal τ)

end NumberField.ComplexEmbedding.IsReal
