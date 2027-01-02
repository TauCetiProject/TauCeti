/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The decomposition map at a real place

Let `K` be a field with separable closure `Kˢ`, for example a number field, and let `τ : Kˢ → ℂ` be
a complex embedding that is real on `K`. Every automorphism of `ℂ` over `ℝ` fixes the image of `K`
and maps the image of the normal extension `Kˢ` of `K` to itself. Restriction along `τ` is therefore
a homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)`, the decomposition map at the real place of `τ`. It is
injective. At a finite place the corresponding homomorphism is
`IsDedekindDomain.HeightOneSpectrum.decompositionMap`.

## Main definitions

* `NumberField.ComplexEmbedding.IsReal.decompositionMap`: the homomorphism
  `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` of a complex embedding `τ` of `Kˢ` that is real on `K`.

## Main results

* `NumberField.ComplexEmbedding.IsReal.apply_decompositionMap`: the characterization of the
  decomposition map by `τ`.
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
homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` given by restriction along a complex embedding `τ` of `Kˢ`
that is real on `K`. It maps an automorphism of `ℂ` to the automorphism that it induces through `τ`
(`NumberField.ComplexEmbedding.IsReal.apply_decompositionMap`). -/
def decompositionMap : Gal(ℂ/ℝ) →* Field.absoluteGaloisGroup K :=
  letI := hτ.embedding.toAlgebra
  (absoluteGaloisGroupRestrictEquiv K).symm.toMulEquiv.toMonoidHom.comp
    (hτ.algHom.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K))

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

/-- The decomposition map at a real place is injective. -/
theorem decompositionMap_injective : Function.Injective hτ.decompositionMap := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_
  have h (y : SeparableClosure K) : σ (τ y) = τ y := by
    rw [← hτ.apply_decompositionMap, hσ, map_one, AlgEquiv.one_apply]
  obtain h' | h' := Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ)
  · exact AlgEquiv.ext fun x ↦ congr($h' x)
  · -- Otherwise `τ` is a real embedding of the algebraically closed field `Kˢ`.
    have : CharZero K := (τ.comp (algebraMap K _)).charZero
    refine absurd (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun y ↦ ?_))
      (IsTotallyComplex.complexEmbedding_not_isReal τ)
    rw [conjugate_coe_eq, ← Complex.conjAe_coe]
    exact congr($h' (τ y)).symm.trans (h y)

end NumberField.ComplexEmbedding.IsReal
