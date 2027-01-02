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

* `TauCeti.realDecompositionMap hτ`: the homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` of a complex
  embedding `τ` of `Kˢ` that is real on `K`.

## Main results

* `TauCeti.apply_realDecompositionMap`: the characterization of the decomposition map by `τ`.
* `TauCeti.realDecompositionMap_injective`: the decomposition map is injective.
-/

public section

noncomputable section

open NumberField

namespace TauCeti

variable {K : Type*} [Field K] {τ : SeparableClosure K →+* ℂ}
  (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K))))

/-- The embedding `τ` as a homomorphism over `K`, for the real embedding of `K` given by `τ`. -/
private def algHomOfIsReal : letI := hτ.embedding.toAlgebra; SeparableClosure K →ₐ[K] ℂ :=
  letI := hτ.embedding.toAlgebra
  { τ with commutes' := fun x ↦ (hτ.coe_embedding_apply x).symm }

/-- **The decomposition map at a real place** of a field `K`, such as a number field: the
homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` given by restriction along a complex embedding `τ` of `Kˢ`
that is real on `K`. It maps an automorphism of `ℂ` to the automorphism that it induces through `τ`
(`TauCeti.apply_realDecompositionMap`). -/
def realDecompositionMap : Gal(ℂ/ℝ) →* Field.absoluteGaloisGroup K :=
  letI := hτ.embedding.toAlgebra
  (absoluteGaloisGroupRestrictEquiv K).symm.toMulEquiv.toMonoidHom.comp
    ((algHomOfIsReal hτ).restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K))

/-- **The characterization of the decomposition map**: the embedding `τ` intertwines the image of
`σ` in the absolute Galois group of `K` with `σ`. -/
@[simp]
theorem apply_realDecompositionMap (σ : Gal(ℂ/ℝ)) (y : SeparableClosure K) :
    τ (absoluteGaloisGroupRestrictEquiv K (realDecompositionMap hτ σ) y) = σ (τ y) := by
  let := hτ.embedding.toAlgebra
  have h : absoluteGaloisGroupRestrictEquiv K (realDecompositionMap hτ σ) =
      (algHomOfIsReal hτ).restrictNormalHom (AlgEquiv.restrictScalarsHom K σ) :=
    (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _
  rw [h]
  -- The underlying function of `algHomOfIsReal hτ` is `τ`.
  exact (algHomOfIsReal hτ).restrictNormalHom_commutes _ y

/-- The decomposition map at a real place is injective. -/
theorem realDecompositionMap_injective : Function.Injective (realDecompositionMap hτ) := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_
  have h (y : SeparableClosure K) : σ (τ y) = τ y := by
    rw [← apply_realDecompositionMap hτ, hσ, map_one, AlgEquiv.one_apply]
  obtain h' | h' := Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ)
  · exact AlgEquiv.ext fun x ↦ congr($h' x)
  · -- Otherwise `τ` is a real embedding of the algebraically closed field `Kˢ`.
    have : CharZero K := (τ.comp (algebraMap K _)).charZero
    refine absurd (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun y ↦ ?_))
      (IsTotallyComplex.complexEmbedding_not_isReal τ)
    exact congr($h' (τ y)).symm.trans (h y)

end TauCeti
