/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# The finite part of the idele norm

On a finite idele viewed as an idele with infinite component one, the idele norm is trivial
on integral units and on a principal finite idele is the inverse absolute field norm.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The finite idele norm of an everywhere-integral unit is one. -/
theorem ideleNorm_ofFiniteIdele_eq_one {y : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hy : y ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K y) = 1 := by
  have h := mixedEmbedding_norm_eq_ideleNorm (by simpa using hy :
    IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofFiniteIdele (𝓞 K) K y) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K)
  apply Units.ext
  apply NNReal.coe_injective
  rw [← h]
  rw [IdeleGroup.coe_ofFiniteIdele, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace]
  rw [← map_one (algebraMap K (InfiniteAdeleRing K)),
    InfiniteAdeleRing.coe_norm_eq_abs_norm]
  simp

/-- The finite part of a principal idele has norm the inverse absolute field norm. -/
@[simp] theorem coe_ideleNorm_ofFiniteIdele_unitEmbedding (a : Kˣ) :
    ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K
      (FiniteAdeleRing.unitEmbedding (𝓞 K) K a)) : NNReal) : ℝ) =
      |((Algebra.norm ℚ (a : K)) : ℝ)|⁻¹ := by
  rw [coe_ideleNorm]
  simp only [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, Units.val_one, map_one,
    Finset.prod_const_one, one_mul, HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele_unitEmbedding]
  rw [← Rat.cast_abs, ← Rat.cast_inv, ← finprod_normalizedAbsValue_inl a.ne_zero]
  refine finprod_congr fun v ↦ ?_
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding]
  simp [HeightOneSpectrum.algebraMap_adicCompletion, FinitePlace.embedding_apply]

end TauCeti.GlobalNumberFields
