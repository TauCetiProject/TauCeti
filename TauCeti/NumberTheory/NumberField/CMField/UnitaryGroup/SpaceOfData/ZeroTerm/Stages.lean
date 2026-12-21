/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Mean

/-!
# Zero terms in stages and along another frame

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, and `D'` a
splitting of `V₀` over `V₁` along `q`. The zero term of the composite splitting `D ∘ D'` of `V`
over `V₁` along `p ⊕ q` is `ev_{D'} ∘ ev_D`
(`TauCeti.IsotropicSplitting.zeroTerm_comp`): the mean over `𝔸^{p ⊕ q} / E^{p ⊕ q}` is the mean
over `𝔸^q / E^q` of the mean over `𝔸^p / E^p`. The zero term depends only on the core embedding
`ι` and on the span of the frame `k`: a splitting `D'` of `V` over `V₀` along `q` with the same `ι`
and `kᴴ J k' = 0` has the same zero term (`TauCeti.IsotropicSplitting.zeroTerm_eq_of_ι_eq`), since
then `k' = kC` for a rational matrix `C` with a right inverse, and the mean over `𝔸^p / E^p` can be
computed on `𝔸^q / E^q` through `C`. All means are taken against the invariant probability measures
of the quotients; the two mean computations are `TauCeti.integral_out_adelicSplitEquiv` and
`TauCeti.integral_out_adelicMulVec`.

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_comp`: zero terms can be taken in stages.
* `TauCeti.IsotropicSplitting.zeroTerm_eq_of_ι_eq`: the zero term depends only on `ι` and the
  span of `k`.
* `TauCeti.IsotropicSplitting.kMean_eq_of_range_k_eq`: the mean along `k` depends only on the span
  of `k`, for splittings over any cores.
* `TauCeti.IsotropicSplitting.zeroTerm_comp_slice_eq_slice_comp_zeroTerm`: for two factorizations
  `D ∘ D'` and `P ∘ R` with the same `ι` and orthogonal frames `k`, a slice of `D` followed by the
  zero term of `D'` is the zero term of `P` followed by a slice of `R`.

## References

Ported from `New.Space.Splitting.zeroTerm_comp` and `New.Space.Splitting.zeroTerm_congr` in
`src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {p q : Type*} [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q]

namespace IsotropicSplitting

variable {n n₀ n₁ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
  [DecidableEq n₁] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}

/-! ### Zero terms in stages and along another frame -/

section ZeroTerm

open ReproducingModel WeilData

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  (μ' : Measure (((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E q).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)

section Integrand

variable (D : IsotropicSplitting V.gram V₀.gram p) (f : W.spaceOfData s)
  (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))

include hθ in
/-- For a form `θ` invariant under the rational vectors of `V`, the theta values
`b ↦ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f)` are periodic under `E^p`. -/
theorem apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem
    (c : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) {γ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])}
    (hγ : γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range) :
    θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (c + γ)) f) =
      θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec c) f) := by
  simp only [D.dataHeisenbergRep_coreVec_add_kVec W]
  exact (W.dataHeisenbergRep s).apply_map_add_of_mem (D.adelicHeisenbergDatum_kVec_kVec _ _)
    (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) _ c hγ

/-- The theta values `b ↦ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f)` are continuous. -/
theorem continuous_apply_dataHeisenbergRep_coreVec_add_kVec :
    Continuous fun c ↦ θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec c) f) :=
  θ.continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
    (continuous_const.add (map_continuous D.kVec)) continuous_const)

end Integrand

include hθ in
/-- **The mean along `k` depends only on the span of `k`**: for a splitting `D'` of `V` over any
core `V₀'` along `q` whose frame `k'` spans the same subspace as the frame `k` of `D`, and a form
`θ` invariant under the rational vectors of `V`, the means `ℓ_{D'}` and `ℓ_D` of `θ` along `k'` and
`k` agree, for right-invariant probability measures `μ'` on `𝔸^q / E^q` and `μ` on `𝔸^p / E^p`. -/
theorem kMean_eq_of_range_k_eq {n₀' : Type*} [Fintype n₀'] [DecidableEq n₀'] {s₀' : n₀' → ℤˣ}
    {V₀' : FramedHermitianSpace E s₀'} (D : IsotropicSplitting V.gram V₀.gram p)
    {D' : IsotropicSplitting V.gram V₀'.gram q}
    (hk : LinearMap.range D'.k.mulVecLin = LinearMap.range D.k.mulVecLin) :
    D'.kMean W μ' hθ = D.kMean W μ hθ := by
  -- `k' = k C` and `k = k' C'` with `C C' = 1`.
  obtain ⟨C, hC⟩ := exists_mul_eq_of_range_le fun j ↦ hk.le (col_mem_range_mulVecLin D'.k j)
  obtain ⟨C', hC'⟩ := exists_mul_eq_of_range_le fun j ↦ hk.ge (col_mem_range_mulVecLin D.k j)
  have hCC : C * C' = 1 := by
    rw [← one_mul (C * C'), ← D.kCoord_mul_k, Matrix.mul_assoc, ← Matrix.mul_assoc D.k, hC, hC',
      D.kCoord_mul_k]
  ext1 f
  rw [kMean_apply, kMean_apply]
  simp_rw [kVec_eq_kVec_adelicMulVec D hC.symm]
  exact integral_out_adelicMulVec μ μ' hCC (θ.continuous.comp
    ((W.dataHeisenbergRep s).continuous_apply_apply (map_continuous D.kVec) continuous_const))
    fun c γ hγ ↦ (W.dataHeisenbergRep s).apply_map_add_of_mem
      (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) f c hγ

variable {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)
  {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}
  {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
  [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)

include hθ h₄ h₇ hθ₀ hθ₁ in
/-- **Zero terms in stages**: for splittings `D` of `V` over `V₀` and `D'` of `V₀` over `V₁`, the
zero term of the composite splitting is `ev_{D'} ∘ ev_D`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` and `θ₁` are
theta functionals of `V₀` and `V₁` for right-invariant probability measures on their core
quotients, and the means are taken against right-invariant probability measures `μ`, `μ'`, `μ''`
on `𝔸^p / E^p`, `𝔸^q / E^q` and `𝔸^{p ⊕ q} / E^{p ⊕ q}`. -/
theorem zeroTerm_comp (D : IsotropicSplitting V.gram V₀.gram p)
    (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (μ'' : Measure (((p ⊕ q → InfiniteAdeleRing E) × (p ⊕ q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range))
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant] :
    (D.comp D').zeroTerm W μ'' θ θ₁ = D'.zeroTerm W μ' θ₀ θ₁ ∘L D.zeroTerm W μ θ θ₀ := by
  refine ((D.comp D').eq_zeroTerm W μ'' hθ₁ ((hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_)).symm
  rw [ContinuousLinearMap.comp_apply,
    D'.apply_dataHeisenbergRep_zeroTerm W μ' hθ₀.isLatticeInvariant h₄ h₇ hθ₁,
    integral_out_adelicSplitEquiv μ μ' μ''
      ((D.comp D').continuous_apply_dataHeisenbergRep_coreVec_add_kVec W f y)
      fun c _ hγ ↦ (D.comp D').apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem W hθ f y c hγ]
  refine integral_congr_ae (.of_forall fun r' ↦ ?_)
  dsimp only
  rw [D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [coreVec_comp, kVec_comp, map_add, add_right_comm, add_assoc]

include hθ h₄ h₇ hθ₀ in
/-- **The zero term depends only on `ι` and the span of `k`**: a splitting `D'` of `V` over `V₀`
along `q` with the same core embedding as `D` and `kᴴ J k' = 0` has the same zero term. Here `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `V`, `θ₀` is a theta functional of `V₀` for a right-invariant probability measure on the core
quotient, and the means are taken against right-invariant probability measures `μ` on
`𝔸^p / E^p` and `μ'` on `𝔸^q / E^q`. -/
theorem zeroTerm_eq_of_ι_eq (D : IsotropicSplitting V.gram V₀.gram p)
    {D' : IsotropicSplitting V.gram V₀.gram q} (hι : D'.ι = D.ι)
    (hk : D.kᴴ * V.gram * D'.k = 0) :
    D'.zeroTerm W μ' θ θ₀ = D.zeroTerm W μ θ θ₀ := by
  refine D.eq_zeroTerm W μ hθ₀ ((hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_)
  -- `k' = k C` and `k = k' C'`, so `k` and `k'` have the same span.
  have hk' : D'.kᴴ * V.gram * D.k = 0 := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hk
  have hrange : LinearMap.range D'.k.mulVecLin = LinearMap.range D.k.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [← D.k_mul_kCoord_mul_eq_of_ι_eq hι hk, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [← D'.k_mul_kCoord_mul_eq_of_ι_eq hι.symm hk', mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
  rw [D'.apply_dataHeisenbergRep_zeroTerm W μ' hθ h₄ h₇ hθ₀,
    D'.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ' hθ,
    D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ, coreVec_eq_of_ι_eq D hι,
    D.kMean_eq_of_range_k_eq W μ μ' hθ hrange]

variable {nU p' q' : Type*} [Fintype nU] [DecidableEq nU] [Fintype p'] [DecidableEq p']
  [Fintype q'] [DecidableEq q'] {sU : nU → ℤˣ} {U : FramedHermitianSpace E sU}
  (μP : Measure (((p' → InfiniteAdeleRing E) × (p' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p').rationalVectors.range))
  (μR : Measure (((q' → InfiniteAdeleRing E) × (q' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E q').rationalVectors.range))
  [IsProbabilityMeasure μP] [μP.IsAddRightInvariant] [IsProbabilityMeasure μR]
  [μR.IsAddRightInvariant] {θU : W.spaceOfData sU →L[ℂ] ℂ}
  {νU : Measure (((nU → InfiniteAdeleRing E) × (nU → 𝔸ᶠ[E])) ⧸ U.rationalVectors.range)}
  [IsProbabilityMeasure νU] [νU.IsAddRightInvariant]
  (hθU : IsThetaFunctional U.rationalVectors νU θU)

include hθ h₄ h₇ hθ₀ hθ₁ hθU in
/-- **A slice in stages is a slice of another zero term**: let `D` split `V` over `V₀` and `D'`
split `V₀` over `V₁`, and `P` split `V` over `U` and `R` split `U` over `V₁`, such that `D ∘ D'`
and `P ∘ R` have the same core embedding and `kᴴ J k' = 0` for their frames `k`, `k'`. If the
vector `x⁻¹ l_R x` of `U` embeds by `P` as the vector `x⁻¹ l_D y` of `V`, then the slice of `D` at
`y` followed by the zero term of `D'` is the zero term of `P` followed by the slice of `R` at `x`.
Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `V`, `θ₀`, `θ₁` and `θ_U` are theta functionals of `V₀`, `V₁` and `U` for
right-invariant probability measures on their core quotients, and the means are taken against
right-invariant probability measures `μ`, `μ'`, `μ_P`, `μ_R` on `𝔸^p / E^p`, `𝔸^q / E^q`,
`𝔸^{p'} / E^{p'}` and `𝔸^{q'} / E^{q'}`. -/
theorem zeroTerm_comp_slice_eq_slice_comp_zeroTerm (D : IsotropicSplitting V.gram V₀.gram p)
    (D' : IsotropicSplitting V₀.gram V₁.gram q) (P : IsotropicSplitting V.gram U.gram p')
    (R : IsotropicSplitting U.gram V₁.gram q') (hι : (P.comp R).ι = (D.comp D').ι)
    (hk : (D.comp D').kᴴ * V.gram * (P.comp R).k = 0)
    {x : (q' → InfiniteAdeleRing E) × (q' → 𝔸ᶠ[E])} {y : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])}
    (hxy : P.coreVec (R.lVec x) = D.lVec y) :
    D'.zeroTerm W μ' θ₀ θ₁ ∘L D.slice W μ θ θ₀ y =
      R.slice W μR θU θ₁ x ∘L P.zeroTerm W μP θ θU := by
  let μC : Measure (((p ⊕ q → InfiniteAdeleRing E) × (p ⊕ q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μC := ⟨Measure.addHaarMeasure_self⟩
  let μPR : Measure (((p' ⊕ q' → InfiniteAdeleRing E) × (p' ⊕ q' → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (p' ⊕ q')).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μPR := ⟨Measure.addHaarMeasure_self⟩
  have hC := zeroTerm_comp W μ μ' hθ h₄ h₇ hθ₀ hθ₁ D D' μC
  have hPR := zeroTerm_comp W μP μR hθ h₄ h₇ hθU hθ₁ P R μPR
  have hPC := zeroTerm_eq_of_ι_eq W μC μPR hθ h₄ h₇ hθ₁ (D.comp D') hι hk
  ext1 f
  rw [ContinuousLinearMap.comp_apply, slice_apply, ← ContinuousLinearMap.comp_apply, ← hC, ← hPC,
    hPR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, slice_apply, ← hxy,
    zeroTerm_dataHeisenbergRep_coreVec _ W μP hθU]

end ZeroTerm

end IsotropicSplitting

end TauCeti
