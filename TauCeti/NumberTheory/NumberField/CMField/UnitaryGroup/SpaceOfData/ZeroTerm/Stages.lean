/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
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
* `TauCeti.IsotropicSplitting.integral_apply_dataHeisenbergRep_coreVec_add_kVec_eq_of_ι_eq`: so do
  the means defining it, for any form `θ` invariant under the rational vectors of `V`.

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

include hθ in
/-- **Means along two frames with the same span**: for a splitting `D'` of `V` over `V₀` along `q`
with the same core embedding as `D` and `kᴴ J k' = 0`, and a form `θ` invariant under the rational
vectors of `V`, the means of the theta values `θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f)` along the two frames
agree, for right-invariant probability measures `μ'` on `𝔸^q / E^q` and `μ` on `𝔸^p / E^p`. -/
theorem integral_apply_dataHeisenbergRep_coreVec_add_kVec_eq_of_ι_eq
    {D' : IsotropicSplitting V.gram V₀.gram q} (hι : D'.ι = D.ι)
    (hk : D.kᴴ * V.gram * D'.k = 0) :
    ∫ r, θ (W.dataHeisenbergRep s (D'.coreVec y + D'.kVec (Quotient.out r)) f) ∂μ' =
      ∫ r, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out r)) f) ∂μ := by
  -- `k' = k C` and `k = k' C'` with `C C' = 1`.
  have hk' : D'.kᴴ * V.gram * D.k = 0 := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hk
  have hC : (D.kCoord * D'.k) * (D'.kCoord * D.k) = 1 := by
    rw [Matrix.mul_assoc, D'.k_mul_kCoord_mul_eq_of_ι_eq hι.symm hk', kCoord_def, D.gram_lk]
  rw [coreVec_eq_of_ι_eq D hι]
  simp_rw [kVec_eq_kVec_adelicMulVec D (D.k_mul_kCoord_mul_eq_of_ι_eq hι hk).symm]
  exact integral_out_adelicMulVec μ μ' hC
    (D.continuous_apply_dataHeisenbergRep_coreVec_add_kVec W f y)
    fun c _ hγ ↦ D.apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem W hθ f y c hγ

end Integrand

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
  rw [D'.apply_dataHeisenbergRep_zeroTerm W μ' hθ h₄ h₇ hθ₀]
  exact D.integral_apply_dataHeisenbergRep_coreVec_add_kVec_eq_of_ι_eq W μ μ' hθ f y hι hk

end ZeroTerm

end IsotropicSplitting

end TauCeti
