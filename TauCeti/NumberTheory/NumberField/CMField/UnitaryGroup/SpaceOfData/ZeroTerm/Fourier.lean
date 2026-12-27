/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
public import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# The theta functional as a sum of rational slices

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, `θ₀` a theta functional of
`V₀` and `μ` a right-invariant probability measure on `𝔸^p / E^p`. The numbers `θ₀(f[ξ])`,
`ξ ∈ E^p`, are the Fourier coefficients of the periodic function `b ↦ θ(ϱ(x⁻¹ k b) f)` on
`𝔸^p / E^p`. So when they are summable their sum is the value `θ(f)` of that function at `0`,
and if the zero term vanished, every such function would vanish, and with it `θ`.

## Main results

* `TauCeti.IsotropicSplitting.apply_slice_rationalVectors`: `θ₀(f[ξ])` is the integral against `μ`
  of `b ↦ θ(ϱ(x⁻¹ k b) f)` times the character of `-ξ`, so for invariant probability `μ` the
  Fourier coefficient of that function at the character of `-ξ`.
* `TauCeti.IsotropicSplitting.hasSum_apply_slice`: if the family `θ₀(f[ξ])` is summable, its sum
  is `θ(f)`.
* `TauCeti.IsotropicSplitting.zeroTerm_ne_zero`: for `θ ≠ 0` the zero term is not `0`.
* `TauCeti.IsotropicSplitting.slice_zero_ne_zero`: so is the slice at `0`.
* `TauCeti.IsotropicSplitting.exists_isMixedLaw_ne_zero`: if `E` contains primitive fourth and
  seventh roots of unity, every splitting has a family with the mixed law that is nonzero at `0`.

## References

Ported from `New.Space.Splitting.hasSum_theta_slice` and `New.Space.Splitting.zeroTerm_ne_zero`
in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source derives the summability of the
coefficients from Wiener's bound; here it is a hypothesis of the summation formula, and the
non-vanishing of the zero term is proved without it, from the uniqueness of Fourier coefficients.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsFiniteMeasure μ] {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The rational slices are Fourier coefficients**: `θ₀(f[ξ])` is the integral against `μ`
over `b ∈ 𝔸^p / E^p` of `χ_{-ξ}(b) · θ(ϱ(x⁻¹ k b) f)`, where `χ_ξ(b) = β₁(ξ, b)²` for the datum
`β₁` of the standard signs on `𝔸^p`. When `μ` is the invariant probability measure this is the
Fourier coefficient of `b ↦ θ(ϱ(x⁻¹ k b) f)` at `χ_{-ξ}`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta
functional of `V₀` for a right-invariant probability measure on the core quotient, and `μ` is a
finite measure on `𝔸^p / E^p`. -/
theorem apply_slice_rationalVectors (f : W.spaceOfData s) (ξ : p → E) :
    θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f) =
      ∫ q, ((W.isSelfDualLattice_rationalVectors
        (FramedHermitianSpace.standard E p)).characterFamily (-ξ) q : ℂ) *
        θ (W.dataHeisenbergRep s (D.kVec (Quotient.out q)) f) ∂μ := by
  have h := D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀
    (W.dataHeisenbergRep s (D.lVec ((FramedHermitianSpace.standard E p).rationalVectors ξ)) f) 0
  rw [HeisenbergDatum.Representation.zero_apply] at h
  have h_inv (g : W.spaceOfData s) :
      θ (W.dataHeisenbergRep s (V.rationalVectors (D.l *ᵥ ξ)) g) = θ g := by
    simpa only [dataHeisenbergRep_eq] using hθ.apply_heisenbergRep _ g
  have h_phase (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (D.kVec b)
          (D.lVec ((FramedHermitianSpace.standard E p).rationalVectors ξ)) =
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          ((FramedHermitianSpace.standard E p).rationalVectors (-ξ)) b := by
    rw [map_neg, ← D.adelicHeisenbergDatum_lVec_kVec, map_neg, HeisenbergDatum.neg_apply]
  rw [slice_apply, h]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  -- Move `ϱ(x⁻¹ l ξ)` to the left, where `θ` absorbs it; the commutator is `χ_{-ξ}(b)`.
  dsimp only
  rw [map_zero, zero_add, HeisenbergDatum.Representation.apply_apply_comm, map_smul, h_phase,
    lVec_rationalVectors, h_inv, HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply,
    smul_eq_mul]

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]

include hθ h₄ h₇ hθ₀ in
/-- **The theta value is the sum of the theta values of the rational slices**: if the family
`θ₀(f[ξ])`, `ξ ∈ E^p`, is summable, its sum is `θ(f)`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta
functional of `V₀` for a right-invariant probability measure on the core quotient, and the slices
are taken against a right-invariant probability measure `μ` on `𝔸^p / E^p`. -/
theorem hasSum_apply_slice {f : W.spaceOfData s}
    (hf : Summable fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) :
    HasSum (fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) (θ f) := by
  set hφ := W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.standard E p)
  have h_inv := D.apply_dataHeisenbergRep_kVec_of_mem W hθ
  -- Fourier inversion at `0` for `q ↦ θ(ϱ(x⁻¹ k b) f)`.
  have h := hφ.characterFamily.hasSum_addChar_mul μ hφ.continuous_characterFamily_apply
    hφ.injective_characterFamily hφ.eq_zero_of_forall_characterFamily_eq_one
    ((W.dataHeisenbergRep s).continuous_apply_map_out (D.adelicHeisenbergDatum_kVec_kVec _ _)
      h_inv f) hf (fun ξ ↦ D.apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f ξ) 0
  simpa only [AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
    h_inv _ ((QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' 0))] using h

include hθ h₄ h₇ hθ₀ in
/-- **The zero term is not zero** for a nonzero form `θ` invariant under the rational vectors of
`V`, if `E` contains primitive fourth and seventh roots of unity, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, and `μ` is a right-invariant
probability measure on `𝔸^p / E^p`. -/
theorem zeroTerm_ne_zero (h_ne : θ ≠ 0) : D.zeroTerm W μ θ θ₀ ≠ 0 := by
  intro h_zero
  refine h_ne (ContinuousLinearMap.ext fun f ↦ ?_)
  have h_slice (ξ : p → E) :
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f) = 0 := by
    simp [slice_apply, h_zero]
  have h := D.hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ (f := f)
    (by simpa only [h_slice] using summable_zero)
  simp only [h_slice] at h
  exact h.unique hasSum_zero

include hθ h₄ h₇ hθ₀ in
/-- **The slice at `0` is not zero**, under the hypotheses of
`TauCeti.IsotropicSplitting.zeroTerm_ne_zero`: it is the zero term. -/
theorem slice_zero_ne_zero (h_ne : θ ≠ 0) : D.slice W μ θ θ₀ 0 ≠ 0 := by
  rw [slice_zero]
  exact D.zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne

include h₄ h₇ in
/-- If `E` contains primitive fourth and seventh roots of unity, every splitting has a family with
the mixed law that is nonzero at `0`: the slices of theta functionals of the two spaces. -/
theorem exists_isMixedLaw_ne_zero :
    ∃ T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀,
      D.IsMixedLaw W T ∧ T 0 ≠ 0 := by
  obtain ⟨ν, θ, -, -, hθ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V₀
  let μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  refine ⟨D.slice W μ θ θ₀, D.isMixedLaw_slice W μ hθ.isLatticeInvariant hθ₀,
    D.slice_zero_ne_zero W μ hθ.isLatticeInvariant h₄ h₇ hθ₀ hθ.ne_zero⟩

end IsotropicSplitting

end TauCeti
