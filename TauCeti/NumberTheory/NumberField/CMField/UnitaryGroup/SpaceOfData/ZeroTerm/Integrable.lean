/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Measure.Haar.Quotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Slices are integrable

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p` and let
`T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps with the mixed law of `D`, for
instance the slices `f ↦ f[ξ]`. Then `ξ ↦ T_ξ f` is continuous
(`TauCeti.IsotropicSplitting.IsMixedLaw.continuous_apply`), and when `E` contains primitive
fourth and seventh roots of unity it is integrable for every Haar measure `ν` on `𝔸^p`: the
integral of `‖T_ξ f‖` over `𝔸^p` is at most the integral over a compact set of representatives
of `𝔸^p / E^p` of the sums of `‖T_ξ f‖` over the translates by `E^p`, which Wiener's bound
controls. The form `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ)` is then invariant under
the Heisenberg operators of `V`, so it is a multiple of `⟨f, f'⟩`.

For the slices themselves, the integral `∫ f[ξ] dν(ξ)` against a Haar measure `ν` on `𝔸^p` is
the zero term of the splitting with `k` and `l` exchanged, times the covolume of `E^p`.

## Main results

* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_apply`: `ξ ↦ T_ξ f` is integrable for every
  Haar measure on `𝔸^p`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_innerSL_apply`: `ξ ↦ ⟨T_ξ f, T_ξ f'⟩` is
  integrable.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_integral_innerSL_apply_eq_mul`: there is `C` with
  `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for all `f, f'`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_pos_integral_innerSL_apply_eq_mul`: if `T_0 ≠ 0`,
  then `C > 0`.
* `TauCeti.IsotropicSplitting.measureReal_smul_zeroTerm_swap`: for a Haar measure `ν` on `𝔸^p` and
  a fundamental domain `𝓕` of `E^p`, `ν(𝓕) · ev_{D'} f = ∫ f[ξ] dν(ξ)`, where `D'` is `D` with `k`
  and `l` exchanged.

## References

Ported from `New.Space.Splitting.continuous_slice`, `New.Space.Splitting.integrable_slice`,
`New.Space.Splitting.integrable_dataInner_slice` and
`New.Space.Splitting.integral_dataInner_slice` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), and the positivity of `C` from the private
`New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi` there. The source states
these for the slices and the Haar measure of `𝔸^p`; here they hold for every family with the
mixed law and every Haar measure. `measureReal_smul_zeroTerm_swap` is ported from the private
`New.Space.Splitting.symm_zeroTerm_eq_integral` in `src/Lib/Weil/DualPair/MixedModel.lean` of the
same repository, which takes the Haar measure for which `E^p` has covolume one; here `ν` is any
Haar measure and the covolume `ν(𝓕)` appears as a factor.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  (ν : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])))

variable [ν.IsAddHaarMeasure]

include h₄ h₇ in
/-- **Slices are integrable.** Let `E` contain primitive fourth and seventh roots of unity and let
`T` have the mixed law of `D`. For every Haar measure `ν` on `𝔸^p`, `∫ ‖T_ξ f‖ dν(ξ) < ∞`. -/
theorem IsMixedLaw.lintegral_enorm_lt_top (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    ∫⁻ ξ, ‖T ξ f‖ₑ ∂ν < ∞ := by
  set Γ := (FramedHermitianSpace.standard E p).rationalVectors
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  -- A compact set `K` of representatives of `𝔸^p / E^p`.
  obtain ⟨K, hK, hKΓ⟩ :=
    (QuotientAddGroup.compactSpace_iff_exists_isCompact_add_eq_univ (Γ := Γ.range)).1
      inferInstance
  have h_cover (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) : ∃ γ, ξ - Γ γ ∈ K := by
    obtain ⟨k, hk, _, ⟨γ, rfl⟩, rfl⟩ := hKΓ.ge (Set.mem_univ ξ)
    exact ⟨γ, by rwa [add_sub_cancel_right]⟩
  calc ∫⁻ ξ, ‖T ξ f‖ₑ ∂ν
    _ ≤ ∫⁻ ξ in K, ∑' γ : p → E, ‖T (ξ + Γ γ) f‖ₑ ∂ν :=
      lintegral_le_setLIntegral_tsum_add ν h_cover
        (hT.continuous_apply f).eNorm.measurable
    _ ≤ ∫⁻ _ in K, M * ‖f‖ₑ ∂ν := by
      refine lintegral_mono fun ξ ↦ ?_
      simp only [add_comm ξ, hT.apply_add]
      refine (hM _).trans_eq ?_
      rw [← ofReal_norm, ← ofReal_norm, HeisenbergDatum.Representation.norm_apply]
    _ < ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (by finiteness) hK.measure_lt_top

include h₄ h₇ in
/-- **Slices are integrable.** Let `E` contain primitive fourth and seventh roots of unity and let
`T` have the mixed law of `D`, for instance the slices. For every `f` and every Haar measure `ν`
on `𝔸^p`, `ξ ↦ T_ξ f` is integrable. -/
theorem IsMixedLaw.integrable_apply (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Integrable (fun ξ ↦ T ξ f) ν :=
  ⟨(hT.continuous_apply f).aestronglyMeasurable, hT.lintegral_enorm_lt_top W h₄ h₇ ν f⟩

include h₄ h₇ in
/-- Let `E` contain primitive fourth and seventh roots of unity and let `T` have the mixed law of
`D`. For every Haar measure `ν` on `𝔸^p`, `ξ ↦ ⟨T_ξ f, T_ξ f'⟩` is integrable. -/
theorem IsMixedLaw.integrable_innerSL_apply (hT : D.IsMixedLaw W T) (f f' : W.spaceOfData s) :
    Integrable (fun ξ ↦ innerSL (T ξ f) (T ξ f')) ν := by
  refine ((hT.integrable_apply W h₄ h₇ ν f').norm.const_mul
    (‖(innerSL : W.spaceOfData s₀ →L⋆[ℂ] _ →L[ℂ] ℂ)‖ * (‖T 0‖ * ‖f‖))).mono'
    (Continuous.aestronglyMeasurable (by
      have := hT.continuous_apply f
      have := hT.continuous_apply f'
      fun_prop))
    (.of_forall fun ξ ↦ ?_)
  calc ‖innerSL (T ξ f) (T ξ f')‖
    _ ≤ ‖(innerSL : W.spaceOfData s₀ →L⋆[ℂ] _ →L[ℂ] ℂ)‖ * ‖T ξ f‖ * ‖T ξ f'‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ _ := by
      gcongr
      exact hT.norm_apply_le ξ f

include h₄ h₇ in
/-- **The form of the slices is a multiple of the scalar product.** Let `E` contain primitive
fourth and seventh roots of unity and let `T` have the mixed law of `D`, for instance the slices.
For every Haar measure `ν` on `𝔸^p` there is `C` with `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for
all `f, f' ∈ 𝒮(V)`. -/
theorem IsMixedLaw.exists_integral_innerSL_apply_eq_mul (hT : D.IsMixedLaw W T) :
    ∃ C : ℂ, ∀ f f' : W.spaceOfData s,
      ∫ ξ, innerSL (T ξ f) (T ξ f') ∂ν = C * innerSL f f' := by
  refine ⟨_, integral_form_eq_mul_innerSL (fun ξ ↦ innerSL.bilinearComp (T ξ) (T ξ))
    (hT.integrable_innerSL_apply W h₄ h₇ ν) fun y f f' ↦ ?_⟩
  -- Write `y = x⁻¹(l a + ι x₀ w + k b)`: `ϱ(y)` moves `ξ` to `ξ + a`, up to a phase of modulus one
  -- and the unitary `ϱ(w)`.
  obtain ⟨a, w, b, rfl⟩ : ∃ a w b, D.lVec a + D.coreVec w + D.kVec b = y :=
    ⟨_, _, _, D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec y⟩
  have h_pt (ξ) : innerSL (T ξ (heisenbergRep (D.lVec a + D.coreVec w + D.kVec b) f))
      (T ξ (heisenbergRep (D.lVec a + D.coreVec w + D.kVec b) f')) =
        innerSL (T (ξ + a) f) (T (ξ + a) f') := by
    rw [← W.dataHeisenbergRep_eq s]
    simp only [(isMixedLaw_iff D W).1 hT, map_smul, map_smulₛₗ, _root_.smul_apply, smul_eq_mul]
    -- the phase has modulus one, and `ϱ(w)` is unitary
    simp only [← mul_assoc, Complex.mul_conj', HeisenbergDatum.norm_apply, Complex.ofReal_one,
      one_pow, one_mul]
    rw [dataHeisenbergRep_eq, innerSL_heisenbergRep]
  simp only [ContinuousLinearMap.bilinearComp_apply]
  exact (integral_congr_ae (.of_forall h_pt)).trans
    (integral_add_right_eq_self (fun ξ ↦ innerSL (T ξ f) (T ξ f')) a)

include h₄ h₇ in
/-- **The form of a nonzero mixed law is a positive multiple of the scalar product.** Let `E`
contain primitive fourth and seventh roots of unity and let `T` have the mixed law of `D` with
`T_0 ≠ 0`, for instance the slices of a nonzero zero term. For every Haar measure `ν` on `𝔸^p`
there is `C > 0` with `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for all `f, f' ∈ 𝒮(V)`. -/
theorem IsMixedLaw.exists_pos_integral_innerSL_apply_eq_mul (hT : D.IsMixedLaw W T)
    (hT0 : T 0 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f f' : W.spaceOfData s,
      ∫ ξ, innerSL (T ξ f) (T ξ f') ∂ν = C * innerSL f f' := by
  obtain ⟨C, hC⟩ := hT.exists_integral_innerSL_apply_eq_mul W h₄ h₇ ν
  -- `C` is the form of `u = ω(γ) vac` for `γ` adapted to `1`, whose values are `w φ(ξ) vac₀`
  -- with `w ≠ 0` and `φ(ξ) = |vac(ξ)|²`, so `C = |w|² ∫ φ²`.
  obtain ⟨-, -, -, -, -, -, γ, hγ, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  set u := W.dataWeilRep s h₄ h₇ γ (W.dataVacuum s)
  set φ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ := fun ξ ↦ ‖W.adelicVacuum p ξ‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ ξ, T ξ u = (w * φ ξ) • W.dataVacuum s₀ := by
    obtain ⟨w, hu⟩ := hγ.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
    exact ⟨w, hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hu,
      fun ξ ↦ by simpa [φ] using hu ξ⟩
  have hvac₀ : innerSL (W.dataVacuum s₀) (W.dataVacuum s₀) = 1 := by
    simp [(W.isVacuum_adelicVacuum s₀).apply_zero]
  have h_uu (ξ) : innerSL (T ξ u) (T ξ u) = ((‖w‖ ^ 2 * (φ ξ * φ ξ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    simp [hu, hvac₀]
    ring
  have hφφ : Integrable (fun ξ ↦ φ ξ * φ ξ) ν := by
    refine ((hT.integrable_innerSL_apply W h₄ h₇ ν u u).norm.const_mul (‖w‖ ^ 2)⁻¹).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [h_uu, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), inv_mul_cancel_left₀ (by simpa using hw)]
  have hφc : Continuous φ := ((W.isVacuum_adelicVacuum (1 : p → ℤˣ)).continuous).norm.pow 2
  have hI : 0 < ∫ ξ, φ ξ * φ ξ ∂ν := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hφc.mul hφc) hφφ
      (fun ξ ↦ by positivity) ?_
    simp [φ, (W.isVacuum_adelicVacuum (1 : p → ℤˣ)).apply_zero]
  have hCu : C = ((‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν : ℝ) : ℂ) := by
    have h := hC u u
    rw [integral_congr_ae (.of_forall h_uu), integral_complex_ofReal, integral_const_mul] at h
    simpa [u, innerSL_dataWeilRep, (W.isVacuum_adelicVacuum s).apply_zero] using h.symm
  exact ⟨‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν, by positivity, fun f f' ↦ by rw [hC, hCu]⟩

/-! ### The zero term of the exchanged splitting -/

section Swap

variable (D) (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)
  {𝓕 : Set ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))}

include h₄ h₇ hθ hθ₀ in
/-- **The zero term of the exchanged splitting is the integral of the slices**:
`ν(𝓕) · ev_{D'} f = ∫ f[ξ] dν(ξ)`, where `D'` is `D` with the frames `k` and `l` exchanged, `ν` is
a Haar measure on `𝔸^p` and `𝓕` is a fundamental domain of the rational vectors `E^p` (one exists
by `TauCeti.FramedHermitianSpace.exists_isAddFundamentalDomain_range_rationalVectors`). Here `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `V`, `θ₀` is a theta functional of `V₀` for a right-invariant probability measure on the core
quotient, and the zero terms are taken against the Haar probability measure `μ` on
`𝔸^p / E^p`. -/
theorem measureReal_smul_zeroTerm_swap
    (h𝓕 : IsAddFundamentalDomain (FramedHermitianSpace.standard E p).rationalVectors.range.op
      𝓕 ν) (f : W.spaceOfData s) :
    ν.real 𝓕 • D.swap.zeroTerm W μ θ θ₀ f = ∫ ξ, D.slice W μ θ θ₀ ξ f ∂ν := by
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  beta_reduce
  rw [← dataHeisenbergRep_eq]
  have h_comm := (θ₀ ∘L W.dataHeisenbergRep s₀ y).integral_comp_comm
    (hT.integrable_apply W h₄ h₇ ν f)
  simp only [ContinuousLinearMap.comp_apply] at h_comm
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
    D.swap.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀, ← h_comm]
  set g := W.dataHeisenbergRep s (D.coreVec y) f
  -- The slices are equivariant along the core.
  have h_core (ξ) : W.dataHeisenbergRep s₀ y (D.slice W μ θ θ₀ ξ f) = D.slice W μ θ θ₀ ξ g := by
    simpa using ((isMixedLaw_iff D W).1 hT ξ 0 y 0 f).symm
  -- The sum of `θ₀(g[b + γ])` over `γ ∈ E^p` is `θ(ϱ(x⁻¹ l b) g)`, by the theta expansion.
  have h_sum (b) : HasSum
      (fun γ : (FramedHermitianSpace.standard E p).rationalVectors.range.op ↦
        θ₀ (D.slice W μ θ θ₀ (γ +ᵥ b) g)) (θ (W.dataHeisenbergRep s (D.lVec b) g)) := by
    refine ((AddMonoidHom.ofInjective (FramedHermitianSpace.standard E p).rationalVectors_injective
      ).toEquiv.trans (AddSubgroup.equivOp _)).hasSum_iff.1 ?_
    convert D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀
      (W.dataHeisenbergRep s (D.lVec b) g) using 2 with ξ
    simp only [Function.comp_apply, Equiv.trans_apply, AddSubgroup.vadd_def,
      AddSubgroup.equivOp_apply_coe, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddMonoidHom.ofInjective_apply, op_vadd_eq_add, ← hT.apply_add, add_comm b]
  have h_inv := D.swap.apply_dataHeisenbergRep_kVec_of_mem W hθ
  rw [swap_kVec] at h_inv
  -- So the sums over the classes are the theta values defining the exchanged zero term.
  have h_aut : QuotientAddGroup.automorphize
      (Γ := (FramedHermitianSpace.standard E p).rationalVectors.range)
      (fun ξ ↦ θ₀ (D.slice W μ θ θ₀ ξ g)) =
      fun q ↦ θ (W.dataHeisenbergRep s (D.lVec (Quotient.out q)) g) := by
    funext q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨⟨γ, hγ⟩, h_out⟩ := QuotientAddGroup.mk_out_eq_add
      (s := (FramedHermitianSpace.standard E p).rationalVectors.range) b
    rw [QuotientAddGroup.automorphize_mk, (h_sum b).tsum_eq, h_out]
    exact ((W.dataHeisenbergRep s).apply_map_add_of_mem (D.adelicHeisenbergDatum_lVec_lVec _ _)
      h_inv g b hγ).symm
  have : Countable (FramedHermitianSpace.standard E p).rationalVectors.range :=
    (Set.countable_range _).to_subtype
  simp only [h_core]
  rw [h𝓕.integral_eq_measureReal_smul_integral_automorphize μ
    (θ₀.integrable_comp (hT.integrable_apply W h₄ h₇ ν g)) (h_aut ▸
      ((W.dataHeisenbergRep s).continuous_apply_map_out (D.adelicHeisenbergDatum_lVec_lVec _ _)
        h_inv g).aestronglyMeasurable), h_aut]
  simp only [D.swap.dataHeisenbergRep_coreVec_add_kVec W]
  simp only [swap_kVec, coreVec_eq_of_ι_eq D (swap_ι D), g]

end Swap

end IsotropicSplitting

end TauCeti
