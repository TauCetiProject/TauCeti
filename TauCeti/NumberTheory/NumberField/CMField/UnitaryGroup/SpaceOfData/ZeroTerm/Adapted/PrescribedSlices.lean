/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PrescribedSlices
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.FundamentalDomain
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Integrable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod

/-!
# Prescribed real slices and the zero term of the exchanged splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, let `T_ξ`,
`ξ ∈ 𝔸^p`, have the mixed law of `D`, and let `T'` have the mixed law of a second splitting `D'` of
`V` over `V₀`, with `T'_0 f = c ∫ T_ξ f dν(ξ)` for a Haar measure `ν` on `𝔸^p`. The main example is
the splitting `D'` with the two isotropic frames of `D` exchanged. In the real mixed models of a
point adapted to both splittings, a Fock vector `Λ` with the values `τ(a) v` for `D` has the value
`(∫ τ) v` at `0` for `D'`, where the integral over the real coordinates is normalised so that the
Gaussian `exp (-|a|²)` has integral one. Indeed the adelic integral is the product of a real and a
finite integral, and the real vacuum has the Gaussian values.

So every Fock vector `v` with finite moments is the value at `0` for `D'` of a Fock vector `Λ` with
finite moments whose values for `D` are `τ(a) v`, for any smooth compactly supported `τ` of
integral one.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.mixedModel_slice_zero_eq_integral_smul`: the value at `0`
  for `D'` of a vector with values `τ(a) v` for `D`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_hasFiniteMoments_mixedModel_slice_eq`: vectors with
  finite moments, values `τ(a) v` for `D` and value `v` at `0` for `D'`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.exists_hasFiniteMoments_homSource_slice_eq`: the
  case of the splitting of `Hom(V, U)` over `Hom(V₀, U)` induced by a base-adapted splitting of
  `V`, and of the one induced by the same splitting with its frames exchanged.

## References

Ported from `New.Exchange.realSlice_symm_zero_eq_of_slice_eq` and
`New.Exchange.exists_isSchwartzVector_realSlice_eq` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source treats the slices of the theta
functional on spaces of homomorphisms and scales `τ` by a constant; here the first result holds
for any two families with the mixed laws, one of which is the integral of the other, and `τ` is
normalised by its integral.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
open scoped ContDiff NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open FramedHermitianSpace ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n' p p' : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p'] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {Φ : CMType E} (W : WeilData Φ)

omit [DecidableEq (InfinitePlace E)] in
/-- Integrals of functions of the form `τ(a) H(z)` in the real and finite coordinates of
`ξ = (t⁻¹)* (κ a, α z)`: up to a constant, they are the product of the two integrals. -/
private theorem exists_integral_eq_smul_integral_of_forall_coordEquiv
    (ν : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))) [ν.IsAddHaarMeasure]
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] :
    ∃ r : ℝ, ∀ (G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → Y)
      (τ : (InfinitePlace E × p → ℂ) → ℂ) (H : (p → 𝔸ᶠ[E]) → Y),
      (∀ a z, G ((adelicInvStar t).adelicMulVec (W.coordEquiv (a, z))) = τ a • H z) →
        ∫ ξ, G ξ ∂ν = r • (∫ a, τ a ∂Fock.measure _) • ∫ z, H z ∂finiteVectorMeasure (𝓞 E) E p := by
  -- Both `(t⁻¹)*` and the change from `ν` to the measure of the coordinates scale the integral.
  have h_scale := fun G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → Y ↦
    Measure.integral_comp_adelicMulVec (W.vacuumMeasure p) (star t.1⁻¹, star t.2⁻¹) G
  set d := ((GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
    (GeneralLinearGroup.det (star t.1⁻¹)) * IdeleGroup.ofFiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det (star t.2⁻¹))) : NNReal) : ℝ)
  have hd : d ≠ 0 := by simp [d]
  refine ⟨(ν.addHaarScalarFactor (W.vacuumMeasure p) : ℝ) * d, fun G τ H h ↦ ?_⟩
  have hG : ∫ ξ, G ((adelicInvStar t).adelicMulVec ξ) ∂W.vacuumMeasure p =
      (∫ a, τ a ∂Fock.measure _) • ∫ z, H z ∂finiteVectorMeasure (𝓞 E) E p := by
    rw [← W.measurePreserving_coordEquiv.integral_comp
      W.coordEquiv.toHomeomorph.measurableEmbedding, ← integral_prod_smul]
    exact integral_congr_ae (.of_forall fun x ↦ h x.1 x.2)
  have h_scale' : ∫ ξ, G ((adelicInvStar t).adelicMulVec ξ) ∂W.vacuumMeasure p =
      d⁻¹ • ∫ ξ, G ξ ∂W.vacuumMeasure p := h_scale G
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν (W.vacuumMeasure p)]
  rw [← hG, h_scale', integral_smul_nnreal_measure, mul_smul, smul_inv_smul₀ hd, NNReal.smul_def]

/-- The Gaussian `exp (-|a|²)` has integral one for the normalised measure. -/
private theorem integral_exp_neg_star_dotProduct (ι : Type*) [Fintype ι] :
    ∫ a : ι → ℂ, Complex.exp (-(star a ⬝ᵥ a)) ∂Fock.measure ι = 1 := by
  classical
  have h := (Fock.isVacuum_gaussian (ε := (1 : ι → ℤˣ))).integral_norm_sq_eq_one
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_one] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [Complex.ofReal_pow, ← Complex.conj_mul',
    (Fock.isVacuum_gaussian (ε := (1 : ι → ℤˣ))).conj_apply, Fock.gaussian_eq_exp_star_dotProduct,
    ← Complex.exp_add, add_halves]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

section Adapted

variable {D : IsotropicSplitting V.gram V₀.gram p} {D' : IsotropicSplitting V.gram V₀.gram p'}
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {T' : ((p' → InfiniteAdeleRing E) × (p' → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {t' : GL p' (InfiniteAdeleRing E) × GL p' 𝔸ᶠ[E]}
  (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
  (hT' : D'.IsMixedLaw W T') (hg' : D'.IsAdapted g t') (hT'0 : T' 0 ≠ 0)
  {ν : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))} [ν.IsAddHaarMeasure] {c : ℂ}
  (hc : ∀ f, T' 0 f = c • ∫ ξ, T ξ f ∂ν)

include hc in
/-- **The value at zero for a second splitting is the integral of the values.** Let `T` and `T'`
have the mixed laws of two splittings `D` and `D'` of `V` over `V₀`, both nonzero at `0`, with
`T'_0 f = c ∫ T_ξ f dν(ξ)` for a Haar measure `ν`, and let `g` be adapted to both splittings. If the
Fock vector `Λ` has the values `τ(a) v` in the real mixed model of `D`, then its value at `0` in the
real mixed model of `D'` is `(∫ τ) v`, for the measure `π^{-N} da` on the real coordinates `ℂ^N`. -/
theorem IsAdapted.mixedModel_slice_zero_eq_integral_smul {τ : (InfinitePlace E × p → ℂ) → ℂ}
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    {Λ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)}
    (hΛ : ∀ a, (hg.mixedModel W h₄ h₇ hT hT0).slice a Λ = τ a • v) :
    (hg'.mixedModel W h₄ h₇ hT' hT'0).slice 0 Λ = (∫ a, τ a ∂Fock.measure _) • v := by
  refine hg'.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT' hT'0 ?_
  set e := W.dataVacuum s
  rw [← hg'.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT' hT'0 Λ e]
  obtain ⟨r, hr⟩ := exists_integral_eq_smul_integral_of_forall_coordEquiv W ν t (W.spaceOfData s₀)
  -- `F z` is the finite part of the slices, common to `Λ ⊗ e` and `vac ⊗ e = pr_∞ e`.
  let F (z : p → 𝔸ᶠ[E]) : W.spaceOfData s₀ := T ((adelicInvStar t).adelicMulVec (0, W.finCoord z))
    (W.dataWeilRep s h₄ h₇ g (W.projReal s e))
  have h_Λ := hr (fun ξ ↦ T ξ (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s Λ e))) τ
    (fun z ↦ W.realIntegrated s₀ v (F z)) fun a z ↦ by
      rw [hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, coordEquiv_apply,
        ContinuousAddEquiv.symm_apply_apply, hΛ, map_smul, _root_.smul_apply]
  have h_vac := hr (fun ξ ↦ W.realIntegrated s₀ v (T ξ (W.dataWeilRep s h₄ h₇ g (W.projReal s e))))
    (fun a ↦ Complex.exp (-(star a ⬝ᵥ a))) (fun z ↦ W.realIntegrated s₀ v (F z)) fun a z ↦ by
      rw [projReal_apply, hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, coordEquiv_apply,
        ContinuousAddEquiv.symm_apply_apply, (hg.mixedModel W h₄ h₇ hT hT0).slice_vacuum,
        map_smul, _root_.smul_apply, ← projReal_apply,
        hg.projReal_apply_dataWeilRep_projReal W h₄ h₇ hT hT0, map_smul]
  rw [integral_exp_neg_star_dotProduct, one_smul,
    (W.realIntegrated s₀ v).integral_comp_comm (hT.integrable_apply W h₄ h₇ ν _)] at h_vac
  rw [hc, hc, h_Λ, map_smul, map_smul, _root_.smul_apply, h_vac, smul_comm r, smul_comm c]

include hc in
/-- **Fock vectors with prescribed values and prescribed value at zero for a second splitting.**
Under the hypotheses of `IsAdapted.mixedModel_slice_zero_eq_integral_smul`, let `τ` be smooth with
compact support and integral one for the measure `π^{-N} da`, and let `v` have finite moments. There
is a Fock vector `Λ` with finite moments that has the values `τ(a) v` in the real mixed model of
`D`, and the value `v` at `0` in the real mixed model of `D'`. -/
theorem IsAdapted.exists_hasFiniteMoments_mixedModel_slice_eq
    {τ : (InfinitePlace E × p → ℂ) → ℂ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτ_supp : HasCompactSupport τ)
    (hτ_int : ∫ a, τ a ∂Fock.measure _ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)} (hv : Fock.HasFiniteMoments v) :
    ∃ Λ, Fock.HasFiniteMoments Λ ∧ (hg'.mixedModel W h₄ h₇ hT' hT'0).slice 0 Λ = v ∧
      ∀ a, (hg.mixedModel W h₄ h₇ hT hT0).slice a Λ = τ a • v := by
  obtain ⟨Λ, hΛ, h⟩ := (hg.mixedModel W h₄ h₇ hT hT0).exists_hasFiniteMoments_slice_eq hτ hτ_supp
    (u := fun _ ↦ 1) (fun _ _ ↦ contDiff_const) hv
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
  refine ⟨Λ, hΛ, ?_, h⟩
  rw [IsAdapted.mixedModel_slice_zero_eq_integral_smul W h₄ h₇ hT hg hT0 hT' hg' hT'0 hc h, hτ_int,
    one_smul]

end Adapted

section Hom

variable {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D)
  (U : FramedHermitianSpace E s')
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom U).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom U).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom U).rationalVectors ν₀ θ₀)
  (hT0 : (D.homSource U).slice W μ θ θ₀ 0 ≠ 0)
  (hT'0 : (D.swap.homSource U).slice W μ θ θ₀ 0 ≠ 0)

/-- **Prescribed real slices of `Hom(V, U)` with prescribed exchanged zero term.** Let `D` be a
base-adapted splitting of `V` over `V₀`, `τ` smooth with compact support and integral one for the
measure `π^{-N} da`, and `v` a Fock vector with finite moments. There is a Fock vector `Λ` with
finite moments whose real slice at `a` for the splitting of `Hom(V, U)` induced by `D` is `τ(a) v`,
and whose real slice at `0` for the splitting induced by `D` with its frames exchanged is `v`. Here
`θ` is invariant under the rational vectors of `Hom(V, U)`, `θ₀` is a theta functional of
`Hom(V₀, U)`, and the slices are those of the pair `θ`, `θ₀`, nonzero at `0`. -/
theorem IsBaseAdapted.exists_hasFiniteMoments_homSource_slice_eq
    {τ : (InfinitePlace E × (n' × p) → ℂ) → ℂ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ)
    (hτ_supp : HasCompactSupport τ) (hτ_int : ∫ a, τ a ∂Fock.measure _ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ Λ, Fock.HasFiniteMoments Λ ∧
      ((isAdapted_homSource D.swap U hD.swap).mixedModel W h₄ h₇
        ((D.swap.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT'0).slice 0 Λ = v ∧
      ∀ a, ((isAdapted_homSource D U hD).mixedModel W h₄ h₇
        ((D.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT0).slice a Λ = τ a • v := by
  let ν : Measure ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) := Measure.addHaar
  obtain ⟨𝓕, -, h𝓕⟩ := (FramedHermitianSpace.standard E
    (n' × p)).exists_isAddFundamentalDomain_range_rationalVectors ν
  have : Countable (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range :=
    (Set.countable_range _).to_subtype
  have h_covol : ν.real 𝓕 ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨h𝓕.measure_ne_zero (NeZero.ne ν), h𝓕.measure_lt_top_of_compactSpace_quotientAddGroup.ne⟩
  refine IsAdapted.exists_hasFiniteMoments_mixedModel_slice_eq W h₄ h₇ _ _ hT0 _ _ hT'0
    (ν := ν) (c := ((ν.real 𝓕)⁻¹ : ℝ)) (fun f ↦ ?_) hτ hτ_supp hτ_int hv
  -- The exchanged zero term is the integral of the slices, divided by the covolume.
  rw [slice_zero, zeroTerm_homSource_swap D U W μ hθ h₄ h₇ hθ₀, Complex.coe_smul,
    ← (D.homSource U).measureReal_smul_zeroTerm_swap W h₄ h₇ ν μ hθ hθ₀ h𝓕,
    inv_smul_smul₀ h_covol]

end Hom

end IsotropicSplitting

end TauCeti
