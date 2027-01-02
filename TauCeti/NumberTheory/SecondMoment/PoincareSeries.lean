/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.SecondMoment.RealHomeomorph
public import TauCeti.NumberTheory.SecondMoment.StdPrincipalLevel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.OrbitCutoff.BoundedSeries
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.SubgroupSeries

/-!
# Poincaré series of filling data and their Petersson products

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` with distinguished element `k₀`, prime `N`, level primes `p₀, p₁`,
and a Bessel system at each infinite place. Let `Φ` be a CM type of `E`, let `V` be a framed
hermitian space (`TauCeti.FramedHermitianSpace E ε`) whose Gram matrix is the split form
`splitGram ϱ (middleGram (S.N : E))`, let `p` be a sign frame carrying
`splitGram ϱ (middleGram 1)` to `diag(ε)`, let `η` be a finite adelic point of `U(X₀)`, and let
`β` be a family of orbit cutoffs on `∏_v G₁` for the class unipotent subgroups `U_c(M)`.

This file builds the Poincaré series attached to `(S, V, Φ, k₀, p, η, β)` and computes their
unfolding, folding, and Petersson products:

* `TauCeti.SecondMoment.Filling.cutBessel`: for `a = (c, i)`, the cut-off Bessel function
  `𝒲_a(g) = β_c(y) W_i(y)` on the coset of `S.stdPrincipalLevel` representing `c`, and `0`
  elsewhere.
* `TauCeti.SecondMoment.Filling.poincareSeries`: for
  `φ ∈ EuclideanSpace ℂ (S.Classes × S.BesselCoord)`, the series
  `𝒫 φ (g) = ∑_a φ_a ∑_{γ ∈ Γ_V} 𝒲_a(γ g)`.
* `TauCeti.SecondMoment.Filling.poincareMap`: the linear map sending `φ` to the automorphic form
  of type `z ↦ ∏_v k_v(z_v)` and level `S.stdPrincipalLevel` given by `poincareSeries`, together
  with `coe_poincareMap`.
* `TauCeti.SecondMoment.Filling.integral_mul_poincareSeries` and
  `TauCeti.SecondMoment.Filling.integral_mul_poincareSeries_eq_sum_classes`: unfolding and folding
  of `∫_{Γ_V \ G} z · 𝒫 φ`.
* `TauCeti.SecondMoment.Filling.mem_principalLevel_iff_mem_termsOver`: identification of the
  finite-adelic level condition in the Petersson product with `S.termsOver k₀ c s c'`.
* `TauCeti.SecondMoment.Filling.petersson_poincare`: for an integral element `k` reducing to `s`
  at the chosen places, the Petersson product `⟨k · 𝒫 e_{c', i'}, 𝒫 e_{c, i}⟩` equals
  `vol(S.stdPrincipalLevel)` times the `(i, i')` amplitude sum over `S.termsOver k₀ c s c'`.

## References

* Adapted from `New.Filling.Fits.cutBessel`, `New.Filling.Fits.cutBessel_ratEquiv_mul`,
  `New.Filling.Fits.enorm_cutBessel_ratEquiv_mul_le`, `New.Filling.Fits.measurable_cutBessel`,
  `New.Filling.Fits.tsum_cutBessel_classUnipotent`,
  `New.Filling.Fits.exists_tsum_enorm_cutBessel_le`,
  `New.Filling.Fits.poincareSeries`, `New.Filling.Fits.integrable_cutBessel`,
  `New.Filling.Fits.integral_mul_poincareSeries`,
  `New.Filling.Fits.integral_mul_poincareSeries_eq_sum_classes`,
  `New.Filling.Fits.realConv_tsum_cutBessel_classUnipotent`,
  `New.Filling.Fits.exists_levelSpace_tsum_cutBessel_eq`, `New.Filling.Fits.poincareMap`,
  `New.Filling.Fits.coe_poincareMap`, `New.Filling.Fits.mem_principalLevel_iff_mem_termsOver`, and
  `New.Filling.Fits.petersson_poincare` in `grh-lean` (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead102f663d5c7a407964a13dc0cf9d977207`,
  file `grh/src/New/Spanning/Unfolding/PoincareSeries.lean`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped ENNReal ComplexConjugate NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The cut-off Bessel function -/

section CutBessel

variable (Φ : CMType E) (k₀ : κ) {ε : BesselIndex ϱ κ → ℤˣ} (V : FramedHermitianSpace E ε)
  (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
  {p : GL (BesselIndex ϱ κ) ℂ}
  (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
    splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
    diagonal fun i ↦ ((ε i : ℤ) : ℂ))
  (η : finiteAdelicUnitaryGroup E κ)
  (β : S.Classes →
    (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞)

open scoped Classical in
/-- For `a = (c, i)`, the cut-off Bessel function on `adelicUnitaryGroup E ε`: equal to
`β c (y) • W_i(y)` (with `y = S.realHomeomorph V Φ hJ hp g_∞`) when
`ψ⁻¹(h_c⁻¹ ι(η)) g_f ∈ S.stdPrincipalLevel`, and `0` otherwise, where `ψ = S.finiteEquiv k₀ V hJ η`,
`h_c = S.classRep k₀ c`, and `ι = S.inclHFin k₀`. -/
def cutBessel (a : S.Classes × S.BesselCoord) (g : adelicUnitaryGroup E ε) : ℂ :=
  if (S.finiteEquiv k₀ V hJ η).symm ((S.classRep k₀ a.1)⁻¹ * S.inclHFin k₀ η) *
      adelicUnitaryGroup.finitePart E ε g ∈ S.stdPrincipalLevel then
    (β a.1 (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g))).toReal •
      besselFn (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) a.2
  else 0

open scoped Classical in
/-- Unfolding lemma for `cutBessel`. -/
theorem cutBessel_def (a : S.Classes × S.BesselCoord) (g : adelicUnitaryGroup E ε) :
    S.cutBessel Φ k₀ V hJ hp η β a g =
      if (S.finiteEquiv k₀ V hJ η).symm ((S.classRep k₀ a.1)⁻¹ * S.inclHFin k₀ η) *
          adelicUnitaryGroup.finitePart E ε g ∈ S.stdPrincipalLevel then
        (β a.1 (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g))).toReal •
          besselFn (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) a.2
      else 0 :=
  (rfl)

/-- `cutBessel` is right invariant under `S.stdPrincipalLevel`. -/
theorem cutBessel_mul_ofFinite (a : S.Classes × S.BesselCoord)
    {u : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} (hu : u ∈ S.stdPrincipalLevel)
    (g : adelicUnitaryGroup E ε) :
    S.cutBessel Φ k₀ V hJ hp η β a (g * adelicUnitaryGroup.ofFinite E ε u) =
      S.cutBessel Φ k₀ V hJ hp η β a g := by
  classical
  simp only [cutBessel_def, map_mul, adelicUnitaryGroup.infinitePart_ofFinite, mul_one,
    adelicUnitaryGroup.finitePart_ofFinite, ← mul_assoc, mul_mem_cancel_right hu]

open scoped Classical in
/-- Evaluation of `cutBessel` at `S.ratEquiv V hJ γ * g` for a rational point `γ`. -/
theorem cutBessel_ratEquiv_mul
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (a : S.Classes × S.BesselCoord) (g : adelicUnitaryGroup E ε)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ γ * g) =
      let y := S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)
      if (S.classRep k₀ a.1)⁻¹ *
          (S.ratToFin k₀ γ *
            (S.inclHFin k₀ η * S.finiteEquiv k₀ V hJ η (adelicUnitaryGroup.finitePart E ε g))) ∈
          S.principalLevel k₀ then
        (β a.1 y).toReal • besselFn y a.2
      else 0 := by
  have hinf : S.realHomeomorph V Φ hJ hp
      (adelicUnitaryGroup.infinitePart E ε (S.ratEquiv V hJ γ * g)) =
      S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g) := by
    rw [map_mul, S.realHomeomorph_ratEquiv_mul]
  have hfin : S.finiteEquiv k₀ V hJ η
      (adelicUnitaryGroup.finitePart E ε (S.ratEquiv V hJ γ)) =
      (S.inclHFin k₀ η)⁻¹ * S.ratToFin k₀ γ * S.inclHFin k₀ η := by
    rw [S.coe_ratEquiv, FramedHermitianSpace.finitePart_rationalEmbedding,
      S.finiteEquiv_finiteRationalEmbedding]
    congr 2
  rw [cutBessel_def, hinf, hstd]
  simp only [map_mul, MulEquiv.apply_symm_apply, hfin, mul_assoc, mul_inv_cancel_left]

/-- Pointwise `eNorm` bound on `cutBessel` at `S.ratEquiv V hJ γ * g`. -/
theorem eNorm_cutBessel_ratEquiv_mul_le
    (a : S.Classes × S.BesselCoord) (g : adelicUnitaryGroup E ε)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    ‖S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ γ * g)‖ₑ ≤
      β a.1 (S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) *
        ∏ v : InfinitePlace E,
          ‖(S.besselSystem v).full
            ((S.ratToInf Φ γ *
              S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) v)‖ₑ := by
  classical
  have hinf : S.realHomeomorph V Φ hJ hp
      (adelicUnitaryGroup.infinitePart E ε (S.ratEquiv V hJ γ * g)) =
      S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g) := by
    rw [map_mul, S.realHomeomorph_ratEquiv_mul]
  rw [cutBessel_def, hinf]
  split_ifs
  · set y := S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)
    calc ‖(β a.1 y).toReal • besselFn y a.2‖ₑ
        = ‖(β a.1 y).toReal‖ₑ * ‖besselFn y a.2‖ₑ := eNorm_smul _ _
      _ ≤ β a.1 y * ∏ v, ‖(S.besselSystem v).full (y v)‖ₑ := by
          gcongr
          · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_toReal_le
          · simp only [eNorm_eq_nnNorm]
            exact_mod_cast nnNorm_besselFn_le y a.2
  · simp

/-- `cutBessel` is measurable whenever `β a.1` is measurable. -/
@[fun_prop]
theorem measurable_cutBessel
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [MeasurableSpace (adelicUnitaryGroup E ε)] [OpensMeasurableSpace (adelicUnitaryGroup E ε)]
    {a : S.Classes × S.BesselCoord} (hβ : Measurable (β a.1)) :
    Measurable (S.cutBessel Φ k₀ V hJ hp η β a) := by
  classical
  have hcont_y : Continuous fun g : adelicUnitaryGroup E ε ↦
      S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g) :=
    (S.realHomeomorph V Φ hJ hp).continuous.comp (adelicUnitaryGroup.continuous_infinitePart ε)
  have hopen : IsOpen {g : adelicUnitaryGroup E ε |
      (S.finiteEquiv k₀ V hJ η).symm ((S.classRep k₀ a.1)⁻¹ * S.inclHFin k₀ η) *
        adelicUnitaryGroup.finitePart E ε g ∈ S.stdPrincipalLevel} :=
    S.stdPrincipalLevel.isOpen.preimage
      (continuous_const.mul (adelicUnitaryGroup.continuous_finitePart ε))
  have hmeas_val : Measurable fun g : adelicUnitaryGroup E ε ↦
      (β a.1 (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g))).toReal •
        besselFn (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) a.2 :=
    ((hβ.comp hcont_y.measurable).ennreal_toReal).smul
      ((continuous_besselFn a.2).comp hcont_y).measurable
  exact hmeas_val.ite hopen.measurableSet measurable_const

open scoped Classical in
/-- Summing `cutBessel a (u * g)` over `u ∈ S.classUnipotent k₀ a.1` removes the cutoff `β a.1`
when the translates of `β a.1` sum to `1` and `besselFn` is left
`S.classUnipotent k₀ a.1`-invariant. -/
theorem tsum_cutBessel_classUnipotent
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (a : S.Classes × S.BesselCoord)
    (hβ_one : ∀ y, ∑' u : S.classUnipotent k₀ a.1, β a.1 (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ (u : S.classUnipotent k₀ a.1) y,
      besselFn (S.ratToInf Φ u * y) a.2 = besselFn y a.2)
    (g : adelicUnitaryGroup E ε) :
    ∑' u : S.classUnipotent k₀ a.1, S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ u * g) =
      if (S.classRep k₀ a.1)⁻¹ *
          (S.inclHFin k₀ η * S.finiteEquiv k₀ V hJ η (adelicUnitaryGroup.finitePart E ε g)) ∈
          S.principalLevel k₀ then
        besselFn (S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)) a.2
      else 0 := by
  set x := S.inclHFin k₀ η * S.finiteEquiv k₀ V hJ η (adelicUnitaryGroup.finitePart E ε g)
  set y := S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)
  have h_level (u : S.classUnipotent k₀ a.1) :
      (S.classRep k₀ a.1)⁻¹ * (S.ratToFin k₀ u * x) ∈ S.principalLevel k₀ ↔
        (S.classRep k₀ a.1)⁻¹ * x ∈ S.principalLevel k₀ := by
    have hu : (S.classRep k₀ a.1)⁻¹ * S.ratToFin k₀ u * S.classRep k₀ a.1 ∈
        S.principalLevel k₀ := by
      simpa only [S.translateByClassReps_def] using (S.mem_classUnipotent_iff.1 u.property).2
    simpa only [mul_assoc, mul_inv_cancel_left] using
      (S.principalLevel k₀).mul_mem_cancel_left hu (y := (S.classRep k₀ a.1)⁻¹ * x)
  simp only [S.cutBessel_ratEquiv_mul Φ k₀ V hJ hp η β hstd, hW_inv, h_level, x, y]
  split_ifs
  · have hne : ∀ u : S.classUnipotent k₀ a.1, β a.1 (S.ratToInf Φ u * y) ≠ ⊤ := by
      intro u hu
      have h1 := hβ_one y
      rw [tsum_eq_top_of_eq_top (f := fun u : S.classUnipotent k₀ a.1 ↦
        β a.1 (S.ratToInf Φ u * y)) ⟨u, hu⟩] at h1
      exact ENNReal.top_ne_one h1
    have hsum : Summable fun u : S.classUnipotent k₀ a.1 ↦ (β a.1 (S.ratToInf Φ u * y)).toReal :=
      ENNReal.summable_toReal (by rw [hβ_one y]; exact ENNReal.one_ne_top)
    have h1 : (∑' u : S.classUnipotent k₀ a.1, (β a.1 (S.ratToInf Φ u * y)).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq hne, hβ_one y, ENNReal.toReal_one]
    simpa only [h1, one_smul] using (hsum.hasSum.smul_const (besselFn y a.2)).tsum_eq
  · exact tsum_zero

/-- Uniform bound on `∑_{γ ∈ Γ_V} ‖cutBessel a (γ g)‖ₑ` from the corresponding bound over
`S.termsOver k₀ a.1 1 a.1`. -/
theorem tsum_eNorm_cutBessel_le
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel → S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (a : S.Classes × S.BesselCoord) {M : ℝ≥0∞}
    (hM : ∀ y, ∑' γ : S.termsOver k₀ a.1 1 a.1,
      β a.1 ((S.ratToInf Φ γ)⁻¹ * y) *
        ∏ v, ‖(S.besselSystem v).full (((S.ratToInf Φ γ)⁻¹ * y) v)‖ₑ ≤ M)
    (g : adelicUnitaryGroup E ε) :
    ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M := by
  classical
  let InLevel (δ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) : Prop :=
    (S.finiteEquiv k₀ V hJ η).symm ((S.classRep k₀ a.1)⁻¹ * S.inclHFin k₀ η) *
      adelicUnitaryGroup.finitePart E ε (S.ratEquiv V hJ δ * g) ∈ S.stdPrincipalLevel
  have hzero (δ) (hδ : ¬InLevel δ) : S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ δ * g) = 0 :=
    (S.cutBessel_def Φ k₀ V hJ hp η β a _).trans (ite_eq_right hδ)
  have hfin_rat (δ) : S.finiteEquiv k₀ V hJ η
      (adelicUnitaryGroup.finitePart E ε (S.ratEquiv V hJ δ)) =
      (S.inclHFin k₀ η)⁻¹ * S.ratToFin k₀ δ * S.inclHFin k₀ η := by
    rw [S.coe_ratEquiv, FramedHermitianSpace.finitePart_rationalEmbedding,
      S.finiteEquiv_finiteRationalEmbedding]
    congr 2
  rw [← (S.ratEquiv V hJ).tsum_eq]
  by_cases h : ∃ δ, InLevel δ
  · obtain ⟨δ, hδ⟩ := h
    have hover (γ) (hγ : InLevel (γ⁻¹ * δ)) : γ ∈ S.termsOver k₀ a.1 1 a.1 := by
      rw [S.mem_termsOver_one_iff, S.translateByClassReps_def]
      have h1 := hstd _ hδ
      have h2 := hstd _ hγ
      rw [map_mul, MulEquiv.apply_symm_apply, map_mul, map_mul, hfin_rat] at h1 h2
      simp only [map_mul, map_inv] at h2
      have hmul := (S.principalLevel k₀).mul_mem h1 ((S.principalLevel k₀).inv_mem h2)
      convert hmul using 1
      group
    calc ∑' γ, ‖S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ γ * g)‖ₑ
        = ∑' γ, ‖S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ (γ⁻¹ * δ) * g)‖ₑ :=
          ((Equiv.divLeft δ).symm.tsum_eq _).symm
      _ = ∑' γ : S.termsOver k₀ a.1 1 a.1,
            ‖S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ (γ.val⁻¹ * δ) * g)‖ₑ := by
          refine (tsum_subtype_eq_of_support_subset fun γ hγ ↦ hover γ (by_contra fun hn ↦ ?_)).symm
          rw [Function.mem_support, hzero _ hn, eNorm_zero] at hγ
          exact hγ rfl
      _ ≤ M := by
          refine le_trans (tsum_le_tsum fun γ ↦ ?_) (hM (S.ratToInf Φ δ *
            S.realHomeomorph V Φ hJ hp (adelicUnitaryGroup.infinitePart E ε g)))
          simpa only [map_mul, map_inv, mul_assoc] using
            S.eNorm_cutBessel_ratEquiv_mul_le Φ k₀ V hJ hp η β a g (γ.val⁻¹ * δ)
  · push Not at h
    have h0 : ∑' γ, ‖S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ γ * g)‖ₑ = 0 :=
      (tsum_congr fun γ ↦ by rw [hzero γ (h γ), eNorm_zero]).trans tsum_zero
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [h0]
    exact zero_le

/-! ### The Poincaré series and unfolding -/

/-- The **Poincaré series** of `φ ∈ EuclideanSpace ℂ (S.Classes × S.BesselCoord)`:
`g ↦ ∑_a φ a * ∑_{γ ∈ Γ_V} cutBessel a (γ * g)`. -/
def poincareSeries [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : adelicUnitaryGroup E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord,
    φ a * ∑' γ : V.rationalPoints, S.cutBessel Φ k₀ V hJ hp η β a (γ * g)

/-- Unfolding lemma for `poincareSeries`. -/
theorem poincareSeries_def [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : adelicUnitaryGroup E ε) :
    S.poincareSeries Φ k₀ V hJ hp η β φ g =
      ∑ a : S.Classes × S.BesselCoord,
        φ a * ∑' γ : V.rationalPoints, S.cutBessel Φ k₀ V hJ hp η β a (γ * g) :=
  (rfl)

section Unfolding

variable [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (adelicUnitaryGroup E ε)] [BorelSpace (adelicUnitaryGroup E ε)]
  {μG : Measure (adelicUnitaryGroup E ε)} [SFinite μG]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E ε) μG]
  [Countable V.rationalPoints]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E ε)]
  [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μG)]

/-- Each `cutBessel a` is integrable on `adelicUnitaryGroup E ε` when `β a.1` is measurable and
its `Γ_V`-sum of `eNorm`s is uniformly bounded. -/
theorem integrable_cutBessel {a : S.Classes × S.BesselCoord} (hβ : Measurable (β a.1))
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M) :
    Integrable (S.cutBessel Φ k₀ V hJ hp η β a) μG :=
  have : MeasurableSingletonClass V.rationalPoints :=
    OpensMeasurableSpace.toMeasurableSingletonClass
  have : MeasurableConstSMul V.rationalPoints (adelicUnitaryGroup E ε) :=
    ⟨fun γ ↦ (continuous_const_mul (γ : adelicUnitaryGroup E ε)).measurable⟩
  integrable_of_tsum_eNorm_le (S.measurable_cutBessel Φ k₀ V hJ hp η β hβ).aestronglyMeasurable
    hM_top (Filter.Eventually.of_forall hM)

/-- **Unfolding** against a bounded automorphic function `z`: `z · poincareSeries φ` is integrable
over `Γ_V \ G` with integral `∑_a φ a * ∫_G z · cutBessel a`. -/
theorem integral_mul_poincareSeries [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (hβ : ∀ c, Measurable (β c))
    (hM : ∀ a, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M)
    (z : V.BoundedAutomorphicFunction) (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    Integrable (fun g ↦ z g * S.poincareSeries Φ k₀ V hJ hp η β φ g)
        (V.rationalPoints.cutoffMeasure μG) ∧
      ∫ g, z g * S.poincareSeries Φ k₀ V hJ hp η β φ g ∂V.rationalPoints.cutoffMeasure μG =
        ∑ a : S.Classes × S.BesselCoord,
          φ a * ∫ g, z g * S.cutBessel Φ k₀ V hJ hp η β a g ∂μG := by
  have : MeasurableSingletonClass V.rationalPoints :=
    OpensMeasurableSpace.toMeasurableSingletonClass
  have : MeasurableConstSMul V.rationalPoints (adelicUnitaryGroup E ε) :=
    ⟨fun γ ↦ (continuous_const_mul (γ : adelicUnitaryGroup E ε)).measurable⟩
  have hterm (a : S.Classes × S.BesselCoord) :
      Integrable (fun g ↦ z g * ∑' γ : V.rationalPoints, S.cutBessel Φ k₀ V hJ hp η β a (γ * g))
          (V.rationalPoints.cutoffMeasure μG) ∧
        ∫ g, z g * ∑' γ : V.rationalPoints, S.cutBessel Φ k₀ V hJ hp η β a (γ * g)
            ∂V.rationalPoints.cutoffMeasure μG =
          ∫ g, z g * S.cutBessel Φ k₀ V hJ hp η β a g ∂μG := by
    obtain ⟨M, hM_top, hMa⟩ := hM a
    simpa only [smul_eq_mul, Subgroup.smul_def] using
      integral_cutoffMeasure_smul_tsum (H := V.rationalPoints)
        (S.integrable_cutBessel Φ k₀ V hJ hp η β (hβ a.1) hM_top hMa)
        z.continuous.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ z.val.norm_coe_le_norm g)
        (fun γ g ↦ z.rationalPoint_mul γ.property g)
  have hsplit : (fun g ↦ z g * S.poincareSeries Φ k₀ V hJ hp η β φ g) =
      fun g ↦ ∑ a, φ a * (z g * ∑' γ : V.rationalPoints,
        S.cutBessel Φ k₀ V hJ hp η β a (γ * g)) := by
    funext g
    simp only [poincareSeries_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
  rw [hsplit]
  refine ⟨integrable_finsetSum _ fun a _ ↦ (hterm a).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ (hterm a).1.const_mul _]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, (hterm a).2]

/-- Single-class folding step for `integral_mul_poincareSeries_eq_sum_classes`. -/
private theorem integral_sum_cutBessel_eq_mul_integral [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
    [BorelSpace (infiniteAdelicUnitaryGroup E ε)]
    [MeasurableSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    [BorelSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    {νInf : Measure (infiniteAdelicUnitaryGroup E ε)} [SFinite νInf]
    {μf : Measure (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))} [SFinite μf]
    [μf.IsMulLeftInvariant]
    (hμG : MeasurePreserving (adelicUnitaryGroup.prodEquiv E ε) μG (νInf.prod μf))
    {c : S.Classes} (hβ : Measurable (β c))
    (hM : ∀ i : S.BesselCoord, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β (c, i) (γ * g)‖ₑ ≤ M)
    (z : V.BoundedAutomorphicFunction)
    (hz_level : ∀ u ∈ S.stdPrincipalLevel, ∀ g, z (g * adelicUnitaryGroup.ofFinite E ε u) = z g)
    (w : S.BesselCoord → ℂ) :
    ∑ i : S.BesselCoord, w i * ∫ g, z g * S.cutBessel Φ k₀ V hJ hp η β (c, i) g ∂μG =
      μf.real S.stdPrincipalLevel * ∫ x : infiniteAdelicUnitaryGroup E ε,
        (β c (S.realHomeomorph V Φ hJ hp x)).toReal •
          (∑ i : S.BesselCoord, w i * besselFn (S.realHomeomorph V Φ hJ hp x) i) *
          z (adelicUnitaryGroup.ofInfinite E ε x *
            adelicUnitaryGroup.ofFinite E ε
              ((S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)))
        ∂νInf := by
  set xc := (S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)
  set A : infiniteAdelicUnitaryGroup E ε → ℂ := fun x ↦
    (β c (S.realHomeomorph V Φ hJ hp x)).toReal •
      (∑ i : S.BesselCoord, w i * besselFn (S.realHomeomorph V Φ hJ hp x) i) *
      z (adelicUnitaryGroup.ofInfinite E ε x * adelicUnitaryGroup.ofFinite E ε xc)
  set χ : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ) → ℂ :=
    fun y ↦ (S.stdPrincipalLevel : Set _).indicator 1 (xc⁻¹ * y)
  have hxc_inv : xc⁻¹ = (S.finiteEquiv k₀ V hJ η).symm ((S.classRep k₀ c)⁻¹ * S.inclHFin k₀ η) := by
    simp [xc]
  have hsplit (g : adelicUnitaryGroup E ε) :
      ∑ i : S.BesselCoord, w i * (z g * S.cutBessel Φ k₀ V hJ hp η β (c, i) g) =
        A (adelicUnitaryGroup.infinitePart E ε g) * χ (adelicUnitaryGroup.finitePart E ε g) := by
    classical
    by_cases hg : xc⁻¹ * adelicUnitaryGroup.finitePart E ε g ∈ S.stdPrincipalLevel
    · have hg_eq : adelicUnitaryGroup.ofInfinite E ε (adelicUnitaryGroup.infinitePart E ε g) *
          adelicUnitaryGroup.ofFinite E ε xc *
          adelicUnitaryGroup.ofFinite E ε (xc⁻¹ * adelicUnitaryGroup.finitePart E ε g) = g := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel_left, adelicUnitaryGroup.ofInfinite_mul_ofFinite,
          adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart]
      have hval : z g =
          z (adelicUnitaryGroup.ofInfinite E ε (adelicUnitaryGroup.infinitePart E ε g) *
            adelicUnitaryGroup.ofFinite E ε xc) := by
        conv_lhs => rw [← hg_eq]; exact hz_level _ hg _
      simp only [cutBessel_def, ← hxc_inv, ite_eq_left hg, χ, Set.indicator_of_mem hg, Pi.one_apply,
        mul_one, A, hval, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [cutBessel_def, ← hxc_inv, ite_eq_right hg, χ, Set.indicator_of_notMem hg]
  have hint (i : S.BesselCoord) :
      Integrable (fun g ↦ w i * (z g * S.cutBessel Φ k₀ V hJ hp η β (c, i) g)) μG :=
    let ⟨_, hM_top, hMa⟩ := hM i
    ((S.integrable_cutBessel Φ k₀ V hJ hp η β hβ hM_top hMa).bdd_smul ‖z.val‖
      z.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ z.val.norm_coe_le_norm g)).const_mul _
  have hvol : ∫ y, χ y ∂μf = μf.real S.stdPrincipalLevel := by
    rw [show χ = fun y ↦ (S.stdPrincipalLevel : Set _).indicator 1 (xc⁻¹ * y) from rfl,
      integral_mul_left_eq_self (μ := μf) (fun y ↦ (S.stdPrincipalLevel : Set _).indicator 1 y),
      Pi.one_def, integral_indicator_const _ S.stdPrincipalLevel.isOpen.measurableSet,
      Complex.real_smul, mul_one]
  calc ∑ i : S.BesselCoord, w i * ∫ g, z g * S.cutBessel Φ k₀ V hJ hp η β (c, i) g ∂μG
      = ∫ g, A (adelicUnitaryGroup.infinitePart E ε g) *
          χ (adelicUnitaryGroup.finitePart E ε g) ∂μG := by
        simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ fun i _ ↦ hint i]
        exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = μf.real S.stdPrincipalLevel * ∫ x, A x ∂νInf := by
        rw [← hvol, mul_comm, ← integral_prod_mul A χ]
        simpa only [adelicUnitaryGroup.prodEquiv_apply] using
          hμG.integral_comp (adelicUnitaryGroup.prodEquiv E ε).toHomeomorph.measurableEmbedding
            (fun p ↦ A p.1 * χ p.2)

/-- **Folding** over the classes: for a bounded automorphic function `z` of level
`S.stdPrincipalLevel`, the integral of `z · poincareSeries φ` over `Γ_V \ G` equals
`μf(S.stdPrincipalLevel)` times the sum over `c : S.Classes` of the integral over `G_∞` of
`β c (y) • (∑_i φ (c, i) * W_i(y)) * z(x, x_c)`. -/
theorem integral_mul_poincareSeries_eq_sum_classes [Fintype S.Classes]
    [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
    [BorelSpace (infiniteAdelicUnitaryGroup E ε)]
    [MeasurableSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    [BorelSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    {νInf : Measure (infiniteAdelicUnitaryGroup E ε)} [SFinite νInf]
    {μf : Measure (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))} [SFinite μf]
    [μf.IsMulLeftInvariant]
    (hμG : MeasurePreserving (adelicUnitaryGroup.prodEquiv E ε) μG (νInf.prod μf))
    (hβ : ∀ c, Measurable (β c))
    (hM : ∀ a, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M)
    (z : V.BoundedAutomorphicFunction)
    (hz_level : ∀ u ∈ S.stdPrincipalLevel, ∀ g, z (g * adelicUnitaryGroup.ofFinite E ε u) = z g)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ∫ g, z g * S.poincareSeries Φ k₀ V hJ hp η β φ g ∂V.rationalPoints.cutoffMeasure μG =
      μf.real S.stdPrincipalLevel * ∑ c : S.Classes,
        ∫ x : infiniteAdelicUnitaryGroup E ε,
          (β c (S.realHomeomorph V Φ hJ hp x)).toReal •
            (∑ i : S.BesselCoord, φ (c, i) * besselFn (S.realHomeomorph V Φ hJ hp x) i) *
            z (adelicUnitaryGroup.ofInfinite E ε x *
              adelicUnitaryGroup.ofFinite E ε
                ((S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)))
          ∂νInf := by
  rw [(S.integral_mul_poincareSeries Φ k₀ V hJ hp η β hβ hM z φ).2,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦
    S.integral_sum_cutBessel_eq_mul_integral Φ k₀ V hJ hp η β hμG (hβ c)
      (fun i ↦ hM (c, i)) z hz_level (fun i ↦ φ (c, i))

end Unfolding

/-! ### The Poincaré map into forms of type `e` and level `S.stdPrincipalLevel` -/

section PoincareMap

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
  [BorelSpace (infiniteAdelicUnitaryGroup E ε)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
  {νInf : Measure (infiniteAdelicUnitaryGroup E ε)}
  {μU : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))}
  [∀ v, SigmaFinite (μU v)]

/-- Right convolution over `G_∞(ε)` with the product kernel `z ↦ ∏ v, k v (Φ.unitaryAt v ε z)`
fixes `x ↦ ∑_{u ∈ U_c(M)} cutBessel (c, i) (u * x)`. -/
theorem infiniteConv_tsum_cutBessel_classUnipotent
    (hν : MeasurePreserving (Φ.placeEquiv ε) νInf (Measure.pi μU))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂(μU v) =
        (S.besselSystem v).full y i)
    (a : S.Classes × S.BesselCoord)
    (hβ_one : ∀ y, ∑' u : S.classUnipotent k₀ a.1, β a.1 (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ (u : S.classUnipotent k₀ a.1) y,
      besselFn (S.ratToInf Φ u * y) a.2 = besselFn y a.2)
    (g : adelicUnitaryGroup E ε) :
    adelicUnitaryGroup.infiniteConv νInf (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z))
        (fun x ↦ ∑' u : S.classUnipotent k₀ a.1,
          S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ u * x)) g =
      ∑' u : S.classUnipotent k₀ a.1, S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ u * g) := by
  classical
  simp_rw [S.tsum_cutBessel_classUnipotent Φ k₀ V hJ hp η β hstd a hβ_one hW_inv]
  rw [adelicUnitaryGroup.infiniteConv_ite_finitePart
    (P := fun x ↦ (S.classRep k₀ a.1)⁻¹ * (S.inclHFin k₀ η * S.finiteEquiv k₀ V hJ η x) ∈
      S.principalLevel k₀)
    (w := fun x ↦ besselFn (S.realHomeomorph V Φ hJ hp x) a.2)]
  split_ifs
  · exact S.integral_prod_mul_besselFn V Φ hJ hp hν k hk
      (adelicUnitaryGroup.infinitePart E ε g) a.2
  · rfl

variable [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (adelicUnitaryGroup E ε)]
  [BorelSpace (adelicUnitaryGroup E ε)]
  [νInf.IsMulLeftInvariant]

/-- Each basis Poincaré series `g ↦ ∑_{γ ∈ Γ_V} cutBessel a (γ * g)` is a form on `V` of type
`z ↦ ∏ v, k v (Φ.unitaryAt v ε z)` and level `S.stdPrincipalLevel`. -/
theorem exists_mem_formsOfTypeOfLevel_eq_tsum_cutBessel
    (hν : MeasurePreserving (Φ.placeEquiv ε) νInf (Measure.pi μU))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (he : IsIdempotentKernel (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) νInf)
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂(μU v) =
        (S.besselSystem v).full y i)
    (a : S.Classes × S.BesselCoord)
    (hβ_meas : Measurable (β a.1))
    (hβ_one : ∀ y, ∑' u : S.classUnipotent k₀ a.1, β a.1 (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ (u : S.classUnipotent k₀ a.1) y,
      besselFn (S.ratToInf Φ u * y) a.2 = besselFn y a.2)
    {M : NNReal}
    (hM : ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M) :
    ∃ F ∈ V.formsOfTypeOfLevel νInf (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) S.stdPrincipalLevel,
      ∀ g, F g = ∑' γ : V.rationalPoints, S.cutBessel Φ k₀ V hJ hp η β a (γ * g) := by
  let U : Subgroup V.rationalPoints := (S.classUnipotent k₀ a.1).map (S.ratEquiv V hJ).toMonoidHom
  let eU : S.classUnipotent k₀ a.1 ≃ U :=
    ((S.classUnipotent k₀ a.1).equivMapOfInjective (S.ratEquiv V hJ).toMonoidHom
      (S.ratEquiv V hJ).injective).toEquiv
  have htsum (x : adelicUnitaryGroup E ε) :
      ∑' u : U, S.cutBessel Φ k₀ V hJ hp η β a ((u : V.rationalPoints) * x) =
        ∑' u : S.classUnipotent k₀ a.1,
          S.cutBessel Φ k₀ V hJ hp η β a (S.ratEquiv V hJ u * x) :=
    (eU.tsum_eq fun u : U ↦ S.cutBessel Φ k₀ V hJ hp η β a ((u : V.rationalPoints) * x)).symm
  refine V.exists_mem_formsOfTypeOfLevel_eq_tsum_of_infiniteConv_eq he
    (S.measurable_cutBessel Φ k₀ V hJ hp η β hβ_meas) hM S.stdPrincipalLevel
    (fun u hu g ↦ S.cutBessel_mul_ofFinite Φ k₀ V hJ hp η β a hu g) U fun g ↦ ?_
  simp_rw [htsum]
  exact S.infiniteConv_tsum_cutBessel_classUnipotent Φ k₀ V hJ hp η β hν k hstd hk a hβ_one hW_inv g

/-- The **Poincaré map** sending `φ ∈ EuclideanSpace ℂ (S.Classes × S.BesselCoord)` to the form of
type `z ↦ ∏ v, k v (Φ.unitaryAt v ε z)` and level `S.stdPrincipalLevel` given by
`S.poincareSeries Φ k₀ V hJ hp η β φ`. -/
def poincareMap [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (hν : MeasurePreserving (Φ.placeEquiv ε) νInf (Measure.pi μU))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (he : IsIdempotentKernel (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) νInf)
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂(μU v) =
        (S.besselSystem v).full y i)
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ c y, ∑' u : S.classUnipotent k₀ c, β c (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ c (u : S.classUnipotent k₀ c) y (i : S.BesselCoord),
      besselFn (S.ratToInf Φ u * y) i = besselFn y i)
    (hM : ∀ a, ∃ M : NNReal,
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      V.formsOfTypeOfLevel νInf (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) S.stdPrincipalLevel where
  toFun φ := ∑ a : S.Classes × S.BesselCoord, φ a •
    let h := S.exists_mem_formsOfTypeOfLevel_eq_tsum_cutBessel Φ k₀ V hJ hp η β hν k he hstd hk a
      (hβ_meas a.1) (hβ_one a.1) (fun u y ↦ hW_inv a.1 u y a.2) (hM a).choose_spec
    ⟨h.choose, h.choose_spec.1⟩
  map_add' φ ψ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- The underlying function on `adelicUnitaryGroup E ε` of `S.poincareMap ... φ` is
`S.poincareSeries ... φ`. -/
theorem coe_poincareMap [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (hν : MeasurePreserving (Φ.placeEquiv ε) νInf (Measure.pi μU))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (he : IsIdempotentKernel (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) νInf)
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂(μU v) =
        (S.besselSystem v).full y i)
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ c y, ∑' u : S.classUnipotent k₀ c, β c (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ c (u : S.classUnipotent k₀ c) y (i : S.BesselCoord),
      besselFn (S.ratToInf Φ u * y) i = besselFn y i)
    (hM : ∀ a, ∃ M : NNReal,
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : adelicUnitaryGroup E ε) :
    (S.poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM φ).val g =
      S.poincareSeries Φ k₀ V hJ hp η β φ g := by
  let ev : V.formsOfTypeOfLevel νInf
      (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) S.stdPrincipalLevel →ₗ[ℂ] ℂ :=
    { toFun F := F.val g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h1 : (S.poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM φ).val g =
      ev (S.poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM φ) := rfl
  have h2 : S.poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM φ =
      ∑ a : S.Classes × S.BesselCoord, φ a •
        let h := S.exists_mem_formsOfTypeOfLevel_eq_tsum_cutBessel Φ k₀ V hJ hp η β hν k he hstd
          hk a (hβ_meas a.1) (hβ_one a.1) (fun u y ↦ hW_inv a.1 u y a.2) (hM a).choose_spec
        ⟨h.choose, h.choose_spec.1⟩ := rfl
  rw [h1, h2, map_sum, poincareSeries_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (φ a * ·) ((S.exists_mem_formsOfTypeOfLevel_eq_tsum_cutBessel Φ k₀ V hJ hp η β
    hν k he hstd hk a (hβ_meas a.1) (hβ_one a.1) (fun u y ↦ hW_inv a.1 u y a.2)
    (hM a).choose_spec).choose_spec.2 g)

end PoincareMap

end CutBessel

/-! ### Petersson products of translated Poincaré series -/

/-- If `h_c⁻¹ x ∈ K(M)` and `m ∈ K` reduces to `s`, then `h_{c'}⁻¹ γ_f⁻¹ x m ∈ K(M)` if and only if
`γ ∈ S.termsOver k₀ c s c'`. -/
theorem mem_principalLevel_iff_mem_termsOver {k₀ : κ} {c : S.Classes} (c' : S.Classes)
    {s : S.ResidueGL} {x : S.latticeUnitaryGroup k₀}
    (hx : (S.classRep k₀ c)⁻¹ * x ∈ S.principalLevel k₀)
    {m : S.latticeStabilizer k₀} (hm : S.reduction k₀ m = s)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.classRep k₀ c')⁻¹ * ((S.ratToFin k₀ γ)⁻¹ * (x * (m : S.latticeUnitaryGroup k₀))) ∈
        S.principalLevel k₀ ↔
      γ ∈ S.termsOver k₀ c s c' := by
  obtain ⟨u, hu_red, hu⟩ : ∃ u : S.latticeStabilizer k₀,
      S.reduction k₀ u = 1 ∧ (u : S.latticeUnitaryGroup k₀) = (S.classRep k₀ c)⁻¹ * x :=
    ⟨⟨_, S.principalLevel_le_latticeStabilizer k₀ hx⟩, (S.mem_principalLevel_iff.1 hx).choose_spec,
      rfl⟩
  have helem :
      (S.classRep k₀ c')⁻¹ * ((S.ratToFin k₀ γ)⁻¹ * (x * (m : S.latticeUnitaryGroup k₀))) =
        (S.translateByClassReps k₀ c c' γ)⁻¹ * ((u * m : S.latticeStabilizer k₀) : _) := by
    simp only [Subgroup.coe_mul, hu, translateByClassReps_def]
    group
  have hred : S.reduction k₀ (u * m) = s := by rw [map_mul, hu_red, hm, one_mul]
  rw [helem, S.mem_principalLevel_iff, S.mem_termsOver_iff]
  constructor
  · rintro ⟨hmem, h1⟩
    set n : S.latticeStabilizer k₀ := ⟨_, hmem⟩
    have hterm_val :
        ((u * m * n⁻¹ : S.latticeStabilizer k₀) : S.latticeUnitaryGroup k₀) =
          S.translateByClassReps k₀ c c' γ := by
      simp [n, mul_assoc]
    refine ⟨hterm_val ▸ (u * m * n⁻¹).property, ?_⟩
    have hsub : (⟨S.translateByClassReps k₀ c c' γ, hterm_val ▸ (u * m * n⁻¹).property⟩ :
        S.latticeStabilizer k₀) = u * m * n⁻¹ := Subtype.ext hterm_val.symm
    rw [hsub, map_mul, map_inv, h1, hred, inv_one, mul_one]
  · rintro ⟨hmem, hs⟩
    set n : S.latticeStabilizer k₀ := ⟨_, hmem⟩
    have hval :
        ((n⁻¹ * (u * m) : S.latticeStabilizer k₀) : S.latticeUnitaryGroup k₀) =
          (S.translateByClassReps k₀ c c' γ)⁻¹ * ((u * m : S.latticeStabilizer k₀) : _) := by
      simp [n]
    refine ⟨hval ▸ (n⁻¹ * (u * m)).property, ?_⟩
    have hsub : (⟨(S.translateByClassReps k₀ c c' γ)⁻¹ * ((u * m : S.latticeStabilizer k₀) : _),
        hval ▸ (n⁻¹ * (u * m)).property⟩ : S.latticeStabilizer k₀) = n⁻¹ * (u * m) :=
      Subtype.ext hval.symm
    rw [hsub, map_mul, map_inv, hs, hred, inv_mul_cancel]

open scoped Classical in
/-- Evaluation of a translated basis Poincaré series at a class point `(x, x_c)`: only the
rational terms `γ⁻¹` with `γ ∈ S.termsOver k₀ c s c'` survive. -/
theorem poincareSeries_single_mul_ofFinite_eq_tsum_termsOver (Φ : CMType E) (k₀ : κ)
    {ε : BesselIndex ϱ κ → ℤˣ} (V : FramedHermitianSpace E ε)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (η : finiteAdelicUnitaryGroup E κ)
    (β : S.Classes →
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞)
    [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (c c' : S.Classes) (i' : S.BesselCoord)
    (g₀ : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))
    {s : S.ResidueGL}
    (hg₀_mem : S.finiteEquiv k₀ V hJ η g₀ ∈ S.latticeStabilizer k₀)
    (hg₀_red : S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g₀, hg₀_mem⟩ = s)
    (x : infiniteAdelicUnitaryGroup E ε) :
    S.poincareSeries Φ k₀ V hJ hp η β (EuclideanSpace.single (c', i') 1)
        (adelicUnitaryGroup.ofInfinite E ε x *
          adelicUnitaryGroup.ofFinite E ε
            ((S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)) *
          adelicUnitaryGroup.ofFinite E ε g₀) =
      ∑' γ : S.termsOver k₀ c s c',
        (β c' ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x)).toReal •
          besselFn ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x) i' := by
  set xc := (S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)
  have hone : (S.classRep k₀ c)⁻¹ * S.classRep k₀ c ∈ S.principalLevel k₀ := by
    rw [inv_mul_cancel]; exact one_mem _
  have hterm (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
      S.cutBessel Φ k₀ V hJ hp η β (c', i')
        (S.ratEquiv V hJ γ⁻¹ *
          (adelicUnitaryGroup.ofInfinite E ε x * adelicUnitaryGroup.ofFinite E ε xc *
            adelicUnitaryGroup.ofFinite E ε g₀)) =
        if γ ∈ S.termsOver k₀ c s c' then
          (β c' ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x)).toReal •
            besselFn ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x) i'
        else 0 := by
    rw [S.cutBessel_ratEquiv_mul Φ k₀ V hJ hp η β hstd]
    simp only [map_mul, map_inv, adelicUnitaryGroup.infinitePart_ofInfinite,
      adelicUnitaryGroup.infinitePart_ofFinite, inv_one, mul_one,
      adelicUnitaryGroup.finitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite, one_mul,
      xc, MulEquiv.apply_symm_apply]
    have harg : (S.classRep k₀ c')⁻¹ * ((S.ratToFin k₀ γ)⁻¹ *
        (S.inclHFin k₀ η * ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c *
          S.finiteEquiv k₀ V hJ η g₀))) =
        (S.classRep k₀ c')⁻¹ * ((S.ratToFin k₀ γ)⁻¹ *
          (S.classRep k₀ c * S.finiteEquiv k₀ V hJ η g₀)) := by
      simp only [← mul_assoc, mul_inv_cancel_right]
    rw [harg, S.mem_principalLevel_iff_mem_termsOver c' hone hg₀_red γ]
  rw [poincareSeries_def,
    Finset.sum_eq_single (c', i')
      (fun a _ ha ↦ by simp [EuclideanSpace.single, ha]) (by simp),
    show (EuclideanSpace.single (c', i') (1 : ℂ)) (c', i') = 1 by simp [EuclideanSpace.single],
    one_mul, ← ((Equiv.inv _).trans (S.ratEquiv V hJ).toEquiv).tsum_eq]
  simp only [Equiv.trans_apply, Equiv.inv_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← tsum_subtype_eq_of_support_subset (s := S.termsOver k₀ c s c')]
  · exact tsum_congr fun γ ↦ by rw [hterm γ.val, ite_eq_left γ.property]
  · exact fun γ hγ ↦ by_contra fun h ↦ hγ ((hterm γ).trans (ite_eq_right h))

open scoped Classical in
/-- **Petersson product of translated Poincaré series.** Let `g₀` be an integral finite adelic point
whose image under `S.finiteEquiv` lies in `S.latticeStabilizer k₀` with reduction `s`. Under the
integrability bound for the amplitude series over `S.termsOver k₀ c s c'`, the Petersson product
`⟨g₀ · 𝒫 e_{c', i'}, 𝒫 e_{c, i}⟩` equals `μf(S.stdPrincipalLevel)` times the `(i, i')` amplitude
sum over `S.termsOver k₀ c s c'`. -/
theorem petersson_poincare (Φ : CMType E) (k₀ : κ) {ε : BesselIndex ϱ κ → ℤˣ}
    (V : FramedHermitianSpace E ε)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (η : finiteAdelicUnitaryGroup E κ)
    (β : S.Classes →
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞)
    [Fintype S.Classes] [DecidableEq (InfinitePlace E)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
    [BorelSpace (infiniteAdelicUnitaryGroup E ε)]
    [MeasurableSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    [BorelSpace (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))]
    [MeasurableSpace (adelicUnitaryGroup E ε)]
    [BorelSpace (adelicUnitaryGroup E ε)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
    {νInf : Measure (infiniteAdelicUnitaryGroup E ε)} [SFinite νInf] [νInf.IsMulLeftInvariant]
    {μf : Measure (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))} [SFinite μf]
    [μf.IsMulLeftInvariant]
    {μG : Measure (adelicUnitaryGroup E ε)} [SFinite μG]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E ε) μG]
    [Countable V.rationalPoints]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E ε)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μG)]
    (hμG : MeasurePreserving (adelicUnitaryGroup.prodEquiv E ε) μG (νInf.prod μf))
    {μU : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))}
    [∀ v, SigmaFinite (μU v)]
    (hν : MeasurePreserving (Φ.placeEquiv ε) νInf (Measure.pi μU))
    {μG₁ : InfinitePlace E →
      Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [∀ v, SigmaFinite (μG₁ v)] [∀ v, (μG₁ v).IsMulLeftInvariant]
    (hframe : ∀ v, MeasurePreserving (unitaryGroupOf.frameEquiv hp).symm (μU v) (μG₁ v))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (he : IsIdempotentKernel (fun z ↦ ∏ v, k v (Φ.unitaryAt v ε z)) νInf)
    (hstd : ∀ x, x ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η x ∈ S.principalLevel k₀)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂(μU v) =
        (S.besselSystem v).full y i)
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ c y, ∑' u : S.classUnipotent k₀ c, β c (S.ratToInf Φ u * y) = 1)
    (hW_inv : ∀ c (u : S.classUnipotent k₀ c) y (i : S.BesselCoord),
      besselFn (S.ratToInf Φ u * y) i = besselFn y i)
    (hM : ∀ a, ∃ M : NNReal,
      ∀ g, ∑' γ : V.rationalPoints, ‖S.cutBessel Φ k₀ V hJ hp η β a (γ * g)‖ₑ ≤ M)
    (c c' : S.Classes) (i i' : S.BesselCoord)
    (g₀ : integralAdelicUnitaryGroup E (BesselIndex ϱ κ))
    {s : S.ResidueGL}
    (hg₀_mem : S.finiteEquiv k₀ V hJ η g₀.val ∈ S.latticeStabilizer k₀)
    (hg₀_red : S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g₀.val, hg₀_mem⟩ = s)
    (hfin : ∑' γ : S.termsOver k₀ c s c',
      ∫⁻ y, ‖(β c y * β c' ((S.ratToInf Φ γ)⁻¹ * y)).toReal •
        S.besselKernel Φ γ y (i, i')‖ₑ ∂(Measure.pi μG₁) ≠ ⊤) :
    let P := S.poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM
    V.peterssonForm (V.rationalPoints.cutoffMeasure μG)
        (V.boundedAutomorphicRepresentation g₀.val (P (EuclideanSpace.single (c', i') 1)).val)
        (P (EuclideanSpace.single (c, i) 1)).val =
      μf.real S.stdPrincipalLevel *
        ∑' γ : S.termsOver k₀ c s c',
          ∫ y, (β c y * β c' ((S.ratToInf Φ γ)⁻¹ * y)).toReal •
            S.besselKernel Φ γ y (i, i') ∂(Measure.pi μG₁) := by
  intro P
  set z : V.BoundedAutomorphicFunction :=
    V.boundedAutomorphicRepresentation g₀.val (P (EuclideanSpace.single (c', i') 1)).val
  set zstar : V.BoundedAutomorphicFunction :=
    ⟨star z.val, FramedHermitianSpace.star_mem_boundedAutomorphicFunctions z⟩
  have hz_level : ∀ u ∈ S.stdPrincipalLevel, ∀ g,
      zstar (g * adelicUnitaryGroup.ofFinite E ε u) = zstar g := fun u hu g ↦ congrArg star (by
    simpa only [z, FramedHermitianSpace.boundedAutomorphicRepresentation_apply] using
      S.rightInvariant_mul_ofFinite_of_mem_integralAdelicUnitaryGroup
        ((V.mem_formsOfTypeOfLevel_iff S.stdPrincipalLevel _).1
          (P (EuclideanSpace.single (c', i') 1)).property).2 g₀ u hu g)
  set xc := (S.finiteEquiv k₀ V hJ η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)
  have hval (x : infiniteAdelicUnitaryGroup E ε) :
      z (adelicUnitaryGroup.ofInfinite E ε x * adelicUnitaryGroup.ofFinite E ε xc) =
        ∑' γ : S.termsOver k₀ c s c',
          (β c' ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x)).toReal •
            besselFn ((S.ratToInf Φ γ)⁻¹ * S.realHomeomorph V Φ hJ hp x) i' := by
    rw [show z _ = (P (EuclideanSpace.single (c', i') 1)).val _ from
        FramedHermitianSpace.boundedAutomorphicRepresentation_apply ..,
      S.coe_poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM]
    exact S.poincareSeries_single_mul_ofFinite_eq_tsum_termsOver Φ k₀ V hJ hp η β hstd c c' i'
      g₀.val hg₀_mem hg₀_red x
  have hmeas_term (γ : S.termsOver k₀ c s c') :
      Measurable fun y ↦ (β c y * β c' ((S.ratToInf Φ γ)⁻¹ * y)).toReal •
        S.besselKernel Φ γ y (i, i') :=
    ((hβ_meas c).mul ((hβ_meas c').comp (continuous_const_mul _).measurable)).ennreal_toReal.smul
      ((PiLp.continuous_apply 2 _ (i, i')).comp (S.continuous_besselKernel Φ γ)).measurable
  have : Countable (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
    (S.ratEquiv V hJ).injective.countable
  rw [FramedHermitianSpace.peterssonForm_apply, adelicUnitaryGroup.petersson_def,
    show (fun g ↦ conj (z g) * (P (EuclideanSpace.single (c, i) 1)).val g) =
        fun g ↦ zstar g * S.poincareSeries Φ k₀ V hJ hp η β (EuclideanSpace.single (c, i) 1) g from
      funext fun g ↦ by
        dsimp only [P]
        rw [S.coe_poincareMap Φ k₀ V hJ hp η β hν k he hstd hk hβ_meas hβ_one hW_inv hM]; rfl,
    S.integral_mul_poincareSeries_eq_sum_classes Φ k₀ V hJ hp η β hμG hβ_meas
      (fun a ↦ ⟨(hM a).choose, ENNReal.coe_ne_top, (hM a).choose_spec⟩) zstar hz_level,
    Finset.sum_eq_single c (fun d _ hd ↦ by simp [EuclideanSpace.single, Prod.ext_iff, hd])
      (by simp),
    ← integral_tsum (fun γ ↦ (hmeas_term γ).aestronglyMeasurable) hfin,
    ← (S.measurePreserving_realHomeomorph V Φ hJ hp hν hframe).integral_comp
      (S.realHomeomorph V Φ hJ hp).measurableEmbedding]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [EuclideanSpace.single, Prod.ext_iff, hj])
    (by simp), show (EuclideanSpace.single (c, i) (1 : ℂ)) (c, i) = 1 by
      simp [EuclideanSpace.single]]
  simp only [one_mul, zstar, xc, BoundedContinuousFunction.coe_star, Pi.star_apply, RCLike.star_def,
    hval, Complex.conj_tsum, ← tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  simp only [S.besselKernel_apply, ENNReal.toReal_mul, Complex.real_smul, Complex.ofReal_mul,
    map_mul, Complex.conj_ofReal, RCLike.star_def]
  ring

end TauCeti.SecondMoment.Filling
