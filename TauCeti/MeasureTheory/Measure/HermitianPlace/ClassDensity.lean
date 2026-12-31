/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ClassGaussSum
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.MeasureTheory.Measure.HermitianPlace.Fourier.Inversion
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# Masses of residue classes on the quadrics of a hermitian form

Let `A` be a finite place with integers `O` (`TauCeti.HermitianPlace.IsFinitePlace`), and let the
measures `l_t` on `A^ι`, indexed by the skew elements `t`, disintegrate the Haar measure along the
form `x ↦ x*Jx`, for a hermitian `J` (`TauCeti.HermitianPlace.IsDisintegration`). Let the character
`ψ` of the place be trivial on the traces `x + star x`. This file computes and bounds the mass
`l_t(x₀ + gO^ι)` of a class on the quadric `x*Jx = δ⁻¹t`.

The indicator of a class is continuous with compact support. So Fourier inversion
(`TauCeti.HermitianPlace.IsDisintegration.integral_integral_mul_ψ`) gives the mass as the integral
over the skew frequencies `b` of the class Gauss sums `G_J(g, x₀; δ⁻¹t, b)`
(`Subring.classGaussSum`), if these are integrable. In any case the integral of their absolute
values bounds the mass. If `J` has an integral inverse and `2m + 1 ≤ #ι`, this integral is at most
`ζ_O(m) Δ(g)⁻¹ Δ(g)^#ι`
(`TauCeti.HermitianPlace.IsFinitePlace.lintegral_enorm_classGaussSum_le_submoduleZeta`), with
`ζ_O(m)` the ideal zeta sum of `O` and `Δ` the modulus. The bound depends neither on `x₀` nor on the
quadric.

Let `J` and `t` also be integral. For the class `O^ι` the Gauss sum is then `1` at each integral
frequency, and the integral frequencies have measure `1`. They contribute `1` to the mass and `1`
to the integral of the absolute values, so the mass differs from `1` by at most `ζ_O(m) - 1`.

## Main results

* `TauCeti.HermitianPlace.IsFinitePlace.classGaussSum_one_zero_eq_one`: the Gauss sum of `O^ι` is
  `1` at integral frequencies, for an integral matrix and an integral norm.
* `TauCeti.HermitianPlace.IsFinitePlace.lintegral_enorm_classGaussSum_le_submoduleZeta`: the bound
  of the integral of the absolute values of the Gauss sums over the frequencies by the ideal zeta
  sum.
* `TauCeti.HermitianPlace.IsDisintegration.integral_classGaussSum`: the mass of a class as an
  integral of Gauss sums.
* `TauCeti.HermitianPlace.IsDisintegration.measure_residueClass_le_lintegral_enorm`: the mass is at
  most the integral of the absolute values of the Gauss sums.
* `TauCeti.HermitianPlace.IsDisintegration.measure_residueClass_le_submoduleZeta`: the bound of the
  mass by the ideal zeta sum.
* `TauCeti.HermitianPlace.IsDisintegration.one_add_enorm_measureReal_residueClass_sub_one_le`: the
  mass of `O^ι` on an integral quadric is close to `1`.

## Attribution

Adapted from [grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC), directory
`grh/src/Lib/SiegelWeil/OneVector/`: `New.Floors.IntegralPlace.integral_classGaussSum` and
`New.Floors.IntegralPlace.measure_residueClass_le_lintegral` in `ClassGaussSums.lean`, and
`New.Floors.IntegralPlace.lintegral_enorm_classGaussSum_le_idealZeta`,
`New.Floors.IntegralPlace.measure_residueClass_le_idealZeta`,
`New.Floors.IntegralPlace.classGaussSum_one_zero_eq_one` and
`New.Floors.IntegralPlace.one_add_enorm_measure_intVectors_sub_one_le` in
`SemilocalDensityBounds.lean`.
-/

public section

noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] {P : HermitianPlace A} {O : Subring A}
  {ι : Type*} [Fintype ι] {J : Matrix ι ι A}

/-- At an integral frequency `b`, the Gauss sum of `O^ι` for an integral matrix and an integral norm
`α` is `1`: the phase is trivial, and `O^ι` has volume one. -/
theorem IsFinitePlace.classGaussSum_one_zero_eq_one (h : P.IsFinitePlace O)
    (hJO : ∀ i j, J i j ∈ O) {α b : A} (hα : α ∈ O) (hb : b ∈ O) :
    O.classGaussSum volume P.ψ P.τ J 1 0 α b = 1 := by
  have := P.isAddHaarMeasure_volume
  have hmeas : MeasurableSet (O.residueClass 1 (0 : ι → A)) :=
    (O.isOpen_residueClass h.isOpen 1 0).measurableSet
  have hphase : EqOn (fun x : ι → A ↦ (P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ)) (fun _ ↦ 1)
      (O.residueClass 1 0) := fun x hx ↦ by
    have hxO (i : ι) : x i ∈ O := by
      simpa using (O.mem_residueClass 1 0 x).1 hx i
    have hform : star x ⬝ᵥ J *ᵥ x ∈ O := O.sum_mem fun i _ ↦
      O.mul_mem (h.star_mem _ (hxO i)) (O.sum_mem fun j _ ↦ O.mul_mem (hJO i j) (hxO j))
    have hone := (h.forall_ψ_mul_eq_one_iff _).2 (O.sub_mem hform hα) _ (O.mul_mem h.τ_mem hb)
    simp only [hone, Circle.coe_one]
  rw [Subring.classGaussSum_def, setIntegral_congr_fun hmeas hphase, setIntegral_const,
    Measure.real, O.measure_residueClass_of_measure_eq_one volume h.volume_eq_one]
  simp

/-- **The ideal zeta bound for the Gauss sums at a finite place.** Let `J` be hermitian with an
integral inverse, and let `ψ` be trivial on the traces `x + star x`. If `2m + 1 ≤ #ι`, then the
integral of `|G_J(g, x₀; α, b)|` over the skew frequencies `b` is at most `ζ_O(m) Δ(g)⁻¹ Δ(g)^#ι`,
for all `x₀` and `α`. The other hypotheses of
`Subring.lintegral_enorm_classGaussSum_le_submoduleZeta` hold at every finite place. -/
theorem IsFinitePlace.lintegral_enorm_classGaussSum_le_submoduleZeta [DecidableEq ι]
    (h : P.IsFinitePlace O) (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian)
    {K : Matrix ι ι A} (hKO : ∀ i j, K i j ∈ O) (hJK : J * K = 1) {m : ℕ}
    (hm : 2 * m + 1 ≤ Fintype.card ι) (g : Aˣ) (x₀ : ι → A) (α : A) :
    ∫⁻ b : skewAdjoint A, ‖O.classGaussSum volume P.ψ P.τ J g x₀ α b‖ₑ ∂P.ν ≤
      Module.submoduleZeta O O m *
        ((distribHaarChar A g : ℝ≥0∞)⁻¹ * (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι) := by
  have := P.isAddHaarMeasure_volume
  exact O.lintegral_enorm_classGaussSum_le_submoduleZeta P.ψ P.τ J g x₀ α volume h.isValuationPair
    h.isCompact h.volume_eq_one h.star_mem P.continuous_ψ hψ
    (fun a ha ↦ (h.forall_ψ_mul_eq_one_iff a).1 fun r hr ↦ mul_comm a r ▸ ha r hr) P.τ_add_star hJ
    hKO hJK (O.mul_mem h.τ_mem h.δ_inv_mem) ⟨by fun_prop, P.map_prod_ν⟩ hm

namespace IsDisintegration

variable {l : skewAdjoint A → Measure (ι → A)}

/-- **The mass of a class as an integral of Gauss sums.** At a finite place, let `(l_t)`
disintegrate the Haar measure along `x ↦ x*Jx` for a hermitian `J`, and let `ψ` be trivial on the
traces `x + star x`. If the Gauss sums `G_J(g, x₀; δ⁻¹t, b)` are integrable over the skew
frequencies `b`, their integral is the mass `l_t(x₀ + gO^ι)`. -/
theorem integral_classGaussSum (hl : P.IsDisintegration J volume l) (h : P.IsFinitePlace O)
    (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian) (g : Aˣ) (x₀ : ι → A)
    (t : skewAdjoint A)
    (hint : Integrable (fun b : skewAdjoint A ↦
      O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b) P.ν) :
    ∫ b : skewAdjoint A, O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b ∂P.ν =
      ((l t).real (O.residueClass g x₀) : ℂ) := by
  have := P.isAddHaarMeasure_volume
  set C := O.residueClass g x₀
  have hCc : IsCompact C := O.isCompact_residueClass h.isCompact g x₀
  have hCo : IsClopen C := ⟨hCc.isClosed, O.isOpen_residueClass h.isOpen g x₀⟩
  let f : C_c(ι → A, ℝ≥0) :=
    ⟨⟨C.indicator 1, hCo.continuous_indicator continuous_one⟩,
      HasCompactSupport.intro hCc fun _ hx ↦ indicator_of_notMem hx _⟩
  -- The value of the bundled function `f` is that of the indicator, by definition.
  have hf (x : ι → A) : f x = C.indicator 1 x := rfl
  have hG (b : A) : O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b =
      ∫ x, ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) := by
    rw [Subring.classGaussSum_def, ← integral_indicator hCo.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ C <;> simp [hf, C, hx]
  have hmass : ∫⁻ x, f x ∂l t = l t C := by
    rw [← lintegral_indicator_one hCo.isOpen.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ C <;> simp [hf, hx]
  simp only [hG] at hint ⊢
  rw [hl.integral_integral_mul_ψ h hψ hJ f t hint, hmass, Measure.real]

/-- **The mass of a class is at most the integral of the absolute values of its Gauss sums.** In the
situation of `integral_classGaussSum`, no integrability is needed: if the Gauss sums are not
integrable, the right side is infinite. -/
theorem measure_residueClass_le_lintegral_enorm (hl : P.IsDisintegration J volume l)
    (h : P.IsFinitePlace O) (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian) (g : Aˣ)
    (x₀ : ι → A) (t : skewAdjoint A) :
    l t (O.residueClass g x₀) ≤
      ∫⁻ b : skewAdjoint A, ‖O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b‖ₑ ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  have hcont : Continuous fun b : skewAdjoint A ↦
      O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b :=
    (O.continuous_classGaussSum volume P.ψ P.τ J g x₀ h.isCompact P.continuous_ψ).comp
      (continuous_const.prodMk continuous_subtypeVal)
  by_cases hint : Integrable (fun b : skewAdjoint A ↦
      O.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b) P.ν
  · have := isFiniteMeasureOnCompacts_of_lintegral_lt_top fun f ↦ hl.lintegral_lt_top f t
    have hfin : l t (O.residueClass g x₀) ≠ ∞ :=
      (O.isCompact_residueClass h.isCompact g x₀).measure_lt_top.ne
    refine le_of_eq_of_le ?_ (eNorm_integral_le_lintegral_eNorm _)
    rw [hl.integral_classGaussSum h hψ hJ g x₀ t hint, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg, ofReal_measureReal hfin]
  · refine le_top.trans_eq (Eq.symm ?_)
    by_contra hne
    exact hint ⟨hcont.aestronglyMeasurable, lt_top_iff_ne_top.2 hne⟩

variable [DecidableEq ι] {K : Matrix ι ι A} {m : ℕ}

/-- **The mass of a class is bounded by the ideal zeta sum.** At a finite place, let `(l_t)`
disintegrate the Haar measure along `x ↦ x*Jx` for a hermitian `J` with an integral inverse, and let
`ψ` be trivial on the traces `x + star x`. If `2m + 1 ≤ #ι`, then
`l_t(x₀ + gO^ι) ≤ ζ_O(m) Δ(g)⁻¹ Δ(g)^#ι` for every skew `t`. Here `Δ(g)^#ι` is the volume of the
class. -/
theorem measure_residueClass_le_submoduleZeta (hl : P.IsDisintegration J volume l)
    (h : P.IsFinitePlace O) (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian)
    (hKO : ∀ i j, K i j ∈ O) (hJK : J * K = 1) (hm : 2 * m + 1 ≤ Fintype.card ι) (g : Aˣ)
    (x₀ : ι → A) (t : skewAdjoint A) :
    l t (O.residueClass g x₀) ≤ Module.submoduleZeta O O m *
      ((distribHaarChar A g : ℝ≥0∞)⁻¹ * (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι) :=
  (hl.measure_residueClass_le_lintegral_enorm h hψ hJ g x₀ t).trans
    (h.lintegral_enorm_classGaussSum_le_submoduleZeta hψ hJ hKO hJK hm g x₀ _)

/-- **The mass of `O^ι` on an integral quadric is close to `1`.** In the situation of
`measure_residueClass_le_submoduleZeta`, let `J` also have integral entries. For an integral skew
`t`, the mass `l_t(O^ι)` differs from `1` by at most `ζ_O(m) - 1`. -/
theorem one_add_enorm_measureReal_residueClass_sub_one_le (hl : P.IsDisintegration J volume l)
    (h : P.IsFinitePlace O) (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian)
    (hJO : ∀ i j, J i j ∈ O) (hKO : ∀ i j, K i j ∈ O) (hJK : J * K = 1)
    (hm : 2 * m + 1 ≤ Fintype.card ι) {t : skewAdjoint A} (ht : (t : A) ∈ O) :
    1 + ‖(l t).real (O.residueClass 1 0) - 1‖ₑ ≤ Module.submoduleZeta O O m := by
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  let G (b : skewAdjoint A) : ℂ := O.classGaussSum volume P.ψ P.τ J 1 0 (↑P.δ⁻¹ * t) b
  have hG : Continuous G :=
    (O.continuous_classGaussSum volume P.ψ P.τ J 1 0 h.isCompact P.continuous_ψ).comp
      (continuous_const.prodMk continuous_subtypeVal)
  have hζ : ∫⁻ b, ‖G b‖ₑ ∂P.ν ≤ Module.submoduleZeta O O m := by
    simpa using
      h.lintegral_enorm_classGaussSum_le_submoduleZeta hψ hJ hKO hJK hm 1 0 (↑P.δ⁻¹ * (t : A))
  obtain hζ_top | hζ_top := eq_or_ne (Module.submoduleZeta O O m) ∞
  · exact hζ_top ▸ le_top
  have hint : Integrable G P.ν := ⟨hG.aestronglyMeasurable, hζ.trans_lt hζ_top.lt_top⟩
  -- Split the frequencies into the integral ones, where `G = 1`, and the others.
  let S : Set (skewAdjoint A) := {b | (b : A) ∈ O}
  have hS : MeasurableSet S := measurable_subtypeVal h.isOpen.measurableSet
  have hνS : P.ν S = 1 := h.ν_setOf_mem
  have hGS (b : skewAdjoint A) (hb : b ∈ S) : G b = 1 :=
    h.classGaussSum_one_zero_eq_one hJO (O.mul_mem h.δ_inv_mem ht) hb
  have hmass : (((l t).real (O.residueClass 1 0) - 1 : ℝ) : ℂ) = ∫ b in Sᶜ, G b ∂P.ν := by
    have hone : ∫ b in S, G b ∂P.ν = 1 := by
      rw [setIntegral_congr_fun hS hGS, setIntegral_const, Measure.real, hνS]
      simp
    rw [Complex.ofReal_sub, ← hl.integral_classGaussSum h hψ hJ 1 0 t hint,
      ← integral_add_compl hS hint, hone, Complex.ofReal_one, add_sub_cancel_left]
  calc 1 + ‖(l t).real (O.residueClass 1 0) - 1‖ₑ = 1 + ‖∫ b in Sᶜ, G b ∂P.ν‖ₑ := by
        rw [← hmass, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    _ ≤ (∫⁻ b in S, ‖G b‖ₑ ∂P.ν) + ∫⁻ b in Sᶜ, ‖G b‖ₑ ∂P.ν := by
        refine add_le_add (le_of_eq ?_) (eNorm_integral_le_lintegral_eNorm _)
        rw [setLIntegral_congr_fun hS fun b hb ↦ by rw [hGS b hb]]
        simp [hνS]
    _ = ∫⁻ b, ‖G b‖ₑ ∂P.ν := lintegral_add_compl _ hS
    _ ≤ _ := hζ

end IsDisintegration

end TauCeti.HermitianPlace
