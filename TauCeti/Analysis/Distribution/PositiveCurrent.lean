/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.FormCurrent
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ComplexLineCone
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive currents of bidimension `(1,1)` and their weak limits

Let `Ω` be an open subset of a real normed space `E` and `J` a field of almost complex structures
on `E`, `J x` acting on the tangent space at `x`. A current `T` on test two-forms on `Ω` is
**positive** for `J` (`Distribution.IsPositiveCurrent J T`) when `T ζ ≥ 0` for every test two-form
`ζ` that is nonnegative on the complex lines of `J`, `ζ x (v, J x v) ≥ 0` for all `x ∈ Ω` and all
`v`. The current of integration over a `J`-holomorphic curve is positive, and so is the current
`ζ ↦ ∫ Θ ∧ ζ` of a field `Θ` of positive `(1,1)`-forms. This file develops the properties of
positive currents that the passage from approximately positive smooth currents to their weak
limits uses.

**Weak limits.** Positivity is a closed condition for pointwise convergence on test forms
(`Distribution.isClosed_setOf_isPositiveCurrent`), so weak cluster points of positive currents are
positive (`Distribution.IsPositiveCurrent.of_mapClusterPt`).

**Mass control.** A positive current is controlled by its pairing with a taming form. If a test
two-form `θ` is nonnegative on complex lines over `Ω`, and on a set `U` satisfies
`θ x (v, J x v) ≥ c₀ ‖v‖²` with `‖J x v‖ ≤ K ‖v‖`, then for every test two-form `φ` supported in
`U` with `‖φ x‖ ≤ 1` the forms `(K / c₀) θ ± φ` are nonnegative on complex lines, so
`|T φ| ≤ (K / c₀) T θ`; that is, the local mass of `T` on `U` is at most `(K / c₀) T θ`
(`Distribution.IsPositiveCurrent.localMass_le`). For a smooth form that tames `J` uniformly on
compact subsets of `Ω`, multiplying it by cutoffs gives such test forms, and a positive current has
locally finite mass (`Distribution.IsPositiveCurrent.hasLocallyFiniteMass`): positive currents are
of order zero.

**Approximately positive currents.** On an oriented four-dimensional inner product space, the
current `[Θ] ζ = ∫ Θ ∧ ζ` of a two-form `Θ` (`Orientation.formCurrent`) pairs with `ζ` through the
two-vectors representing them: in a positively oriented orthonormal basis,
`(Θ ∧ ζ)(b) = ⟪ξ_ζ, ⋆ξ_Θ⟫` (`Orientation.wedge_apply_orthonormalBasis_eq_inner`). The two-vector
`⋆ξ_Θ x` is the pointwise density of the current, and `[Θ]` is positive when it lies in the cone of
complex lines of `J x` (`TauCeti.AlmostComplexStructure.complexLineCone`). For a test form `ζ`
nonnegative on complex lines, `⟪ξ_ζ, η⟫ ≥ -‖ξ_ζ‖ dist(η, cone)`
(`TauCeti.AlmostComplexStructure.neg_mul_infDist_complexLineCone_le_inner`), so `[Θ] ζ` is bounded
below by `-sup ‖ξ_ζ‖` times the **cone defect** `∫ dist(⋆ξ_Θ, cone(J))` over the support of `ζ`
(`Distribution.ofReal_neg_formCurrent_apply_le`). Hence a weak cluster point of currents `[Θᵢ]`
whose cone defect on each compact subset of `Ω` tends to zero is positive
(`Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent`). No orthogonality of `J` is needed,
which matters for limits whose structure, such as the normal linearization of an almost complex
structure along a curve, is not orthogonal for the metric in use. When every `J x` has a
positively oriented unitary frame, the cone of complex lines is the cone of positive
`(1,1)`-forms and the Hodge star preserves it, so the cone defect may be measured on `ξ_Θ` itself
(`Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent_of_positiveCone`). In particular the
current of a field of positive `(1,1)`-forms is positive
(`Distribution.isPositiveCurrent_formCurrent_of_mem_positiveCone`).

The cone-defect hypothesis has the form of Taubes's estimate for the cutoff currents of
large-parameter Seiberg–Witten solutions, whose integrated distance to the positive cone is
`O(r^(-1/2))` (`TauCeti.SeibergWitten.integral_infDist_positiveCone_le`).

## Main definitions

* `Distribution.IsPositiveCurrent J T`: `T` is nonnegative on the test two-forms that are
  nonnegative on the complex lines of `J`.

## Main results

* `Distribution.isClosed_setOf_isPositiveCurrent`, `Distribution.IsPositiveCurrent.of_mapClusterPt`:
  positivity passes to weak limits.
* `Distribution.IsPositiveCurrent.localMass_le`,
  `Distribution.IsPositiveCurrent.hasLocallyFiniteMass`: mass control by a taming form.
* `Distribution.ofReal_neg_formCurrent_apply_le`: the current of a form is bounded below on
  test forms nonnegative on complex lines by its cone defect.
* `Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent`: weak limits of currents of forms
  with vanishing cone defect are positive.
* `Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent_of_positiveCone`,
  `Distribution.isPositiveCurrent_formCurrent_of_mem_positiveCone`: the same for orthogonal `J`,
  with the cone of positive `(1,1)`-forms.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter III, §1 (positive forms
  and positive currents, and their order zero).
* H. Federer, *Geometric Measure Theory*, §4.1.7.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set Metric Module exteriorPower TauCeti
open scoped Distributions Topology ENNReal NNReal RealInnerProductSpace

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens E} {n : ℕ∞}

section Positive

variable [NormedSpace ℝ E] {J : E → AlmostComplexStructure E}

variable (J) in
/-- A current `T` on test two-forms on `Ω` is **positive** for a field `J` of almost complex
structures when `T ζ ≥ 0` for every test two-form `ζ` that is nonnegative on the complex lines of
`J`: `ζ x (v, J x v) ≥ 0` for every `x ∈ Ω` and every `v`. These are the positive currents of
bidimension `(1,1)`; the current of integration over a `J`-holomorphic curve is one. -/
def IsPositiveCurrent (T : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ ζ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ), (∀ x ∈ Ω, ∀ v, 0 ≤ ζ x ![v, J x v]) → 0 ≤ T ζ

variable {T S : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ}

/-- A current is positive if and only if it is nonnegative on every test two-form that is
nonnegative on complex lines. -/
theorem isPositiveCurrent_iff : IsPositiveCurrent J T ↔
    ∀ ζ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ), (∀ x ∈ Ω, ∀ v, 0 ≤ ζ x ![v, J x v]) → 0 ≤ T ζ :=
  Iff.rfl

/-- A positive current is nonnegative on every test two-form that is nonnegative on complex
lines. -/
theorem IsPositiveCurrent.apply_nonneg (hT : IsPositiveCurrent J T)
    {ζ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ)} (hζ : ∀ x ∈ Ω, ∀ v, 0 ≤ ζ x ![v, J x v]) : 0 ≤ T ζ :=
  isPositiveCurrent_iff.1 hT ζ hζ

/-- The zero current is positive. -/
theorem isPositiveCurrent_zero :
    IsPositiveCurrent J (0 : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) :=
  isPositiveCurrent_iff.2 fun _ _ ↦ le_rfl

/-- A sum of positive currents is positive. -/
theorem IsPositiveCurrent.add (hT : IsPositiveCurrent J T) (hS : IsPositiveCurrent J S) :
    IsPositiveCurrent J (T + S) :=
  isPositiveCurrent_iff.2 fun _ hζ ↦ add_nonneg (hT.apply_nonneg hζ) (hS.apply_nonneg hζ)

/-- A nonnegative multiple of a positive current is positive. -/
theorem IsPositiveCurrent.smul (hT : IsPositiveCurrent J T) {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveCurrent J (c • T) :=
  isPositiveCurrent_iff.2 fun _ hζ ↦ mul_nonneg hc (hT.apply_nonneg hζ)

variable (J) in
/-- **Positivity is a closed condition** for pointwise convergence on test forms, the weak
topology of currents. -/
theorem isClosed_setOf_isPositiveCurrent :
    IsClosed {T : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ | IsPositiveCurrent J T} := by
  simp only [isPositiveCurrent_iff, ofPred_forall]
  exact isClosed_iInter fun ζ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_apply ζ)

/-- **Weak limits of positive currents are positive**: a cluster point, for pointwise convergence
on test forms, of a family of currents that are eventually positive is positive. -/
theorem IsPositiveCurrent.of_mapClusterPt {ι : Type*} {l : Filter ι}
    {u : ι → 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ} (hT : MapClusterPt T l u)
    (hu : ∀ᶠ i in l, IsPositiveCurrent J (u i)) : IsPositiveCurrent J T :=
  (isClosed_setOf_isPositiveCurrent J).mem_of_mapClusterPt hT hu

end Positive

/-! ### Mass control by a taming form -/

section Mass

variable [NormedSpace ℝ E] {J : E → AlmostComplexStructure E}
  {T : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- **The mass of a positive current is controlled by its pairing with a taming form.** Let `θ` be
a test two-form that is nonnegative on the complex lines of `J` over `Ω` and tames `J` on a set
`U`: `θ x (v, J x v) ≥ c₀ ‖v‖²` with `c₀ > 0`, and `‖J x v‖ ≤ K ‖v‖` with `K ≥ 0`, for `x ∈ U`.
Then the local mass of a positive current `T` on `U` is at most `(K / c₀) T θ`. -/
theorem IsPositiveCurrent.localMass_le (hT : IsPositiveCurrent J T) {U : Set E}
    {θ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ)} {c₀ K : ℝ} (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hθ : ∀ x ∈ Ω, ∀ v, 0 ≤ θ x ![v, J x v])
    (hθU : ∀ x ∈ U, ∀ v, c₀ * ‖v‖ ^ 2 ≤ θ x ![v, J x v])
    (hJ : ∀ x ∈ U, ∀ v, ‖J x v‖ ≤ K * ‖v‖) :
    localMass T U ≤ ENNReal.ofReal (K / c₀ * T θ) := by
  refine localMass_le_iff.2 fun φ hφU hφ ↦ ?_
  have hKc : 0 ≤ K / c₀ := div_nonneg hK hc₀.le
  -- On complex lines, `|φ x (v, J x v)| ≤ (K / c₀) θ x (v, J x v)` at every point of `Ω`.
  have hline (x) (hx : x ∈ Ω) (v : E) : |φ x ![v, J x v]| ≤ K / c₀ * θ x ![v, J x v] := by
    by_cases hxφ : x ∈ tsupport φ
    · have hxU := hφU hxφ
      calc |φ x ![v, J x v]| ≤ ‖φ x‖ * (‖v‖ * ‖J x v‖) := by
            simpa [Real.norm_eq_abs, Fin.prod_univ_two] using (φ x).le_opNorm ![v, J x v]
        _ ≤ 1 * (‖v‖ * (K * ‖v‖)) := by
            gcongr
            exacts [hφ x, hJ x hxU v]
        _ = K / c₀ * (c₀ * ‖v‖ ^ 2) := by field_simp
        _ ≤ K / c₀ * θ x ![v, J x v] := mul_le_mul_of_nonneg_left (hθU x hxU v) hKc
    · rw [image_eq_zero_of_notMem_tsupport hxφ]
      simpa using mul_nonneg hKc (hθ x hx v)
  have h₁ := hT.apply_nonneg (ζ := (K / c₀) • θ - φ) fun x hx v ↦ by
    simpa using sub_nonneg.2 (le_of_abs_le (hline x hx v))
  have h₂ := hT.apply_nonneg (ζ := (K / c₀) • θ + φ) fun x hx v ↦ by
    have h := (abs_le.1 (hline x hx v)).1
    simp only [add_apply, smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linarith
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **Positive currents have locally finite mass.** Let `θ` be a `C^n` two-form that is nonnegative
on the complex lines of `J` over `Ω` and tames `J` uniformly on each compact subset `K` of `Ω`:
`θ x (v, J x v) ≥ c₀ ‖v‖²` with `c₀ > 0`, and `‖J x v‖ ≤ C ‖v‖`, for `x ∈ K`. Then every positive
current has locally finite mass: positive currents are of order zero. -/
theorem IsPositiveCurrent.hasLocallyFiniteMass [FiniteDimensional ℝ E]
    (hT : IsPositiveCurrent J T) {θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hθ : ContDiff ℝ n θ)
    (hθ₀ : ∀ x ∈ Ω, ∀ v, 0 ≤ θ x ![v, J x v])
    (htame : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ c₀ > 0, ∃ C, ∀ x ∈ K, ∀ v,
      c₀ * ‖v‖ ^ 2 ≤ θ x ![v, J x v] ∧ ‖J x v‖ ≤ C * ‖v‖) :
    HasLocallyFiniteMass T := by
  refine (hasLocallyFiniteMass_iff_localMass_ne_top T).2 fun K hK hKΩ ↦ ?_
  obtain ⟨c₀, hc₀, C, hC⟩ := htame K hKΩ hK
  -- Cut `θ` off by a test function `χ` with values in `[0, 1]`, equal to one near `K`.
  obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := n) hK hKΩ
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (θ x))
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ _).contDiff.comp hθ) inter_subset_right χ
  have hψx (x : E) : ψ x = χ x • θ x := by
    simp [hψ, ContinuousLinearMap.toSpanSingleton_apply]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hT.localMass_le (θ := ψ) hc₀
    (le_max_right C 0) (fun x hx v ↦ ?_) (fun x hx v ↦ ?_) (fun x hx v ↦ ?_))
  · rw [hψx]
    exact mul_nonneg (hχ01 x).1 (hθ₀ x hx v)
  · rw [hψx, hχ1.self_of_nhdsSet x hx, one_smul]
    exact (hC x hx v).1
  · exact (hC x hx v).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v))

end Mass

/-! ### Weak limits of approximately positive currents in dimension four -/

section FormCurrent

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 4)]
  [MeasurableSpace E] [BorelSpace E] {J : E → AlmostComplexStructure E}
  {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound behind the positivity of limits: for a test two-form `ζ` nonnegative on
the complex lines of `J`, the coefficient of `Θ ∧ ζ` in a positively oriented orthonormal basis is
at least `-‖ξ_ζ‖ dist(⋆ξ_Θ, cone)`, where `ξ` denotes the two-vector representing a form. -/
private theorem neg_mul_infDist_le_wedge (b : OrthonormalBasis (Fin 4) ℝ E)
    (hb : b.toBasis.orientation = o) {I : AlmostComplexStructure E}
    {ζ Θ : E [⋀^Fin 2]→L[ℝ] ℝ} (hζ : ∀ v, 0 ≤ ζ ![v, I v]) :
    -(‖(alternatingFormEquiv E 2).symm ζ‖ * infDist (o.hodgeStar hkl
      ((alternatingFormEquiv E 2).symm Θ)) (I.complexLineCone : Set (⋀[ℝ]^2 E))) ≤
      Θ.wedge ζ b := by
  have h := o.wedge_apply_orthonormalBasis_eq_inner even_two hkl b hb Θ ζ
  have hv : (⇑b ∘ finCongr (hkl.trans (Fact.out : finrank ℝ E = 4))) = ⇑b := by
    funext i
    simp
  rw [hv] at h
  rw [h]
  exact AlmostComplexStructure.neg_mul_infDist_complexLineCone_le_inner
    (fun v ↦ by rw [inner_alternatingFormEquiv_symm_ιMulti]; exact hζ v) _

/-- **A current with small cone defect is almost positive.** On an oriented four-dimensional inner
product space, let `Θ` be a two-form locally integrable on `Ω` and `ζ` a test two-form that is
nonnegative on the complex lines of `J` over `Ω`, whose representing two-vectors have norm at most
`M`. Then the current `[Θ] ζ = ∫ Θ ∧ ζ` is at least `-M` times the cone defect of `Θ` over the
support of `ζ`, the integral of the distance from the density two-vector `⋆ξ_(Θ x)` to the cone of
complex lines of `J x`:

`ENNReal.ofReal (-[Θ] ζ) ≤ M ∫_(supp ζ) dist(⋆ξ_Θ, cone(J))`. -/
theorem ofReal_neg_formCurrent_apply_le {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hΘ : LocallyIntegrableOn Θ Ω) {ζ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ)}
    (hζ : ∀ x ∈ Ω, ∀ v, 0 ≤ ζ x ![v, J x v]) {M : ℝ}
    (hM : ∀ x, ‖(alternatingFormEquiv E 2).symm (ζ x)‖ ≤ M) :
    ENNReal.ofReal (-o.formCurrent (j := 2) (l := 2) Ω Θ ζ) ≤ ENNReal.ofReal M *
      ∫⁻ x in tsupport ζ, ENNReal.ofReal (infDist (o.hodgeStar hkl
        ((alternatingFormEquiv E 2).symm (Θ x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) := by
  set K := tsupport ζ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let b := o.finOrthonormalBasis (by norm_num) Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  have hvol : b.toBasis.addHaar = volume := b.addHaar_eq_volume
  rw [o.formCurrent_apply Ω b.toBasis hb hΘ ζ, hvol]
  set f : E → ℝ := fun x ↦ (Θ x).wedge (ζ x) b.toBasis
  set d : E → ℝ := fun x ↦ infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ x)))
    ((J x).complexLineCone : Set (⋀[ℝ]^2 E))
  -- Pointwise, `-f ≤ M d` on the support `K` of `ζ`, and `f = 0` off it.
  have hpt (x : E) : ENNReal.ofReal (-f x) ≤
      K.indicator (fun x ↦ ENNReal.ofReal M * ENNReal.ofReal (d x)) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul hM₀]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := neg_mul_infDist_le_wedge hkl b hb (I := J x) (ζ := ζ x) (Θ := Θ x)
        (hζ x (ζ.tsupport_subset hx))
      simp only [f, OrthonormalBasis.coe_toBasis]
      linarith [mul_le_mul_of_nonneg_right (hM x) (infDist_nonneg (x := o.hodgeStar hkl
        ((alternatingFormEquiv E 2).symm (Θ x))) (s := ((J x).complexLineCone : Set (⋀[ℝ]^2 E))))]
    · simp [indicator_of_notMem hx, f, image_eq_zero_of_notMem_tsupport hx]
  calc ENNReal.ofReal (-∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (-f x) := by
        simpa [integral_neg] using
          TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal (f := fun x ↦ -f x)
    _ ≤ ∫⁻ x, K.indicator (fun x ↦ ENNReal.ofReal M * ENNReal.ofReal (d x)) x := lintegral_mono hpt
    _ = ENNReal.ofReal M * ∫⁻ x in K, ENNReal.ofReal (d x) := by
        rw [lintegral_indicator (ζ.hasCompactSupport.isCompact.isClosed.measurableSet),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Weak limits of currents with vanishing cone defect are positive.** On an oriented
four-dimensional inner product space, let `Θᵢ` be two-forms, locally integrable on `Ω`, whose
currents `[Θᵢ] ζ = ∫ Θᵢ ∧ ζ` have the weak cluster point `T` along `l`. Suppose that the cone
defect of `Θᵢ` for `J`, the integral over each compact `K ⊆ Ω` of the distance from the density
two-vector `⋆ξ_(Θᵢ x)` to the cone of complex lines of `J x`, tends to zero along `l`, for some
additive Haar measure `μ`. Then `T` is a positive current. The structures `J x` need not be
orthogonal. -/
theorem isPositiveCurrent_of_mapClusterPt_formCurrent {ι : Type*} {l : Filter ι}
    {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} {T : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ}
    (μ : Measure E) [μ.IsAddHaarMeasure] (hΘ : ∀ᶠ i in l, LocallyIntegrableOn (Θ i) Ω μ)
    (hD : ∀ K ⊆ (Ω : Set E), IsCompact K → Tendsto (fun i ↦ ∫⁻ x in K, ENNReal.ofReal
      (infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) ∂μ) l (𝓝 0))
    (hT : MapClusterPt T l fun i ↦
      ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)) :
    IsPositiveCurrent J T := by
  refine isPositiveCurrent_iff.2 fun ζ hζ ↦ ?_
  -- The two-vectors representing `ζ` are bounded by some `M`.
  have hξ := LinearMap.continuous_of_finiteDimensional
    (alternatingFormEquiv E 2).symm.toLinearMap |>.comp ζ.continuous
  obtain ⟨M, hM⟩ := hξ.bounded_above_of_compact_support
    (ζ.hasCompactSupport.comp_left (map_zero (alternatingFormEquiv E 2).symm))
  -- The bound `M` times the cone defect over the support of `ζ`, for the volume, tends to zero,
  -- since the volume is a constant multiple of `μ`.
  have hDv := ENNReal.Tendsto.const_mul (hD _ ζ.tsupport_subset ζ.hasCompactSupport)
    (a := ENNReal.ofReal M * Measure.addHaarScalarFactor volume μ) (Or.inr (by finiteness))
  rw [mul_zero] at hDv
  -- So `[Θᵢ] ζ ≥ -ε` eventually, for every `ε > 0`, and the closed condition `-ε ≤ S ζ` passes
  -- to the cluster point `T`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ i in l, -ε ≤ o.formCurrent (j := 2) (l := 2) Ω (Θ i) ζ := by
    filter_upwards [hΘ, hDv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi hlt
    have hle := ofReal_neg_formCurrent_apply_le (o := o) hkl (hi.of_isAddHaarMeasure volume) hζ
      fun x ↦ hM x
    rw [Measure.isAddLeftInvariant_eq_smul volume μ, Measure.restrict_smul,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc] at hle
    have := (ENNReal.ofReal_lt_ofReal_iff hε).1 (hle.trans_lt hlt)
    linarith
  have hclosed : IsClosed {S : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ | -ε ≤ S ζ} :=
    isClosed_le continuous_const (continuous_apply ζ)
  have hmem : -ε ≤ T ζ := hclosed.mem_of_mapClusterPt hT hev
  linarith

/-- **Weak limits of currents with vanishing cone defect are positive, for orthogonal `J`.** If
every `J x`, `x ∈ Ω`, has a positively oriented unitary frame, the cone of complex lines of `J x`
is its cone of positive `(1,1)`-forms, which the Hodge star preserves. So the conclusion of
`Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent` holds when the integrated distance
from the two-vectors `ξ_(Θᵢ x)` representing `Θᵢ` to the positive cone of `J x` tends to zero on
each compact subset of `Ω`. -/
theorem isPositiveCurrent_of_mapClusterPt_formCurrent_of_positiveCone {ι : Type*} {l : Filter ι}
    {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} {T : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ}
    (hJ : ∀ x ∈ Ω, ∃ e : OrthonormalBasis (Fin 4) ℝ E,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hΘ : ∀ᶠ i in l, LocallyIntegrableOn (Θ i) Ω μ)
    (hD : ∀ K ⊆ (Ω : Set E), IsCompact K → Tendsto (fun i ↦ ∫⁻ x in K, ENNReal.ofReal
      (infDist ((alternatingFormEquiv E 2).symm (Θ i x))
        ((J x).positiveCone : Set (⋀[ℝ]^2 E))) ∂μ) l (𝓝 0))
    (hT : MapClusterPt T l fun i ↦
      ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)) :
    IsPositiveCurrent J T := by
  have hkl : 2 + 2 = finrank ℝ E := (Fact.out : finrank ℝ E = 4).symm
  refine isPositiveCurrent_of_mapClusterPt_formCurrent hkl μ hΘ (fun K hKΩ hK ↦ ?_) hT
  refine (hD K hKΩ hK).congr fun i ↦ setLIntegral_congr_fun hK.isClosed.measurableSet
    fun x hx ↦ ?_
  obtain ⟨e, h₀, h₂, he⟩ := hJ x (hKΩ hx)
  rw [AlmostComplexStructure.complexLineCone_eq_positiveCone
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂),
    AlmostComplexStructure.infDist_hodgeStar_positiveCone h₀ h₂ hkl he]

/-- **The current of a field of positive `(1,1)`-forms is positive.** If every `J x`, `x ∈ Ω`,
has a positively oriented unitary frame and the two-form `Θ`, locally integrable on `Ω`, is
represented at each point of `Ω` by a positive `(1,1)`-form of `J x`, then its current
`ζ ↦ ∫ Θ ∧ ζ` is positive. -/
theorem isPositiveCurrent_formCurrent_of_mem_positiveCone {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hJ : ∀ x ∈ Ω, ∃ e : OrthonormalBasis (Fin 4) ℝ E,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hΘ : LocallyIntegrableOn Θ Ω μ)
    (hpos : ∀ x ∈ Ω, (alternatingFormEquiv E 2).symm (Θ x) ∈ (J x).positiveCone) :
    IsPositiveCurrent J
      ⇑(o.formCurrent (j := 2) (l := 2) Ω Θ : 𝓓^{n}(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  refine isPositiveCurrent_of_mapClusterPt_formCurrent_of_positiveCone (l := pure ())
    (Θ := fun _ ↦ Θ) hJ μ (Eventually.of_forall fun _ ↦ hΘ) (fun K hKΩ hK ↦ ?_)
    (tendsto_const_nhds.mapClusterPt)
  refine tendsto_const_nhds.congr fun _ ↦ ?_
  rw [setLIntegral_congr_fun hK.isClosed.measurableSet (g := 0) fun x hx ↦ by
    simp [infDist_zero_of_mem (hpos x (hKΩ hx))]]
  simp

end FormCurrent

end Distribution
