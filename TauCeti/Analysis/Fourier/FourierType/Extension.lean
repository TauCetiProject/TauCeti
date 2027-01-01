/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.FourierType.Norm
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The Fourier transform on `Lᵖ(V; X)` for a space `X` with Fourier type

Let `V` be a finite-dimensional real inner product space and `X` a complex Banach space. A Fourier
bound `h : FourierBound X V p q A` says that some bounded operator `Lᵖ(V; X) → L^q(V; X)` of norm
at most `A` agrees with the Fourier integral on `L¹ ∩ Lᵖ`. This file names that operator,
`TauCeti.FourierBound.fourierCLM`, and develops its basic properties. The main case is
`1 ≤ p ≤ 2` and `q = p'`, where `X` has Fourier type `p`.

The operator is the Fourier transform of tempered distributions: for `f ∈ Lᵖ(V; X)` the
distribution `𝓕 f` is the function `h.fourierCLM f ∈ L^q(V; X)`
(`TauCeti.FourierBound.fourier_toTemperedDistribution_eq`). This identity determines the operator,
so it depends neither on the bound `A` nor on a choice. It also gives compatibility for different
exponents, naturality in the fibre and injectivity.

Conversely, Fourier type can be read off from tempered distributions. The space `X` has some Fourier
bound at `(p, q)` exactly when the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is a
function in `L^q(V; X)`: the estimate is then automatic, by the closed graph theorem
(`TauCeti.exists_fourierBound_iff_forall_exists_toTemperedDistribution_eq`).

None of the statements excludes `p = ∞`. A Fourier bound at `p = ∞` forces `X` or `V` to be trivial
(`TauCeti.FourierBound.le_two`), and then every function in `L^∞(V; X)` is integrable. So in all
cases the integrable functions are dense in `Lᵖ(V; X)`
(`TauCeti.FourierBound.dense_setOf_integrable`).

## Main definitions

* `TauCeti.FourierBound.fourierCLM`: the Fourier transform `Lᵖ(V; X) → L^q(V; X)`.

## Main results

* `TauCeti.FourierBound.coeFn_fourierCLM`, `TauCeti.FourierBound.fourierCLM_toLp`: on integrable
  functions it is the Fourier integral, and on Schwartz functions it is the Fourier transform of
  `𝓢(V, X)`.
* `TauCeti.FourierBound.eq_fourierCLM`: it is the only bounded extension of the Fourier integral.
* `TauCeti.FourierBound.enorm_fourierCLM`: its norm is the optimal constant `TauCeti.fourierENorm`.
* `TauCeti.FourierBound.fourierCLM_eq_fourier`: on `L²(V; H)`, `H` a Hilbert space, it is the
  Plancherel transform.
* `TauCeti.FourierBound.fourierCLM_injective` and
  `TauCeti.FourierBound.ae_eq_fourierInv_fourierCLM`: injectivity, and Fourier inversion when the
  transform is integrable.
* `TauCeti.FourierBound.integral_bilin_fourierCLM_eq`: the multiplication formula
  `∫ M (𝓕 f) g = ∫ M f (𝓕 g)` for `f ∈ Lᵖ(V; X)`, `g ∈ Lᵖ(V; Y)` and a bounded bilinear map `M`.
* `TauCeti.FourierBound.bochnerDualMap_comp_fourierCLM`: on `Lᵖ(V; X⋆)` the adjoint of the Fourier
  transform of `X` is the Fourier transform of `X⋆`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-! ### Bounded extensions of the Fourier integral and tempered distributions -/

/-- If `X` has a Fourier bound at `(p, q)`, then the integrable functions are dense in `Lᵖ(V; X)`.
For `p = ∞` this holds because `X` or `V` is trivial. -/
theorem FourierBound.dense_setOf_integrable (h : FourierBound X V p q A) :
    Dense {f : Lp X p (volume : Measure V) | Integrable (f : V → X)} := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine dense_univ.mono fun f _ ↦ ?_
    rcases subsingleton_or_nontrivial X with _ | _
    · exact (integrable_zero V X volume).congr (.of_forall fun _ ↦ Subsingleton.elim _ _)
    rcases subsingleton_or_nontrivial V with _ | _
    · exact (Lp.memLp f).integrable le_top
    · exact absurd h.le_two (by simp)
  · simpa only [memLp_one_iff_integrable] using Lp.dense_setOf_memLp (E := X) (μ := volume) hp 1

/-- **Extensions of the Fourier integral are distributional Fourier transforms.** A bounded operator
`U : Lᵖ(V; X) → L^q(V; X)` agrees with the Fourier integral on `L¹ ∩ Lᵖ` if and only if, for every
`f ∈ Lᵖ(V; X)`, the Fourier transform of `f` as a tempered distribution is the function `U f`. -/
theorem forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)} :
    (∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) ↔
    ∀ f : Lp X p (volume : Measure V), 𝓕 (f : 𝓢'(V, X)) = (U f : 𝓢'(V, X)) := by
  refine ⟨fun hU f ↦ ?_, fun hU f hf ↦ ?_⟩
  · -- Both sides are continuous in `f`, and they agree for integrable `f`.
    have hcont : Continuous fun f : Lp X p (volume : Measure V) ↦ 𝓕 (f : 𝓢'(V, X)) :=
      ((fourierCLM ℂ 𝓢'(V, X)).comp (Lp.toTemperedDistributionCLM X volume p)).continuous
    have hcont' : Continuous fun f : Lp X p (volume : Measure V) ↦ (U f : 𝓢'(V, X)) :=
      ((Lp.toTemperedDistributionCLM X volume q).comp U).continuous
    have h : FourierBound X V p q ‖U‖₊ := .intro U le_rfl hU
    refine congrFun (hcont.ext_on h.dense_setOf_integrable hcont' fun f hf ↦ ?_) f
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply f hf .rfl, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((hU f hf).mono fun ξ hξ ↦ by simp only [hξ])
  · refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourier.locallyIntegrable
      fun φ ↦ ?_
    rw [← hU, Lp.fourier_toTemperedDistribution_apply f hf .rfl]

/-- Under a Fourier bound, a bounded operator `Lᵖ(V; X) → L^q(V; X)` gives the Fourier transform of
tempered distributions. This operator is `FourierBound.fourierCLM` below. -/
private theorem FourierBound.exists_forall_fourier_toTemperedDistribution_eq
    (h : FourierBound X V p q A) :
    ∃ U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V),
      ∀ f : Lp X p (volume : Measure V), 𝓕 (f : 𝓢'(V, X)) = (U f : 𝓢'(V, X)) :=
  let ⟨U, _, hU⟩ := fourierBound_iff.1 h
  ⟨U, forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.1 hU⟩

/-! ### The Fourier operator -/

/-- **The Fourier transform on `Lᵖ(V; X)`** for a complex Banach space `X` with a Fourier bound at
`(p, q)`: the bounded operator `Lᵖ(V; X) → L^q(V; X)` which sends `f` to its Fourier transform as a
tempered distribution. It is the unique bounded extension of the Fourier integral on `L¹ ∩ Lᵖ`, and
it does not depend on the bound `A`. -/
def FourierBound.fourierCLM (h : FourierBound X V p q A) :
    Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V) :=
  h.exists_forall_fourier_toTemperedDistribution_eq.choose

/-- The Fourier transform on `Lᵖ(V; X)` is the Fourier transform of tempered distributions. -/
theorem FourierBound.fourier_toTemperedDistribution_eq (h : FourierBound X V p q A)
    (f : Lp X p (volume : Measure V)) :
    𝓕 (f : 𝓢'(V, X)) = (h.fourierCLM f : 𝓢'(V, X)) :=
  h.exists_forall_fourier_toTemperedDistribution_eq.choose_spec f

/-- The Fourier transform of `f ∈ Lᵖ(V; X)` is the function `g ∈ L^q(V; X)` if and only if this
holds for the associated tempered distributions. -/
theorem FourierBound.fourierCLM_eq_iff (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} {g : Lp X q (volume : Measure V)} :
    h.fourierCLM f = g ↔ 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  rw [h.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_injective.eq_iff]

/-- On integrable functions the Fourier transform on `Lᵖ(V; X)` is the Fourier integral. -/
theorem FourierBound.coeFn_fourierCLM (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} (hf : Integrable (f : V → X)) :
    h.fourierCLM f =ᵐ[volume] 𝓕 (f : V → X) :=
  forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.2
    h.fourier_toTemperedDistribution_eq f hf

/-- The Fourier transform on `Lᵖ(V; X)` sends the class of `f ∈ L¹ ∩ Lᵖ` to the class of its
Fourier integral. -/
theorem FourierBound.coeFn_fourierCLM_toLp (h : FourierBound X V p q A) {f : V → X}
    (hf : Integrable f) (hfp : MemLp f p) : h.fourierCLM (hfp.toLp f) =ᵐ[volume] 𝓕 f :=
  (h.coeFn_fourierCLM (hf.congr hfp.coeFn_toLp.symm)).trans
    (.of_forall (Real.fourier_congr_ae hfp.coeFn_toLp))

/-- On Schwartz functions the Fourier transform on `Lᵖ(V; X)` is the Fourier transform of
`𝓢(V, X)`. -/
@[simp]
theorem FourierBound.fourierCLM_toLp (h : FourierBound X V p q A) (φ : 𝓢(V, X)) :
    h.fourierCLM (φ.toLp p) = (𝓕 φ).toLp q := by
  rw [h.fourierCLM_eq_iff, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourier_toTemperedDistributionCLM_eq]

/-- **Uniqueness of the Fourier transform on `Lᵖ(V; X)`.** A bounded operator which agrees with the
Fourier integral on `L¹ ∩ Lᵖ` is the Fourier transform on `Lᵖ(V; X)`. -/
theorem FourierBound.eq_fourierCLM (h : FourierBound X V p q A)
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) : U = h.fourierCLM :=
  ContinuousLinearMap.ext fun f ↦ (h.fourierCLM_eq_iff.2
    (forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.1 hU f)).symm

/-- A Fourier bound bounds the norm of the Fourier transform on `Lᵖ(V; X)`. -/
theorem FourierBound.norm_fourierCLM_le (h : FourierBound X V p q A) : ‖h.fourierCLM‖ ≤ A := by
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  rwa [← h.eq_fourierCLM hU]

/-- The norm of the Fourier transform on `Lᵖ(V; X)` is the optimal Fourier bound. -/
theorem FourierBound.enorm_fourierCLM (h : FourierBound X V p q A) :
    ‖h.fourierCLM‖ₑ = fourierENorm X V p q := by
  refine le_antisymm ?_ (FourierBound.intro (A := ‖h.fourierCLM‖₊) _ le_rfl
    fun _ ↦ h.coeFn_fourierCLM).fourierENorm_le
  rw [fourierENorm_def]
  refine le_iInf₂ fun B hB ↦ ?_
  rw [← h.eq_fourierCLM fun _ ↦ hB.coeFn_fourierCLM]
  exact ENNReal.coe_le_coe.2 hB.norm_fourierCLM_le

/-- If integrable functions `F i` converge to `f` in `Lᵖ(V; X)`, then their Fourier integrals
converge to the Fourier transform of `f` in `L^q(V; X)`. -/
theorem FourierBound.tendsto_eLpNorm_fourier_sub_fourierCLM (h : FourierBound X V p q A)
    {ι : Type*} {l : Filter ι} {F : ι → V → X} (f : Lp X p (volume : Measure V))
    (hF : ∀ᶠ i in l, Integrable (F i))
    (hlim : Tendsto (fun i ↦ eLpNorm (F i - ⇑f) p volume) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (𝓕 (F i) - ⇑(h.fourierCLM f)) q volume) l (𝓝 0) :=
  tendsto_eLpNorm_fourier_sub_of_forall_ae_eq_fourier (fun _ ↦ h.coeFn_fourierCLM) f hF hlim

/-- **Compatibility for different exponents.** If `X` has Fourier bounds at `(p, q)` and at
`(r, s)`, then the two Fourier transforms of a function in `Lᵖ(V; X) ∩ Lʳ(V; X)` agree. -/
theorem FourierBound.fourierCLM_ae_eq_of_ae_eq {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    (h : FourierBound X V p q A) (h' : FourierBound X V r s B) {f : Lp X p (volume : Measure V)}
    {g : Lp X r (volume : Measure V)} (hfg : f =ᵐ[volume] g) :
    h.fourierCLM f =ᵐ[volume] h'.fourierCLM g := by
  rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff] at hfg ⊢
  rw [← h.fourier_toTemperedDistribution_eq, ← h'.fourier_toTemperedDistribution_eq, hfg]

/-- **Naturality in the fibre.** The Fourier transform on `Lᵖ(V; X)` commutes with applying a
bounded operator `T : X → Y` to the values. -/
theorem FourierBound.fourierCLM_compLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (h : FourierBound X V p q A) (h' : FourierBound Y V p q B) (T : X →L[ℂ] Y)
    (f : Lp X p (volume : Measure V)) :
    h'.fourierCLM (T.compLp f) = T.compLp (h.fourierCLM f) := by
  rw [h'.fourierCLM_eq_iff]
  ext φ
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_compLp_apply,
    Lp.toTemperedDistribution_compLp_apply, ← h.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply]

/-- For a Hilbert space `H` the Fourier transform on `L²(V; H)` is the Plancherel transform. -/
@[simp]
theorem FourierBound.fourierCLM_eq_fourier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (h : FourierBound H V 2 2 A)
    (f : Lp H 2 (volume : Measure V)) : h.fourierCLM f = 𝓕 f :=
  h.fourierCLM_eq_iff.2 (Lp.fourier_toTemperedDistribution_eq f)

/-! ### Injectivity and Fourier inversion -/

/-- The Fourier transform on `Lᵖ(V; X)` is injective. -/
theorem FourierBound.fourierCLM_injective (h : FourierBound X V p q A) :
    Function.Injective h.fourierCLM := fun f g hfg ↦ Lp.toTemperedDistribution_injective <| by
  have := congrArg (fun u : Lp X q (volume : Measure V) ↦ 𝓕⁻ (u : 𝓢'(V, X))) hfg
  simpa only [← h.fourier_toTemperedDistribution_eq, fourierInv_fourier_eq] using this

/-- **Fourier inversion on `Lᵖ(V; X)`.** If the Fourier transform of `f ∈ Lᵖ(V; X)` is integrable,
then `f` is almost everywhere its inverse Fourier integral. -/
theorem FourierBound.ae_eq_fourierInv_fourierCLM (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} (hf : Integrable (h.fourierCLM f : V → X)) :
    f =ᵐ[volume] 𝓕⁻ (h.fourierCLM f : V → X) := by
  have hf₁ := memLp_one_iff_integrable.2 hf
  refine (Lp.ae_eq_fourierInv_of_fourier_eq (v := hf₁.toLp _) ?_).trans
    (.of_forall (Real.fourierInv_congr_ae hf₁.coeFn_toLp))
  rw [h.fourier_toTemperedDistribution_eq]
  exact Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf₁.coeFn_toLp.symm

/-! ### Fourier type in terms of tempered distributions -/

/-- **Fourier type through tempered distributions.** A complex Banach space `X` has a Fourier bound
at `(p, q)` if and only if the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is a
function in `L^q(V; X)`. The norm estimate is automatic, by the closed graph theorem. -/
theorem exists_fourierBound_iff_forall_exists_toTemperedDistribution_eq :
    (∃ A, FourierBound X V p q A) ↔ ∀ f : Lp X p (volume : Measure V),
      ∃ g : Lp X q (volume : Measure V), 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  refine ⟨fun ⟨_, h⟩ f ↦ ⟨_, h.fourier_toTemperedDistribution_eq f⟩, fun H ↦ ?_⟩
  obtain ⟨U, hU⟩ := ContinuousLinearMap.exists_comp_eq_of_range_le_range
    ((fourierCLM ℂ 𝓢'(V, X)).comp (Lp.toTemperedDistributionCLM X volume p))
    (Lp.toTemperedDistributionCLM X (volume : Measure V) q)
    (fun f g hfg ↦ Lp.toTemperedDistribution_injective (by simpa using hfg)) (by
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := H f
      exact ⟨g, by simpa using hg.symm⟩)
  exact ⟨‖U‖₊, .intro U le_rfl
    (forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.2 fun f ↦ by
      simpa using congr($hU.symm f))⟩

/-- **Fourier bounds through tempered distributions.** `A` is a Fourier bound for the complex Banach
space `X` at `(p, q)` if and only if the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is
a function in `L^q(V; X)` of norm at most `A ‖f‖`. -/
theorem fourierBound_iff_forall_exists_toTemperedDistribution_eq :
    FourierBound X V p q A ↔ ∀ f : Lp X p (volume : Measure V),
      ∃ g : Lp X q (volume : Measure V), ‖g‖ ≤ A * ‖f‖ ∧ 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  refine ⟨fun h f ↦ ⟨h.fourierCLM f, h.fourierCLM.le_of_opNorm_le h.norm_fourierCLM_le f,
    h.fourier_toTemperedDistribution_eq f⟩, fun H ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_fourierBound_iff_forall_exists_toTemperedDistribution_eq.2
    fun f ↦ (H f).imp fun _ ↦ And.right
  refine .intro hB.fourierCLM (ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun f ↦ ?_)
    fun _ ↦ hB.coeFn_fourierCLM
  obtain ⟨g, hgA, hg⟩ := H f
  rwa [hB.fourierCLM_eq_iff.2 hg]

/-! ### Duality -/

section Duality

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- **The multiplication formula.** Let the complex Banach spaces `X` and `Y` have Fourier bounds at
`(p, q)`. For a bounded bilinear map `M : X × Y → Z`, `f ∈ Lᵖ(V; X)` and `g ∈ Lᵖ(V; Y)`, the Fourier
transform can be moved from `f` to `g`: `∫ M (𝓕 f ξ) (g ξ) dξ = ∫ M (f x) (𝓕 g x) dx`. -/
theorem FourierBound.integral_bilin_fourierCLM_eq (h : FourierBound X V p q A)
    (h' : FourierBound Y V p q B) (M : X →L[ℂ] Y →L[ℂ] Z) (f : Lp X p (volume : Measure V))
    (g : Lp Y p (volume : Measure V)) :
    ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ x, M (f x) (h'.fourierCLM g x) := by
  by_cases hZ : CompleteSpace Z
  swap; · simp only [integral_of_not_completeSpace hZ]
  -- For integrable `f` and `g` this is the multiplication formula for the Fourier integral.
  have key {f : Lp X p (volume : Measure V)} {g : Lp Y p (volume : Measure V)}
      (hf : Integrable (f : V → X)) (hg : Integrable (g : V → Y)) :
      ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ x, M (f x) (h'.fourierCLM g x) := by
    calc ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ ξ, M (𝓕 (f : V → X) ξ) (g ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [h.coeFn_fourierCLM hf] with ξ hξ
          rw [hξ]
      _ = ∫ x, M (f x) (𝓕 (g : V → Y) x) := hf.integral_bilin_fourier_eq hg M
      _ = ∫ x, M (f x) (h'.fourierCLM g x) := by
          refine integral_congr_ae ?_
          filter_upwards [h'.coeFn_fourierCLM hg] with x hx
          rw [hx]
  -- If `X` or `V` is trivial, then `p` and `q` need not be conjugate, but the formula is direct.
  rcases subsingleton_or_nontrivial X with _ | _
  · have hM (x : X) (y : Y) : M x y = 0 := by rw [Subsingleton.elim x 0, M.map_zero₂]
    simp only [hM]
  rcases subsingleton_or_nontrivial V with _ | _
  · exact key ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)
  -- Otherwise both sides are bounded bilinear maps of `(f, g)`, and integrable functions are dense.
  have : p.HolderConjugate q := ENNReal.holderConjugate_iff.2 h.inv_add_inv_eq_one
  let S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V) →L[ℂ] Z :=
    (M.lpPairing volume q p).comp h.fourierCLM
  let T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V) →L[ℂ] Z :=
    ((M.lpPairing volume p q).flip.comp h'.fourierCLM).flip
  have hS (f g) : S f g = ∫ ξ, M (h.fourierCLM f ξ) (g ξ) := M.lpPairing_eq_integral _ _
  have hT (f g) : T f g = ∫ x, M (f x) (h'.fourierCLM g x) := M.lpPairing_eq_integral _ _
  suffices S = T by rw [← hS, ← hT, this]
  refine DFunLike.coe_injective (S.continuous.ext_on h.dense_setOf_integrable T.continuous
    fun f hf ↦ DFunLike.coe_injective ((S f).continuous.ext_on h'.dense_setOf_integrable
      (T f).continuous fun g hg ↦ ?_))
  rw [hS, hT, key hf hg]

/-- **The adjoint of the Fourier transform.** For conjugate exponents `p` and `q`, pairing
`G ∈ Lᵖ(V; X⋆)` with the Fourier transform of `f ∈ Lᵖ(V; X)` is pairing the Fourier transform of `G`
with `f`. For `p < ∞` the Fourier bound for `X⋆` follows from the one for `X`, by
`TauCeti.FourierBound.strongDual`. -/
theorem FourierBound.bochnerDualMap_comp_fourierCLM [p.HolderConjugate q]
    (h : FourierBound X V p q A) (h' : FourierBound (StrongDual ℂ X) V p q B)
    (G : Lp (StrongDual ℂ X) p (volume : Measure V)) :
    (bochnerDualMap ℂ X volume q p G).comp h.fourierCLM =
      bochnerDualMap ℂ X volume p q (h'.fourierCLM G) := by
  ext f
  rw [ContinuousLinearMap.comp_apply, bochnerDualMap_apply, bochnerDualMap_apply]
  exact (h'.integral_bilin_fourierCLM_eq h (ContinuousLinearMap.id ℂ _) G f).symm

end Duality

end TauCeti
