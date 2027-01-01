/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The Fourier transform on `Lᵖ(V; X)` for a space `X` with Fourier type

Let `V` be a finite-dimensional real inner product space and `X` a complex Banach space. A Fourier
bound `h : FourierBound X V p q A` says that some bounded operator `Lᵖ(V; X) → L^q(V; X)` of norm
at most `A` agrees with the Fourier integral on `L¹ ∩ Lᵖ`. This file names that operator,
`TauCeti.FourierBound.fourierCLM`, and develops its basic properties. The main case is
`1 ≤ p ≤ 2` and `q = p'`, where `X` has Fourier type `p`.

The operator is the Fourier transform of tempered distributions: for `f ∈ Lᵖ(V; X)` the
distribution `𝓕 f` is the function `h.fourierCLM f ∈ L^q(V; X)`
(`TauCeti.FourierBound.toTemperedDistribution_fourierCLM`). This identity determines the operator,
so it depends neither on the bound `A` nor on a choice. It also gives compatibility for different
fibres and exponents, naturality in the fibre and injectivity.

Conversely, Fourier type can be read off from tempered distributions. The space `X` has some Fourier
bound at `(p, q)` exactly when the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is a
function in `L^q(V; X)`: the estimate is then automatic, by the closed graph theorem
(`TauCeti.exists_fourierBound_iff_forall_exists_fourier_toTemperedDistribution_eq`).

None of the statements excludes `p = ∞`. A Fourier bound at `p = ∞` forces `X` or `V` to be trivial
(`TauCeti.FourierBound.le_two`), and then every function in `L^∞(V; X)` is integrable. So in all
cases the integrable functions are dense in `Lᵖ(V; X)`
(`TauCeti.FourierBound.dense_setOf_integrable`).

## Main definitions

* `TauCeti.FourierBound.fourierCLM`: the Fourier transform `Lᵖ(V; X) → L^q(V; X)`.

## Main results

* `TauCeti.FourierBound.coeFn_fourierCLM`, `TauCeti.FourierBound.fourierCLM_toLp_of_integrable`: on
  integrable functions it is the Fourier integral.
* `TauCeti.FourierBound.fourierCLM_toLp`: on Schwartz functions it is the Fourier transform of
  `𝓢(V, X)`.
* `TauCeti.FourierBound.eq_fourierCLM`: it is the only bounded extension of the Fourier integral.
  Its norm is the optimal constant `TauCeti.fourierENorm`, see
  `TauCeti.FourierBound.enorm_fourierCLM` in `TauCeti.Analysis.Fourier.FourierType.Norm`.
* `TauCeti.FourierBound.fourierCLM_eq_toLpTop_comp`, `TauCeti.FourierBound.fourierCLM_eq_fourier`:
  at `(1, ∞)` it is the Fourier transform from `L¹(V; X)` to the bounded continuous functions, and
  on `L²(V; H)`, `H` a Hilbert space, it is the Plancherel transform.
* `TauCeti.FourierBound.compLp_fourierCLM_ae_eq_compLp_fourierCLM_iff`: let `X` and `X'` have
  Fourier bounds at possibly different exponents, and let `T` and `S` be bounded operators from `X`
  and `X'` into a common Banach space. Then `T (𝓕 f)` and `S (𝓕 g)` agree almost everywhere if and
  only if `T f` and `S g` agree almost everywhere.
* `TauCeti.FourierBound.fourierCLM_ae_eq_fourierCLM_iff`: for one fibre and possibly different
  exponents, the Fourier transforms of two functions agree almost everywhere if and only if the
  functions agree almost everywhere. In particular `h.fourierCLM` is injective
  (`TauCeti.FourierBound.fourierCLM_injective`).
* `TauCeti.FourierBound.ae_eq_fourierInv_fourierCLM`: Fourier inversion when the transform is
  integrable.

The multiplication formula and the adjoint of `h.fourierCLM` are in
`TauCeti.Analysis.Fourier.FourierType.Duality`.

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
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-! ### The Fourier operator -/

/-- **The Fourier transform on `Lᵖ(V; X)`** for a space `X` with a Fourier bound at `(p, q)`: a
bounded operator `Lᵖ(V; X) → L^q(V; X)` which extends the Fourier integral on `L¹ ∩ Lᵖ`. For a
complex Banach space `X` it is the only such operator (`TauCeti.FourierBound.eq_fourierCLM`), and it
sends `f` to its Fourier transform as a tempered distribution
(`TauCeti.FourierBound.toTemperedDistribution_fourierCLM`). So it does not depend on the
bound `A`. As for `TauCeti.FourierBound`, the definition does not use that `X` is complete. -/
def FourierBound.fourierCLM (h : FourierBound X V p q A) :
    Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V) :=
  (fourierBound_iff.1 h).choose

/-- A Fourier bound bounds the norm of the Fourier transform on `Lᵖ(V; X)`. -/
theorem FourierBound.norm_fourierCLM_le (h : FourierBound X V p q A) : ‖h.fourierCLM‖ ≤ A :=
  (fourierBound_iff.1 h).choose_spec.1

/-- On integrable functions the Fourier transform on `Lᵖ(V; X)` is the Fourier integral. -/
theorem FourierBound.coeFn_fourierCLM (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} (hf : Integrable (f : V → X)) :
    h.fourierCLM f =ᵐ[volume] 𝓕 (f : V → X) :=
  (fourierBound_iff.1 h).choose_spec.2 f hf

/-- The Fourier transform on `Lᵖ(V; X)` sends the class of `f ∈ L¹ ∩ Lᵖ` to the class of its
Fourier integral in `L^q(V; X)`. -/
theorem FourierBound.fourierCLM_toLp_of_integrable (h : FourierBound X V p q A) {f : V → X}
    (hf : Integrable f) (hfp : MemLp f p) :
    h.fourierCLM (hfp.toLp f) = (h.memLp_fourier hf hfp).toLp (𝓕 f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_fourierCLM (hf.congr hfp.coeFn_toLp.symm),
    (h.memLp_fourier hf hfp).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, h₂, Real.fourier_congr_ae hfp.coeFn_toLp]

variable [CompleteSpace X]

/-! ### The Fourier operator and tempered distributions -/

/-- **Extensions of the Fourier integral are distributional Fourier transforms.** A bounded operator
`U : Lᵖ(V; X) → L^q(V; X)` agrees with the Fourier integral on `L¹ ∩ Lᵖ` if and only if, for every
`f ∈ Lᵖ(V; X)`, the Fourier transform of `f` as a tempered distribution is the function `U f`.

Both directions generalize existing proofs for the Plancherel transform on `L²(V; H)`. The forward
direction extends the distributional identity by density, as Mathlib does in
`MeasureTheory.Lp.fourier_toTemperedDistribution_eq`. The converse recovers the Fourier integral
from the distributional identity, as in `MeasureTheory.Integrable.coeFn_fourier_toLp`. -/
theorem forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)} :
    (∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) ↔
    ∀ f : Lp X p (volume : Measure V), 𝓕 (f : 𝓢'(V, X)) = (U f : 𝓢'(V, X)) := by
  refine ⟨fun hU f ↦ ?_, fun hU f hf ↦ ?_⟩
  · -- Both sides are continuous in `f`, and they agree for integrable `f`.
    have hcont : Continuous fun f : Lp X p (volume : Measure V) ↦ 𝓕 (f : 𝓢'(V, X)) :=
      ((fourierCLM ℂ 𝓢'(V, X)).comp (Lp.toTemperedDistributionCLM X volume p)).continuous.congr
        fun f ↦ by
          rw [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, fourierCLM_apply]
    have hcont' : Continuous fun f : Lp X p (volume : Measure V) ↦ (U f : 𝓢'(V, X)) :=
      ((Lp.toTemperedDistributionCLM X volume q).comp U).continuous.congr fun f ↦ by
        rw [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply]
    have h : FourierBound X V p q ‖U‖₊ := .intro U le_rfl hU
    refine congrFun (hcont.ext_on h.dense_setOf_integrable hcont' fun f hf ↦ ?_) f
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply f hf .rfl, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((hU f hf).mono fun ξ hξ ↦ by simp only [hξ])
  · refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourier.locallyIntegrable
      fun φ ↦ ?_
    rw [← hU, Lp.fourier_toTemperedDistribution_apply f hf .rfl]

/-- The Fourier transform on `Lᵖ(V; X)` is the Fourier transform of tempered distributions. -/
@[simp]
theorem FourierBound.toTemperedDistribution_fourierCLM (h : FourierBound X V p q A)
    (f : Lp X p (volume : Measure V)) :
    (h.fourierCLM f : 𝓢'(V, X)) = 𝓕 (f : 𝓢'(V, X)) :=
  (forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.1
    (fun _ ↦ h.coeFn_fourierCLM) f).symm

/-- The Fourier transform of `f ∈ Lᵖ(V; X)` is the function `g ∈ L^q(V; X)` if and only if this
holds for the associated tempered distributions. -/
theorem FourierBound.fourierCLM_eq_iff (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} {g : Lp X q (volume : Measure V)} :
    h.fourierCLM f = g ↔ 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  rw [← h.toTemperedDistribution_fourierCLM, Lp.toTemperedDistribution_injective.eq_iff]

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
  eq_of_forall_ae_eq_fourier hU fun _ ↦ h.coeFn_fourierCLM

/-- At the exponents `(1, ∞)` the Fourier transform is the class in `L^∞(V; X)` of the bounded
continuous function `𝓕 f`. -/
theorem FourierBound.fourierCLM_eq_toLpTop_comp (h : FourierBound X V 1 ∞ A) :
    h.fourierCLM =
      (BoundedContinuousFunction.toLpTop volume ℂ).comp (Real.Lp.fourierTransformCLM V X) :=
  (h.eq_fourierCLM fun _ _ ↦ BoundedContinuousFunction.coeFn_toLpTop volume _).symm

/-- For a Hilbert space `H` the Fourier transform on `L²(V; H)` is the Plancherel transform. -/
@[simp]
theorem FourierBound.fourierCLM_eq_fourier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (h : FourierBound H V 2 2 A)
    (f : Lp H 2 (volume : Measure V)) : h.fourierCLM f = 𝓕 f :=
  h.fourierCLM_eq_iff.2 (Lp.fourier_toTemperedDistribution_eq f)

/-! ### Compatibility for different fibres and exponents -/

section Compatibility

variable {X' Y : Type*} [NormedAddCommGroup X'] [NormedSpace ℂ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- Applying a bounded operator `T : X → Y` to the values of the Fourier transform of
`f ∈ Lᵖ(V; X)` gives the Fourier transform of `T f` as a tempered distribution. The space `Y` need
not have a Fourier bound. -/
@[simp]
theorem FourierBound.toTemperedDistribution_compLp_fourierCLM (h : FourierBound X V p q A)
    (T : X →L[ℂ] Y) (f : Lp X p (volume : Measure V)) :
    (T.compLp (h.fourierCLM f) : 𝓢'(V, Y)) = 𝓕 (T.compLp f : 𝓢'(V, Y)) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_compLp_apply,
    Lp.toTemperedDistribution_compLp_apply, h.toTemperedDistribution_fourierCLM,
    TemperedDistribution.fourier_apply]

/-- **Compatibility for different fibres and exponents.** Let `X` have a Fourier bound at `(p, q)`
and `X'` one at `(r, s)`, and let `T : X → Y` and `S : X' → Y` be bounded operators into a common
Banach space, which need not have a Fourier bound. For `f ∈ Lᵖ(V; X)` and `g ∈ Lʳ(V; X')` the
functions `T (𝓕 f)` and `S (𝓕 g)` agree almost everywhere if and only if `T f` and `S g` do. -/
@[simp]
theorem FourierBound.compLp_fourierCLM_ae_eq_compLp_fourierCLM_iff (h : FourierBound X V p q A)
    (h' : FourierBound X' V r s B) {T : X →L[ℂ] Y} {S : X' →L[ℂ] Y}
    {f : Lp X p (volume : Measure V)} {g : Lp X' r (volume : Measure V)} :
    T.compLp (h.fourierCLM f) =ᵐ[volume] S.compLp (h'.fourierCLM g) ↔
      T.compLp f =ᵐ[volume] S.compLp g := by
  rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff,
    ← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff,
    h.toTemperedDistribution_compLp_fourierCLM, h'.toTemperedDistribution_compLp_fourierCLM]
  exact (Function.LeftInverse.injective (g := 𝓕⁻) fourierInv_fourier_eq).eq_iff

/-- **Compatibility for different exponents.** If `X` has Fourier bounds at `(p, q)` and at
`(r, s)`, then the Fourier transforms of `f ∈ Lᵖ(V; X)` and `g ∈ Lʳ(V; X)` agree almost everywhere
if and only if `f` and `g` agree almost everywhere. -/
@[simp]
theorem FourierBound.fourierCLM_ae_eq_fourierCLM_iff (h : FourierBound X V p q A)
    (h' : FourierBound X V r s B) {f : Lp X p (volume : Measure V)}
    {g : Lp X r (volume : Measure V)} :
    h.fourierCLM f =ᵐ[volume] h'.fourierCLM g ↔ f =ᵐ[volume] g := by
  simpa only [ContinuousLinearMap.id_compLp] using
    h.compLp_fourierCLM_ae_eq_compLp_fourierCLM_iff h' (T := .id ℂ X) (S := .id ℂ X)

/-- **Naturality in the fibre.** Let `X` and `Y` have Fourier bounds at the same exponents `(p, q)`,
and let `T : X → Y` be a bounded complex-linear operator. Then applying `T` to the values commutes
with the Fourier transforms on `Lᵖ(V; X)` and `Lᵖ(V; Y)`. -/
theorem FourierBound.fourierCLM_compLp (h : FourierBound X V p q A) (h' : FourierBound Y V p q B)
    (T : X →L[ℂ] Y) (f : Lp X p (volume : Measure V)) :
    h'.fourierCLM (T.compLp f) = T.compLp (h.fourierCLM f) := by
  rw [h'.fourierCLM_eq_iff, h.toTemperedDistribution_compLp_fourierCLM]

end Compatibility

/-! ### Injectivity and Fourier inversion -/

/-- The Fourier transform on `Lᵖ(V; X)` is injective. -/
theorem FourierBound.fourierCLM_injective (h : FourierBound X V p q A) :
    Function.Injective h.fourierCLM := fun _ _ hfg ↦
  Lp.ext ((h.fourierCLM_ae_eq_fourierCLM_iff h).1 (.of_eq congr(⇑$hfg)))

/-- The Fourier transforms of `f, g ∈ Lᵖ(V; X)` are equal if and only if `f = g`. -/
@[simp]
theorem FourierBound.fourierCLM_inj (h : FourierBound X V p q A)
    {f g : Lp X p (volume : Measure V)} : h.fourierCLM f = h.fourierCLM g ↔ f = g :=
  h.fourierCLM_injective.eq_iff

/-- **Fourier inversion on `Lᵖ(V; X)`.** If the Fourier transform of `f ∈ Lᵖ(V; X)` is integrable,
then `f` is almost everywhere its inverse Fourier integral. -/
theorem FourierBound.ae_eq_fourierInv_fourierCLM (h : FourierBound X V p q A)
    {f : Lp X p (volume : Measure V)} (hf : Integrable (h.fourierCLM f : V → X)) :
    f =ᵐ[volume] 𝓕⁻ (h.fourierCLM f : V → X) := by
  have hf₁ := memLp_one_iff_integrable.2 hf
  refine (Lp.ae_eq_fourierInv_of_fourier_eq (v := hf₁.toLp _) ?_).trans
    (.of_forall (Real.fourierInv_congr_ae hf₁.coeFn_toLp))
  rw [← h.toTemperedDistribution_fourierCLM]
  exact Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf₁.coeFn_toLp.symm

/-! ### Fourier type in terms of tempered distributions -/

/-- **Fourier type through tempered distributions.** A complex Banach space `X` has a Fourier bound
at `(p, q)` if and only if the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is a
function in `L^q(V; X)`. The norm estimate is automatic, by the closed graph theorem. -/
theorem exists_fourierBound_iff_forall_exists_fourier_toTemperedDistribution_eq :
    (∃ A, FourierBound X V p q A) ↔ ∀ f : Lp X p (volume : Measure V),
      ∃ g : Lp X q (volume : Measure V), 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  refine ⟨fun ⟨_, h⟩ f ↦ ⟨_, (h.toTemperedDistribution_fourierCLM f).symm⟩, fun H ↦ ?_⟩
  let T := (fourierCLM ℂ 𝓢'(V, X)).comp (Lp.toTemperedDistributionCLM X volume p)
  have hT (f : Lp X p (volume : Measure V)) : T f = 𝓕 (f : 𝓢'(V, X)) := by
    rw [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, fourierCLM_apply]
  obtain ⟨U, hU⟩ := ContinuousLinearMap.exists_comp_eq_of_range_le_range T
    (Lp.toTemperedDistributionCLM X (volume : Measure V) q)
    (fun f g hfg ↦ Lp.toTemperedDistribution_injective (by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hfg)) (by
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := H f
      exact ⟨g, by
        rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
          Lp.toTemperedDistributionCLM_apply, hT, hg]⟩)
  exact ⟨‖U‖₊, .intro U le_rfl
    (forall_ae_eq_fourier_iff_forall_fourier_toTemperedDistribution_eq.2 fun f ↦ by
      rw [← hT, ← hU, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply])⟩

/-- **Fourier bounds through tempered distributions.** `A` is a Fourier bound for the complex Banach
space `X` at `(p, q)` if and only if the distributional Fourier transform of every `f ∈ Lᵖ(V; X)` is
a function in `L^q(V; X)` of norm at most `A ‖f‖`. -/
theorem fourierBound_iff_forall_exists_norm_le_and_fourier_toTemperedDistribution_eq :
    FourierBound X V p q A ↔ ∀ f : Lp X p (volume : Measure V),
      ∃ g : Lp X q (volume : Measure V), ‖g‖ ≤ A * ‖f‖ ∧ 𝓕 (f : 𝓢'(V, X)) = (g : 𝓢'(V, X)) := by
  refine ⟨fun h f ↦ ⟨h.fourierCLM f, h.fourierCLM.le_of_opNorm_le h.norm_fourierCLM_le f,
    (h.toTemperedDistribution_fourierCLM f).symm⟩, fun H ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_fourierBound_iff_forall_exists_fourier_toTemperedDistribution_eq.2
    fun f ↦ (H f).imp fun _ ↦ And.right
  refine .intro hB.fourierCLM (ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun f ↦ ?_)
    fun _ ↦ hB.coeFn_fourierCLM
  obtain ⟨g, hgA, hg⟩ := H f
  rwa [hB.fourierCLM_eq_iff.2 hg]

end TauCeti
