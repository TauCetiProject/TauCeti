/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.AEStronglyAdapted
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.DominatedInduction
import TauCeti.Probability.Process.Stopping

/-!
# Changes of filtration and of measure for the stochastic integral

The stochastic integral of a process `V` against `X` is attached to `V` and `X`: it does not depend
on the filtration for which `V` is predictable, and it depends on the measure only through its null
sets. This file proves it for arbitrary extensions of the elementary integral
(`TauCeti.IsElementaryIntegralExtension`), linear maps which satisfy the dominated convergence
theorem. No condition is imposed on the integrator or on the filtrations.

* **Filtrations.** If `𝓖 ≤ 𝓕`, an extension of the elementary integral for `𝓕` is one for `𝓖`,
  with the same integrals and the same domain. By uniqueness of the extensions, the integrals of a
  `𝓖`-predictable process for `𝓖` and for `𝓕` are indistinguishable. In particular its integral
  for `𝓕` is adapted to `𝓖`, up to indistinguishability, if the integrator is.
* **Measures.** If `Q ≪ P`, the integrals of a predictable process under `P` and under `Q` are
  equal `Q`-almost surely. If moreover `P ≪ Q` and `Q` is finite, an extension of the elementary
  integral under `P` is one under `Q`.

A control process for `𝓕` is likewise a control process for every smaller filtration to which it is
adapted.

## Main statements

* `ContinuousLinearMap.IsControlProcess.of_le`: a control process for a filtration is one for every
  smaller filtration to which it is adapted.
* `TauCeti.IsElementaryIntegralExtension.of_le`,
  `TauCeti.IsElementaryIntegralExtension.indist_of_le`: an extension of the elementary integral
  remains one for a smaller filtration, and the integral does not depend on the filtration.
* `TauCeti.IsElementaryIntegralExtension.congr_measure`,
  `TauCeti.IsElementaryIntegralExtension.indist_of_absolutelyContinuous`: an extension of the
  elementary integral remains one under an equivalent finite measure, and the integral does not
  depend on the measure.
* `TauCeti.IsElementaryIntegralExtension.aestronglyAdapted`: the integral of a predictable process
  against an adapted process is indistinguishable from an adapted process.

## References

* J. Jacod, *Intégrales stochastiques par rapport à une semimartingale vectorielle et changements de
  filtration*, Séminaire de Probabilités XIV, Lecture Notes in Mathematics 784, Springer, 1980.
* P. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer, 2005,
  Chapter II, §5 and Chapter IV, §2.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/SemimartingaleIntegral/ChangeOfFiltration.lean` and
`BrownianMotion/SemimartingaleIntegral/ChangeOfMeasure.lean` by Rémy Degenne. The theorems there
compare the integrals built from control processes. The statements about arbitrary extensions of the
elementary integral are new.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology TauCeti.SimpleProcess

/-- A simple process for a filtration is, with the same intervals and heights, a simple process for
every larger filtration. -/
private theorem TauCeti.SimpleProcess.exists_coe_eq_and_integral_eq_of_le {ι Ω E F G : Type*}
    [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) {𝓕 𝓖 : Filtration ι mΩ} (h : 𝓖 ≤ 𝓕)
    (V : SimpleProcess E 𝓖) :
    ∃ W : SimpleProcess E 𝓕, ⇑W = ⇑V ∧ (W ●[B] X) = (V ●[B] X) := by
  refine ⟨{
    valueBot := V.valueBot
    value := V.value
    le_of_mem_support_value := V.le_of_mem_support_value
    stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.mono (h ⊥)
    stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).mono (h p.1)
    bounded_valueBot := V.bounded_valueBot
    bounded_value := V.bounded_value }, ?_, ?_⟩
  · ext t ω
    simp only [SimpleProcess.coe_apply]
  · ext t ω
    simp only [SimpleProcess.integral_apply]

/-! ### Control processes -/

section Control

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {𝓕 𝓖 : Filtration ι mΩ} {A : ι → Ω → ℝ}

/-- A control process of `X` for a filtration `𝓕` is a control process of `X` for every smaller
filtration to which it is adapted. -/
theorem ContinuousLinearMap.IsControlProcess.of_le [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}
    {X : ι → Ω → F} {P : Measure Ω} (hA : B.IsControlProcess X A 𝓕 P) (h : 𝓖 ≤ 𝓕)
    (hA_adapted : Adapted 𝓖 A) : B.IsControlProcess X A 𝓖 P where
  adapted := hA_adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le V τ hτ := by
    obtain ⟨W, hW, hW_int⟩ := V.exists_coe_eq_and_integral_eq_of_le B X h
    simpa only [hW, hW_int] using hA.lintegral_iSup_le W (hτ.mono_filtration h)

/-- A process integrable with respect to `A` for a filtration is integrable with respect to `A` for
every larger filtration. -/
theorem TauCeti.IsControlIntegrable.mono_filtration {V : ι → Ω → E}
    (hV : IsControlIntegrable 𝓖 A V) (h : 𝓖 ≤ 𝓕) : IsControlIntegrable 𝓕 A V where
  isStronglyPredictable := hV.isStronglyPredictable.mono_filtration h
  lintegral_ne_top := hV.lintegral_ne_top

end Control

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 𝓕' 𝓖 : Filtration ι mΩ} {P P' Q : Measure Ω} {I J : (ι → Ω → E) → ι → Ω → G}
  {S S' : Set (ι → Ω → E)} {V : ι → Ω → E}

/-! ### Extensions of the elementary integral -/

namespace IsElementaryIntegralExtension

/-- **Changes of filtration**: an extension of the elementary integral for a filtration `𝓕` is an
extension of the elementary integral for every smaller filtration, with the same domain. Its domain
then contains processes which are not predictable for the smaller filtration. -/
theorem of_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (h : 𝓖 ≤ 𝓕) :
    IsElementaryIntegralExtension B X 𝓖 P I S where
  __ := hI
  mem_simple V := by
    obtain ⟨W, hW, -⟩ := V.exists_coe_eq_and_integral_eq_of_le B X h
    exact hW ▸ hI.mem_simple W
  simple V := by
    obtain ⟨W, hW, hW_int⟩ := V.exists_coe_eq_and_integral_eq_of_le B X h
    simpa only [hW, hW_int] using hI.simple W

/-- **Equivalent measures**: an extension of the elementary integral under `P` is an extension of
the elementary integral under every finite measure `Q` with the same null sets.

The condition `P ≪ Q` is only used for the integrals of indistinguishable processes: two processes
which are indistinguishable under `Q ≪ P` need not be so under `P`. To compare the integrals under
`P` and under an absolutely continuous measure, use
`TauCeti.IsElementaryIntegralExtension.indist_of_absolutelyContinuous`. -/
theorem congr_measure [IsFiniteMeasure Q] (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hQP : Q ≪ P) (hPQ : P ≪ Q) : IsElementaryIntegralExtension B X 𝓕 Q I S where
  mem_simple := hI.mem_simple
  simple W := hQP.ae_le (hI.simple W)
  add_mem := hI.add_mem
  add hV hW := hQP.ae_le (hI.add hV hW)
  smul_mem := hI.smul_mem
  smul c hV := hQP.ae_le (hI.smul c hV)
  congr hV hW hVW := hQP.ae_le (hI.congr hV hW (hPQ.ae_le hVW))
  mem_of_tendsto := hI.mem_of_tendsto
  tendstoUcp hW hΦ h_le h_lim := (hI.tendstoUcp hW hΦ h_le h_lim).of_absolutelyContinuous hQP

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- **The integral does not depend on the filtration**: let `I` and `J` be extensions of the
elementary integral against `X` for two filtrations `𝓕` and `𝓕'`. They agree, up to
indistinguishability, on the processes of both domains which are predictable for a common smaller
filtration `𝓖`, for instance `𝓖 = 𝓕'` if `𝓕' ≤ 𝓕`. -/
theorem indist_of_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B X 𝓕' P J S') (h𝓕 : 𝓖 ≤ 𝓕) (h𝓕' : 𝓖 ≤ 𝓕')
    (hV : IsStronglyPredictable 𝓖 V) (hVS : V ∈ S) (hVS' : V ∈ S') : I V ≡ᵐ[P] J V :=
  (hI.of_le h𝓕).indist (hJ.of_le h𝓕') hV hVS hVS'

/-- **The integral does not depend on the measure**: let `I` and `J` be extensions of the elementary
integral against `X` under two measures `P` and `P'`. They agree, up to `Q`-indistinguishability, on
the predictable processes of both domains, for every measure `Q` which is absolutely continuous with
respect to `P` and `P'`, for instance `Q = P'` if `P' ≪ P`. -/
theorem indist_of_absolutelyContinuous (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B X 𝓕 P' J S') (hP : Q ≪ P) (hP' : Q ≪ P')
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hVS' : V ∈ S') : I V ≡ᵐ[Q] J V :=
  (hI.ae_forall_apply_eq_of_sub_bot hJ hP hP' hV hVS hVS').mono fun _ h t ↦ h t fun _ _ ↦ rfl

/-- **The integral is adapted**: against an integrator `X` which is indistinguishable from a
strongly adapted process, the integral of a predictable process is indistinguishable from a strongly
adapted process. The filtration need not be complete.

Here `𝓖` is any filtration smaller than the filtration `𝓕` of the integral: if `X` is adapted to `𝓖`
and `V` is predictable for `𝓖`, then the integral of `V` for `𝓕` is adapted to `𝓖`. -/
theorem aestronglyAdapted [CompleteSpace G] (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (h : 𝓖 ≤ 𝓕) (hX : AEStronglyAdapted X 𝓖 P) (hV : IsStronglyPredictable 𝓖 V) (hVS : V ∈ S) :
    AEStronglyAdapted (I V) 𝓖 P := by
  replace hI := hI.of_le h
  refine (hV.induction_of_dominated (D := S) (Φ := V)
    (motive := fun V ↦ V ∈ S ∧ AEStronglyAdapted (I V) 𝓖 P)
    (fun W ↦ ⟨W, hI.mem_simple W, fun _ _ ↦ le_rfl⟩) (fun W ↦ ⟨hI.mem_simple W, ?_⟩)
    (fun V W _ _ ⟨hV, hV'⟩ ⟨hW, hW'⟩ ↦
      ⟨hI.add_mem hV hW, (hV'.add hW').congr (hI.add hV hW).symm⟩)
    (fun W V Φ _ hΦ h_le h_lim hW ↦ ⟨hI.mem_of_tendsto (fun n ↦ (hW n).1) hΦ h_le h_lim,
      (hI.tendstoUcp (fun n ↦ (hW n).1) hΦ h_le h_lim).aestronglyAdapted fun n ↦ (hW n).2⟩)
    hVS fun _ _ ↦ le_rfl).2
  refine (W.stronglyAdapted_integral (B := B) hX.stronglyAdapted_mk).aestronglyAdapted.congr ?_
  exact ((hI.congr_integrator hX.indist_mk).simple W).symm

end IsElementaryIntegralExtension

end TauCeti
