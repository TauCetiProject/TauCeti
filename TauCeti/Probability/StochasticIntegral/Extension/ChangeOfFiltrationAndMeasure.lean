/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.AEStronglyAdapted
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.SimpleProcess.DominatedInduction

/-!
# Changes of filtration and of measure for the stochastic integral

This file compares extensions of the elementary integral against the same process `X`
(`TauCeti.IsElementaryIntegralExtension`), linear maps which satisfy the dominated convergence
theorem, for two filtrations or under two measures. The integrals of a process `V` which belongs to
both domains are the same for two filtrations if `V` is predictable for a common smaller filtration.
The integral of a predictable process depends on the measure only through its null sets. The
comparisons impose no condition on the integrator, and none on the filtrations beyond their
inclusions.

* **Filtrations.** If `𝓖 ≤ 𝓕`, an extension of the elementary integral for `𝓕` is one for `𝓖`,
  with the same integrals and the same domain. By uniqueness of the extensions, the integrals for
  `𝓖` and for `𝓕` of a `𝓖`-predictable process which belongs to both domains are indistinguishable.
  Moreover, if the process of the increments `X t - X ⊥` of the integrator is indistinguishable from
  a process strongly adapted to `𝓖`, then so is the integral for `𝓕` of a `𝓖`-predictable process.
* **Measures.** If `Q ≪ P`, the integrals under `P` and under `Q` of a predictable process which
  belongs to both domains are `Q`-indistinguishable. If moreover `P ≪ Q` and `Q` is finite, an
  extension of the elementary integral under `P` is one under `Q`.

An extension remains one for a smaller filtration, and under an equivalent finite measure, for every
linearly ordered time index with a least element. The comparisons of two integrals and the
adaptedness of the integral assume in addition that the time index has a countable cofinal sequence,
as the uniqueness of the extensions does. The adaptedness also assumes that the space `G` in which
the integral takes its values is complete.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.of_le`,
  `TauCeti.IsElementaryIntegralExtension.indist_of_le`: an extension of the elementary integral
  remains one for a smaller filtration, and the integrals for two filtrations of a process of both
  domains are indistinguishable if the process is predictable for a common smaller filtration and
  the time index has a countable cofinal sequence.
* `TauCeti.IsElementaryIntegralExtension.congr_measure`,
  `TauCeti.IsElementaryIntegralExtension.indist_of_absolutelyContinuous`: an extension of the
  elementary integral remains one under an equivalent finite measure, and the integrals under two
  measures of a predictable process of both domains are indistinguishable for every measure which is
  absolutely continuous with respect to both, if the time index has a countable cofinal sequence.
* `TauCeti.IsElementaryIntegralExtension.aestronglyAdapted`: if the increments from `⊥` of the
  integrator are indistinguishable from a strongly adapted process, then so is the integral of a
  predictable process, if the time index has a countable cofinal sequence and the integral takes its
  values in a complete space.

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

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 𝓕' 𝓖 : Filtration ι mΩ} {P P' Q : Measure Ω} {I J : (ι → Ω → E) → ι → Ω → G}
  {S S' : Set (ι → Ω → E)} {V : ι → Ω → E}

/-! ### Extensions of the elementary integral -/

namespace IsElementaryIntegralExtension

/-- **Changes of filtration**: an extension of the elementary integral for a filtration `𝓕` is an
extension of the elementary integral for every smaller filtration, with the same domain. The domain
may contain processes which are not predictable for the smaller filtration. -/
theorem of_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (h : 𝓖 ≤ 𝓕) :
    IsElementaryIntegralExtension B X 𝓖 P I S where
  __ := hI
  mem_simple V := by simpa only [SimpleProcess.coe_ofLE] using hI.mem_simple (V.ofLE h)
  simple V := by
    simpa only [SimpleProcess.coe_ofLE, SimpleProcess.integral_ofLE] using hI.simple (V.ofLE h)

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
filtration `𝓖`, for instance `𝓖 = 𝓕'` if `𝓕' ≤ 𝓕`. The time index is assumed to have a countable
cofinal sequence. -/
theorem indist_of_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B X 𝓕' P J S') (h𝓕 : 𝓖 ≤ 𝓕) (h𝓕' : 𝓖 ≤ 𝓕')
    (hV : IsStronglyPredictable 𝓖 V) (hVS : V ∈ S) (hVS' : V ∈ S') : I V ≡ᵐ[P] J V :=
  (hI.of_le h𝓕).indist (hJ.of_le h𝓕') hV hVS hVS'

/-- **The integral does not depend on the measure**: let `I` and `J` be extensions of the elementary
integral against `X` under two measures `P` and `P'`. They agree, up to `Q`-indistinguishability, on
the predictable processes of both domains, for every measure `Q` which is absolutely continuous with
respect to `P` and `P'`, for instance `Q = P'` if `P' ≪ P`. The time index is assumed to have a
countable cofinal sequence. -/
theorem indist_of_absolutelyContinuous (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B X 𝓕 P' J S') (hP : Q ≪ P) (hP' : Q ≪ P')
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hVS' : V ∈ S') : I V ≡ᵐ[Q] J V :=
  (hI.ae_forall_apply_eq_of_sub_bot hJ hP hP' hV hVS hVS').mono fun _ h t ↦ h t fun _ _ ↦ rfl

/-- **The integral is adapted, up to indistinguishability**: let `𝓖` be a filtration smaller than
the filtration `𝓕` of the integral, for instance `𝓖 = 𝓕`, and let `V` be a `𝓖`-predictable process
of the domain. If the process of the increments `X t - X ⊥` of the integrator is indistinguishable
from a process strongly adapted to `𝓖`, then so is the integral of `V` for `𝓕`. The time index is
assumed to have a countable cofinal sequence and the space `G` of the values of the integral to be
complete. The filtrations need not be complete.

The condition on the increments holds if `X` itself is indistinguishable from a process strongly
adapted to `𝓖`, by `TauCeti.AEStronglyAdapted.sub_bot`. -/
theorem aestronglyAdapted [CompleteSpace G] (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (h : 𝓖 ≤ 𝓕) (hX : AEStronglyAdapted (fun t ω ↦ X t ω - X ⊥ ω) 𝓖 P)
    (hV : IsStronglyPredictable 𝓖 V) (hVS : V ∈ S) : AEStronglyAdapted (I V) 𝓖 P := by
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
  filter_upwards [hI.simple W, hX.indist_mk] with ω hω hXω t
  rw [hω t, ← W.integral_sub_const_right X (X ⊥)]
  exact W.integral_apply_congr fun s _ ↦ (hXω s).symm

end IsElementaryIntegralExtension

end TauCeti
