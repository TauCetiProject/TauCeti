/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Linearity of the stochastic integral in the integrator, and stopped integrators

Extensions of the elementary integral against two processes `X` and `Y` give extensions of the
elementary integral against `X + Y`, `X - Y`, `-X`, `c • X` and, for a random time `τ`, against the
stopped process `X^τ`: the integrals are added, subtracted, negated, multiplied by `c` and stopped
at `τ`.
By uniqueness of the extension on the predictable processes, *any* extension against `X + Y` is, up
to indistinguishability, the sum of any extensions against `X` and against `Y`, and similarly for
the other operations. So the integral `∫ B(V, dX)` is linear in the integrator, and
`∫ B(V, dX^τ) = (∫ B(V, dX))^τ`.

The random time `τ` need not be a stopping time, because the elementary integral commutes with
stopping at any random time and stopping is continuous for the convergence uniformly on compacts in
probability. Stopping the integrand, for which `τ` must be a stopping time, is treated in
`TauCeti.Probability.StochasticIntegral.Extension.Stopping`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.add_integrator`,
  `TauCeti.IsElementaryIntegralExtension.sub_integrator`,
  `TauCeti.IsElementaryIntegralExtension.neg_integrator`,
  `TauCeti.IsElementaryIntegralExtension.smul_integrator`,
  `TauCeti.IsElementaryIntegralExtension.stoppedProcess_integrator`: the extensions against
  `X + Y`, `X - Y`, `-X`, `c • X` and `X^τ`.
* `TauCeti.IsElementaryIntegralExtension.indist_add_integrator`,
  `TauCeti.IsElementaryIntegralExtension.indist_sub_integrator`,
  `TauCeti.IsElementaryIntegralExtension.indist_neg_integrator`,
  `TauCeti.IsElementaryIntegralExtension.indist_smul_integrator`,
  `TauCeti.IsElementaryIntegralExtension.indist_stoppedProcess_integrator`: the resulting
  identities between arbitrary extensions, on the predictable processes.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Integral/Linearity.lean`, declarations `stochIntegral_add_right`,
`stochIntegral_sub_right` and `stochIntegral_smul_right`, and file
`BrownianMotion/Integral/Stopping.lean`, declaration `ae_stochIntegral_stoppedProcess`, by Rémy
Degenne. They are about the integral built from a control process of the integrator; here the
extensions of the elementary integral are arbitrary. The proofs were written for this file from the
mathematics.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I J K : (ι → Ω → E) → ι → Ω → G} {S S' S'' : Set (ι → Ω → E)} {V : ι → Ω → E}

/-! ### Extensions for a new integrator -/

/-- The sum of extensions of the elementary integral against `X` and against `Y` is an extension of
the elementary integral against `X + Y`, on the intersection of the domains. -/
theorem add_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B Y 𝓕 P J S') :
    IsElementaryIntegralExtension B (X + Y) 𝓕 P (fun V ↦ I V + J V) (S ∩ S') where
  mem_simple W := ⟨hI.mem_simple W, hJ.mem_simple W⟩
  simple W := by
    rw [SimpleProcess.integral_add_right]
    exact (hI.simple W).add (hJ.simple W)
  add_mem hV hW := ⟨hI.add_mem hV.1 hW.1, hJ.add_mem hV.2 hW.2⟩
  add hV hW := by
    filter_upwards [hI.add hV.1 hW.1, hJ.add hV.2 hW.2] with ω h₁ h₂ t
    simp only [Pi.add_apply, h₁ t, h₂ t]
    abel
  smul_mem c hV := ⟨hI.smul_mem c hV.1, hJ.smul_mem c hV.2⟩
  smul c hV := by
    filter_upwards [hI.smul c hV.1, hJ.smul c hV.2] with ω h₁ h₂ t
    simp only [Pi.add_apply, Pi.smul_apply, h₁ t, h₂ t, smul_add]
  congr hV hW h := (hI.congr hV.1 hW.1 h).add (hJ.congr hV.2 hW.2 h)
  mem_of_tendsto hW hΦ h_le h_lim := ⟨hI.mem_of_tendsto (fun n ↦ (hW n).1) hΦ.1 h_le h_lim,
    hJ.mem_of_tendsto (fun n ↦ (hW n).2) hΦ.2 h_le h_lim⟩
  tendstoUcp hW hΦ h_le h_lim := (hI.tendstoUcp (fun n ↦ (hW n).1) hΦ.1 h_le h_lim).add
    (hJ.tendstoUcp (fun n ↦ (hW n).2) hΦ.2 h_le h_lim)

/-- Multiplying by `c` an extension of the elementary integral against `X` gives an extension of the
elementary integral against `c • X`, on the same domain. -/
theorem smul_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (c : ℝ) :
    IsElementaryIntegralExtension B (c • X) 𝓕 P (fun V ↦ c • I V) S where
  mem_simple := hI.mem_simple
  simple W := by
    rw [SimpleProcess.integral_smul_right]
    exact (hI.simple W).const_smul
  add_mem := hI.add_mem
  add hV hW := by simpa only [smul_add] using (hI.add hV hW).const_smul (c := c)
  smul_mem := hI.smul_mem
  smul a hV := by simpa only [smul_comm c a] using (hI.smul a hV).const_smul (c := c)
  congr hV hW h := (hI.congr hV hW h).const_smul
  mem_of_tendsto := hI.mem_of_tendsto
  tendstoUcp hW hΦ h_le h_lim := (hI.tendstoUcp hW hΦ h_le h_lim).const_smul c

/-- The opposite of an extension of the elementary integral against `X` is an extension of the
elementary integral against `-X`, on the same domain. -/
theorem neg_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S) :
    IsElementaryIntegralExtension B (-X) 𝓕 P (fun V ↦ -I V) S := by
  simpa only [neg_one_smul] using hI.smul_integrator (-1)

/-- The difference of extensions of the elementary integral against `X` and against `Y` is an
extension of the elementary integral against `X - Y`, on the intersection of the domains. -/
theorem sub_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B Y 𝓕 P J S') :
    IsElementaryIntegralExtension B (X - Y) 𝓕 P (fun V ↦ I V - J V) (S ∩ S') := by
  simpa only [← sub_eq_add_neg] using hI.add_integrator hJ.neg_integrator

/-- Stopping at a random time `τ` the integrals of an extension of the elementary integral against
`X` gives an extension of the elementary integral against the stopped process `X^τ`, on the same
domain. The random time need not be a stopping time, nor be measurable. -/
theorem stoppedProcess_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (τ : Ω → WithTop ι) :
    IsElementaryIntegralExtension B (stoppedProcess X τ) 𝓕 P (fun V ↦ stoppedProcess (I V) τ)
      S where
  mem_simple := hI.mem_simple
  simple W := by
    rw [← SimpleProcess.stoppedProcess_integral]
    exact (hI.simple W).stoppedProcess τ
  add_mem := hI.add_mem
  add hV hW := by simpa only [stoppedProcess_add] using (hI.add hV hW).stoppedProcess τ
  smul_mem := hI.smul_mem
  smul c hV := by simpa only [stoppedProcess_const_smul] using (hI.smul c hV).stoppedProcess τ
  congr hV hW h := (hI.congr hV hW h).stoppedProcess τ
  mem_of_tendsto := hI.mem_of_tendsto
  tendstoUcp hW hΦ h_le h_lim := (hI.tendstoUcp hW hΦ h_le h_lim).stoppedProcess τ

/-! ### Linearity and stopping, for arbitrary extensions -/

variable [(Filter.atTop : Filter ι).IsCountablyGenerated]

/-- **Additivity in the integrator**: on the predictable processes, every extension of the
elementary integral against `X + Y` is the sum of any extensions against `X` and against `Y`. -/
theorem indist_add_integrator (hK : IsElementaryIntegralExtension B (X + Y) 𝓕 P K S'')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B Y 𝓕 P J S') (hV : IsStronglyPredictable 𝓕 V)
    (hVK : V ∈ S'') (hVI : V ∈ S) (hVJ : V ∈ S') : K V ≡ᵐ[P] I V + J V :=
  hK.indist (hI.add_integrator hJ) hV hVK ⟨hVI, hVJ⟩

/-- **Subtraction in the integrator**: on the predictable processes, every extension of the
elementary integral against `X - Y` is the difference of any extensions against `X` and against
`Y`. -/
theorem indist_sub_integrator (hK : IsElementaryIntegralExtension B (X - Y) 𝓕 P K S'')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B Y 𝓕 P J S') (hV : IsStronglyPredictable 𝓕 V)
    (hVK : V ∈ S'') (hVI : V ∈ S) (hVJ : V ∈ S') : K V ≡ᵐ[P] I V - J V :=
  hK.indist (hI.sub_integrator hJ) hV hVK ⟨hVI, hVJ⟩

/-- **Negation of the integrator**: on the predictable processes, every extension of the elementary
integral against `-X` is the opposite of any extension against `X`. -/
theorem indist_neg_integrator (hJ : IsElementaryIntegralExtension B (-X) 𝓕 P J S')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : IsStronglyPredictable 𝓕 V)
    (hVJ : V ∈ S') (hVI : V ∈ S) : J V ≡ᵐ[P] -I V :=
  hJ.indist hI.neg_integrator hV hVJ hVI

/-- **Homogeneity in the integrator**: on the predictable processes, every extension of the
elementary integral against `c • X` is `c` times any extension against `X`. -/
theorem indist_smul_integrator {c : ℝ} (hJ : IsElementaryIntegralExtension B (c • X) 𝓕 P J S')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : IsStronglyPredictable 𝓕 V)
    (hVJ : V ∈ S') (hVI : V ∈ S) : J V ≡ᵐ[P] c • I V :=
  hJ.indist (hI.smul_integrator c) hV hVJ hVI

/-- **Stopping the integrator**: on the predictable processes, every extension of the elementary
integral against the stopped process `X^τ` is any extension against `X`, stopped at `τ`. The random
time `τ` need not be a stopping time. -/
theorem indist_stoppedProcess_integrator {τ : Ω → WithTop ι}
    (hJ : IsElementaryIntegralExtension B (stoppedProcess X τ) 𝓕 P J S')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : IsStronglyPredictable 𝓕 V)
    (hVJ : V ∈ S') (hVI : V ∈ S) : J V ≡ᵐ[P] stoppedProcess (I V) τ :=
  hJ.indist (hI.stoppedProcess_integrator τ) hV hVJ hVI

end TauCeti.IsElementaryIntegralExtension
