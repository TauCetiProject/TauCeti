/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.Analysis.PDE.Incompressible.Yudovich
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Displacement
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Flow
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Radial
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Dynamics.Flow.Forward
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.UniformLimit

/-!
# Existence of Yudovich solutions

For an initial vorticity `ω₀ ∈ L¹ ∩ L^∞` of an oriented Euclidean plane, with `∫ |ω₀| ≤ A` and
`|ω₀| ≤ M` almost everywhere, there is a Yudovich solution of the two-dimensional Euler equations
(`Orientation.IsYudovichSolution`) on `[a, b)` for every `b`, from any initial time `a`
(`Orientation.exists_isYudovichSolution`). It is Lagrangian: `ω t = ω₀ ∘ (φ t)⁻¹`, where `φ` is
the flow of its own velocity `u t = ω t ⋆ K` and each `φ t` is an area-preserving homeomorphism.
Hence `∫ |ω t| ≤ A`, `|ω t| ≤ M`, and the distribution and every `Lᵖ` norm of `ω t` are those of
`ω₀`. A radial vorticity is a stationary solution
(`Orientation.isYudovichSolution_const_of_radial`).

## The construction

The solution is the limit of a Picard iteration on flows (Marchioro–Pulvirenti, Chapter 2,
Theorem 3.1). Start from the identity maps `φ⁰ t = id`. Given area-preserving maps `φⁿ t` that
start at the identity and move points at speed at most `V = √(2 A M / π)`, the vorticity
`ωⁿ t = ω₀ ∘ (φⁿ t)⁻¹` has a velocity `ωⁿ t ⋆ K` that is bounded by `V`, log-Lipschitz with
constant `7 (A + M)` and continuous in time, so it has a flow `φⁿ⁺¹`
(`TauCeti.exists_forall_isFlowOn_of_logLipschitzWith`), whose time maps are again area-preserving
homeomorphisms.

Let `ρ_N(t)` be the largest distance `‖φⁿ s x - φᵐ s x‖` over `n, m ≥ N`, `s ∈ [a, t]` and all
`x`. The displacement estimate
(`Orientation.norm_convolution_biotSavartKernel_sub_le_of_dist_le`) bounds the difference of the
velocities of two iterates by `7 (A + M) ℓ(δ)` when their maps differ by at most `δ`, with
`ℓ(r) = r (1 + log⁺ r⁻¹)`. Comparing the trajectories of two flows then gives
`ρ_{N+1}(t) ≤ 14 (A + M) ∫ₐᵗ ℓ(ρ_N)`. The decreasing limit `r = inf_N ρ_N` satisfies
`r(t) ≤ 14 (A + M) ∫ₐᵗ ℓ(r)`, and Osgood's lemma (`eqOn_zero_of_le_integral_mul_one_add_posLog_inv`)
applied to the right-hand side gives `r = 0`. So the flows and their velocities converge uniformly
on `[a, t] × E`. The limit field is bounded, log-Lipschitz and continuous in time; the flows of
the iterates converge to its flow `φ` (`TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`),
whose time maps are therefore area-preserving
(`MeasureTheory.MeasurePreserving.of_tendstoUniformly`). The displacement estimate identifies the
limit field with the velocity of `ω₀ ∘ (φ t)⁻¹`, and `Orientation.isYudovichSolution_of_isFlowOn`
shows that this Lagrangian vorticity is a Yudovich solution.

## References

* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, Zh. Vychisl. Mat. i
  Mat. Fiz. 3 (1963), 1032–1066.
* C. Marchioro, M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer, 1994, Chapter 2, §3.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2, Theorem 8.1.
-/

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Real
open scoped Convolution ENNReal NNReal Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-! ### The log-Lipschitz modulus `ℓ(r) = r (1 + log⁺ r⁻¹)` -/

/-- The modulus `ℓ(r) = r (1 + log⁺ r⁻¹)` is monotone on `[0, ∞)`. -/
lemma mul_one_add_posLog_inv_mono {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') :
    r * (1 + log⁺ r⁻¹) ≤ r' * (1 + log⁺ r'⁻¹) := by
  simpa only [one_div] using mul_one_add_posLog_div_mono hr h zero_le_one le_rfl

/-- The modulus `ℓ` is continuous on `[0, ∞)`. -/
lemma tendsto_mul_one_add_posLog_inv {ι : Type*} {l : Filter ι} {f : ι → ℝ} {r : ℝ}
    (hf : Tendsto f l (𝓝 r)) (h0 : ∀ᶠ i in l, 0 ≤ f i) (hr : 0 ≤ r) :
    Tendsto (fun i ↦ f i * (1 + log⁺ (f i)⁻¹)) l (𝓝 (r * (1 + log⁺ r⁻¹))) :=
  (continuousOn_mul_one_add_posLog_inv r hr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, h0⟩)

/-! ### The largest distance between late iterates -/

section Rho

variable {X : Type*} [PseudoMetricSpace X] {a : ℝ}

variable (a) in
/-- `rho a Φ N t` is the largest distance, at times in `[a, t]`, between the maps `Φ n` and `Φ m`
with `n, m ≥ N`. -/
def rho (Φ : ℕ → ℝ → X → X) (N : ℕ) (t : ℝ) : ℝ :=
  ⨆ p : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} × Icc a t × X,
    dist (Φ p.1.val.1 p.2.1 p.2.2) (Φ p.1.val.2 p.2.1 p.2.2)

variable {Φ : ℕ → ℝ → X → X} {V : ℝ}

lemma rho_nonneg (N : ℕ) (t : ℝ) : 0 ≤ rho a Φ N t :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

lemma rho_le_of_forall {N : ℕ} {t B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n m, N ≤ n → N ≤ m → ∀ s ∈ Icc a t, ∀ x, dist (Φ n s x) (Φ m s x) ≤ B) :
    rho a Φ N t ≤ B :=
  Real.iSup_le (fun p ↦ h _ _ p.1.property.1 p.1.property.2 _ p.2.1.property _) hB

variable (hV : 0 ≤ V) (hΦ : ∀ n, ∀ s ∈ Ici a, ∀ x, dist (Φ n s x) x ≤ V * (s - a))
include hV hΦ

lemma dist_le_two_mul {n m : ℕ} {s t : ℝ} (hs : s ∈ Icc a t) (x : X) :
    dist (Φ n s x) (Φ m s x) ≤ 2 * (V * (t - a)) := by
  have h₁ := hΦ n s hs.1 x
  have h₂ := hΦ m s hs.1 x
  have h₃ : V * (s - a) ≤ V * (t - a) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hV
  linarith [dist_triangle_right (Φ n s x) (Φ m s x) x]

lemma dist_le_rho {N n m : ℕ} (hn : N ≤ n) (hm : N ≤ m) {s t : ℝ} (hs : s ∈ Icc a t) (x : X) :
    dist (Φ n s x) (Φ m s x) ≤ rho a Φ N t := by
  refine le_ciSup (f := fun p : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} × Icc a t × X ↦
    dist (Φ p.1.val.1 p.2.1 p.2.2) (Φ p.1.val.2 p.2.1 p.2.2)) ⟨2 * (V * (t - a)), ?_⟩
    (⟨⟨(n, m), hn, hm⟩, ⟨s, hs⟩, x⟩ : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} × Icc a t × X)
  rintro _ ⟨⟨⟨⟨n', m'⟩, -⟩, ⟨s', hs'⟩, x'⟩, rfl⟩
  exact dist_le_two_mul hV hΦ hs' x'

lemma rho_le (N : ℕ) {t : ℝ} (ht : a ≤ t) : rho a Φ N t ≤ 2 * (V * (t - a)) :=
  rho_le_of_forall (by nlinarith) fun _ _ _ _ _ hs x ↦ dist_le_two_mul hV hΦ hs x

lemma monotone_rho (N : ℕ) : Monotone (rho a Φ N) := fun _ _ htt' ↦
  rho_le_of_forall (rho_nonneg _ _) fun _ _ hn hm _ hs x ↦
    dist_le_rho hV hΦ hn hm ⟨hs.1, hs.2.trans htt'⟩ x

lemma antitone_rho (t : ℝ) : Antitone (rho a Φ · t) := fun _ _ hNN' ↦
  rho_le_of_forall (rho_nonneg _ _) fun _ _ hn hm _ hs x ↦
    dist_le_rho hV hΦ (hNN'.trans hn) (hNN'.trans hm) hs x

lemma monotone_rho_mul (N : ℕ) :
    Monotone fun s ↦ rho a Φ N s * (1 + log⁺ (rho a Φ N s)⁻¹) := fun _ _ h ↦
  mul_one_add_posLog_inv_mono (rho_nonneg _ _) (monotone_rho hV hΦ N h)

end Rho

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω₀ : E → ℝ} {A M a : ℝ}

/-! ### Vorticities carried by area-preserving maps -/

/-- A vorticity history `ω` carried from `ω₀` by area-preserving maps `φ t`, `t ≥ a`, that start
at the identity and move points at speed at most `√(2 A M / π)`: the data of one step of the
Picard iteration. -/
structure IsCarried (ω₀ : E → ℝ) (A M a : ℝ) (ω : ℝ → E → ℝ) (φ : ℝ → E → E) :
    Prop where
  /-- Each vorticity is integrable. -/
  integrable : ∀ s ∈ Ici a, Integrable (ω s)
  /-- The `L¹` bound. -/
  integral_le : ∀ s ∈ Ici a, ∫ y, ‖ω s y‖ ≤ A
  /-- The `L^∞` bound. -/
  ae_le : ∀ s ∈ Ici a, ∀ᵐ y, ‖ω s y‖ ≤ M
  /-- The maps preserve area. -/
  measurePreserving : ∀ s ∈ Ici a, MeasurePreserving (φ s)
  /-- The maps carry `ω₀` to `ω s`. -/
  comp_ae_eq : ∀ s ∈ Ici a, ω s ∘ φ s =ᵐ[volume] ω₀
  /-- The maps start at the identity. -/
  initial : ∀ x, φ a x = x
  /-- The maps are Lipschitz in time. -/
  dist_le : ∀ s ∈ Ici a, ∀ t ∈ Ici a, ∀ x, dist (φ s x) (φ t x) ≤ √(2 * A * M / π) * |s - t|

variable {o} {ω : ℝ → E → ℝ} {φ ψ : ℝ → E → E}

/-- A family of area-preserving homeomorphisms `ψ t`, `t ≥ a`, that starts at the identity and is
Lipschitz in time carries `ω₀` to `ω₀ ∘ (ψ t)⁻¹`. -/
lemma isCarried_comp_invFun (hω₀ : Integrable ω₀) (hA : ∫ y, ‖ω₀ y‖ ≤ A)
    (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M) (hψa : ∀ x, ψ a x = x)
    (he : ∀ t ∈ Ici a, ∃ e : E ≃ₜ E, (e : E → E) = ψ t ∧ MeasurePreserving e)
    (hdist : ∀ s ∈ Ici a, ∀ t ∈ Ici a, ∀ x, dist (ψ s x) (ψ t x) ≤ √(2 * A * M / π) * |s - t|) :
    IsCarried ω₀ A M a (fun t ↦ ω₀ ∘ invFun (ψ t)) ψ := by
  have key (t : ℝ) (ht : t ∈ Ici a) : ∃ e : E ≃ₜ E, (e : E → E) = ψ t ∧ MeasurePreserving e ∧
      MeasurePreserving e.symm ∧ invFun (ψ t) = e.symm := by
    obtain ⟨e, he, hmp⟩ := he t ht
    refine ⟨e, he, hmp, ?_, ?_⟩
    · simpa using MeasurePreserving.symm e.toMeasurableEquiv (by simpa using hmp)
    · rw [← he]
      funext y
      exact e.injective (by rw [invFun_eq (e.surjective y), e.apply_symm_apply])
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, hψa, hdist⟩
  · obtain ⟨e, -, -, hmp, hinv⟩ := key t ht
    rw [hinv]
    exact (hmp.integrable_comp hω₀.aestronglyMeasurable).2 hω₀
  · obtain ⟨e, -, -, hmp, hinv⟩ := key t ht
    simp only [hinv]
    change ∫ y, ‖ω₀ (e.symm y)‖ ≤ A
    rwa [hmp.integral_comp e.symm.measurableEmbedding fun y ↦ ‖ω₀ y‖]
  · obtain ⟨e, -, -, hmp, hinv⟩ := key t ht
    simpa only [hinv, Function.comp_apply] using hmp.quasiMeasurePreserving.ae hM
  · obtain ⟨e, he, hmp, -⟩ := key t ht
    rwa [← he]
  · obtain ⟨e, he, -, -⟩ := key t ht
    refine ae_of_all _ fun x ↦ ?_
    simp only [Function.comp_apply, leftInverse_invFun (he ▸ e.injective) x]

namespace IsCarried

variable (h : IsCarried ω₀ A M a ω φ)
include h

lemma ae_eq_initial : ω a =ᵐ[volume] ω₀ := by
  simpa [show φ a = id from funext h.initial] using h.comp_ae_eq a le_rfl

lemma integrable_initial : Integrable ω₀ :=
  (h.integrable a le_rfl).congr h.ae_eq_initial

lemma integral_initial_le : ∫ y, ‖ω₀ y‖ ≤ A :=
  (integral_congr_ae (h.ae_eq_initial.symm.fun_comp norm)).trans_le (h.integral_le a le_rfl)

lemma ae_initial_le : ∀ᵐ y, ‖ω₀ y‖ ≤ M := by
  filter_upwards [h.ae_eq_initial, h.ae_le a le_rfl] with y h₁ h₂
  rwa [← h₁]

lemma nonneg_M : 0 ≤ M :=
  nonneg_of_ae_abs_le (h.ae_le a le_rfl)

/-- The velocities are log-Lipschitz with constant `7 (A + M)` at every scale. -/
lemma norm_sub_le {s : ℝ} (hs : s ∈ Ici a) (p q : E) :
    ‖(ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p - (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) q‖ ≤
      7 * (A + M) * (dist p q * (1 + log⁺ (dist p q)⁻¹)) :=
  (o.norm_convolution_biotSavartKernel_sub_le (h.integrable s hs) (h.ae_le s hs) p q).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.integral_le s hs])
      (mul_one_add_posLog_inv_nonneg dist_nonneg))

lemma logLipschitzWith {s : ℝ} (hs : s ∈ Ici a) :
    LogLipschitzWith (7 * (A + M)).toNNReal (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
  (o.logLipschitzWith_convolution_biotSavartKernel (h.integrable s hs) (h.ae_le s hs)).weaken
    (Real.toNNReal_le_toNNReal (by linarith [h.integral_le s hs]))

/-- The velocities are bounded by `√(2 A M / π)`. -/
lemma norm_le {s : ℝ} (hs : s ∈ Ici a) (y : E) :
    ‖(ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤ √(2 * A * M / π) :=
  (o.norm_convolution_biotSavartKernel_le (h.integrable s hs) (h.ae_le s hs) y).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [h.integral_le s hs]) h.nonneg_M) pi_pos.le))

/-- **Displacement estimate.** The velocities of two carried histories differ by at most
`7 (A + M) ℓ(δ)` at times when their maps differ by at most `δ`. -/
lemma norm_sub_le_of_dist_le {ω' : ℝ → E → ℝ} {φ' : ℝ → E → E}
    (h' : IsCarried ω₀ A M a ω' φ') {s s' δ : ℝ} (hs : s ∈ Ici a) (hs' : s' ∈ Ici a)
    (hδ : ∀ x, dist (φ s x) (φ' s' x) ≤ δ) (y : E) :
    ‖(ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y - (ω' s' ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤
      7 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) :=
  o.norm_convolution_biotSavartKernel_sub_le_of_dist_le (h.measurePreserving s hs)
    (h'.measurePreserving s' hs') (h.integrable s hs) (h'.integrable s' hs')
    (h.integral_le s hs) (h.ae_le s hs) (h'.ae_le s' hs') (h.comp_ae_eq s hs)
    (h'.comp_ae_eq s' hs') hδ y

/-- The velocities are continuous in time. -/
lemma continuousOn (y : E) :
    ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y) (Ici a) := by
  intro s₀ hs₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s ↦ √(2 * A * M / π) * |s - s₀|) (𝓝[Ici a] s₀) (𝓝 0) := by
    have hc : Continuous fun s ↦ √(2 * A * M / π) * |s - s₀| := by fun_prop
    simpa using (hc.tendsto s₀).mono_left nhdsWithin_le_nhds
  have hℓ := (tendsto_mul_one_add_posLog_inv hlim
    (.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) le_rfl).const_mul
      (7 * (A + M))
  rw [zero_mul, mul_zero] at hℓ
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hℓ
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.norm_sub_le_of_dist_le (o := o) h hs hs₀ (fun x ↦ h.dist_le s hs s₀ hs₀ x) y

lemma continuousOn_Icc (b : ℝ) (y : E) :
    ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y) (Icc a b) :=
  (h.continuousOn y).mono Icc_subset_Ici_self

/-- The velocity has a flow on every interval `[a, b]`. -/
lemma exists_isFlowOn :
    ∃ ψ : ℝ → E → E, ∀ b, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b :=
  exists_forall_isFlowOn_of_logLipschitzWith h.continuousOn fun _ hs ↦ h.logLipschitzWith hs

variable (hψ : ∀ b, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b)
include hψ

/-- The time maps of the flow are area-preserving homeomorphisms. -/
lemma exists_homeomorph {t : ℝ} (ht : t ∈ Ici a) :
    ∃ e : E ≃ₜ E, (e : E → E) = ψ t ∧ MeasurePreserving e := by
  obtain ⟨e, he, -⟩ := (hψ t).exists_homeomorph_of_logLipschitzWith (h.continuousOn_Icc t)
    (fun s hs ↦ h.logLipschitzWith hs.1) ⟨ht, le_rfl⟩
  refine ⟨e, he, ?_⟩
  rw [he]
  exact o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel
    (fun s hs ↦ h.integrable s hs.1) (fun s hs ↦ h.integral_le s hs.1)
    (fun s hs ↦ h.ae_le s hs.1) (h.continuousOn_Icc t) (hψ t) ⟨ht, le_rfl⟩

/-- **One step of the Picard iteration.** The flow of the velocity of a carried history carries
`ω₀` again. -/
lemma isCarried_flow : IsCarried ω₀ A M a (fun t ↦ ω₀ ∘ invFun (ψ t)) ψ :=
  isCarried_comp_invFun h.integrable_initial h.integral_initial_le h.ae_initial_le (hψ a).initial
    (fun _ ht ↦ h.exists_homeomorph hψ ht) fun s hs t ht x ↦
      (hψ (max s t)).dist_le_mul (fun _ hr y ↦ h.norm_le hr.1 y)
        ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩ x

end IsCarried

/-! ### The Picard iteration -/

/-- The constant history `ω₀`, carried by the identity. -/
lemma isCarried_const (hω₀ : Integrable ω₀) (hA : ∫ y, ‖ω₀ y‖ ≤ A) (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M) :
    IsCarried ω₀ A M a (fun _ ↦ ω₀) (fun _ ↦ id) where
  integrable _ _ := hω₀
  integral_le _ _ := hA
  ae_le _ _ := hM
  measurePreserving _ _ := .id volume
  comp_ae_eq _ _ := .rfl
  initial _ := rfl
  dist_le _ _ _ _ x := by
    rw [id, dist_self]
    positivity

open Classical in
variable (o ω₀ A M a) in
/-- One step of the Picard iteration: the flow of the velocity of a carried history, with the
vorticity it carries. A history that is not carried is left as it is. -/
def picardStep (p : (ℝ → E → ℝ) × (ℝ → E → E)) : (ℝ → E → ℝ) × (ℝ → E → E) :=
  if h : IsCarried ω₀ A M a p.1 p.2 then
    (fun t ↦ ω₀ ∘ invFun ((h.exists_isFlowOn (o := o)).choose t),
      (h.exists_isFlowOn (o := o)).choose)
  else p

variable (o ω₀ A M a) in
/-- The Picard iterates, starting from the constant history. -/
def picard (n : ℕ) : (ℝ → E → ℝ) × (ℝ → E → E) :=
  (picardStep o ω₀ A M a)^[n] (fun _ ↦ ω₀, fun _ ↦ id)

lemma picard_succ (n : ℕ) :
    picard o ω₀ A M a (n + 1) = picardStep o ω₀ A M a (picard o ω₀ A M a n) :=
  iterate_succ_apply' _ _ _

variable (o ω₀ A M a) in
/-- The maps of the Picard iterates. -/
def picardMap (n : ℕ) : ℝ → E → E :=
  (picard o ω₀ A M a n).2

section Picard

variable (hω₀ : Integrable ω₀) (hA : ∫ y, ‖ω₀ y‖ ≤ A) (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M)
include hω₀ hA hM

lemma isCarried_picard (n : ℕ) :
    IsCarried ω₀ A M a (picard o ω₀ A M a n).1 (picard o ω₀ A M a n).2 := by
  induction n with
  | zero => exact isCarried_const hω₀ hA hM
  | succ n ih =>
    rw [picard_succ, picardStep, dite_eq_left_of_eq_true (eq_true ih)]
    exact ih.isCarried_flow ih.exists_isFlowOn.choose_spec

lemma isFlowOn_picard (n : ℕ) (b : ℝ) :
    IsFlowOn (fun s ↦ (picard o ω₀ A M a n).1 s ⋆[lsmul ℝ ℝ] o.biotSavartKernel)
      (picard o ω₀ A M a (n + 1)).2 a b := by
  rw [picard_succ, picardStep, dite_eq_left_of_eq_true (eq_true (isCarried_picard hω₀ hA hM n))]
  exact (isCarried_picard hω₀ hA hM n).exists_isFlowOn.choose_spec b

end Picard


/-! ### Convergence of the iteration -/

/-- **The basic estimate of the iteration.** Let `ψ₁` and `ψ₂` be flows of the velocities of two
carried histories. If at each time `s ∈ [a, t]` the flows differ by at most `D s` and the carrying
maps by at most `D' s`, then the flows differ at time `t` by at most
`∫ₐᵗ 7 (A + M) (ℓ(D s) + ℓ(D' s)) ds`. -/
lemma IsCarried.dist_le_integral {ω₁ ω₂ : ℝ → E → ℝ} {φ₁ φ₂ ψ₁ ψ₂ : ℝ → E → E}
    (h₁ : IsCarried ω₀ A M a ω₁ φ₁) (h₂ : IsCarried ω₀ A M a ω₂ φ₂)
    (hψ₁ : ∀ b, IsFlowOn (fun s ↦ ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ₁ a b)
    (hψ₂ : ∀ b, IsFlowOn (fun s ↦ ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ₂ a b)
    {D D' : ℝ → ℝ} (hD : Monotone fun s ↦ D s * (1 + log⁺ (D s)⁻¹))
    (hD' : Monotone fun s ↦ D' s * (1 + log⁺ (D' s)⁻¹)) {t : ℝ} (ht : a ≤ t)
    (hψ : ∀ s ∈ Icc a t, ∀ x, dist (ψ₁ s x) (ψ₂ s x) ≤ D s)
    (hφ : ∀ s ∈ Icc a t, ∀ x, dist (φ₁ s x) (φ₂ s x) ≤ D' s) (x : E) :
    dist (ψ₁ t x) (ψ₂ t x) ≤ ∫ s in a..t,
      7 * (A + M) * (D s * (1 + log⁺ (D s)⁻¹) + D' s * (1 + log⁺ (D' s)⁻¹)) := by
  have hc0 : 0 ≤ 7 * (A + M) := by
    linarith [h₁.nonneg_M,
      (integral_nonneg fun _ ↦ norm_nonneg _).trans (h₁.integral_le a le_rfl)]
  have hc {ω : ℝ → E → ℝ} {φ ψ : ℝ → E → E} (h : IsCarried ω₀ A M a ω φ)
      (hψ : ∀ b, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b) :
      ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (ψ s x)) (Icc a t) :=
    (LogLipschitzWith.continuousOn_uncurry (fun s (hs : s ∈ Icc a t) ↦ h.logLipschitzWith hs.1)
      (h.continuousOn_Icc t)).comp
        (continuousOn_id.prodMk ((hψ t).isIntegralCurveOn x).continuousOn)
        fun s hs ↦ ⟨hs, mem_univ _⟩
  have hsub := (hc h₁ hψ₁).sub (hc h₂ hψ₂)
  refine ((hψ₁ t).dist_le_integral_norm_sub (hψ₂ t) hsub ⟨ht, le_rfl⟩).trans <|
    intervalIntegral.integral_mono_on ht (hsub.norm.intervalIntegrable_of_Icc ht)
      (Monotone.intervalIntegrable fun r r' hr ↦
        mul_le_mul_of_nonneg_left (add_le_add (hD hr) (hD' hr)) hc0) fun s hs ↦ ?_
  calc _ ≤ ‖(ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (ψ₁ s x) -
          (ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (ψ₂ s x)‖ +
        ‖(ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (ψ₂ s x) -
          (ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (ψ₂ s x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 7 * (A + M) * (dist (ψ₁ s x) (ψ₂ s x) * (1 + log⁺ (dist (ψ₁ s x) (ψ₂ s x))⁻¹)) +
        7 * (A + M) * (D' s * (1 + log⁺ (D' s)⁻¹)) :=
      add_le_add (h₁.norm_sub_le hs.1 _ _) (h₁.norm_sub_le_of_dist_le h₂ hs.1 hs.1 (hφ s hs) _)
    _ ≤ 7 * (A + M) * (D s * (1 + log⁺ (D s)⁻¹)) +
        7 * (A + M) * (D' s * (1 + log⁺ (D' s)⁻¹)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_one_add_posLog_inv_mono dist_nonneg (hψ s hs x)) hc0) le_rfl
    _ = _ := by ring

section Convergence

variable (hω₀ : Integrable ω₀) (hA : ∫ y, ‖ω₀ y‖ ≤ A) (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M)
include hω₀ hA hM

lemma dist_picard_le (n : ℕ) {s : ℝ} (hs : s ∈ Ici a) (x : E) :
    dist (picardMap o ω₀ A M a n s x) x ≤ √(2 * A * M / π) * (s - a) := by
  have h := (isCarried_picard (o := o) hω₀ hA hM n).dist_le s hs a le_rfl x
  rwa [(isCarried_picard (o := o) hω₀ hA hM n).initial, abs_of_nonneg (sub_nonneg.2 hs)] at h

/-- **The recursive estimate.** `ρ_{N+1}(t) ≤ ∫ₐᵗ 14 (A + M) ℓ(ρ_N(s)) ds`. -/
lemma rho_succ_le (N : ℕ) {t : ℝ} (ht : a ≤ t) :
    rho a (picardMap o ω₀ A M a) (N + 1) t ≤ ∫ s in a..t, 2 * (7 * (A + M)) *
      (rho a (picardMap o ω₀ A M a) N s * (1 + log⁺ (rho a (picardMap o ω₀ A M a) N s)⁻¹)) := by
  have hV := Real.sqrt_nonneg (2 * A * M / π)
  have hΦ := dist_picard_le (o := o) (a := a) hω₀ hA hM
  have hc0 : 0 ≤ 7 * (A + M) := by
    linarith [nonneg_of_ae_abs_le hM, (integral_nonneg fun _ ↦ norm_nonneg _).trans hA]
  have hmono := monotone_rho_mul hV hΦ
  set R := rho a (picardMap o ω₀ A M a)
  set g : ℝ → ℝ := fun s ↦ 7 * (A + M) *
    (R (N + 1) s * (1 + log⁺ (R (N + 1) s)⁻¹) + R N s * (1 + log⁺ (R N s)⁻¹))
  have hint (b : ℝ) : IntervalIntegrable g volume a b :=
    (((hmono (N + 1)).add (hmono N)).const_mul hc0).intervalIntegrable
  have hnn (s : ℝ) : 0 ≤ g s :=
    mul_nonneg hc0 (add_nonneg (mul_one_add_posLog_inv_nonneg (rho_nonneg _ _))
      (mul_one_add_posLog_inv_nonneg (rho_nonneg _ _)))
  calc R (N + 1) t ≤ ∫ s in a..t, g s := by
        refine rho_le_of_forall (intervalIntegral.integral_nonneg ht fun s _ ↦ hnn s)
          fun n m hn hm s hs x ↦ ?_
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        refine ((isCarried_picard hω₀ hA hM n).dist_le_integral (isCarried_picard hω₀ hA hM m)
          (isFlowOn_picard hω₀ hA hM n) (isFlowOn_picard hω₀ hA hM m)
          (D := R (N + 1)) (D' := R N) (hmono (N + 1)) (hmono N) hs.1
          (fun r hr y ↦ dist_le_rho hV hΦ hn hm ⟨hr.1, le_rfl⟩ y)
          (fun r hr y ↦ dist_le_rho hV hΦ (by omega) (by omega) ⟨hr.1, le_rfl⟩ y) x).trans ?_
        exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ hnn) (hint t)
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on ht (hint t)
          ((hmono N).const_mul (by positivity)).intervalIntegrable fun s _ ↦ ?_
        have := mul_le_mul_of_nonneg_left (mul_one_add_posLog_inv_mono (rho_nonneg _ _)
          (antitone_rho hV hΦ s (Nat.le_succ N))) hc0
        simp only [g]
        linarith

/-- The limit `r = inf_N ρ_N` of the largest distances satisfies `r t ≤ ∫ₐᵗ 14 (A + M) ℓ(r)`,
by dominated convergence in the recursive estimate. -/
lemma iInf_rho_le_integral {t : ℝ} (ht : a ≤ t) :
    ⨅ N, rho a (picardMap o ω₀ A M a) N t ≤ ∫ s in a..t, 2 * (7 * (A + M)) *
      ((⨅ N, rho a (picardMap o ω₀ A M a) N s) *
        (1 + log⁺ (⨅ N, rho a (picardMap o ω₀ A M a) N s)⁻¹)) := by
  have hV := Real.sqrt_nonneg (2 * A * M / π)
  have hΦ := dist_picard_le (o := o) (a := a) hω₀ hA hM
  have hc0 : 0 ≤ 2 * (7 * (A + M)) := by
    linarith [nonneg_of_ae_abs_le hM, (integral_nonneg fun _ ↦ norm_nonneg _).trans hA]
  set c := 2 * (7 * (A + M))
  set R := rho a (picardMap o ω₀ A M a)
  have hbdd (s : ℝ) : BddBelow (range fun N ↦ R N s) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact rho_nonneg _ _⟩
  refine ge_of_tendsto' (x := atTop) ?_ fun N ↦
    (ciInf_le (hbdd t) (N + 1)).trans (rho_succ_le hω₀ hA hM N ht)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ c * (2 * (√(2 * A * M / π) * (t - a)) *
      (1 + log⁺ (2 * (√(2 * A * M / π) * (t - a)))⁻¹)))
    (.of_forall fun N ↦
      ((monotone_rho_mul hV hΦ N).const_mul hc0).measurable.aestronglyMeasurable)
    (.of_forall fun N ↦ ae_of_all _ fun s hs ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ (tendsto_mul_one_add_posLog_inv
      (tendsto_atTop_ciInf (antitone_rho hV hΦ s) (hbdd s)) (.of_forall fun N ↦ rho_nonneg _ _)
        (le_ciInf fun N ↦ rho_nonneg _ _)).const_mul c)
  rw [uIoc_of_le ht] at hs
  rw [Real.norm_of_nonneg (mul_nonneg hc0 (mul_one_add_posLog_inv_nonneg (rho_nonneg _ _)))]
  refine mul_le_mul_of_nonneg_left (mul_one_add_posLog_inv_mono (rho_nonneg _ _)
    ((rho_le hV hΦ N hs.1.le).trans ?_)) hc0
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hV) zero_le_two

/-- **Osgood's argument.** The flows of late iterates are uniformly close: `ρ_N(t) → 0`. -/
lemma tendsto_rho {t : ℝ} (ht : a ≤ t) :
    Tendsto (fun N ↦ rho a (picardMap o ω₀ A M a) N t) atTop (𝓝 0) := by
  have hV := Real.sqrt_nonneg (2 * A * M / π)
  have hΦ := dist_picard_le (o := o) (a := a) hω₀ hA hM
  have hc0 : 0 ≤ 2 * (7 * (A + M)) := by
    linarith [nonneg_of_ae_abs_le hM, (integral_nonneg fun _ ↦ norm_nonneg _).trans hA]
  set c := 2 * (7 * (A + M))
  set r : ℝ → ℝ := fun s ↦ ⨅ N, rho a (picardMap o ω₀ A M a) N s
  have hbdd (s : ℝ) : BddBelow (range fun N ↦ rho a (picardMap o ω₀ A M a) N s) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact rho_nonneg _ _⟩
  have hr0 (s : ℝ) : 0 ≤ r s := le_ciInf fun N ↦ rho_nonneg _ _
  have hℓr : Monotone fun s ↦ c * (r s * (1 + log⁺ (r s)⁻¹)) := fun s s' h ↦
    mul_le_mul_of_nonneg_left (mul_one_add_posLog_inv_mono (hr0 s)
      (le_ciInf fun N ↦ (ciInf_le (hbdd s) N).trans (monotone_rho hV hΦ N h))) hc0
  -- Osgood's lemma for the continuous majorant `σ t = ∫ₐᵗ c ℓ(r)` gives `σ = 0`.
  set σ : ℝ → ℝ := fun s ↦ ∫ s' in a..s, c * (r s' * (1 + log⁺ (r s')⁻¹))
  have hσc : ContinuousOn σ (Icc a t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := t)
      ((hℓr.monotoneOn _).integrableOn_isCompact isCompact_uIcc)
    rwa [uIcc_of_le ht] at this
  have hσ0 (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ σ s :=
    intervalIntegral.integral_nonneg hs.1 fun s' _ ↦
      mul_nonneg hc0 (mul_one_add_posLog_inv_nonneg (hr0 s'))
  have hσ := eqOn_zero_of_le_integral_mul_one_add_posLog_inv (C := c.toNNReal) hσc hσ0
    fun s hs ↦ by
      rw [Real.coe_toNNReal _ hc0]
      refine intervalIntegral.integral_mono_on hs.1 hℓr.intervalIntegrable ?_ fun s' hs' ↦
        mul_le_mul_of_nonneg_left (mul_one_add_posLog_inv_mono (hr0 s')
          (iInf_rho_le_integral hω₀ hA hM hs'.1)) hc0
      exact (continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp
        (hσc.mono (Icc_subset_Icc_right hs.2)) fun s' hs' ↦
          hσ0 s' ⟨hs'.1, hs'.2.trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
  have h0 : r t = 0 := le_antisymm (by
    simpa using (iInf_rho_le_integral hω₀ hA hM ht).trans (hσ ⟨ht, le_rfl⟩).le) (hr0 t)
  rw [← h0]
  exact tendsto_atTop_ciInf (antitone_rho hV hΦ t) (hbdd t)

/-- The velocities of the iterates are uniformly Cauchy on `[a, t] × E`. -/
lemma uniformCauchySeqOn_velocity {t : ℝ} (ht : a ≤ t) :
    UniformCauchySeqOn (fun n ↦ uncurry fun s ↦
      (picard o ω₀ A M a n).1 s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) atTop (Icc a t ×ˢ univ) := by
  have hV := Real.sqrt_nonneg (2 * A * M / π)
  have hΦ := dist_picard_le (o := o) (a := a) hω₀ hA hM
  have hℓ := (tendsto_mul_one_add_posLog_inv (tendsto_rho (o := o) hω₀ hA hM ht)
    (.of_forall fun N ↦ rho_nonneg _ _) le_rfl).const_mul (7 * (A + M))
  rw [zero_mul, mul_zero] at hℓ
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hℓ.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn m hm q hq ↦ ?_⟩
  rw [dist_eq_norm]
  exact ((isCarried_picard hω₀ hA hM n).norm_sub_le_of_dist_le (isCarried_picard hω₀ hA hM m)
    hq.1.1 hq.1.1 (fun x ↦ dist_le_rho hV hΦ hn hm hq.1 x) q.2).trans_lt (hN N le_rfl)

/-- **The limit of the iteration.** The velocities of the iterates converge uniformly on
`[a, t] × E` to a field `v` that is bounded by `√(2 A M / π)`, log-Lipschitz with constant
`7 (A + M)` and continuous in time, and the flows converge uniformly on `[a, t] × E` to a flow `Ψ`
of `v`. -/
lemma exists_limit : ∃ v Ψ : ℝ → E → E,
    (∀ s ∈ Ici a, LogLipschitzWith (7 * (A + M)).toNNReal (v s)) ∧
    (∀ s ∈ Ici a, ∀ y, ‖v s y‖ ≤ √(2 * A * M / π)) ∧ (∀ x, ContinuousOn (v · x) (Ici a)) ∧
    (∀ b, IsFlowOn v Ψ a b) ∧ (∀ t ∈ Ici a, ∀ y, Tendsto (fun n ↦
      ((picard o ω₀ A M a n).1 t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y) atTop (𝓝 (v t y))) ∧
    ∀ t ∈ Ici a, TendstoUniformlyOn (fun n ↦ uncurry (picardMap o ω₀ A M a (n + 1)))
      (uncurry Ψ) atTop (Icc a t ×ˢ univ) := by
  have hC := isCarried_picard (o := o) (a := a) hω₀ hA hM
  set U : ℕ → ℝ → E → E := fun n s ↦ (picard o ω₀ A M a n).1 s ⋆[lsmul ℝ ℝ] o.biotSavartKernel
  set v : ℝ → E → E := fun s y ↦ limUnder atTop fun n ↦ U n s y
  have hlim (s : ℝ) (hs : s ∈ Ici a) (y : E) : Tendsto (fun n ↦ U n s y) atTop (𝓝 (v s y)) :=
    ((uniformCauchySeqOn_velocity hω₀ hA hM hs).cauchySeq
      (x := (s, y)) ⟨⟨hs, le_rfl⟩, mem_univ _⟩).tendsto_limUnder
  have hU (t : ℝ) (ht : t ∈ Ici a) :
      TendstoUniformlyOn (fun n ↦ uncurry (U n)) (uncurry v) atTop (Icc a t ×ˢ univ) :=
    (uniformCauchySeqOn_velocity hω₀ hA hM ht).tendstoUniformlyOn_of_tendsto fun q hq ↦
      hlim q.1 hq.1.1 q.2
  have hLL (s : ℝ) (hs : s ∈ Ici a) : LogLipschitzWith (7 * (A + M)).toNNReal (v s) :=
    logLipschitzWith_iff.2 fun x y hxy ↦ le_of_tendsto ((hlim s hs x).dist (hlim s hs y))
      (.of_forall fun n ↦ logLipschitzWith_iff.1 ((hC n).logLipschitzWith hs) x y hxy)
  have hcont (x : E) : ContinuousOn (v · x) (Ici a) := fun s hs ↦ by
    have hUx : TendstoUniformlyOn (fun n s ↦ U n s x) (v · x) atTop (Icc a (s + 1)) :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.1 (hU (s + 1) (by simp only [mem_Ici] at hs ⊢; linarith))
          ε hε).mono fun n hn r hr ↦ hn (r, x) ⟨hr, mem_univ _⟩
    refine ((hUx.continuousOn (.of_forall fun n ↦ (hC n).continuousOn_Icc (s + 1) x)) s
      ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, lt_add_one s, fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
  obtain ⟨Ψ, hΨ⟩ := exists_forall_isFlowOn_of_logLipschitzWith hcont hLL
  refine ⟨v, Ψ, hLL, fun s hs y ↦ le_of_tendsto (hlim s hs y).norm
    (.of_forall fun n ↦ (hC n).norm_le hs y), hcont, hΨ, hlim, fun t ht ↦ ?_⟩
  exact (hΨ t).tendstoUniformlyOn_of_logLipschitzWith (fun s hs ↦ hLL s hs.1)
    (fun n ↦ isFlowOn_picard hω₀ hA hM n t) (hU t ht)

/-- The limit flow carries `ω₀` to the vorticity whose Biot–Savart velocity is the limit field:
the velocities of the iterates converge to the velocity of the limit vorticity. -/
lemma convolution_eq_of_tendsto {ω : ℝ → E → ℝ} {v Ψ : ℝ → E → E}
    (hω : IsCarried ω₀ A M a ω Ψ)
    (hv : ∀ t ∈ Ici a, ∀ y, Tendsto (fun n ↦
      ((picard o ω₀ A M a n).1 t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y) atTop (𝓝 (v t y)))
    (hΨ : ∀ t ∈ Ici a, TendstoUniformlyOn (fun n ↦ uncurry (picardMap o ω₀ A M a (n + 1)))
      (uncurry Ψ) atTop (Icc a t ×ˢ univ)) {s : ℝ} (hs : s ∈ Ici a) :
    ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel = v s := by
  funext y
  have hC := isCarried_picard (o := o) (a := a) hω₀ hA hM
  have key (ε : ℝ) (hε : 0 < ε) : ‖v s y - (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤
      7 * (A + M) * (ε * (1 + log⁺ ε⁻¹)) := by
    refine le_of_tendsto (((hv s hs y).comp (tendsto_add_atTop_nat 1)).sub_const _).norm ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hΨ s hs) ε hε] with n hn
    exact (hC (n + 1)).norm_sub_le_of_dist_le hω hs hs
      (fun x ↦ (dist_comm _ _).trans_le (hn (s, x) ⟨⟨hs, le_rfl⟩, mem_univ _⟩).le) y
  have hlim : Tendsto (fun ε : ℝ ↦ 7 * (A + M) * (ε * (1 + log⁺ ε⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_mul_one_add_posLog_inv (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi (0 : ℝ)) ↦ le_of_lt hε)
        le_rfl).const_mul (7 * (A + M))
    rw [zero_mul, mul_zero] at h
    exact h
  have h0 := ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) hlim (eventually_nhdsWithin_of_forall key)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

/-- The time maps of the limit flow are area-preserving homeomorphisms, as uniform limits of the
area-preserving flows of the iterates. -/
lemma exists_homeomorph_of_tendstoUniformlyOn {v Ψ : ℝ → E → E}
    (hLL : ∀ s ∈ Ici a, LogLipschitzWith (7 * (A + M)).toNNReal (v s))
    (hcont : ∀ x, ContinuousOn (v · x) (Ici a)) (hΨ : ∀ b, IsFlowOn v Ψ a b)
    (hconv : ∀ t ∈ Ici a, TendstoUniformlyOn (fun n ↦ uncurry (picardMap o ω₀ A M a (n + 1)))
      (uncurry Ψ) atTop (Icc a t ×ˢ univ)) {t : ℝ} (ht : t ∈ Ici a) :
    ∃ e : E ≃ₜ E, (e : E → E) = Ψ t ∧ MeasurePreserving e := by
  obtain ⟨e, he, -⟩ := (hΨ t).exists_homeomorph_of_logLipschitzWith
    (fun x ↦ (hcont x).mono Icc_subset_Ici_self) (fun s hs ↦ hLL s hs.1) ⟨ht, le_rfl⟩
  refine ⟨e, he, ?_⟩
  rw [he]
  refine MeasurePreserving.of_tendstoUniformly (l := atTop)
    (fun n ↦ (isCarried_picard (o := o) hω₀ hA hM (n + 1)).measurePreserving t ht) ?_
  exact Metric.tendstoUniformly_iff.2 fun ε hε ↦
    (Metric.tendstoUniformlyOn_iff.1 (hconv t ht) ε hε).mono
      fun n hn x ↦ hn (t, x) ⟨⟨ht, le_rfl⟩, mem_univ _⟩

end Convergence

/-! ### Measurability in time and space -/

/-- A vorticity carried by a jointly continuous family of injective area-preserving maps
`ψ t`, `t ∈ [a, b]`, from an a.e. strongly measurable `ω₀` is jointly a.e. strongly measurable on
`(a, b) × E`: the map `(t, x) ↦ (t, ψ t x)` is a measurable embedding preserving the product
measure. -/
lemma aestronglyMeasurable_uncurry {ω : ℝ → E → ℝ} {b : ℝ} (hab : a ≤ b)
    (hψc : ContinuousOn (uncurry ψ) (Icc a b ×ˢ univ)) (hinj : ∀ t ∈ Icc a b, Injective (ψ t))
    (hmp : ∀ t ∈ Icc a b, MeasurePreserving (ψ t)) (hω₀ : AEStronglyMeasurable ω₀)
    (hω : ∀ t ∈ Icc a b, ∀ x, ω t (ψ t x) = ω₀ x) :
    AEStronglyMeasurable (uncurry ω) ((volume.restrict (Ioo a b)).prod volume) := by
  set c : ℝ → ℝ := fun t ↦ max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hct (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  have hg : Continuous fun q : ℝ × E ↦ ψ (c q.1) q.2 :=
    hψc.comp_continuous ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd) fun q ↦ ⟨hc q.1, mem_univ _⟩
  set F : ℝ × E → ℝ × E := fun q ↦ (q.1, ψ (c q.1) q.2)
  have hFi : Injective F := fun p q hpq ↦ by
    simp only [F, Prod.mk.injEq] at hpq
    obtain ⟨h₁, h₂⟩ := hpq
    rw [h₁] at h₂
    exact Prod.ext h₁ (hinj _ (hc q.1) h₂)
  have hFm : MeasurePreserving F ((volume.restrict (Ioo a b)).prod volume)
      ((volume.restrict (Ioo a b)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun t ↦ ψ (c t)) hg.measurable
      (ae_of_all _ fun t ↦ (hmp _ (hc t)).map_eq)
  refine (hFm.aestronglyMeasurable_comp_iff
    ((continuous_fst.prodMk hg).measurableEmbedding hFi)).1 ?_
  refine (hω₀.comp_snd).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with q hq
  simp only [comp_apply, F, uncurry_apply_pair, hct q.1 (Ioo_subset_Icc_self hq),
    hω q.1 (Ioo_subset_Icc_self hq)]

/-! ### Yudovich's existence theorem -/

public section

variable (o)

/-- **Yudovich's theorem: existence.** Let `ω₀` be integrable with `∫ |ω₀| ≤ A` and `|ω₀| ≤ M`
almost everywhere. Then from every initial time `a` there are a vorticity `ω` with `ω a = ω₀` and
a map `φ` such that

* `ω` is a Yudovich solution with initial vorticity `ω₀` on `[a, b)` for every `b`;
* `φ` is a flow on every `[a, b]` of the velocity `u s = ω s ⋆ K`, which is continuous in time;
* for every `t ≥ a` the time map `φ t` preserves area and carries `ω₀` to `ω t`,
  `ω t (φ t x) = ω₀ x`; so `ω t` is integrable with `∫ |ω t| ≤ A` and `|ω t| ≤ M` almost
  everywhere, and the distribution and every `Lᵖ` norm of `ω t` are those of `ω₀`.

The flow is the uniform limit of the Picard iteration in which `φⁿ⁺¹` is the flow of the velocity
of `ω₀ ∘ (φⁿ t)⁻¹`, starting from the identity. -/
theorem exists_isYudovichSolution (hω₀ : Integrable ω₀) (hA : ∫ x, ‖ω₀ x‖ ≤ A)
    (hM : ∀ᵐ x, ‖ω₀ x‖ ≤ M) (a : ℝ) :
    ∃ (ω : ℝ → E → ℝ) (φ : ℝ → E → E), ω a = ω₀ ∧ (∀ b, o.IsYudovichSolution ω₀ ω a b) ∧
      (∀ b, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b) ∧
      (∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Ici a)) ∧
      ∀ t ∈ Ici a, MeasurePreserving (φ t) ∧ (∀ x, ω t (φ t x) = ω₀ x) ∧
        Integrable (ω t) ∧ (∫ x, ‖ω t x‖ ≤ A) ∧ (∀ᵐ x, ‖ω t x‖ ≤ M) ∧
        Measure.map (ω t) volume = Measure.map ω₀ volume ∧
        ∀ p, eLpNorm (ω t) p volume = eLpNorm ω₀ p volume := by
  obtain ⟨v, Ψ, hLL, hbd, hcont, hΨ, hv, hconv⟩ := exists_limit (o := o) (a := a) hω₀ hA hM
  have hhom (t : ℝ) (ht : t ∈ Ici a) :=
    exists_homeomorph_of_tendstoUniformlyOn hω₀ hA hM hLL hcont hΨ hconv ht
  have hω := isCarried_comp_invFun hω₀ hA hM (hΨ a).initial hhom fun s hs t ht x ↦
    (hΨ (max s t)).dist_le_mul (fun _ hr y ↦ hbd _ hr.1 y) ⟨hs, le_max_left _ _⟩
      ⟨ht, le_max_right _ _⟩ x
  set ω : ℝ → E → ℝ := fun t ↦ ω₀ ∘ invFun (Ψ t)
  have hinj (t : ℝ) (ht : t ∈ Ici a) : Injective (Ψ t) := by
    obtain ⟨e, he, -⟩ := hhom t ht
    exact he ▸ e.injective
  have htr (t : ℝ) (ht : t ∈ Ici a) (x : E) : ω t (Ψ t x) = ω₀ x := by
    simp only [ω, Function.comp_apply, leftInverse_invFun (hinj t ht) x]
  have hωa : ω a = ω₀ := funext fun x ↦ by simpa only [(hΨ a).initial] using htr a le_rfl x
  have htr' (b : ℝ) (s : ℝ) (hs : s ∈ Icc a b) (x : E) : ω s (Ψ s x) = ω a x :=
    (htr s hs.1 x).trans (congrFun hωa x).symm
  have hflow (b : ℝ) : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) Ψ a b :=
    (hΨ b).congr_field fun s hs ↦ convolution_eq_of_tendsto hω₀ hA hM hω hv hconv hs.1
  have hfacts (b : ℝ) := And.intro (fun s (hs : s ∈ Icc a b) ↦ hω.integrable s hs.1) <|
    And.intro (fun s (hs : s ∈ Icc a b) ↦ hω.integral_le s hs.1)
      (fun s (hs : s ∈ Icc a b) ↦ hω.ae_le s hs.1)
  refine ⟨ω, Ψ, hωa, fun b ↦ ?_, hflow, hω.continuousOn, fun t ht ↦ ⟨hω.measurePreserving t ht,
    htr t ht, hω.integrable t ht, hω.integral_le t ht, hω.ae_le t ht, ?_, fun p ↦ ?_⟩⟩
  · have hm : AEStronglyMeasurable (uncurry ω) ((volume.restrict (Ioo a b)).prod volume) := by
      rcases le_or_gt a b with hab | hab
      · exact aestronglyMeasurable_uncurry hab
          ((hΨ b).continuousOn_of_logLipschitzWith fun s hs ↦ hLL s hs.1)
          (fun t ht ↦ hinj t ht.1) (fun t ht ↦ hω.measurePreserving t ht.1)
          hω₀.aestronglyMeasurable fun t ht x ↦ htr t ht.1 x
      · rw [Ioo_eq_empty (not_lt.2 hab.le), Measure.restrict_empty, Measure.zero_prod]
        exact aestronglyMeasurable_zero_measure _
    have h := o.isYudovichSolution_of_isFlowOn hm (hfacts b).1 (hfacts b).2.1 (hfacts b).2.2
      (hω.continuousOn_Icc b) (hflow b) (htr' b)
    rwa [hωa] at h
  · rw [← hωa]
    exact o.map_eq_of_isFlowOn_convolution_biotSavartKernel (hfacts t).1 (hfacts t).2.1
      (hfacts t).2.2 (hω.continuousOn_Icc t) (hflow t) (htr' t) ⟨ht, le_rfl⟩
  · rw [← hωa]
    exact o.eLpNorm_eq_of_isFlowOn_convolution_biotSavartKernel (hfacts t).1 (hfacts t).2.1
      (hfacts t).2.2 (hω.continuousOn_Icc t) (hflow t) (htr' t) ⟨ht, le_rfl⟩ p

/-- **Check: radial vorticities are stationary.** A radial vorticity `ω₀`, bounded and
integrable, is a stationary Yudovich solution on every `[a, b)`, `ω t = ω₀`. Its flow turns the
circle of radius `r` about the origin rigidly, at the angular velocity
`(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω₀` (`Orientation.isFlowOn_convolution_biotSavartKernel_rotation`). -/
theorem isYudovichSolution_const_of_radial (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω₀ y = ω₀ z)
    (hω₀ : Integrable ω₀) (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M) (a b : ℝ) :
    o.IsYudovichSolution ω₀ (fun _ ↦ ω₀) a b :=
  o.isYudovichSolution_of_isFlowOn (A := ∫ y, ‖ω₀ y‖) hω₀.aestronglyMeasurable.comp_snd
    (fun _ _ ↦ hω₀) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hM) (fun _ ↦ continuousOn_const)
    (o.isFlowOn_convolution_biotSavartKernel_rotation hω
      (o.convolutionExistsAt_biotSavartKernel hω₀ hM) a b)
    fun _ _ x ↦ hω _ _ ((o.rotation _).norm_map x)

end

end Orientation
