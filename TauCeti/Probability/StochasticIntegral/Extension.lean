/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.Probability.Process.SimpleProcess.Density
import TauCeti.Probability.Process.SimpleProcess.DominatedInduction

/-!
# Extensions of the elementary integral

An *extension of the elementary integral* against a process `X` is a map `I`, from a set `S` of
processes to processes, which agrees with the elementary integral `V ●[B] X` on the simple
processes, is linear, respects indistinguishability and satisfies the dominated convergence theorem
for the convergence uniformly on compacts in probability. The stochastic integral against a
semimartingale is such an extension.

These properties determine the integral of a predictable process: two extensions, with possibly
different domains, agree up to indistinguishability on every predictable process which belongs to
both domains (`TauCeti.IsElementaryIntegralExtension.indist`). No property of the integrator `X`, of
the filtration or of the measure is used.

The time index is a linear order with a least element. It is also assumed to have a countable
cofinal sequence for the uniqueness and for the fact that the domain contains every predictable
process dominated by one of its members (`TauCeti.IsElementaryIntegralExtension.mem_of_norm_le`).
This assumption is not needed for the bounded predictable processes which vanish after some time
(`TauCeti.IsElementaryIntegralExtension.mem_of_forall_norm_le_of_forall_lt_eq_zero`).

In discrete time, every extension is given on the predictable processes of its domain, up to
indistinguishability, by the discrete stochastic integral
`(t, ω) ↦ ∑_{k < t} B (V (k + 1) ω) (X (k + 1) ω - X k ω)`. For a finite measure and an integrator
with almost everywhere strongly measurable increments, this integral is an extension defined on all
the predictable processes.

## Main definitions

* `TauCeti.IsElementaryIntegralExtension B X 𝓕 P I S`: `I` is an extension of the elementary
  integral against `X` on the set `S` of processes.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.mem_of_norm_le`: the domain of an extension contains every
  predictable process dominated by a process of the domain, if the time index has a countable
  cofinal sequence.
* `TauCeti.IsElementaryIntegralExtension.mem_of_forall_norm_le_of_forall_lt_eq_zero`: the domain
  contains every bounded predictable process which vanishes after some time, without this condition
  on the time index.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_apply_eq_of_sub_bot`: at time `t` and along the
  path `ω`, the integral of a predictable process depends on the integrator only through its
  increments up to `t` along `ω`, outside a null set which does not depend on `t`.
* `TauCeti.IsElementaryIntegralExtension.indist`: **uniqueness** of the extension, on the
  predictable processes, if the time index has a countable cofinal sequence.
* `TauCeti.IsElementaryIntegralExtension.congr_integral`,
  `TauCeti.IsElementaryIntegralExtension.congr_integrator`: an extension remains one when the
  integrals, or the integrator, are replaced by indistinguishable processes.
* `TauCeti.isElementaryIntegralExtension_sum_range`,
  `TauCeti.IsElementaryIntegralExtension.indist_sum_range`: on `ℕ`, the discrete stochastic integral
  is an extension on the predictable processes, for a finite measure and an integrator with almost
  everywhere strongly measurable increments, and every extension is given by it up to
  indistinguishability.

## Implementation notes

The domain is not required to be closed under indistinguishability: without completeness of the
filtration, a process indistinguishable from a predictable process need not be predictable. It is
not required to consist of predictable processes either, and the uniqueness theorem does not apply
to the other processes.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files by
Rémy Degenne:
* `BrownianMotion/Integral/Characterization.lean`, declaration `IsElementaryIntegralExtension`;
* `BrownianMotion/SemimartingaleIntegral/Characterization.lean`, declaration
  `IsElementaryIntegralExtension.congr_ae`, here `IsElementaryIntegralExtension.congr_integral`.

The uniqueness theorem there compares an extension with the stochastic integral built from a control
process of the integrator. Here it compares two arbitrary extensions.
-/

public section

open MeasureTheory ProbabilityTheory Function Set
open Filter hiding curry
open scoped Topology

namespace TauCeti

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map `I`, defined on a set `S` of processes, is an **extension of the elementary integral**
against `X` if the simple processes belong to `S` and `I` agrees with the elementary integral on
them, `S` is a vector space on which `I` is linear, `I` respects indistinguishability, and `S` and
`I` satisfy the dominated convergence theorem for the convergence uniformly on compacts in
probability. All the identities between integrals hold up to indistinguishability. -/
structure IsElementaryIntegralExtension (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (I : (ι → Ω → E) → ι → Ω → G)
    (S : Set (ι → Ω → E)) : Prop where
  /-- The simple processes belong to the domain. -/
  mem_simple (W : SimpleProcess E 𝓕) : ⇑W ∈ S
  /-- On simple processes, the integral is the elementary integral. -/
  simple (W : SimpleProcess E 𝓕) : I W ≡ᵐ[P] (W ●[B] X)
  /-- The domain is closed under addition. -/
  add_mem {V W : ι → Ω → E} : V ∈ S → W ∈ S → V + W ∈ S
  /-- The integral is additive. -/
  add {V W : ι → Ω → E} : V ∈ S → W ∈ S → I (V + W) ≡ᵐ[P] I V + I W
  /-- The domain is closed under scalar multiplication. -/
  smul_mem {V : ι → Ω → E} (c : ℝ) : V ∈ S → c • V ∈ S
  /-- The integral is homogeneous. -/
  smul {V : ι → Ω → E} (c : ℝ) : V ∈ S → I (c • V) ≡ᵐ[P] c • I V
  /-- The integrals of indistinguishable processes are indistinguishable. -/
  congr {V W : ι → Ω → E} : V ∈ S → W ∈ S → V ≡ᵐ[P] W → I V ≡ᵐ[P] I W
  /-- The domain is closed under dominated pointwise limits. -/
  mem_of_tendsto {W : ℕ → ι → Ω → E} {V Φ : ι → Ω → E} : (∀ n, W n ∈ S) → Φ ∈ S →
    (∀ n t ω, ‖W n t ω‖ ≤ ‖Φ t ω‖) → (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) → V ∈ S
  /-- **Dominated convergence theorem**: if a sequence of integrands converges pointwise and is
  dominated by a process of the domain, then the integrals converge uniformly on compacts in
  probability. -/
  tendstoUcp {W : ℕ → ι → Ω → E} {V Φ : ι → Ω → E} : (∀ n, W n ∈ S) → Φ ∈ S →
    (∀ n t ω, ‖W n t ω‖ ≤ ‖Φ t ω‖) → (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) →
    TendstoUcp P (fun n ↦ I (W n)) (I V)

namespace IsElementaryIntegralExtension

variable {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I J : (ι → Ω → E) → ι → Ω → G} {S S' : Set (ι → Ω → E)} {V W : ι → Ω → E}

/-! ### Linearity -/

/-- The zero process belongs to the domain. -/
theorem zero_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S) : (0 : ι → Ω → E) ∈ S := by
  simpa using hI.mem_simple 0

/-- The integral of the zero process vanishes. -/
theorem zero (hI : IsElementaryIntegralExtension B X 𝓕 P I S) : I 0 ≡ᵐ[P] 0 := by
  simpa using hI.simple 0

/-- The domain is closed under negation. -/
theorem neg_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : V ∈ S) : -V ∈ S := by
  simpa using hI.smul_mem (-1) hV

/-- The integral commutes with negation. -/
theorem neg (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : V ∈ S) :
    I (-V) ≡ᵐ[P] -I V := by
  simpa using hI.smul (-1) hV

/-- The domain is closed under subtraction. -/
theorem sub_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : V ∈ S) (hW : W ∈ S) :
    V - W ∈ S := by
  simpa only [sub_eq_add_neg] using hI.add_mem hV (hI.neg_mem hW)

/-- The integral commutes with subtraction. -/
theorem sub (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : V ∈ S) (hW : W ∈ S) :
    I (V - W) ≡ᵐ[P] I V - I W := by
  simpa only [sub_eq_add_neg] using
    (hI.add hV (hI.neg_mem hW)).trans ((Indistinguishable.refl P _).add (hI.neg hW))

/-! ### Indistinguishable integrals and integrators -/

/-- An extension of the elementary integral remains one when the integral of each process of the
domain is replaced by an indistinguishable process. -/
theorem congr_integral (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (h : ∀ V ∈ S, I V ≡ᵐ[P] J V) : IsElementaryIntegralExtension B X 𝓕 P J S where
  mem_simple := hI.mem_simple
  simple W := (h _ (hI.mem_simple W)).symm.trans (hI.simple W)
  add_mem := hI.add_mem
  add hV hW := (h _ (hI.add_mem hV hW)).symm.trans
    ((hI.add hV hW).trans ((h _ hV).add (h _ hW)))
  smul_mem := hI.smul_mem
  smul c hV := (h _ (hI.smul_mem c hV)).symm.trans ((hI.smul c hV).trans (h _ hV).const_smul)
  congr hV hW hVW := (h _ hV).symm.trans ((hI.congr hV hW hVW).trans (h _ hW))
  mem_of_tendsto := hI.mem_of_tendsto
  tendstoUcp hW hΦ h_le h_lim := ((hI.tendstoUcp hW hΦ h_le h_lim).congr
    fun n ↦ h _ (hW n)).congr_right (h _ (hI.mem_of_tendsto hW hΦ h_le h_lim))

/-- An extension of the elementary integral against `X` is an extension of the elementary integral
against every process indistinguishable from `X`. -/
theorem congr_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (h : X ≡ᵐ[P] Y) :
    IsElementaryIntegralExtension B Y 𝓕 P I S where
  __ := hI
  simple W := by
    refine (hI.simple W).trans ?_
    filter_upwards [h] with ω hω t
    exact W.integral_apply_congr fun s _ ↦ hω s

/-! ### The domain, and uniqueness -/

/-- The domain of an extension of the elementary integral contains every bounded predictable process
which vanishes after some time. The time index need not have a countable cofinal sequence. -/
theorem mem_of_forall_norm_le_of_forall_lt_eq_zero (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) {T : ι}
    (hT : ∀ t ω, T < t → V t ω = 0) : V ∈ S := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim V 0]
    exact hI.zero_mem
  obtain ⟨e, he⟩ := exists_norm_eq E (le_max_left 0 C)
  obtain ⟨W, hW⟩ := 𝓕.exists_simpleProcess_eq_indicator_Iic_prod_univ T e
  refine hV.induction_of_dominated_of_forall_lt_eq_zero (motive := (· ∈ S))
    (fun W ↦ ⟨W, hI.mem_simple W, fun _ _ ↦ le_rfl⟩) hI.mem_simple (fun _ _ _ _ ↦ hI.add_mem)
    (fun _ _ _ _ hΦ h_le h_lim hW ↦ hI.mem_of_tendsto hW hΦ h_le h_lim) (hI.mem_simple W)
    (fun t ω ↦ ?_) hT
  rw [← uncurry_apply_pair ⇑W, hW]
  rcases le_or_gt t T with ht | ht
  · simpa [ht, he] using Or.inr (hC t ω)
  · simp [hT t ω ht]

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- The domain of an extension of the elementary integral contains every predictable process
dominated by a process of the domain. The time index is assumed to have a countable cofinal
sequence. -/
theorem mem_of_norm_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hW : W ∈ S) (h : ∀ t ω, ‖V t ω‖ ≤ ‖W t ω‖) : V ∈ S :=
  hV.induction_of_dominated (motive := (· ∈ S))
    (fun W ↦ ⟨W, hI.mem_simple W, fun _ _ ↦ le_rfl⟩) hI.mem_simple
    (fun _ _ _ _ ↦ hI.add_mem) (fun _ _ _ _ hΦ h_le h_lim hW ↦ hI.mem_of_tendsto hW hΦ h_le h_lim)
    hW h

/-- **Comparison of two integrals along the paths**: let `I` be an extension of the elementary
integral against `X` under the measure `P`, and `J` an extension of the elementary integral against
`Y` under `P'`. Let `V` be a predictable process which belongs to both domains, and `Q` a measure
absolutely continuous with respect to `P` and `P'`. Then for `Q`-almost every `ω`, the integrals
`I V` and `J V` take the same value along `ω` at every time `t` such that the paths of `X` and `Y`
at `ω` have the same increments from `⊥` up to `t`.

The null set does not depend on `t`. No measurability of `X` and `Y` is assumed. The time index is
assumed to have a countable cofinal sequence. -/
theorem ae_forall_apply_eq_of_sub_bot {P' Q : Measure Ω}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B Y 𝓕 P' J S') (hP : Q ≪ P) (hP' : Q ≪ P')
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hVS' : V ∈ S') :
    ∀ᵐ ω ∂Q, ∀ t, (∀ s ≤ t, X s ω - X ⊥ ω = Y s ω - Y ⊥ ω) → I V t ω = J V t ω := by
  refine (hV.induction_of_dominated (D := S ∩ S') (Φ := V)
    (motive := fun V ↦ (V ∈ S ∧ V ∈ S') ∧ ∀ᵐ ω ∂Q, ∀ t,
      (∀ s ≤ t, X s ω - X ⊥ ω = Y s ω - Y ⊥ ω) → I V t ω = J V t ω)
    (fun W ↦ ⟨W, ⟨hI.mem_simple W, hJ.mem_simple W⟩, fun _ _ ↦ le_rfl⟩)
    (fun W ↦ ⟨⟨hI.mem_simple W, hJ.mem_simple W⟩, ?_⟩)
    (fun V W _ _ ⟨⟨hV, hV'⟩, hV_eq⟩ ⟨⟨hW, hW'⟩, hW_eq⟩ ↦
      ⟨⟨hI.add_mem hV hW, hJ.add_mem hV' hW'⟩, ?_⟩)
    (fun W V Φ _ hΦ h_le h_lim hW ↦ ?_) ⟨hVS, hVS'⟩ fun _ _ ↦ le_rfl).2
  · filter_upwards [hP.ae_le (hI.simple W), hP'.ae_le (hJ.simple W)] with ω h₁ h₂ t ht
    rw [h₁ t, h₂ t, W.integral_apply_eq_of_sub_bot ht]
  · filter_upwards [hP.ae_le (hI.add hV hW), hP'.ae_le (hJ.add hV' hW'), hV_eq, hW_eq]
      with ω h₁ h₂ hVω hWω t ht
    simp only [h₁ t, h₂ t, Pi.add_apply, hVω t ht, hWω t ht]
  · have hWS (n : ℕ) : W n ∈ S := (hW n).1.1
    have hWS' (n : ℕ) : W n ∈ S' := (hW n).1.2
    refine ⟨⟨hI.mem_of_tendsto hWS hΦ.1 h_le h_lim, hJ.mem_of_tendsto hWS' hΦ.2 h_le h_lim⟩, ?_⟩
    -- along a common subsequence, both sequences of integrals converge almost surely
    obtain ⟨φ, hφ, hφ_lim⟩ :=
      (hI.tendstoUcp hWS hΦ.1 h_le h_lim).exists_subseq_ae_tendstoUniformlyOn
    obtain ⟨ψ, hψ, hψ_lim⟩ := ((hJ.tendstoUcp hWS' hΦ.2 h_le h_lim).comp
      hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformlyOn
    filter_upwards [hP.ae_le hφ_lim, hP'.ae_le hψ_lim, ae_all_iff.2 fun n ↦ (hW n).2]
      with ω h₁ h₂ h_eq t ht
    refine tendsto_nhds_unique (((h₁ t).tendsto_at self_mem_Iic).comp hψ.tendsto_atTop) ?_
    simpa only [Function.comp_def, h_eq _ t ht] using (h₂ t).tendsto_at self_mem_Iic

/-- **Uniqueness of the extension of the elementary integral**: two extensions of the elementary
integral against `X` agree, up to indistinguishability, on the predictable processes which belong to
both domains. The time index is assumed to have a countable cofinal sequence. -/
protected theorem indist (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hJ : IsElementaryIntegralExtension B X 𝓕 P J S') (hV : IsStronglyPredictable 𝓕 V)
    (hVS : V ∈ S) (hVS' : V ∈ S') : I V ≡ᵐ[P] J V :=
  (hI.ae_forall_apply_eq_of_sub_bot hJ .rfl .rfl hV hVS hVS').mono fun _ h t ↦ h t fun _ _ ↦ rfl

end IsElementaryIntegralExtension

/-! ### Discrete time -/

section Nat

variable {B : E →L[ℝ] F →L[ℝ] G} {X : ℕ → Ω → F} {𝓕 : Filtration ℕ mΩ} {P : Measure Ω}

/-- **Existence of an extension of the elementary integral in discrete time**: on `ℕ`, for a finite
measure `P` and an integrator `X` whose increments `X (k + 1) - X k` are almost everywhere strongly
measurable, the discrete stochastic integral is an extension of the elementary integral on the
predictable processes. -/
theorem isElementaryIntegralExtension_sum_range [IsFiniteMeasure P]
    (hX : ∀ k, AEStronglyMeasurable (X (k + 1) - X k) P) :
    IsElementaryIntegralExtension B X 𝓕 P
      (fun V t ω ↦ ∑ k ∈ Finset.range t, B (V (k + 1) ω) (X (k + 1) ω - X k ω))
      {V | IsStronglyPredictable 𝓕 V} where
  mem_simple W := W.isStronglyPredictable
  simple W := ae_of_all _ fun ω t ↦ (W.integral_apply_eq_sum_range X t ω).symm
  add_mem hV hW := hV.add hW
  add _ _ := ae_of_all _ fun ω t ↦ by simp [Finset.sum_add_distrib]
  smul_mem c hV := hV.const_smul c
  smul c _ := ae_of_all _ fun ω t ↦ by simp [Finset.smul_sum, -map_sub]
  congr _ _ h := by
    filter_upwards [h] with ω hω t
    simp only [hω]
  mem_of_tendsto hW _ _ h_lim := .of_stronglyMeasurable_uncurry <|
    stronglyMeasurable_of_tendsto (f := fun n ↦ uncurry _) atTop
      (fun n ↦ (hW n).stronglyMeasurable_uncurry) (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  tendstoUcp {W V Φ} hW _ _ h_lim := by
    refine tendstoUcp_iff_forall_tendstoInMeasure.2 fun t ↦ tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ?_) (ae_of_all _ fun ω ↦ tendsto_finsetSum _ fun k _ ↦ ?_)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ B.aestronglyMeasurable_comp₂ ?_ (hX k)
      exact (((hW n).measurable_add_one k).mono (𝓕.le k)).aestronglyMeasurable
    · exact ((B.flip _).continuous.tendsto _).comp (h_lim (k + 1) ω)

/-- **Uniqueness in discrete time**: on `ℕ`, every extension of the elementary integral is given, up
to indistinguishability, on the predictable processes of its domain by the discrete stochastic
integral. Neither the measure nor the integrator is restricted. -/
theorem IsElementaryIntegralExtension.indist_sum_range {I : (ℕ → Ω → E) → ℕ → Ω → G}
    {S : Set (ℕ → Ω → E)} (hI : IsElementaryIntegralExtension B X 𝓕 P I S) {V : ℕ → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    I V ≡ᵐ[P] fun t ω ↦ ∑ k ∈ Finset.range t, B (V (k + 1) ω) (X (k + 1) ω - X k ω) := by
  refine (hV.induction_of_dominated (D := S) (Φ := V)
    (motive := fun V ↦ V ∈ S ∧
      I V ≡ᵐ[P] fun t ω ↦ ∑ k ∈ Finset.range t, B (V (k + 1) ω) (X (k + 1) ω - X k ω))
    (fun W ↦ ⟨W, hI.mem_simple W, fun _ _ ↦ le_rfl⟩)
    (fun W ↦ ⟨hI.mem_simple W, (hI.simple W).trans
      (ae_of_all _ fun ω t ↦ W.integral_apply_eq_sum_range X t ω)⟩)
    (fun V W _ _ ⟨hV, hV_eq⟩ ⟨hW, hW_eq⟩ ↦ ⟨hI.add_mem hV hW, ?_⟩)
    (fun W V Φ _ hΦ h_le h_lim hW ↦ ?_) hVS fun _ _ ↦ le_rfl).2
  · filter_upwards [hI.add hV hW, hV_eq, hW_eq] with ω h hVω hWω t
    simp [h t, hVω t, hWω t, Finset.sum_add_distrib]
  · refine ⟨hI.mem_of_tendsto (fun n ↦ (hW n).1) hΦ h_le h_lim, ?_⟩
    -- the integrals converge almost surely along a subsequence, and the finite sums converge
    obtain ⟨φ, hφ, hφ_lim⟩ :=
      (hI.tendstoUcp (fun n ↦ (hW n).1) hΦ h_le h_lim).exists_subseq_ae_tendstoUniformlyOn
    filter_upwards [hφ_lim, ae_all_iff.2 fun n ↦ (hW n).2] with ω h_int h_eq t
    refine tendsto_nhds_unique ((h_int t).tendsto_at self_mem_Iic) ?_
    simp only [h_eq _ t]
    exact tendsto_finsetSum _ fun k _ ↦
      ((B.flip _).continuous.tendsto _).comp ((h_lim (k + 1) ω).comp hφ.tendsto_atTop)

end Nat

end TauCeti
