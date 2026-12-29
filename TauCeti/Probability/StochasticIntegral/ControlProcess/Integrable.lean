/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Induction

/-!
# Processes integrable with respect to a control process

Let `A` be a real process, whose paths should be thought of as monotone and right-continuous. A
process `V` is integrable with respect to `A` if it is predictable and if
`∫_{(⊥, t]} ‖V_s(ω)‖² dA_s(ω)` is finite for all `t` and `ω`, where `dA(ω)` is the Stieltjes
measure of the path of `A`.

The definition makes sense on every linear order with a second-countable order topology, but it has
the intended meaning only if the closed intervals of the time index are compact. In that case
`dA(ω)` gives mass `A_t(ω) - A_s(ω)` to `(s, t]` for a monotone right-continuous path. Without
compactness, `dA(ω)` can give less mass to `(s, t]`, and it can be `0` even if the path is
continuous and strictly increasing: on the nonnegative rationals with `A_t(ω) = t`, every
predictable process is integrable with respect to `A`.

In Métivier's construction of the stochastic integral, `A` is a control process of the integrator
`X`: it bounds the elementary integrals against `X` in `L²`. The elementary integral then extends
by continuity to the processes which are integrable with respect to `A`. The class defined here
does not involve `X`.

The class is stable under sums, and it contains with a process the predictable processes dominated
by it. If the processes take values in a normed space over a field `𝕜`, it is a vector space over
`𝕜`. It contains the simple processes and the predictable processes which are bounded on each
interval `[⊥, t]`. Every property of processes which holds for the simple processes and is stable
under sums of bounded predictable processes and under dominated pointwise limits of bounded
predictable processes holds for the whole class. This is the monotone class principle
`TauCeti.IsControlIntegrable.induction`, which extends identities from the elementary integral to
the stochastic integral.

## Main definitions

* `TauCeti.IsControlIntegrable 𝓕 A V`: `V` is predictable and `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t`
  and `ω`.

## Main statements

* `TauCeti.isControlIntegrable_iff_memLp`: the finiteness of the integrals says that the paths of
  `V` are in `L²((⊥, t], dA)` for all `t`.
* `TauCeti.IsControlIntegrable.mono`, `TauCeti.IsControlIntegrable.of_tendsto`: stability under
  domination and under dominated pointwise limits.
* `TauCeti.IsControlIntegrable.tendsto_setLIntegral_eNorm_sq`: pathwise dominated convergence of the
  integrals `∫_{(⊥, t]} ‖U_k‖² dA` to `0`.
* `MeasureTheory.IsStronglyPredictable.isControlIntegrable_of_bddAbove`: a predictable process with
  paths bounded on each `[⊥, t]` is integrable with respect to every process.
* `TauCeti.IsControlIntegrable.induction`: the monotone class principle.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§23–24.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Integral/Construction.lean`, `BrownianMotion/Integral/Properties.lean` and
`BrownianMotion/Integral/Induction.lean` by Rémy Degenne, the declaration
`ProbabilityTheory.IsControlIntegrable` and the lemmas in its namespace. The proofs through `L²`
spaces are new.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {A A₁ A₂ : ι → Ω → ℝ} {V W : ι → Ω → E}

variable (𝓕) in
/-- A process `V` is **integrable with respect to a process `A`** if it is predictable and
`∫_{(⊥, t]} ‖V_s(ω)‖² dA_s(ω) < ∞` for all `t` and `ω`. Here `dA(ω)` is the Stieltjes measure of the
path of `A`, which is `0` if the path is not monotone and right-continuous. The value of `V` at `⊥`
plays no role in the second condition.

If the closed intervals of the time index are not compact, then the Stieltjes measure can give to
`(s, t]` less mass than the increment `A_t(ω) - A_s(ω)`. It can be `0` even if the path is
continuous and strictly increasing, for instance on the nonnegative rationals with `A_t(ω) = t`, and
the second condition is then always satisfied. -/
structure IsControlIntegrable (A : ι → Ω → ℝ) (V : ι → Ω → E) : Prop where
  /-- A process integrable with respect to `A` is predictable. -/
  isStronglyPredictable : IsStronglyPredictable 𝓕 V
  /-- The integrals `∫_{(⊥, t]} ‖V‖² dA` are finite. -/
  lintegral_ne_top (ω : Ω) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞

/-- A process `V` is integrable with respect to `A` exactly when it is predictable and its paths
are in `L²((⊥, t], dA)` for all `t`. -/
theorem isControlIntegrable_iff_memLp :
    IsControlIntegrable 𝓕 A V ↔ IsStronglyPredictable 𝓕 V ∧
      ∀ ω t, MemLp (V · ω) 2 ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t)) := by
  have h_iff (hV : IsStronglyPredictable 𝓕 V) (ω : Ω) (t : ι) :
      MemLp (V · ω) 2 ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t)) ↔
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞ :=
    hV.stronglyMeasurable_path.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.trans
      lt_top_iff_ne_top
  exact ⟨fun ⟨hV, h⟩ ↦ ⟨hV, fun ω t ↦ (h_iff hV ω t).2 (h ω t)⟩,
    fun ⟨hV, h⟩ ↦ ⟨hV, fun ω t ↦ (h_iff hV ω t).1 (h ω t)⟩⟩

namespace IsControlIntegrable

/-- The paths of a process integrable with respect to `A` are in `L²((⊥, t], dA)`. -/
theorem memLp (hV : IsControlIntegrable 𝓕 A V) (ω : Ω) (t : ι) :
    MemLp (V · ω) 2 ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t)) :=
  (isControlIntegrable_iff_memLp.1 hV).2 ω t

/-! ### Domination -/

/-- A predictable process whose norm is at most the norm of a process integrable with respect to
`A`, except possibly at `⊥`, is integrable with respect to `A`. -/
theorem mono {Φ : ι → Ω → F} (hΦ : IsControlIntegrable 𝓕 A Φ) (hV : IsStronglyPredictable 𝓕 V)
    (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, ‖V t ω‖ ≤ ‖Φ t ω‖) : IsControlIntegrable 𝓕 A V :=
  isControlIntegrable_iff_memLp.2 ⟨hV, fun ω t ↦
    (hΦ.memLp ω t).of_le hV.stronglyMeasurable_path.aestronglyMeasurable <|
      ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs ↦ h hs.1 ω⟩

/-- A predictable process whose norm is at most a real process integrable with respect to `A`,
except possibly at `⊥`, is integrable with respect to `A`. -/
theorem of_norm_le {Φ : ι → Ω → ℝ} (hΦ : IsControlIntegrable 𝓕 A Φ)
    (hV : IsStronglyPredictable 𝓕 V) (h : ∀ ⦃t⦄, ⊥ < t → ∀ ω, ‖V t ω‖ ≤ Φ t ω) :
    IsControlIntegrable 𝓕 A V :=
  hΦ.mono hV fun _ ht ω ↦ (h ht ω).trans (Real.le_norm_self _)

/-- A pointwise limit of predictable processes whose norms are at most a real process integrable
with respect to `A`, except possibly at `⊥`, is integrable with respect to `A`. -/
theorem of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] [l.IsCountablyGenerated]
    {W : κ → ι → Ω → E} {Φ : ι → Ω → ℝ} (hΦ : IsControlIntegrable 𝓕 A Φ)
    (hW : ∀ n, IsStronglyPredictable 𝓕 (W n)) (h : ∀ n ⦃t⦄, ⊥ < t → ∀ ω, ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (W · t ω) l (𝓝 (V t ω))) : IsControlIntegrable 𝓕 A V :=
  hΦ.of_norm_le
    (.of_stronglyMeasurable_uncurry <| stronglyMeasurable_of_tendsto l
      (fun n ↦ (hW n).stronglyMeasurable_uncurry) <| tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
    fun t ht ω ↦ le_of_tendsto' (h_lim t ω).norm fun n ↦ h n ht ω

/-- **Pathwise dominated convergence.** Let `Φ` be integrable with respect to `A`, and fix `ω` and
`T`. Suppose that, eventually in `k`, the function `t ↦ ‖U k t ω‖²` is almost everywhere measurable
and `‖U k t ω‖ ≤ Φ t ω` for almost every `t`, and that `U k t ω → 0` for almost every `t`, all with
respect to the restriction of `dA(ω)` to `(⊥, T]`. Then `∫_{(⊥, T]} ‖U k‖² dA → 0` at `ω`. -/
theorem tendsto_setLIntegral_eNorm_sq {H κ : Type*} [SeminormedAddCommGroup H] {l : Filter κ}
    [l.IsCountablyGenerated] {U : κ → ι → Ω → H} {Φ : ι → Ω → ℝ} (hΦ : IsControlIntegrable 𝓕 A Φ)
    {ω : Ω} {T : ι}
    (hU : ∀ᶠ k in l, AEMeasurable (fun s ↦ ‖U k s ω‖ₑ ^ 2)
      ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T)))
    (h_le : ∀ᶠ k in l, ∀ᵐ s ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T),
      ‖U k s ω‖ ≤ Φ s ω)
    (h_lim : ∀ᵐ s ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T),
      Tendsto (U · s ω) l (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ s in Ioc ⊥ T, ‖U k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)))
      l (𝓝 0) := by
  have h_dct := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T))
    (F := fun k s ↦ ‖U k s ω‖ₑ ^ 2) (f := fun _ ↦ 0) (l := l) (fun s ↦ ‖Φ s ω‖ₑ ^ 2) hU
    (h_le.mono fun k hk ↦ hk.mono fun s hs ↦ ?_) (hΦ.lintegral_ne_top ω T)
    (h_lim.mono fun s hs ↦ ?_)
  · simpa using h_dct
  · gcongr
    exact eNorm_le_iff_norm_le.2 (hs.trans (Real.le_norm_self _))
  · simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto _).comp hs.eNorm

/-- The norm of a process integrable with respect to `A` is integrable with respect to `A`. -/
theorem norm (hV : IsControlIntegrable 𝓕 A V) : IsControlIntegrable 𝓕 A fun t ω ↦ ‖V t ω‖ :=
  hV.mono hV.isStronglyPredictable.norm fun _ _ _ ↦ (norm_norm _).le

/-! ### Linearity in the integrand -/

/-- The zero process is integrable with respect to every process. -/
@[simp]
theorem zero : IsControlIntegrable 𝓕 A (0 : ι → Ω → E) :=
  isControlIntegrable_iff_memLp.2 ⟨isStronglyPredictable_const 𝓕 0, fun _ _ ↦ .zero⟩

/-- The sum of two processes integrable with respect to `A` is integrable with respect to `A`. -/
theorem add (hV : IsControlIntegrable 𝓕 A V) (hW : IsControlIntegrable 𝓕 A W) :
    IsControlIntegrable 𝓕 A (V + W) :=
  isControlIntegrable_iff_memLp.2 ⟨hV.isStronglyPredictable.add hW.isStronglyPredictable,
    fun ω t ↦ (hV.memLp ω t).add (hW.memLp ω t)⟩

/-- A scalar multiple of a process integrable with respect to `A` is integrable with respect to
`A`. -/
theorem smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hV : IsControlIntegrable 𝓕 A V) (c : 𝕜) : IsControlIntegrable 𝓕 A (c • V) :=
  isControlIntegrable_iff_memLp.2 ⟨hV.isStronglyPredictable.const_smul c,
    fun ω t ↦ (hV.memLp ω t).const_smul c⟩

/-- The opposite of a process integrable with respect to `A` is integrable with respect to `A`. -/
theorem neg (hV : IsControlIntegrable 𝓕 A V) : IsControlIntegrable 𝓕 A (-V) :=
  hV.mono hV.isStronglyPredictable.neg fun _ _ _ ↦ (norm_neg _).le

/-- The difference of two processes integrable with respect to `A` is integrable with respect to
`A`. -/
theorem sub (hV : IsControlIntegrable 𝓕 A V) (hW : IsControlIntegrable 𝓕 A W) :
    IsControlIntegrable 𝓕 A (V - W) :=
  sub_eq_add_neg V W ▸ hV.add hW.neg

/-! ### Dependence on the control process -/

/-- A process integrable with respect to `A` is integrable with respect to `c A`, for `c ≥ 0`. -/
theorem const_mul_control (hV : IsControlIntegrable 𝓕 A V) {c : ℝ} (hc : 0 ≤ c) :
    IsControlIntegrable 𝓕 (fun t ω ↦ c * A t ω) V where
  isStronglyPredictable := hV.isStronglyPredictable
  lintegral_ne_top ω t := by
    rw [stieltjesMeasureOfMono_const_mul hc, Measure.restrict_smul, lintegral_smul_measure]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hV.lintegral_ne_top ω t)

/-- A process integrable with respect to `A₁` and to `A₂`, two processes with monotone
right-continuous paths, is integrable with respect to `A₁ + A₂`. -/
theorem add_control [CompactIccSpace ι]
    (hV₁ : IsControlIntegrable 𝓕 A₁ V) (hV₂ : IsControlIntegrable 𝓕 A₂ V)
    (hA₁ : ∀ ω, Monotone (A₁ · ω)) (hA₁_rc : ∀ ω, IsRightContinuous (A₁ · ω))
    (hA₂ : ∀ ω, Monotone (A₂ · ω)) (hA₂_rc : ∀ ω, IsRightContinuous (A₂ · ω)) :
    IsControlIntegrable 𝓕 (A₁ + A₂) V where
  isStronglyPredictable := hV₁.isStronglyPredictable
  lintegral_ne_top ω t := by
    have h : stieltjesMeasureOfMono ((A₁ + A₂) · ω) =
        stieltjesMeasureOfMono (A₁ · ω) + stieltjesMeasureOfMono (A₂ · ω) :=
      (hA₁ ω).stieltjesMeasureOfMono_add (hA₁_rc ω) (hA₂ ω) (hA₂_rc ω)
    rw [h, Measure.restrict_add, lintegral_add_measure]
    exact ENNReal.add_ne_top.2 ⟨hV₁.lintegral_ne_top ω t, hV₂.lintegral_ne_top ω t⟩

end IsControlIntegrable

/-! ### Bounded processes -/

/-- A predictable process whose paths are bounded on each interval `[⊥, t]` is integrable with
respect to every process. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.isControlIntegrable_of_bddAbove
    (hV : IsStronglyPredictable 𝓕 V) (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsControlIntegrable 𝓕 A V := by
  refine isControlIntegrable_iff_memLp.2 ⟨hV, fun ω t ↦ ?_⟩
  obtain ⟨C, hC⟩ := h ω t
  have : IsFiniteMeasure ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t)) := by
    rw [isFiniteMeasure_restrict]
    by_cases hA : Monotone (A · ω) ∧ IsRightContinuous (A · ω)
    · rw [hA.1.stieltjesMeasureOfMono_eq_toMeasure hA.2]
      exact ((StieltjesFunction.toMeasure_Ioc_le _ _ _).trans_lt ENNReal.ofReal_lt_top).ne
    · simp [stieltjesMeasureOfMono_of_not hA]
  exact .of_bound hV.stronglyMeasurable_path.aestronglyMeasurable C <|
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC (mem_image_of_mem _ hs.2)

/-- A bounded predictable process is integrable with respect to every process. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.isControlIntegrable_of_bound
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) :
    IsControlIntegrable 𝓕 A V :=
  hV.isControlIntegrable_of_bddAbove fun ω _ ↦ ⟨C, forall_mem_image.2 fun s _ ↦ hC s ω⟩

/-- If the intervals `[⊥, t]` are finite, for instance on `ℕ`, then every predictable process is
integrable with respect to every process. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.isControlIntegrable_of_locallyFiniteOrderBot
    [LocallyFiniteOrderBot ι] (hV : IsStronglyPredictable 𝓕 V) : IsControlIntegrable 𝓕 A V :=
  hV.isControlIntegrable_of_bddAbove fun _ t ↦ ((finite_Iic t).image _).bddAbove

/-- A constant process is integrable with respect to every process. -/
theorem IsControlIntegrable.const (c : E) : IsControlIntegrable 𝓕 A fun _ _ ↦ c :=
  (isStronglyPredictable_const 𝓕 c).isControlIntegrable_of_bound fun _ _ ↦ le_rfl

variable [NormedSpace ℝ E]

/-- A simple process is integrable with respect to every process. -/
theorem SimpleProcess.isControlIntegrable (W : SimpleProcess E 𝓕) : IsControlIntegrable 𝓕 A W :=
  let ⟨_, hC⟩ := W.exists_norm_coe_le
  W.isStronglyPredictable.isControlIntegrable_of_bound hC

/-- **Monotone class principle for the processes integrable with respect to `A`**: a property of
processes which holds for simple processes, is stable under sums of bounded predictable processes,
and is stable under pointwise limits of sequences of bounded predictable processes dominated by a
real process integrable with respect to `A`, holds for every process integrable with respect to `A`.
The bounds of the processes in the sequence need not be uniform.

See `MeasureTheory.IsStronglyPredictable.induction_of_norm_le` for the principle for bounded
predictable processes. -/
theorem IsControlIntegrable.induction {motive : (ι → Ω → E) → Prop}
    (simple : ∀ W : SimpleProcess E 𝓕, motive W)
    (add : ∀ ⦃V W : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V → IsStronglyPredictable 𝓕 W →
      (∃ C, ∀ t ω, ‖V t ω‖ ≤ C) → (∃ C, ∀ t ω, ‖W t ω‖ ≤ C) → motive V → motive W →
      motive (V + W))
    (lim : ∀ ⦃W : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃Φ : ι → Ω → ℝ⦄,
      (∀ n, IsStronglyPredictable 𝓕 (W n)) → (∀ n, ∃ C, ∀ t ω, ‖W n t ω‖ ≤ C) →
      IsControlIntegrable 𝓕 A Φ →
      (∀ n t ω, ‖W n t ω‖ ≤ Φ t ω) → (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) →
      (∀ n, motive (W n)) → motive V)
    (hV : IsControlIntegrable 𝓕 A V) : motive V := by
  obtain ⟨W, hW, -, hW_le, hWV, h_lim⟩ := hV.isStronglyPredictable.exists_seq_tendsto_norm_le
  exact lim hW (fun n ↦ ⟨n, hW_le n⟩) hV.norm hWV h_lim fun n ↦
    (hW n).induction_of_norm_le simple add
      (fun _ _ C h hC ↦ lim h (fun n ↦ ⟨C, hC n⟩) (.const C) hC) (hW_le n)

end TauCeti
