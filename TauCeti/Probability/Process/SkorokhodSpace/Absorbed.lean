/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Lifetime

import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue

/-!
# Absorbed strong Markov families of real càdlàg paths

A family `P : ℝ≥0 → Measure (Cadlag ℝ)` of laws of real càdlàg paths, indexed by the starting
point, is *absorbed* (`TauCeti.Cadlag.IsAbsorbed`) when it depends measurably on the starting point,
each `P x` is a probability measure under which the path almost surely starts at `x`, is
nonnegative and stays at zero once it has reached zero, and the family has the strong Markov
property (`TauCeti.Cadlag.IsStrongMarkov`): for every stopping time `T` of the right-continuous
hull `𝓕` of the canonical filtration, every event `H` of the σ-algebra `𝓕_T` and every Borel set
`B` of paths,
`P x (H ∩ {T < ∞} ∩ {θ_T X ∈ B}) = ∫_{H ∩ {T < ∞}} P (X_T) B dP x`,
where `θ_T X = X (T + ·)` is the path seen from time `T` (`TauCeti.Cadlag.shift`). No separation
from zero before the lifetime is assumed. These are the families underlying positive Markov
processes absorbed at zero, such as positive self-similar Markov processes and the cells of
growth-fragmentations.

The first section records that a path shifted before its lifetime loses exactly the elapsed time
from its lifetime (`TauCeti.Cadlag.life_shift`), with no regularity assumption. The second shows
that the value of a càdlàg path at a stopping time is measurable for the stopped σ-algebra
(`TauCeti.Cadlag.measurable_apply_toNNReal`), so the integrand of the strong Markov identity is
meaningful.

## Main results

* `TauCeti.Cadlag.IsAbsorbed.setLIntegral_comp_shift`: the strong Markov identity extends from
  events to nonnegative functions `F (X, θ_T X)` jointly measurable for `𝓕_T` in the past path and
  Borel in the future path.
* `TauCeti.Cadlag.IsAbsorbed.kernel`: the family as a Markov kernel, and
  `TauCeti.Cadlag.IsAbsorbed.transition`: its coordinate transition kernels, which are jointly
  measurable in time and state (`TauCeti.Cadlag.IsAbsorbed.measurable_transition`), start from the
  identity (`TauCeti.Cadlag.IsAbsorbed.transition_zero`) and satisfy the Chapman–Kolmogorov
  equation (`TauCeti.Cadlag.IsAbsorbed.transition_add`).
* `TauCeti.Cadlag.IsAbsorbed.eq_dirac_const_zero`: the law from zero is the point mass at the
  zero path.
* `TauCeti.Cadlag.isAbsorbed_dirac`: a deterministic semiflow of real càdlàg paths whose path from
  zero is the zero path gives an absorbed family, for instance
  `TauCeti.Cadlag.isAbsorbed_dirac_tsub`, the paths `t ↦ (x - t)₊` that reach zero in finite time.

## References

* J. Lamperti, *Semi-stable Markov processes. I*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 22
  (1972), 205–225, §§2–3.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §13.3.
* R. M. Blumenthal and R. K. Getoor, *Markov Processes and Potential Theory*, Academic Press,
  1968, Chapter I.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Cadlag

/-! ### The lifetime after a shift -/

section Shift

variable {w : Cadlag ℝ} {s : ℝ≥0}

/-- Before the lifetime of `w`, a time `t` is before the lifetime of the path seen from time `s`
exactly when `s + t` is before the lifetime of `w`. -/
theorem coe_lt_life_shift_iff (h : (s : ℝ≥0∞) < life w) (t : ℝ≥0) :
    (t : ℝ≥0∞) < life (shift s w) ↔ ((s + t : ℝ≥0) : ℝ≥0∞) < life w := by
  simp only [coe_lt_life_iff, shift_apply]
  constructor
  · rintro ⟨ε₁, hε₁, h₁⟩
    obtain ⟨ε₀, hε₀, h₀⟩ := coe_lt_life_iff.1 h
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun r hr ↦ ?_⟩
    rcases le_total r s with hrs | hsr
    · exact (min_le_left _ _).trans (h₀ r hrs)
    · have hr' := h₁ (r - s) (tsub_le_iff_left.2 hr)
      rw [add_tsub_cancel_of_le hsr] at hr'
      exact (min_le_right _ _).trans hr'
  · rintro ⟨ε, hε, h'⟩
    exact ⟨ε, hε, fun r hr ↦ h' _ (add_le_add le_rfl hr)⟩

/-- A path seen from a time `s` before its lifetime has the remaining lifetime `life w - s`. No
regularity of the path is needed. -/
theorem life_shift (h : (s : ℝ≥0∞) < life w) : life (shift s w) = life w - s := by
  have key (t : ℝ≥0) : (t : ℝ≥0∞) < life (shift s w) ↔ (t : ℝ≥0∞) < life w - s := by
    rw [coe_lt_life_shift_iff h, ENNReal.coe_add, lt_tsub_iff_left]
  exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).1 ht).le)
    (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).2 ht).le)

end Shift

/-! ### The value at a stopping time -/

section StoppingTime

variable {E : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag E))}
  {T : Cadlag E → ℝ≥0∞}

/-- The value of a càdlàg path at a stopping time `T` of a filtration containing the canonical one
is measurable for the stopped σ-algebra. On `{T = ∞}` the time `T.toNNReal` is `0`. -/
theorem measurable_apply_toNNReal (h𝓕 : canonicalFiltration E ≤ 𝓕) (hT : IsStoppingTime 𝓕 T) :
    Measurable[hT.measurableSpace] fun x : Cadlag E ↦ x (T x).toNNReal := by
  have hadapt := canonicalFiltration_le_iff.1 h𝓕
  have hprog : IsStronglyProgressive 𝓕 fun t (x : Cadlag E) ↦ x t :=
    StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      (fun t ↦ (hadapt t).stronglyMeasurable) fun x ↦ x.isCadlag.isRightContinuous
  have h0 : Measurable[hT.measurableSpace] fun x : Cadlag E ↦ x 0 :=
    (hadapt 0).mono (hT.le_measurableSpace_of_const_le fun _ ↦ bot_le) le_rfl
  have htop : MeasurableSet[hT.measurableSpace] {x | T x = ⊤} :=
    hT.measurable (measurableSet_singleton ⊤)
  have heq : (fun x : Cadlag E ↦ x (T x).toNNReal) =
      {x | T x = ⊤}.piecewise (fun x ↦ x 0) (stoppedValue (fun t x ↦ x t) T) := by
    ext1 x
    by_cases hx : T x = ⊤
    · simp [hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      rw [MeasureTheory.stoppedValue_of_eq (i := (T x).toNNReal) (ENNReal.coe_toNNReal hx).symm]
  rw [heq]
  exact Measurable.piecewise htop h0 (measurable_stoppedValue hprog hT)

end StoppingTime

/-! ### Absorbed strong Markov families -/

/-- The **strong Markov property** of a family `P` of laws of real càdlàg paths indexed by the
starting point: for every starting point `x`, every stopping time `T` of the right-continuous hull
of the canonical filtration, every event `H` of the stopped σ-algebra and every Borel set `B` of
paths, the probability under `P x` that `H` occurs, `T` is finite and the path seen from `T` lies in
`B` is the integral over `H ∩ {T < ∞}` of the probability of `B` from the value at `T`. The value
at `T` is real, and is converted to a starting point by `Real.toNNReal`. -/
def IsStrongMarkov (P : ℝ≥0 → Measure (Cadlag ℝ)) : Prop :=
  ∀ (x : ℝ≥0) (T : Cadlag ℝ → ℝ≥0∞) (hT : IsStoppingTime (canonicalFiltration ℝ).rightCont T)
    (H : Set (Cadlag ℝ)), MeasurableSet[hT.measurableSpace] H →
    ∀ B : Set (Cadlag ℝ), MeasurableSet B →
      P x {w | w ∈ H ∧ T w < ⊤ ∧ shift (T w).toNNReal w ∈ B} =
        ∫⁻ w in {w | w ∈ H ∧ T w < ⊤}, P (w (T w).toNNReal).toNNReal B ∂P x

/-- An **absorbed family**: a measurable family `P` of probability laws of real càdlàg paths with
the strong Markov property, under which the path from `x` almost surely starts at `x`, is
nonnegative and stays at zero once it has reached zero. No separation from zero before the lifetime
is assumed. -/
structure IsAbsorbed (P : ℝ≥0 → Measure (Cadlag ℝ)) : Prop where
  /-- The law depends measurably on the starting point. -/
  measurable : Measurable P
  /-- Each law is a probability measure. -/
  isProbabilityMeasure (x : ℝ≥0) : IsProbabilityMeasure (P x)
  /-- The path from `x` starts at `x`. -/
  ae_apply_zero (x : ℝ≥0) : ∀ᵐ w ∂P x, w 0 = (x : ℝ)
  /-- The path is nonnegative. -/
  ae_nonneg (x : ℝ≥0) : ∀ᵐ w ∂P x, ∀ t, 0 ≤ w t
  /-- Once the path vanishes, it stays at zero. -/
  ae_absorbed (x : ℝ≥0) : ∀ᵐ w ∂P x, ∀ s t, s ≤ t → w s = 0 → w t = 0
  /-- The family has the strong Markov property. -/
  isStrongMarkov : IsStrongMarkov P

namespace IsAbsorbed

variable {P : ℝ≥0 → Measure (Cadlag ℝ)} (h : IsAbsorbed P)

include h

/-- An absorbed family as a Markov kernel from starting points to laws of paths. -/
noncomputable def kernel : Kernel ℝ≥0 (Cadlag ℝ) where
  toFun := P
  measurable' := h.measurable

/-- The kernel of an absorbed family recovers the family. -/
@[simp] theorem coe_kernel : ⇑h.kernel = P := (rfl)

/-- The kernel of an absorbed family is a Markov kernel. -/
instance isMarkovKernel_kernel : IsMarkovKernel h.kernel :=
  ⟨fun x ↦ h.isProbabilityMeasure x⟩

/-- The strong Markov identity of an absorbed family, extended from events to nonnegative functions
of the path and of the path seen from a stopping time `T`, jointly measurable for the stopped
σ-algebra of `T` in the first argument and Borel in the second. -/
theorem setLIntegral_comp_shift (x : ℝ≥0) {T : Cadlag ℝ → ℝ≥0∞}
    (hT : IsStoppingTime (canonicalFiltration ℝ).rightCont T)
    {F : Cadlag ℝ × Cadlag ℝ → ℝ≥0∞}
    (hF : Measurable[hT.measurableSpace.prod inferInstance] F) :
    ∫⁻ w in {w | T w < ⊤}, F (w, shift (T w).toNNReal w) ∂P x =
      ∫⁻ w in {w | T w < ⊤}, ∫⁻ w', F (w, w') ∂P (w (T w).toNNReal).toNNReal ∂P x := by
  have := h.isProbabilityMeasure x
  have hm := hT.measurableSpace_le
  -- The law from the value at `T`, as a kernel on the stopped σ-algebra.
  let κ := h.kernel.comap (mγ := hT.measurableSpace) (fun w ↦ (w (T w).toNNReal).toNNReal)
    (measurable_real_toNNReal.comp (measurable_apply_toNNReal (Filtration.le_rightCont _) hT))
  have hY : Measurable fun w : Cadlag ℝ ↦ shift (T w).toNNReal w :=
    (ENNReal.measurable_toNNReal.comp hT.measurable').cadlagShift measurable_id
  have hpair : @Measurable _ _ _ (hT.measurableSpace.prod inferInstance)
      fun w : Cadlag ℝ ↦ (w, shift (T w).toNNReal w) := (measurable_id'' hm).prodMk hY
  -- The joint law of the path and the shifted path is the stopped law composed with `κ`.
  have heq : @Measure.map _ _ _ (hT.measurableSpace.prod inferInstance)
      (fun w : Cadlag ℝ ↦ (w, shift (T w).toNNReal w)) ((P x).restrict {w | T w < ⊤}) =
        ((P x).restrict {w | T w < ⊤}).trim hm ⊗ₘ κ := by
    refine Measure.ext_prod fun {H B} hH hB ↦ ?_
    rw [Measure.map_apply hpair (hH.prod hB), Measure.compProd_apply_prod hH hB,
      restrict_trim hm _ hH, lintegral_trim hm (κ.measurable_coe hB), Set.mk_preimage_prod,
      preimage_id', Measure.restrict_apply ((hm _ hH).inter (hY hB)),
      Measure.restrict_restrict (hm _ hH)]
    simp only [κ, Kernel.comap_apply, coe_kernel]
    exact (congrArg (P x) (by ext; simp; tauto)).trans (h.isStrongMarkov x T hT H hH B hB)
  rw [← @lintegral_map _ _ _ (hT.measurableSpace.prod inferInstance) _ _ _ hF hpair, heq,
    Measure.lintegral_compProd hF, lintegral_trim hm hF.lintegral_kernel_prod_right']
  simp only [κ, Kernel.comap_apply, coe_kernel]

/-- The coordinate transition kernel of an absorbed family at time `t`: the law of the value at time
`t` of the path from each starting point. -/
noncomputable def transition (t : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 :=
  h.kernel.map fun w ↦ (w t).toNNReal

omit h in
private theorem measurable_toNNReal_eval (t : ℝ≥0) :
    Measurable fun w : Cadlag ℝ ↦ (w t).toNNReal :=
  measurable_real_toNNReal.comp (measurable_eval t)

/-- The transition kernel at time `t` from `x` is the image of `P x` under the value at time `t`. -/
theorem transition_apply (t x : ℝ≥0) :
    h.transition t x = (P x).map fun w ↦ (w t).toNNReal :=
  Kernel.map_apply _ (measurable_toNNReal_eval t) x

/-- The transition probability of a measurable set of states. -/
theorem transition_apply' (t x : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    h.transition t x B = P x {w | (w t).toNNReal ∈ B} :=
  Kernel.map_apply' _ (measurable_toNNReal_eval t) x hB

/-- The transition kernels of an absorbed family are Markov kernels. -/
instance isMarkovKernel_transition (t : ℝ≥0) : IsMarkovKernel (h.transition t) :=
  Kernel.IsMarkovKernel.map _ (measurable_toNNReal_eval t)

/-- The transition kernels are jointly measurable in the time and the starting point. -/
theorem measurable_transition :
    Measurable fun p : ℝ≥0 × ℝ≥0 ↦ h.transition p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [h.transition_apply' _ _ hB]
  have hS : MeasurableSet {q : (ℝ≥0 × ℝ≥0) × Cadlag ℝ | (q.2 q.1.1).toNNReal ∈ B} :=
    measurable_real_toNNReal.comp (measurable_eval₂.comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))) hB
  exact (h.kernel.comap Prod.snd measurable_snd).measurable_kernel_prodMk_left hS

/-- At time zero the transition kernel is the identity. -/
theorem transition_zero : h.transition 0 = Kernel.id := by
  ext1 x
  have := h.isProbabilityMeasure x
  have hae : (fun w : Cadlag ℝ ↦ (w 0).toNNReal) =ᵐ[P x] fun _ ↦ x :=
    (h.ae_apply_zero x).mono fun w hw ↦ by simp [hw]
  rw [h.transition_apply, Kernel.id_apply, Measure.map_congr hae, Measure.map_const, measure_univ,
    one_smul]

/-- The **Chapman–Kolmogorov equation**: the transition kernel at time `s + t` is the transition
kernel at time `s` followed by the transition kernel at time `t`. -/
theorem transition_add (s t : ℝ≥0) :
    h.transition (s + t) = h.transition t ∘ₖ h.transition s := by
  ext x B hB
  have hB' : MeasurableSet {w : Cadlag ℝ | (w t).toNNReal ∈ B} := measurable_toNNReal_eval t hB
  have hM := h.isStrongMarkov x (fun _ ↦ (s : ℝ≥0∞)) (isStoppingTime_const _ s) univ
    MeasurableSet.univ _ hB'
  simp only [mem_univ, ENNReal.coe_lt_top, and_self, true_and, ENNReal.toNNReal_coe,
    ofPred_true, Measure.restrict_univ, mem_ofPred_eq, shift_apply] at hM
  rw [h.transition_apply' _ _ hB, Kernel.comp_apply' _ _ _ hB, hM, h.transition_apply,
    lintegral_map ((h.transition t).measurable_coe hB) (measurable_toNNReal_eval s)]
  simp_rw [h.transition_apply' _ _ hB]

/-- From the starting point zero, the path is almost surely the zero path. -/
theorem ae_eq_const_zero : ∀ᵐ w ∂P 0, w = const 0 := by
  filter_upwards [h.ae_apply_zero 0, h.ae_absorbed 0] with w h0 habs
  ext t
  rw [const_apply]
  exact habs 0 t bot_le (by simpa using h0)

/-- The law of an absorbed family from zero is the point mass at the zero path. -/
theorem eq_dirac_const_zero : P 0 = Measure.dirac (const 0) := by
  have := h.isProbabilityMeasure 0
  rw [← Measure.map_id (μ := P 0), Measure.map_congr (f := id) h.ae_eq_const_zero,
    Measure.map_const, measure_univ, one_smul]

end IsAbsorbed

/-! ### Deterministic semiflows -/

/-- A deterministic semiflow of real càdlàg paths gives an absorbed family of point masses when
the path `φ x` starts at `x`, the path from `x` seen from any time `s` is the path from its value
at `s`, and the path from zero is the zero path. The paths are then nonnegative and stay at zero
once they reach it. -/
theorem isAbsorbed_dirac {φ : ℝ≥0 → Cadlag ℝ} (hφ : Measurable φ) (h0 : ∀ x, φ x 0 = x)
    (hflow : ∀ x s, shift s (φ x) = φ (φ x s).toNNReal) (hzero : φ 0 = const 0) :
    IsAbsorbed fun x ↦ Measure.dirac (φ x) where
  measurable := Measure.measurable_dirac.comp hφ
  isProbabilityMeasure _ := inferInstance
  ae_apply_zero x := by simp [ae_dirac_eq, h0]
  ae_nonneg x := by
    refine (ae_dirac_eq (φ x)).symm ▸ fun t ↦ ?_
    have h := congrArg (· 0) (hflow x t)
    simp only [shift_apply, add_zero, h0] at h
    exact h ▸ NNReal.coe_nonneg _
  ae_absorbed x := by
    refine (ae_dirac_eq (φ x)).symm ▸ fun s t hst hs ↦ ?_
    have h := congrArg (· (t - s)) (hflow x s)
    simpa only [shift_apply, add_tsub_cancel_of_le hst, hs, Real.toNNReal_zero, hzero,
      const_apply] using h
  isStrongMarkov x T hT H _ B _ := by
    classical
    dsimp only
    rw [restrict_dirac, Measure.dirac_apply]
    split_ifs with hx
    · rw [lintegral_dirac, ← hflow, Measure.dirac_apply]
      simp [indicator, hx.1, hx.2]
    · simp only [mem_ofPred_eq, not_and] at hx
      simp only [indicator, mem_ofPred_eq, lintegral_zero_measure, ite_eq_right_iff]
      exact fun h ↦ absurd h.2.1 (hx h.1)

/-- The paths `t ↦ (x - t)₊`, which decrease linearly and are absorbed at zero at time `x`, form an
absorbed family. -/
theorem isAbsorbed_dirac_tsub :
    IsAbsorbed fun x : ℝ≥0 ↦ Measure.dirac (ofFun fun t ↦ ((x - t : ℝ≥0) : ℝ)) := by
  have hc (x : ℝ≥0) : IsCadlag fun t : ℝ≥0 ↦ ((x - t : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).isCadlag
  refine isAbsorbed_dirac ?_ (fun x ↦ ?_) (fun x s ↦ ?_) ?_
  · refine measurable_iff_eval.2 fun t ↦ ?_
    simp_rw [coe_ofFun (hc _)]
    exact (measurable_id.sub_const t).coe_nnreal_real
  · simp
  · ext t
    simp only [shift_apply, coe_ofFun (hc _), Real.toNNReal_coe]
    rw [tsub_tsub]
  · ext t
    rw [const_apply]
    exact (congrFun (coe_ofFun (hc 0)) t).trans (by simp)

end TauCeti.Cadlag
