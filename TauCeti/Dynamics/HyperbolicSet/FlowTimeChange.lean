/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow
public import TauCeti.Dynamics.HyperbolicSet.Uniqueness

/-!
# Time reversal, time changes and time maps of hyperbolic sets of flows

Let `Λ` carry a hyperbolic splitting `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` of a real flow `g`, with
constants `C` and `κ`.

* The reversed flow `t ↦ g^(−t)` (`Flow.reverse`) has generator `−X`, and the same subspaces with
  `E^s` and `E^u` exchanged form a hyperbolic splitting of it with the same constants
  (`TauCeti.FlowHyperbolicSplitting.reverse`).
* For `a > 0`, the rescaled flow `t ↦ g^(at)` (`Flow.timeChange`) has generator `aX`, and the same
  subspaces form a hyperbolic splitting of it with constant `C` and rate `aκ`
  (`TauCeti.FlowHyperbolicSplitting.timeChange`).

Hence a hyperbolic set of `g` is a hyperbolic set of the reversed flow and of every positive
rescaling of `g`, and the same holds for Anosov flows. Finally, no time map of an Anosov flow on a
nonempty manifold is an Anosov diffeomorphism (`TauCeti.IsAnosovFlow.not_isAnosov_of_coe_eq`):
the time-`t` map carries the generator `X(x)` to `X(g^t x)`, so the forward derivative orbit of
`X(x)` stays bounded, forcing `X(x)` into the stable subspace, while its length stays bounded
below, contradicting the decay of stable vectors.

## Main results

* `Flow.generator_reverse`: the generator of the reversed flow is `−X`.
* `TauCeti.IsFlowHyperbolicSet.reverse`, `TauCeti.IsAnosovFlow.reverse`: hyperbolicity passes to
  the reversed flow.
* `TauCeti.IsFlowHyperbolicSet.timeChange`, `TauCeti.IsAnosovFlow.timeChange`: hyperbolicity
  passes to positive rescalings of time.
* `TauCeti.IsAnosovFlow.not_isAnosov_of_coe_eq`: a time map of an Anosov flow on a nonempty
  manifold is not an Anosov diffeomorphism.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The time-`t` map of the reversed flow is the time-`(−t)` map. -/
theorem coe_reverse_apply (ϕ : Flow ℝ M) (t : ℝ) : ϕ.reverse t = ϕ (-t) :=
  funext (ϕ.reverse_apply t)

/-- The reversed flow is the time change by `−1`. -/
theorem reverse_eq_timeChange_neg_one (ϕ : Flow ℝ M) : ϕ.reverse = ϕ.timeChange (-1) :=
  Flow.ext fun t x ↦ by rw [reverse_apply, timeChange_apply, neg_one_mul]

variable (I) in
/-- The generator of the reversed flow is the negative of the generator. -/
@[simp]
theorem generator_reverse (ϕ : Flow ℝ M) (x : M) :
    ϕ.reverse.generator I x = -ϕ.generator I x := by
  rw [reverse_eq_timeChange_neg_one, generator_timeChange, neg_one_smul]

/-- Time reversal preserves the differentiability class of the joint flow. -/
theorem contMDiff_reverse {ϕ : Flow ℝ M} {n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun)) :
    ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.reverse.toFun) := by
  rw [reverse_eq_timeChange_neg_one]
  exact contMDiff_timeChange hϕ (-1)

end Flow

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {g : Flow ℝ M} {Λ : Set M}

/-- A set invariant under a flow is invariant under the reversed flow. -/
theorem isInvariant_reverse (h : IsInvariant g Λ) : IsInvariant g.reverse Λ :=
  fun t ↦ by rw [Flow.coe_reverse_apply]; exact h (-t)

/-- A set invariant under a flow is invariant under every time change of it. -/
theorem isInvariant_timeChange (h : IsInvariant g Λ) (a : ℝ) :
    IsInvariant (g.timeChange a) Λ :=
  fun t ↦ by rw [Flow.timeChange_apply]; exact h (a * t)

namespace FlowHyperbolicSplitting

/-- The splitting of the reversed flow `t ↦ g^(−t)`: the same subspaces with stable and unstable
exchanged, and the same constants. Its generator is `−X`, which spans the same line as `X`. -/
@[expose, simps]
def reverse (S : FlowHyperbolicSplitting I g Λ) : FlowHyperbolicSplitting I g.reverse Λ where
  C := S.C
  rate := S.rate
  stable := S.unstable
  unstable := S.stable
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  stable_eq_bot := S.unstable_eq_bot
  unstable_eq_bot := S.stable_eq_bot
  disjoint_span_generator x hx := by
    rw [Flow.generator_reverse, ← Set.neg_singleton, Submodule.span_neg]
    exact ((S.isCompl x hx).disjoint.mono_left le_sup_right).symm
  isCompl x hx := by
    rw [Flow.generator_reverse, ← Set.neg_singleton, Submodule.span_neg, sup_comm]
    exact (Disjoint.isCompl_sup_right_of_isCompl_sup_left (S.disjoint_span_generator x hx)
      (S.isCompl x hx)).symm
  map_stable x hx t := by rw [Flow.coe_reverse_apply]; exact S.map_unstable x hx (-t)
  map_unstable x hx t := by rw [Flow.coe_reverse_apply]; exact S.map_stable x hx (-t)
  norm_stable_le x hx t ht v hv := by
    rw [Flow.coe_reverse_apply]
    exact S.norm_unstable_le x hx t ht v hv
  norm_unstable_le x hx t ht v hv := by
    rw [Flow.coe_reverse_apply, neg_neg]
    exact S.norm_stable_le x hx t ht v hv

/-- The splitting of the rescaled flow `t ↦ g^(at)` for `a > 0`: the same subspaces, constant `C`
and rate `aκ`. Its generator is `aX`, which spans the same line as `X`. -/
@[expose, simps]
def timeChange (S : FlowHyperbolicSplitting I g Λ) {a : ℝ} (ha : 0 < a) :
    FlowHyperbolicSplitting I (g.timeChange a) Λ where
  C := S.C
  rate := a * S.rate
  stable := S.stable
  unstable := S.unstable
  C_pos := S.C_pos
  rate_pos := mul_pos ha S.rate_pos
  stable_eq_bot := S.stable_eq_bot
  unstable_eq_bot := S.unstable_eq_bot
  disjoint_span_generator x hx := by
    rw [Flow.generator_timeChange, Submodule.span_singleton_smul_eq (Ne.isUnit ha.ne')]
    exact S.disjoint_span_generator x hx
  isCompl x hx := by
    rw [Flow.generator_timeChange, Submodule.span_singleton_smul_eq (Ne.isUnit ha.ne')]
    exact S.isCompl x hx
  map_stable x hx t := by rw [Flow.timeChange_apply]; exact S.map_stable x hx (a * t)
  map_unstable x hx t := by rw [Flow.timeChange_apply]; exact S.map_unstable x hx (a * t)
  norm_stable_le x hx t ht v hv := by
    rw [Flow.timeChange_apply, show a * S.rate * t = S.rate * (a * t) by ring]
    exact S.norm_stable_le x hx (a * t) (mul_nonneg ha.le ht) v hv
  norm_unstable_le x hx t ht v hv := by
    rw [Flow.timeChange_apply, mul_neg, show a * S.rate * t = S.rate * (a * t) by ring]
    exact S.norm_unstable_le x hx (a * t) (mul_nonneg ha.le ht) v hv

end FlowHyperbolicSplitting

/-- A hyperbolic set of a flow is a hyperbolic set of the reversed flow. -/
theorem IsFlowHyperbolicSet.reverse (h : IsFlowHyperbolicSet I g Λ) :
    IsFlowHyperbolicSet I g.reverse Λ :=
  h.nonempty_flowHyperbolicSplitting.some.reverse.isFlowHyperbolicSet
    (Flow.contMDiff_reverse h.contMDiff) h.isCompact (isInvariant_reverse h.isInvariant)
    fun x hx ↦ by
      rw [Flow.generator_reverse, neg_ne_zero]
      exact h.generator_ne_zero hx

/-- A hyperbolic set of a flow `g` is a hyperbolic set of the rescaled flow `t ↦ g^(at)` for every
`a > 0`. -/
theorem IsFlowHyperbolicSet.timeChange (h : IsFlowHyperbolicSet I g Λ) {a : ℝ} (ha : 0 < a) :
    IsFlowHyperbolicSet I (g.timeChange a) Λ :=
  (h.nonempty_flowHyperbolicSplitting.some.timeChange ha).isFlowHyperbolicSet
    (Flow.contMDiff_timeChange h.contMDiff a) h.isCompact (isInvariant_timeChange h.isInvariant a)
    fun x hx ↦ by
      rw [Flow.generator_timeChange]
      exact smul_ne_zero ha.ne' (h.generator_ne_zero hx)

/-- The reversal of an Anosov flow is Anosov. -/
theorem IsAnosovFlow.reverse (h : IsAnosovFlow I g) : IsAnosovFlow I g.reverse :=
  isAnosovFlow_iff.2 ⟨h.compactSpace, h.isFlowHyperbolicSet.reverse⟩

/-- Every positive rescaling `t ↦ g^(at)` of an Anosov flow is Anosov. -/
theorem IsAnosovFlow.timeChange (h : IsAnosovFlow I g) {a : ℝ} (ha : 0 < a) :
    IsAnosovFlow I (g.timeChange a) :=
  isAnosovFlow_iff.2 ⟨h.compactSpace, h.isFlowHyperbolicSet.timeChange ha⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The iterates of the time-`t` map of a differentiable flow carry the generator at `x` to the
generator at the image point. -/
private theorem mfderiv_iterate_generator
    (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun)) (t : ℝ) (n : ℕ) (x : M) :
    mfderiv I I (g t)^[n] x (g.generator I x) = g.generator I ((g t)^[n] x) := by
  rw [← g.map_nsmul]
  exact Flow.mfderiv_time_generator hg _ x

/-- No time map of an Anosov flow on a nonempty manifold is an Anosov diffeomorphism: the time-`t`
map carries the generator to the generator, so the forward derivative orbit of `X(x)` is bounded,
which puts `X(x)` in the stable subspace, while `|X|` is bounded below, so it does not decay. -/
theorem IsAnosovFlow.not_isAnosov_of_coe_eq [Nonempty M] (h : IsAnosovFlow I g)
    {f : M ≃ₘ^1⟮I, I⟯ M} {t : ℝ} (hf : ⇑f = g t) : ¬IsAnosov I f := by
  intro hA
  obtain ⟨a, b, ha, hab⟩ := h.exists_pos_le_norm_generator_le
  obtain ⟨S⟩ := hA.isHyperbolicSet.nonempty_hyperbolicSplitting
  have hd : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun) :=
    h.contMDiff.mdifferentiable one_ne_zero
  let x : (univ : Set M) := ⟨Classical.arbitrary M, mem_univ _⟩
  have horbit (n : ℕ) : ‖mfderiv I I (⇑f)^[n] x (g.generator I x)‖ =
      ‖g.generator I ((g t)^[n] x)‖ := by
    rw [hf, mfderiv_iterate_generator hd t n x]
  have hs : g.generator I x ∈ S.stable x :=
    (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate x _).2
      ⟨b, fun n ↦ (horbit n).trans_le (hab _).2⟩
  have hlim := S.tendsto_norm_mfderiv_iterate_of_mem_stable x hs
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  exact (hab _).1.not_gt ((horbit n).symm.trans_lt hn)

end TauCeti
