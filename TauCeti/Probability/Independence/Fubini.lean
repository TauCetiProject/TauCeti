/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Almost sure properties of pairs of independent random variables

The joint law of two independent random variables `X` and `Y` is a product measure. So by Fubini's
theorem a measurable relation `p (X ω) (Y ω)` holds almost surely exactly when, for almost every
value `x` of `X`, the relation `p x (Y ω)` holds almost surely
(`ProbabilityTheory.IndepFun.ae_prodMk_iff`).

Let `(X t, Y t)` be a family of pairs, indexed by a space with an s-finite measure, in which `Y` is
jointly measurable in `t` and `ω` and, for almost every `t`, `X t` and `Y t` are independent and
`X t` has a law `ρ` which does not depend on `t`. Then
the exceptional sets of times may depend on the value of `X`: if for `ρ`-almost every `x` the
relation `p x (Y t ω)` holds almost surely for almost every `t`, then for almost every `t` the
relation `p (X t ω) (Y t ω)` holds almost surely (`ProbabilityTheory.ae_ae_of_ae_indepFun`).
If the state space has a measurable diagonal, `p` can be the relation `≠`. This shows that a jointly
measurable process with values in such a space which avoids every fixed value at almost every time
also avoids an independent random variable at almost every time.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω} [IsFiniteMeasure P] {p : α → β → Prop}

/-- **Fubini's theorem for independent random variables**: a measurable relation between two
independent random variables `X` and `Y` holds almost surely exactly when it holds almost surely
between `x` and `Y`, for almost every value `x` of `X`. -/
theorem IndepFun.ae_prodMk_iff {X : Ω → α} {Y : Ω → β} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hp : MeasurableSet {z : α × β | p z.1 z.2}) :
    (∀ᵐ ω ∂P, p (X ω) (Y ω)) ↔ ∀ᵐ x ∂P.map X, ∀ᵐ ω ∂P, p x (Y ω) := by
  rw [← ae_map_iff (p := fun z : α × β ↦ p z.1 z.2) (hX.prodMk hY) hp,
    h.map_prod_eq_prod_map_map hX hY, Measure.ae_prod_iff_ae_ae hp]
  exact Filter.eventually_congr (.of_forall fun x ↦
    ae_map_iff (p := p x) hY (measurable_prodMk_left hp))

/-- Let `Y` be a jointly measurable process, indexed by a space with an s-finite measure, and for
almost every `t` let `X t` be independent of `Y t`, with a law `ρ` which does not depend on `t`. If
for `ρ`-almost every `x` a measurable relation holds almost surely between `x` and `Y t`, for almost
every `t`, then it holds almost surely between `X t` and `Y t`, for almost every `t`. -/
theorem ae_ae_of_ae_indepFun {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {ρ : Measure α} {X : T → Ω → α} {Y : T → Ω → β} (hXY : ∀ᵐ t ∂ν, IndepFun (X t) (Y t) P)
    (hX : ∀ᵐ t ∂ν, HasLaw (X t) ρ P) (hY : Measurable (Function.uncurry Y))
    (hp : MeasurableSet {z : α × β | p z.1 z.2})
    (h : ∀ᵐ x ∂ρ, ∀ᵐ t ∂ν, ∀ᵐ ω ∂P, p x (Y t ω)) :
    ∀ᵐ t ∂ν, ∀ᵐ ω ∂P, p (X t ω) (Y t ω) := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨t₀, ht₀⟩ := hX.exists
  have : IsFiniteMeasure ρ := ht₀.map_eq ▸ inferInstance
  have hm : MeasurableSet {z : α × T | ∀ᵐ ω ∂P, p z.1 (Y z.2 ω)} :=
    TauCeti.measurableSet_setOfPred_ae (P := fun (z : α × T) ω ↦ p z.1 (Y z.2 ω))
      ((measurable_fst.fst.prodMk (hY.comp (measurable_fst.snd.prodMk measurable_snd))) hp)
  filter_upwards [(Measure.ae_ae_comm hm).1 h, hXY, hX] with t ht hXYt hXt
  rw [hXYt.ae_prodMk_iff hXt.aemeasurable hY.of_uncurry_left.aemeasurable hp, hXt.map_eq]
  exact ht

end ProbabilityTheory
