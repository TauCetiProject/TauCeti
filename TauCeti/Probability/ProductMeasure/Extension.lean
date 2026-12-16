/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.HasLaw
import TauCeti.Probability.ProductMeasure

/-!
# Extending a probability space by new independent coordinates

Probabilistic arguments often need randomness that the original space `(Ω, P)` does not carry:
an independent copy, a family of Rademacher signs, or a fresh uniform variable. The standard
remedy is to pass to the product `Ω × E` with `P.prod ν`. A random object `X` on `Ω` becomes
`X ∘ Prod.fst`, which keeps its law and every relationship with the other old random objects,
while the new coordinate has law `ν` and is independent of everything that came from `Ω`
(Tao, *Topics in random matrix theory*, §1.1.2). Mathlib's `ProbabilityTheory.indepFun_prod₀` and
Tau Ceti's `ProbabilityTheory.HasLaw.prod_extension` handle one new coordinate.

This file extends the construction to an arbitrary family of new coordinates at once, records how
successive extensions can be reordered, and checks that independence from the old space does not
make the new coordinate independent of itself.

## Main results

* `ProbabilityTheory.iIndepFun_option_rec_prod_infinitePi`: on `Ω × ∀ i, β (some i)` with
  `P.prod (Measure.infinitePi ν)`, the old random object `X ∘ Prod.fst` (indexed by `none`) and
  the new coordinates `z.2 i` (indexed by `some i`) are mutually independent. The index type is
  arbitrary, so countably many new coordinates are added in one step.
* `MeasureTheory.measurePreserving_prod_prod_comm_right`: extending by `ν` and then by `ρ` is
  the same as extending by `ρ` and then by `ν`, up to exchanging the two new coordinates.
  Reassociating two successive extensions into one extension by `ν.prod ρ` is Mathlib's
  `MeasureTheory.measurePreserving_prodAssoc`.
* `ProbabilityTheory.not_indepFun_snd_snd_prod`: the new coordinate is independent of the old
  space but not of itself, unless its law gives every set mass `0` or `1`. For
  `ν = (δ₀ + δ₁) / 2` on `ℝ` the event `{snd = 0} ∩ {snd = 0}` has probability `1/2`, not `1/4`
  (`ProbabilityTheory.not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac`).

## References

* T. Tao, *Topics in random matrix theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  §1.1.2 (extension of the sample space).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- **Extension by a family of new coordinates.** On `Ω × ∀ i, β (some i)` with the measure
`P.prod (Measure.infinitePi ν)`, the old random object `X ∘ Prod.fst`, indexed by `none`, and the
new coordinates `z.2 i`, indexed by `some i`, are mutually independent. The index type `ι` is
arbitrary, so this adds countably many (or more) independent coordinates in one step. -/
theorem iIndepFun_option_rec_prod_infinitePi [IsProbabilityMeasure P] {ι : Type*}
    {β : Option ι → Type*} [∀ o, MeasurableSpace (β o)] {X : Ω → β none} (hX : AEMeasurable X P)
    (ν : ∀ i, Measure (β (some i))) [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun o (z : Ω × ∀ i, β (some i)) => (Option.rec (X z.1) z.2 o : β o))
      (P.prod (Measure.infinitePi ν)) := by
  -- The laws of the coordinates, indexed by `Option ι`.
  set M : ∀ o, Measure (β o) := fun o => Option.rec (P.map X) ν o with hM
  have : ∀ o, IsProbabilityMeasure (M o) := by
    rintro (_ | i) <;> simp only [hM] <;> infer_instance
  -- `split` reads an `Option ι`-indexed family as its `none` coordinate and its `some` part, and
  -- `join` is its inverse.
  set split : (∀ o, β o) → β none × ∀ i, β (some i) := fun x => (x none, fun i => x (some i))
  set join : β none × (∀ i, β (some i)) → ∀ o, β o := fun p o => Option.rec p.1 p.2 o
  have hjoin : Measurable join := by
    refine measurable_pi_iff.2 fun o => ?_
    cases o with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd
  have hsplit : Measurable split := by fun_prop
  have hjoin_split : join ∘ split = id := by
    funext x o
    cases o <;> rfl
  -- `split` carries `infinitePi M` to `(P.map X).prod (infinitePi ν)`, so `join` carries it back.
  have hjoin_law : HasLaw join (Measure.infinitePi M) ((P.map X).prod (Measure.infinitePi ν)) := by
    refine ⟨hjoin.aemeasurable, ?_⟩
    rw [← TauCeti.MeasureTheory.Measure.infinitePi_map_none_some M, Measure.map_map hjoin hsplit,
      hjoin_split, Measure.map_id]
  have hjoint := hjoin_law.comp (HasLaw.prod_extension (ν := Measure.infinitePi ν) ⟨hX, rfl⟩)
  have hlaw : ∀ o, HasLaw (fun (z : Ω × ∀ i, β (some i)) => (Option.rec (X z.1) z.2 o : β o))
      (M o) (P.prod (Measure.infinitePi ν)) := by
    rintro (_ | i)
    · exact HasLaw.comp ⟨hX, rfl⟩ measurePreserving_fst.hasLaw
    · exact (measurePreserving_eval_infinitePi ν i).hasLaw.comp measurePreserving_snd.hasLaw
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw hjoint.aemeasurable).2 hjoint

/-- **The new coordinate is not independent of itself.** Under `P.prod ν` with `ν` finite, the
new coordinate `Prod.snd` is not independent of itself as soon as some set `s` has `ν`-mass
different from `0` and `1`; independence would force `ν t = ν t * ν t` for the measurable hull `t`
of `s`, which has the same mass. -/
theorem not_indepFun_snd_snd_prod [IsProbabilityMeasure P] {ν : Measure E}
    [IsFiniteMeasure ν] {s : Set E} (h0 : ν s ≠ 0) (h1 : ν s ≠ 1) :
    ¬ IndepFun (Prod.snd : Ω × E → E) Prod.snd (P.prod ν) := by
  intro h
  have ht := measurableSet_toMeasurable ν s
  have hmul := h.measure_inter_preimage_eq_mul _ _ ht ht
  rw [Set.inter_self, measurePreserving_snd.measure_preimage ht.nullMeasurableSet,
    measure_toMeasurable] at hmul
  exact h1 ((ENNReal.mul_right_inj h0 (measure_ne_top ν s)).1 (by rw [mul_one]; exact hmul.symm))

/-- For the fair Bernoulli law `ν = (δ₀ + δ₁) / 2` on `ℝ`, the new coordinate of `P.prod ν` is not
independent of itself: the event `{snd = 0} ∩ {snd = 0}` has probability `1/2`, while
independence would give `1/4`. -/
theorem not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac [IsProbabilityMeasure P] :
    ¬ IndepFun (Prod.snd : Ω × ℝ → ℝ) Prod.snd
      (P.prod ((2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1))) := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac 1)) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  refine not_indepFun_snd_snd_prod (s := {0}) ?_ ?_ <;> simp

end ProbabilityTheory

namespace MeasureTheory

/-- **Reordering two successive extensions.** Extending `μ` first by `ν` and then by `ρ` gives the
same measure space as extending first by `ρ` and then by `ν`, up to exchanging the two new
coordinates. -/
theorem measurePreserving_prod_prod_comm_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : (α × β) × γ => ((z.1.1, z.2), z.1.2)) ((μ.prod ν).prod ρ)
      ((μ.prod ρ).prod ν) :=
  ((measurePreserving_prodAssoc μ ρ ν).symm _).comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))).comp
      (measurePreserving_prodAssoc μ ν ρ))

end MeasureTheory
