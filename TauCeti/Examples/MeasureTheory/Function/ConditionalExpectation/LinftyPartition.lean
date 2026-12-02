/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The conditional expectation on `L∞` for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation on `L∞` with respect to it averages over each fibre
(`TauCeti.Examples.condExpLinftyCLM_comap_count`).

On `{0, 1, 2, 3}` with counting measure, the indicator `φ` of `{0}` has conditional expectation
`(1/2, 1/2, 0, 0)` for the σ-algebra `𝒜` of the partition `{0, 1}, {2, 3}`, whose mean `1/4` is
the mean of `φ`, as the tower law for the trivial σ-algebra requires. The inclusion of
σ-algebras in the tower law is needed: for the σ-algebra `𝒜'` of the partition `{0, 2}, {1, 3}`,
the expectation of `(1/2, 1/2, 0, 0)` is the constant `1/4`, while that of `φ` is
`(1/2, 0, 1/2, 0)`.

These are the four-point Checks of §2.5 of the SchattenClassesAndSchurMultipliers roadmap, with
the points `1, 2, 3, 4` renamed `0, 1, 2, 3`.

## Main declarations

* `TauCeti.Examples.fibreAverage q g`: the average of `g` over the fibre of `q` through a point.
* `TauCeti.Examples.condExpLinftyCLM_comap_count`: `E[g | q] = fibreAverage q g`.
* `TauCeti.Examples.condExpLinftyCLM_halves`, `TauCeti.Examples.condExpLinftyCLM_toUnit`,
  `TauCeti.Examples.condExpLinftyCLM_parity`, `TauCeti.Examples.condExpLinftyCLM_parity_halves_ne`:
  the four-point Checks.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Examples

section Partition

variable {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] (q : α → β)

/-- The σ-algebra of the fibres of `q`, pulled back from the discrete σ-algebra of `β`, is
contained in the discrete σ-algebra of `α`. -/
theorem comap_top_le : MeasurableSpace.comap q ⊤ ≤ ‹MeasurableSpace α› :=
  fun _ _ ↦ MeasurableSet.of_discrete

instance instSigmaFiniteTrimCount [Finite α] :
    SigmaFinite ((Measure.count : Measure α).trim (comap_top_le q)) := by
  infer_instance

variable [Fintype α] [DecidableEq β]

/-- The average `(∑_{q y = q x} g y) / #{y | q y = q x}` of `g` over the fibre of `q` through
`x`. -/
def fibreAverage (g : α → ℝ) (x : α) : ℝ :=
  (∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y) /
    (Finset.univ.filter (fun y ↦ q y = q x)).card


/-- On a finite discrete space, set integrals for counting measure are finite sums. -/
theorem setIntegral_count_eq_sum (f : α → ℝ) (s : Set α) :
    ∫ x in s, f x ∂Measure.count = ∑ x, s.indicator f x := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_count]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation on `L∞` with respect to the
σ-algebra pulled back along `q` averages over each fibre. -/
theorem condExpLinftyCLM_comap_count (g : Lp ℝ ∞ (Measure.count : Measure α)) :
    (condExpLinftyCLM ℝ ℝ (comap_top_le q) Measure.count g : α → ℝ) =ᵐ[Measure.count]
      fibreAverage q g := by
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq ℝ g
    (fun _ _ _ ↦ Integrable.integrableOn (Integrable.of_finite)) (fun s hs _ ↦ ?_) ?_).symm
  · obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [setIntegral_count_eq_sum, setIntegral_count_eq_sum,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image q)
        (g := q) (fun x _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ x)),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image q)
        (g := q) (fun x _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ x))]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hb
    have hcard : ((Finset.univ.filter (fun y ↦ q y = q x₀)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x₀, by simp⟩)
    classical
    by_cases hS : q x₀ ∈ S
    · have hmem {x : α} (hx : x ∈ Finset.univ.filter (fun y ↦ q y = q x₀)) : x ∈ q ⁻¹' S := by
        rw [Finset.mem_filter] at hx
        simpa [Set.mem_preimage, hx.2] using hS
      have h₁ : ∀ x ∈ Finset.univ.filter (fun y ↦ q y = q x₀),
          (q ⁻¹' S).indicator (fibreAverage q g) x = fibreAverage q g x₀ := by
        intro x hx
        rw [Set.indicator_of_mem (hmem hx)]
        rw [Finset.mem_filter] at hx
        simp only [fibreAverage, hx.2]
      have h₂ : ∀ x ∈ Finset.univ.filter (fun y ↦ q y = q x₀),
          (q ⁻¹' S).indicator g x = g x := fun x hx ↦ Set.indicator_of_mem (hmem hx) _
      rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_const, nsmul_eq_mul,
        fibreAverage]
      field_simp
    · have hmem {x : α} (hx : x ∈ Finset.univ.filter (fun y ↦ q y = q x₀)) : x ∉ q ⁻¹' S := by
        rw [Finset.mem_filter] at hx
        simpa [Set.mem_preimage, hx.2] using hS
      rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_notMem (hmem hx) _,
        Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_notMem (hmem hx) _]
  · have hmeas : Measurable[MeasurableSpace.comap q ⊤] (fibreAverage q g) := by
      have : fibreAverage q g = (fun b ↦ (∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y) /
          (Finset.univ.filter (fun y ↦ q y = b)).card) ∘ q := rfl
      rw [this]
      exact (measurable_from_top (f := fun b ↦ _)).comp (comap_measurable q)
    exact hmeas.stronglyMeasurable.aestronglyMeasurable

end Partition

/-- The partition `{0, 1}, {2, 3}` of `Fin 4`. -/
def halves (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

/-- The partition `{0, 2}, {1, 3}` of `Fin 4`. -/
def parity (i : Fin 4) : Fin 2 := if i.val % 2 = 0 then 0 else 1

/-- The constant map, whose fibre σ-algebra is trivial. -/
def toUnit (_ : Fin 4) : Unit := ()

/-- The class in `L∞` of a function on `Fin 4`. -/
def finFourLp (f : Fin 4 → ℝ) : Lp ℝ ∞ (Measure.count : Measure (Fin 4)) :=
  (MemLp.of_discrete (f := f)).toLp f

theorem coeFn_finFourLp (f : Fin 4 → ℝ) :
    (finFourLp f : Fin 4 → ℝ) =ᵐ[Measure.count] f :=
  MemLp.coeFn_toLp _

/-- On `Fin 4` with counting measure, the conditional expectation for the fibres of `q` of the
class of `f` is the class of the fibre average of `f`. -/
theorem condExpLinftyCLM_finFourLp {β : Type*} [DecidableEq β] (q : Fin 4 → β) (f : Fin 4 → ℝ) :
    condExpLinftyCLM ℝ ℝ (comap_top_le q) Measure.count (finFourLp f) =
      finFourLp (fibreAverage q f) := by
  have hf : ⇑(finFourLp f) = f := funext (Measure.ae_count_iff.1 (coeFn_finFourLp f))
  refine Lp.ext ((condExpLinftyCLM_comap_count q _).trans ?_)
  rw [hf]
  exact (coeFn_finFourLp _).symm

/-- Two classes `finFourLp f`, `finFourLp g` agree only if `f = g`. -/
theorem finFourLp_injective : Function.Injective finFourLp := by
  intro f g h
  have hf := Measure.ae_count_iff.1 (coeFn_finFourLp f)
  have hg := Measure.ae_count_iff.1 (coeFn_finFourLp g)
  funext x
  rw [← hf x, ← hg x, h]

theorem fibreAverage_fin_four {β : Type*} [DecidableEq β] (q : Fin 4 → β) (g : Fin 4 → ℝ)
    (x : Fin 4) :
    fibreAverage q g x =
      ((if q 0 = q x then g 0 else 0) + (if q 1 = q x then g 1 else 0) +
          (if q 2 = q x then g 2 else 0) + (if q 3 = q x then g 3 else 0)) /
        ((if q 0 = q x then 1 else 0) + (if q 1 = q x then 1 else 0) +
          (if q 2 = q x then 1 else 0) + (if q 3 = q x then 1 else 0)) := by
  rw [fibreAverage, Finset.sum_filter, Finset.card_filter, Fin.sum_univ_four, Nat.cast_sum,
    Fin.sum_univ_four]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Check.** For the partition `{0, 1}, {2, 3}`, the indicator of `{0}` has conditional
expectation `(1/2, 1/2, 0, 0)`. -/
theorem condExpLinftyCLM_halves :
    condExpLinftyCLM ℝ ℝ (comap_top_le halves) Measure.count (finFourLp ![1, 0, 0, 0]) =
      finFourLp ![1 / 2, 1 / 2, 0, 0] := by
  rw [condExpLinftyCLM_finFourLp]
  congr 1
  funext x
  fin_cases x <;> simp [fibreAverage_fin_four, halves] <;> norm_num

/-- **Check.** For the trivial σ-algebra, both `(1/2, 1/2, 0, 0)` and the indicator of `{0}`
have conditional expectation the constant `1/4`, their common mean: the tower law. -/
theorem condExpLinftyCLM_toUnit :
    condExpLinftyCLM ℝ ℝ (comap_top_le toUnit) Measure.count
        (finFourLp ![1 / 2, 1 / 2, 0, 0]) = finFourLp (fun _ ↦ 1 / 4) ∧
      condExpLinftyCLM ℝ ℝ (comap_top_le toUnit) Measure.count (finFourLp ![1, 0, 0, 0]) =
        finFourLp (fun _ ↦ 1 / 4) := by
  rw [condExpLinftyCLM_finFourLp, condExpLinftyCLM_finFourLp]
  constructor <;> congr 1 <;> funext x <;> fin_cases x <;>
    simp [fibreAverage_fin_four, toUnit] <;> norm_num

/-- **Check.** For the partition `{0, 2}, {1, 3}`, the vector `(1/2, 1/2, 0, 0)` has conditional
expectation the constant `1/4`, while the indicator of `{0}` has `(1/2, 0, 1/2, 0)`. -/
theorem condExpLinftyCLM_parity :
    condExpLinftyCLM ℝ ℝ (comap_top_le parity) Measure.count
        (finFourLp ![1 / 2, 1 / 2, 0, 0]) = finFourLp (fun _ ↦ 1 / 4) ∧
      condExpLinftyCLM ℝ ℝ (comap_top_le parity) Measure.count (finFourLp ![1, 0, 0, 0]) =
        finFourLp ![1 / 2, 0, 1 / 2, 0] := by
  rw [condExpLinftyCLM_finFourLp, condExpLinftyCLM_finFourLp]
  constructor <;> congr 1 <;> funext x <;> fin_cases x <;>
    simp [fibreAverage_fin_four, parity] <;> norm_num

/-- **Check: the tower law needs nested σ-algebras.** For the partitions `{0, 1}, {2, 3}` and
`{0, 2}, {1, 3}`, neither σ-algebra containing the other, conditioning the indicator of `{0}` on
the first and then on the second does not give its conditional expectation on the second. -/
theorem condExpLinftyCLM_parity_halves_ne :
    condExpLinftyCLM ℝ ℝ (comap_top_le parity) Measure.count
        (condExpLinftyCLM ℝ ℝ (comap_top_le halves) Measure.count (finFourLp ![1, 0, 0, 0])) ≠
      condExpLinftyCLM ℝ ℝ (comap_top_le parity) Measure.count (finFourLp ![1, 0, 0, 0]) := by
  rw [condExpLinftyCLM_halves, condExpLinftyCLM_parity.1, condExpLinftyCLM_parity.2]
  intro h
  have := congrFun (finFourLp_injective h) 1
  norm_num at this

end TauCeti.Examples
