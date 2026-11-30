/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Invariance

/-!
# Auxiliary-variable kernels and reversibility

Given a kernel `K` on `X × Y` and an auxiliary measure `ρ` on `Y`, `K.auxKernel ρ` is the
marginalized kernel `K.fst ∘ₖ (Kernel.id ×ₖ Kernel.const X ρ)`. When `ρ` is s-finite
(`[SFinite ρ]`), it draws an auxiliary coordinate from `ρ`, applies `K` from `(x, y)`, and
projects back to `X` (`auxKernel_apply'`); when `ρ` is not s-finite,
`Kernel.id ×ₖ Kernel.const X ρ` vanishes and so `K.auxKernel ρ = 0` (`auxKernel_of_not_sfinite`).
When `ρ` is a probability measure and `K` is Markov, `K.auxKernel ρ` is a Markov kernel.

If `K` satisfies detailed balance with respect to the product measure `π.prod ρ`, then
`K.auxKernel ρ` satisfies detailed balance with respect to `π`, with no finiteness or σ-finiteness
assumption on `π`. Together with Mathlib's `Kernel.IsReversible.invariant`, this yields
invariance of `π` for augmented-space Markov chains such as Hamiltonian Monte Carlo.

## Main definitions

* `ProbabilityTheory.Kernel.auxKernel`: marginalize a kernel on `X × Y` over an auxiliary measure
  `ρ` on `Y`.

## Main results

* `ProbabilityTheory.Kernel.auxKernel_apply'`: evaluation of `K.auxKernel ρ x B` as an integral
  over an s-finite auxiliary measure `ρ`.
* `ProbabilityTheory.Kernel.IsReversible.auxKernel`: detailed balance with respect to `π.prod ρ`
  passes to `K.auxKernel ρ` with respect to `π`.

## References

* K. Neklyudov, M. Welling, E. Egorov, and D. Vetrov, *Involutive MCMC: a unifying framework*,
  ICML (2020), Proposition 2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Marginalize a kernel `K` on `X × Y` over an auxiliary measure `ρ` on `Y`. When `ρ` is
s-finite (`[SFinite ρ]`), from `x` it samples `y` from `ρ`, applies `K` at `(x, y)`, and projects
to `X`; when `ρ` is not s-finite, `K.auxKernel ρ = 0` (`auxKernel_of_not_sfinite`). -/
def auxKernel (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) : Kernel X X :=
  K.fst ∘ₖ ((Kernel.id : Kernel X X) ×ₖ Kernel.const X ρ)

theorem auxKernel_def (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) :
    K.auxKernel ρ = K.fst ∘ₖ ((Kernel.id : Kernel X X) ×ₖ Kernel.const X ρ) :=
  (rfl)

instance isSFiniteKernel_auxKernel (K : Kernel (X × Y) (X × Y)) [IsSFiniteKernel K]
    (ρ : Measure Y) : IsSFiniteKernel (K.auxKernel ρ) := by
  unfold auxKernel
  infer_instance

instance isFiniteKernel_auxKernel (K : Kernel (X × Y) (X × Y)) [IsFiniteKernel K]
    (ρ : Measure Y) [IsFiniteMeasure ρ] : IsFiniteKernel (K.auxKernel ρ) := by
  unfold auxKernel
  infer_instance

instance isMarkovKernel_auxKernel (K : Kernel (X × Y) (X × Y)) [IsMarkovKernel K]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] : IsMarkovKernel (K.auxKernel ρ) := by
  unfold auxKernel
  infer_instance

@[simp]
theorem auxKernel_zero (ρ : Measure Y) :
    (0 : Kernel (X × Y) (X × Y)).auxKernel ρ = 0 := by
  simp [auxKernel]

/-- When `ρ` is not s-finite, `Kernel.id ×ₖ Kernel.const X ρ` vanishes, so `K.auxKernel ρ = 0`. -/
theorem auxKernel_of_not_sfinite (K : Kernel (X × Y) (X × Y)) {ρ : Measure Y} (hρ : ¬ SFinite ρ) :
    K.auxKernel ρ = 0 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · ext x
    exact hX.elim x
  · have hconst : ¬ IsSFiniteKernel (Kernel.const X ρ) := fun h ↦
      hρ (by simpa using (inferInstance : SFinite ((Kernel.const X ρ) x)))
    rw [auxKernel, prod_of_not_isSFiniteKernel_right _ hconst, comp_zero]

/-- For an s-finite auxiliary measure `ρ`, `K.auxKernel ρ x` pushes the auxiliary-augmented kernel
slice `ρ.bind (fun y ↦ K (x, y))` forward to `X`. -/
theorem auxKernel_apply (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) [SFinite ρ] (x : X) :
    K.auxKernel ρ x = (ρ.bind fun y ↦ K (x, y)).map Prod.fst := by
  ext B hB
  rw [auxKernel, comp_apply, prod_apply, id_apply, const_apply, Measure.dirac_prod,
    Measure.map_apply measurable_fst hB, Measure.bind_apply (measurable_fst hB) (by fun_prop),
    Measure.bind_apply hB (Kernel.aemeasurable _),
    MeasureTheory.lintegral_map (K.fst.measurable_coe hB) measurable_prodMk_left]
  simp_rw [fst_apply' _ _ hB]
  rfl

/-- Evaluation of `K.auxKernel ρ x B` for a measurable set `B` and an s-finite auxiliary measure
`ρ`. -/
theorem auxKernel_apply' (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) [SFinite ρ] (x : X)
    {B : Set X} (hB : MeasurableSet B) :
    K.auxKernel ρ x B = ∫⁻ y, K (x, y) (B ×ˢ univ) ∂ρ := by
  rw [auxKernel_apply, Measure.map_apply measurable_fst hB,
    Measure.bind_apply (measurable_fst hB) (by fun_prop)]
  have hpre : Prod.fst ⁻¹' B = B ×ˢ (univ : Set Y) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]

@[simp]
theorem auxKernel_id (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    (Kernel.id : Kernel (X × Y) (X × Y)).auxKernel ρ = Kernel.id := by
  ext x B hB
  rw [auxKernel_apply' _ _ _ hB, id_apply]
  have hind : ∀ y : Y, Kernel.id (x, y) (B ×ˢ univ) = B.indicator 1 x := fun y ↦ by
    rw [id_apply, Measure.dirac_apply' _ (hB.prod .univ)]
    by_cases hx : x ∈ B <;> simp [hx]
  simp [hind, Measure.dirac_apply' _ hB]

/-- **Reversibility passes to the marginal kernel.** If `K` is reversible with respect to
`π.prod ρ`, then `K.auxKernel ρ` is reversible with respect to `π`. -/
theorem IsReversible.auxKernel {π : Measure X} {ρ : Measure Y} {K : Kernel (X × Y) (X × Y)}
    (hK : K.IsReversible (π.prod ρ)) : (K.auxKernel ρ).IsReversible π := by
  by_cases hρ : SFinite ρ
  swap
  · rw [auxKernel_of_not_sfinite K hρ]
    intro A B _ _
    simp
  intro A B hA hB
  have flow (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, K.auxKernel ρ x T ∂π = ∫⁻ z in S ×ˢ univ, K z (T ×ˢ univ) ∂(π.prod ρ) := by
    rw [← lintegral_indicator (hS.prod .univ), MeasureTheory.lintegral_prod]
    swap
    · exact ((K.measurable_coe (hT.prod .univ)).indicator (hS.prod .univ)).aemeasurable
    have hcongr : ∀ x, ∫⁻ y, (S ×ˢ univ).indicator (fun z ↦ K z (T ×ˢ univ)) (x, y) ∂ρ =
        S.indicator (fun x ↦ K.auxKernel ρ x T) x := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx, auxKernel_apply' _ _ _ hT]
    simp_rw [hcongr, lintegral_indicator hS]
  rw [flow A B hA hB, flow B A hB hA, hK (hA.prod .univ) (hB.prod .univ)]

end ProbabilityTheory.Kernel
