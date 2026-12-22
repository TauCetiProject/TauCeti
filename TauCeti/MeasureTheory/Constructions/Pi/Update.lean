/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Replacing one factor of a product measure

Overwriting one probability coordinate of a product sample by an independent draw from another law
replaces the law of that coordinate and leaves the others unchanged. When the new law is the old
one, this is `TauCeti.measurePreserving_update_prod_pi`.

## Main statements

* `TauCeti.measurePreserving_update_prod_pi_update`: overwriting the coordinate `i`
  of a sample of `Measure.pi μ` by a draw from `ν` gives a sample of
  `Measure.pi (Function.update μ i ν)`.
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Replacing one coordinate.** Overwriting the probability coordinate `i` of a sample of
`Measure.pi μ` by an independent draw from `ν` gives a sample of the product measure whose `i`-th
factor is `ν` and whose other factors are those of `μ`. -/
theorem measurePreserving_update_prod_pi_update (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] (ν : Measure (α i)) [SigmaFinite ν] :
    MeasurePreserving (fun q : (∀ j, α j) × α i ↦ update q.1 i q.2)
      ((Measure.pi μ).prod ν) (Measure.pi (update μ i ν)) := by
  have (j : ι) : SigmaFinite (update μ i ν j) :=
    (forall_update_iff μ fun _ m ↦ SigmaFinite m).2 ⟨inferInstance, fun _ _ ↦ inferInstance⟩ j
  refine ⟨measurable_update', (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun q : (∀ j, α j) × α i ↦ update q.1 i q.2) ⁻¹' univ.pi s =
      univ.pi (update s i univ) ×ˢ s i := by
    ext ⟨x, b⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    rw [forall_update_iff x fun j c ↦ c ∈ s j, forall_update_iff s fun j t ↦ x j ∈ t]
    simp [and_comm]
  rw [Measure.map_apply measurable_update' (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ update μ i ν j (s j)) (Finset.mem_univ i), update_self,
    update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]

end TauCeti
