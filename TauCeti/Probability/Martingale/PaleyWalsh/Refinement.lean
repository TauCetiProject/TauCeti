/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.BinaryModel
public import TauCeti.Probability.Martingale.Transform.Basic

/-!
# Binary refinement preserving scalar transforms

A martingale on finitely many dyadic levels can be recovered at selected generations of a
finite binary model. Each old scalar multiplier must then be repeated on the binary steps
between consecutive selected generations. The initial multiplier is repeated from generation
zero through the first selected generation, which also handles nonconstant initial values.

`MeasureTheory.Martingale.exists_binaryModel_scalarTransform` chooses the binary model and one
assignment of old coefficient indices to its steps, simultaneously for every scalar multiplier.
Thus deterministic signs or phases stay deterministic and retain their bounds exactly. Repeated
selected times cause no difficulty: their original increments vanish almost everywhere.
This permits binary transform tests to be applied to dyadic paths with prescribed coefficients.
`MeasureTheory.Martingale.eLpNorm_scalarTransform_le_of_binaryModel` transfers a uniform terminal
bound from finite binary models to dyadic martingales, with the same constant. Coefficients may
be restricted to any prescribed set, for example real signs or complex phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §§3.6 and 4.2.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {Ω E 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [DistribSMul 𝕜 E]

/-- A martingale whose levels through `n` are dyadic has a finite binary refinement that
recovers both the path and every prescribed scalar transform at the selected generations.

The map `σ` assigns an original index in `Fin (n + 1)` to each refined coefficient. It is chosen
before the multipliers, so it preserves deterministic coefficients and their range, including
unit-modulus or contractive coefficients. No measurability of the multipliers is needed for the
algebraic transform identities. If the initial value is constant almost everywhere, it can be
recovered at generation zero. -/
theorem exists_binaryModel_scalarTransform {F : Filtration ℕ m} {f : ℕ → Ω → E}
    (hf : Martingale f F μ) {n : ℕ} (hdy : ∀ j ≤ n, DyadicLevel μ (F j)) :
    ∃ (N : ℕ) (g : ℕ → Ω → E) (t : Fin (n + 1) → ℕ) (σ : ℕ → Fin (n + 1)),
      BinaryModel μ univ N g ∧ Monotone t ∧ t (Fin.last n) = N ∧
        (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j)) ∧
        (∀ v : ℕ → Ω → 𝕜, ∀ j : Fin (n + 1),
          scalarTransform v f j =ᵐ[μ] scalarTransform (fun i => v (σ i)) g (t j)) ∧
        ((∃ x : E, f 0 =ᵐ[μ] fun _ => x) → t 0 = 0) := by
  obtain ⟨N, g, t, hg, ht, htN, hfg, ht0, -⟩ := hf.exists_binaryModel_ae_eq hdy
  obtain ⟨σ, hσ⟩ := exists_scalarTransform_ae_eq_of_monotone (𝕜 := 𝕜) ht hfg
  exact ⟨N, g, t, σ, hg, ht, htN, hfg, hσ, ht0⟩

/-- A uniform terminal scalar-transform bound on finite binary models holds, with the same
constant, for martingales on dyadic levels. Both tests include the initial value and allow
coefficients in any fixed set `S`. The exponent and constant may be extended nonnegative reals:
this transfer uses exact almost-everywhere identities, rather than a limiting argument. -/
theorem eLpNorm_scalarTransform_le_of_binaryModel {F : Filtration ℕ m} {f : ℕ → Ω → E}
    (hf : Martingale f F μ) {n : ℕ} (hdy : ∀ j ≤ n, DyadicLevel μ (F j))
    {S : Set 𝕜} {p C : ℝ≥0∞}
    (hbound : ∀ (N : ℕ) (g : ℕ → Ω → E), BinaryModel μ univ N g →
      ∀ c : ℕ → 𝕜, (∀ i ≤ N, c i ∈ S) →
        eLpNorm (scalarTransform (fun i _ => c i) g N) p μ ≤ C * eLpNorm (g N) p μ)
    (c : ℕ → 𝕜) (hc : ∀ i ≤ n, c i ∈ S) :
    eLpNorm (scalarTransform (fun i _ => c i) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  obtain ⟨N, g, t, σ, hg, _, htN, hfg, hσ, _⟩ :=
    hf.exists_binaryModel_scalarTransform (𝕜 := 𝕜) hdy
  have hterminal : f n =ᵐ[μ] g N := by
    simpa only [Fin.val_last, htN] using hfg (Fin.last n)
  have htransform : scalarTransform (fun i _ => c i) f n =ᵐ[μ]
      scalarTransform (fun i _ => c (σ i)) g N := by
    simpa only [Fin.val_last, htN] using hσ (fun i _ => c i) (Fin.last n)
  rw [eLpNorm_congr_ae hterminal, eLpNorm_congr_ae htransform]
  exact hbound N g hg (fun i => c (σ i)) (fun i _ => hc (σ i) (σ i).is_le)

end MeasureTheory.Martingale
