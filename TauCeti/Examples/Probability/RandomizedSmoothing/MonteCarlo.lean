/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.HalfSpace
public import TauCeti.Probability.RandomizedSmoothing.MonteCarlo

/-!
# Checks for Monte Carlo certification

With no samples the hit count and the Clopper–Pearson bound are `0`, so nothing is certified.
For a constant classifier every sample is a hit, the bound is `α ^ (1 / N)`, and the certificate
is true. At level `α = 0` the bound is `0`, so the failure event is empty. A constant selection
rule reduces the selection stage to a fixed class, and with an empty selection sample every rule
is constant. The selection sample must be independent of the estimation sample: reading the class
off the single estimation sample of a half-space classifier at a point of its boundary, where both
classes have probability `1 / 2`, returns the radius `σ Φ⁻¹ (3 / 4)` at level `3 / 4` on every
sample, so the failure event has probability `1 > 3 / 4`. With one sample at level `3 / 4` the
radius is at most `σ Φ⁻¹ (3 / 4)`, and at level `1 / 2` no radius is returned.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- With `N = 0` samples the hit count and the bound are `0`, and the failure event is empty. -/
example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) {α : ℝ} (hα : α < 1)
    (ω : Fin 0 → E) :
    hitCount σ C x A ω = 0 ∧ cpLower α 0 (hitCount σ C x A ω) = 0 ∧
      certifyFailure σ C x A α 0 = ∅ := by
  have h0 : ∀ ω : Fin 0 → E, hitCount σ C x A ω = 0 := fun ω => Nat.le_zero.1 (hitCount_le ..)
  refine ⟨h0 ω, by rw [h0, cpLower_zero hα], eq_empty_of_forall_notMem fun ω' hω' => ?_⟩
  have := ((mem_certifyFailure_iff).1 hω').1
  rw [h0, cpLower_zero hα] at this
  norm_num at this

/- A constant classifier `C ≡ A` with `N ≥ 1` samples: `K = N`, the bound is `α ^ (1 / N)`, and
the certificate is true, so the failure event is empty. -/
example {k N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (x : E) (A : Fin k) {α : ℝ} (hα : α ∈ Ico 0 1)
    (ω : Fin N → E) :
    hitCount σ (fun _ => A) x A ω = N ∧
      cpLower α N (hitCount σ (fun _ => A) x A ω) = α ^ ((1 : ℝ) / N) ∧
      certifyFailure σ (fun _ => A) x A α N = ∅ := by
  refine ⟨by simp, by rw [hitCount_const_self, cpLower_self hα.1 hα.2.le hN], ?_⟩
  exact eq_empty_of_forall_notMem fun _ hω =>
    ((mem_certifyFailure_iff).1 hω).2 smoothCertified_const

/- At level `α = 0` the bound is `0` for every sample, and the failure event is empty. -/
example {k N : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) :
    certifyFailure σ C x A 0 N = ∅ := by
  refine eq_empty_of_forall_notMem fun ω hω => ?_
  have := ((mem_certifyFailure_iff).1 hω).1
  rw [cpLower_eq_zero_of_nonpos le_rfl (hitCount_le σ C x A ω)] at this
  norm_num at this

/- The guarantee at level `α = 1 / 20` for a measurable classifier. -/
example {k N : ℕ} (σ : ℝ) {C : E → Fin k} (hC : Measurable C) (x : E) (A : Fin k) :
    (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure σ C x A (1 / 20) N) ≤
      1 / 20 :=
  measureReal_certifyFailure_le hC σ x A N (by norm_num)

/- A constant selection rule reduces the selection stage to the fixed-class failure event. -/
example {k N₀ N : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (α : ℝ) :
    ((Measure.pi fun _ : Fin N₀ => stdGaussian E).prod
        (Measure.pi fun _ : Fin N => stdGaussian E)).real
      {ω | ω.2 ∈ certifyFailure σ C x ((fun _ => A) ω.1) α N} =
      (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure σ C x A α N) := by
  rw [show {ω : (Fin N₀ → E) × (Fin N → E) | ω.2 ∈ certifyFailure σ C x ((fun _ => A) ω.1) α N} =
      univ ×ˢ certifyFailure σ C x A α N by ext; simp, measureReal_prod_prod]
  simp

/- With an empty selection sample `N₀ = 0`, every selection rule is constant. -/
example {k : ℕ} (s : (Fin 0 → E) → Fin k) (ω₀ ω₀' : Fin 0 → E) : s ω₀ = s ω₀' := by
  rw [Subsingleton.elim ω₀ ω₀']

/- Independence of the two samples is needed. Take one sample at level `3 / 4`, a two-class
half-space classifier with `x` on its boundary, and the class `C (x + σ • ω 0)` read off the
estimation sample. Then `K = 1` and the bound is `3 / 4` on every sample, while both classes have
probability `1 / 2` at `x`, so the failure event has probability `1 > 3 / 4`. -/
example {u : E} (hu : ‖u‖ = 1) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    (∀ ω : Fin 1 → E,
      hitCount σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) x
        (halfSpaceClassifier u ⟪x, u⟫ (0 : Fin 2) 1 (x + σ • ω 0)) ω = 1 ∧
      cpLower (3 / 4) 1 (hitCount σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) x
        (halfSpaceClassifier u ⟪x, u⟫ (0 : Fin 2) 1 (x + σ • ω 0)) ω) = 3 / 4) ∧
    classProb σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) (0 : Fin 2) x = 1 / 2 ∧
    classProb σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) (1 : Fin 2) x = 1 / 2 ∧
    (Measure.pi fun _ : Fin 1 => stdGaussian E).real
      {ω | ω ∈ certifyFailure σ (halfSpaceClassifier u ⟪x, u⟫ (0 : Fin 2) 1) x
        (halfSpaceClassifier u ⟪x, u⟫ 0 1 (x + σ • ω 0)) (3 / 4) 1} = 1 := by
  have hA : classProb σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) (0 : Fin 2) x = 1 / 2 := by
    rw [classProb_halfSpaceClassifier_left hu hσ.ne' (by decide), sub_self, zero_div,
      cdf_gaussianReal_self 0 one_ne_zero]
  have hB : classProb σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) (1 : Fin 2) x = 1 / 2 := by
    rw [classProb_halfSpaceClassifier_right hu hσ.ne' (by decide), sub_self, zero_div,
      cdf_gaussianReal_self 0 one_ne_zero]
  have hK : ∀ ω : Fin 1 → E, hitCount σ (halfSpaceClassifier u ⟪x, u⟫ 0 1) x
      (halfSpaceClassifier u ⟪x, u⟫ (0 : Fin 2) 1 (x + σ • ω 0)) ω = 1 := fun ω =>
    le_antisymm (hitCount_le ..) (hitCount_pos σ _ x ω 0)
  -- Neither class is strictly the most probable: each is matched by the other one.
  refine ⟨fun ω => ⟨hK ω, ?_⟩, hA, hB, measureReal_certifyFailure_apply_zero hσ
    ⟨by norm_num, by norm_num⟩ (Fin.forall_fin_two.2
      ⟨⟨1, by decide, (hA.trans hB.symm).le⟩, ⟨0, by decide, (hB.trans hA.symm).le⟩⟩)⟩
  rw [hK, cpLower_self (by norm_num) (by norm_num) le_rfl]
  norm_num

/- With one sample at level `3 / 4`, every returned radius is at most `σ Φ⁻¹ (3 / 4)`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 1 → E)
    (h : 1 / 2 < cpLower (3 / 4) 1 (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower (3 / 4) 1 (hitCount σ C x A ω)) ≤
      σ * (gaussianReal 0 1).quantile (3 / 4) := by
  simpa using mul_le_mul_of_nonneg_left (quantile_cpLower_le_quantile_rpow (gaussianReal 0 1)
    ⟨by norm_num, by norm_num⟩ (hitCount_le σ C x A ω) (by linarith)) hσ

/- With one sample at level `1 / 2`, the bound is at most `1 / 2`, so no radius is returned. -/
example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 1 → E) :
    ¬ 1 / 2 < cpLower (1 / 2) 1 (hitCount σ C x A ω) := by
  simpa using cpLower_le_rpow (α := 1 / 2) (by norm_num) (hitCount_le σ C x A ω)
