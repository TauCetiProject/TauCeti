/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ResonanceSet
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree

/-!
# Resonance sets and resonance-free points of a Dirac system

Let `E(t, ·)` and `E~(t, ·)` be the Hermite–Biehler functions
(`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`) of the Dirac system with
potential `q`. Their zeros near a real point `s` at the scale `1 / t` are the resonances of the
system near `s`; the sets of times at which they occur are
`resonanceTimes (diracHermiteBiehler q) s C`, `lowResonanceTimes (diracHermiteBiehler q) s C` and
the same sets for `E~`, written `T₀(s, C)`, `T₁(s, C)`, `T~₀(s, C)` and `T~₁(s, C)`.

A real point `s` is *resonance-free* (`TauCeti.IsDiracResonanceFree`) when `T₀(s, C)` and
`T~₀(s, C)` are bounded for every constant `C > 0`, that is, when for each `C` the box
`Q(s, C / t)` contains no zero of `E(t, ·)` or `E~(t, ·)` for large `t`. Both functions are
needed: see `TauCeti.Examples.Analysis.ODE.DiracSystem.Resonance` for a potential for which the
condition on `E` alone holds at `0` and the condition on `E~` fails.

## Main results

* `TauCeti.resonanceTimes_diracHermiteBiehler_neg_potential` and its companions: changing the
  sign of the potential exchanges the resonance sets of `E` and `E~`.
* `TauCeti.isDiracResonanceFree_iff`: the condition in terms of zeros in boxes.
* `TauCeti.IsDiracResonanceFree.exists_tendsto_atTop`: at a resonance-free point there is one
  function `C(t) → ∞` such that `Q(s, C(t) / t)` contains no zero of `E(t, ·)` or `E~(t, ·)` for
  large `t`.
* `TauCeti.isDiracResonanceFree_neg_potential_iff`: `q` and `-q` have the same resonance-free
  points.
* `TauCeti.isDiracResonanceFree_of_ae_eq_zero`: if `q` vanishes almost everywhere on some
  `[T₀, ∞)`, every real point is resonance-free. This uses
  `E(t, z) = e^{-iz(t - T₀)} E(T₀, z)` for `t ≥ T₀`
  (`TauCeti.diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286.
-/

public section

open MeasureTheory Set Filter Complex

namespace TauCeti

variable {q : ℝ → ℂ} {s t T₀ : ℝ} {c : ℝ → ℝ}

/-! ### The sign of the potential -/

/-- For `q` locally integrable on `[0, ∞)`, the set `T₀(s, C)` of the potential `-q` is the set
`T~₀(s, C)` of `q`. -/
theorem resonanceTimes_diracHermiteBiehler_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) :
    resonanceTimes (diracHermiteBiehler (-q)) s c =
      resonanceTimes (diracHermiteBiehlerDirichlet q) s c :=
  resonanceTimes_congr fun t ht z ↦ by simp [diracHermiteBiehler_neg_potential hq ht.le]

/-- For `q` locally integrable on `[0, ∞)`, the set `T~₀(s, C)` of the potential `-q` is the set
`T₀(s, C)` of `q`. -/
theorem resonanceTimes_diracHermiteBiehlerDirichlet_neg_potential
    (hq : LocallyIntegrableOn q (Ici 0)) :
    resonanceTimes (diracHermiteBiehlerDirichlet (-q)) s c =
      resonanceTimes (diracHermiteBiehler q) s c :=
  resonanceTimes_congr fun t ht z ↦ by simp [diracHermiteBiehlerDirichlet_neg_potential hq ht.le]

/-- For `q` locally integrable on `[0, ∞)`, the set `T₁(s, C)` of the potential `-q` is the set
`T~₁(s, C)` of `q`. -/
theorem lowResonanceTimes_diracHermiteBiehler_neg_potential
    (hq : LocallyIntegrableOn q (Ici 0)) :
    lowResonanceTimes (diracHermiteBiehler (-q)) s c =
      lowResonanceTimes (diracHermiteBiehlerDirichlet q) s c :=
  lowResonanceTimes_congr fun t ht z ↦ by simp [diracHermiteBiehler_neg_potential hq ht.le]

/-- For `q` locally integrable on `[0, ∞)`, the set `T~₁(s, C)` of the potential `-q` is the set
`T₁(s, C)` of `q`. -/
theorem lowResonanceTimes_diracHermiteBiehlerDirichlet_neg_potential
    (hq : LocallyIntegrableOn q (Ici 0)) :
    lowResonanceTimes (diracHermiteBiehlerDirichlet (-q)) s c =
      lowResonanceTimes (diracHermiteBiehler q) s c :=
  lowResonanceTimes_congr fun t ht z ↦ by
    simp [diracHermiteBiehlerDirichlet_neg_potential hq ht.le]

/-! ### Resonance-free points -/

/-- A real point `s` is a **resonance-free point** of the potential `q` when, for every `C > 0`,
the sets `T₀(s, C)` and `T~₀(s, C)` of times `t > 0` at which `E(t, ·)`, respectively `E~(t, ·)`,
has a zero in the box `Q(s, C / t)` are bounded. -/
def IsDiracResonanceFree (q : ℝ → ℂ) (s : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → BddAbove (resonanceTimes (diracHermiteBiehler q) s fun _ ↦ C) ∧
    BddAbove (resonanceTimes (diracHermiteBiehlerDirichlet q) s fun _ ↦ C)

/-- The definition of a resonance-free point: `T₀(s, C)` and `T~₀(s, C)` are bounded for every
`C > 0`. -/
theorem isDiracResonanceFree_def :
    IsDiracResonanceFree q s ↔
      ∀ C : ℝ, 0 < C → BddAbove (resonanceTimes (diracHermiteBiehler q) s fun _ ↦ C) ∧
        BddAbove (resonanceTimes (diracHermiteBiehlerDirichlet q) s fun _ ↦ C) := Iff.rfl

/-- A point `s` is resonance-free exactly when, for every `C > 0` and all large `t`, the box
`Q(s, C / t)` contains no zero of `E(t, ·)` and no zero of `E~(t, ·)`. -/
theorem isDiracResonanceFree_iff :
    IsDiracResonanceFree q s ↔ ∀ C : ℝ, 0 < C → ∀ᶠ t in atTop, ∀ z ∈ resonanceBox s (C / t),
      diracHermiteBiehler q t z ≠ 0 ∧ diracHermiteBiehlerDirichlet q t z ≠ 0 := by
  simp only [isDiracResonanceFree_def, bddAbove_resonanceTimes_iff, ← eventually_and,
    ← forall₂_and]

/-- At a resonance-free point `s` there is a function `C(t) → ∞` such that, for all large `t`, the
box `Q(s, C(t) / t)` contains no zero of `E(t, ·)` and no zero of `E~(t, ·)`. -/
theorem IsDiracResonanceFree.exists_tendsto_atTop (h : IsDiracResonanceFree q s) :
    ∃ c : ℝ → ℝ, Tendsto c atTop atTop ∧ ∀ᶠ t in atTop, ∀ z ∈ resonanceBox s (c t / t),
      diracHermiteBiehler q t z ≠ 0 ∧ diracHermiteBiehlerDirichlet q t z ≠ 0 := by
  obtain ⟨c, hc, hcF⟩ := exists_tendsto_atTop_forall_notMem_resonanceTimes (s := s)
    (F := fun b : Bool ↦ if b then diracHermiteBiehler q else diracHermiteBiehlerDirichlet q)
    (Bool.forall_bool.2 ⟨fun C hC ↦ (h C hC).2, fun C hC ↦ (h C hC).1⟩)
  exact ⟨c, hc, hcF.mono fun t ht z hz ↦ ⟨ht true z hz, ht false z hz⟩⟩

/-- For `q` locally integrable on `[0, ∞)`, the potentials `q` and `-q` have the same
resonance-free points. -/
theorem isDiracResonanceFree_neg_potential_iff (hq : LocallyIntegrableOn q (Ici 0)) :
    IsDiracResonanceFree (-q) s ↔ IsDiracResonanceFree q s := by
  simp only [isDiracResonanceFree_def, resonanceTimes_diracHermiteBiehler_neg_potential hq,
    resonanceTimes_diracHermiteBiehlerDirichlet_neg_potential hq, and_comm]

/-! ### Potentials vanishing near infinity -/

/-- If `q` vanishes almost everywhere on `[T₀, ∞)`, the `j`-th column `X` of the fundamental
matrix satisfies `X₀(t, z) - i X₁(t, z) = e^{-iz(t - T₀)} (X₀(T₀, z) - i X₁(T₀, z))` for
`t ≥ T₀ ≥ 0`. -/
private theorem diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero
    (hq : IntegrableOn q (Icc 0 T₀)) (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t)
    (z : ℂ) (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j =
      exp (-I * z * (t - T₀)) *
        (diracFundamentalMatrix q T₀ z 0 j - I * diracFundamentalMatrix q T₀ z 1 j) := by
  have hq' : IntegrableOn q (Icc T₀ t) := by
    refine integrableOn_zero.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hq0, ae_restrict_mem measurableSet_Icc] with r hr hrm
    exact (hr hrm.1).symm
  have hqt : IntegrableOn q (Icc 0 t) := by
    rw [← Icc_union_Icc_eq_Icc h0 ht]
    exact hq.union hq'
  rw [diracFundamentalMatrix_sub_I_mul_eq_exp_mul_add_integral hqt ⟨le_rfl, h0.trans ht⟩
    ⟨h0, ht⟩ ⟨h0.trans ht, le_rfl⟩ z j, add_eq_left]
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [hq0] with r hr hrm
  rw [uIoc_of_le ht] at hrm
  simp [hr hrm.1.le]

/-- **The free evolution of `E`.** If `q` is integrable on `[0, T₀]` and vanishes almost everywhere
on `[T₀, ∞)`, then `E(t, z) = e^{-iz(t - T₀)} E(T₀, z)` for `t ≥ T₀ ≥ 0`. -/
theorem diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 T₀))
    (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t) (z : ℂ) :
    diracHermiteBiehler q t z = exp (-I * z * (t - T₀)) * diracHermiteBiehler q T₀ z := by
  simpa only [diracHermiteBiehler_def] using
    diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht z 0

/-- **The free evolution of `E~`.** If `q` is integrable on `[0, T₀]` and vanishes almost
everywhere on `[T₀, ∞)`, then `E~(t, z) = e^{-iz(t - T₀)} E~(T₀, z)` for `t ≥ T₀ ≥ 0`. -/
theorem diracHermiteBiehlerDirichlet_eq_exp_mul_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 T₀))
    (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t) (z : ℂ) :
    diracHermiteBiehlerDirichlet q t z =
      exp (-I * z * (t - T₀)) * diracHermiteBiehlerDirichlet q T₀ z := by
  simpa only [diracHermiteBiehlerDirichlet_def] using
    diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht z 1

/-- **Potentials vanishing near infinity have no resonances.** If `q` is integrable on `[0, T₀]`
and vanishes almost everywhere on `[T₀, ∞)`, every real point is resonance-free: for `t ≥ T₀` the
zeros of `E(t, ·)` and `E~(t, ·)` are the fixed zeros of `E(T₀, ·)` and `E~(T₀, ·)`, none of which
is real. -/
theorem isDiracResonanceFree_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 T₀))
    (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (s : ℝ) : IsDiracResonanceFree q s := by
  wlog h0 : 0 ≤ T₀ generalizing T₀
  · refine this (T₀ := 0) (by simp) ?_ le_rfl
    filter_upwards [hq0] with r hr h using hr ((le_of_not_ge h0).trans h)
  have hqu : IntegrableOn q (uIcc 0 T₀) := by rwa [uIcc_of_le h0]
  refine fun C _ ↦ ⟨?_, ?_⟩
  · refine bddAbove_resonanceTimes_of_forall_eq_zero
      (differentiable_diracHermiteBiehler hqu).continuous.continuousAt
      (diracHermiteBiehler_ne_zero hq h0 (by simp)) ?_ C
    filter_upwards [eventually_ge_atTop T₀] with t ht z hz
    simpa [diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht] using hz
  · refine bddAbove_resonanceTimes_of_forall_eq_zero
      (differentiable_diracHermiteBiehlerDirichlet hqu).continuous.continuousAt
      (diracHermiteBiehlerDirichlet_ne_zero hq h0 (by simp)) ?_ C
    filter_upwards [eventually_ge_atTop T₀] with t ht z hz
    simpa [diracHermiteBiehlerDirichlet_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht] using hz

end TauCeti
