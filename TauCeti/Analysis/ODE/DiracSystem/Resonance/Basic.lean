/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Resonance.Sets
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
    (F := fun b ↦ cond b (diracHermiteBiehler q) (diracHermiteBiehlerDirichlet q))
    (Bool.forall_bool.2
      ⟨fun C hC ↦ (isDiracResonanceFree_def.1 h C hC).2,
        fun C hC ↦ (isDiracResonanceFree_def.1 h C hC).1⟩)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcF, eventually_gt_atTop 0] with t ht ht0 z hz
  exact ⟨fun h0 ↦ ht true (mem_resonanceTimes.2 ⟨ht0, z, hz, h0⟩),
    fun h0 ↦ ht false (mem_resonanceTimes.2 ⟨ht0, z, hz, h0⟩)⟩

/-- For `q` locally integrable on `[0, ∞)`, the potentials `q` and `-q` have the same
resonance-free points. -/
theorem isDiracResonanceFree_neg_potential_iff (hq : LocallyIntegrableOn q (Ici 0)) :
    IsDiracResonanceFree (-q) s ↔ IsDiracResonanceFree q s := by
  simp only [isDiracResonanceFree_def, resonanceTimes_diracHermiteBiehler_neg_potential hq,
    resonanceTimes_diracHermiteBiehlerDirichlet_neg_potential hq, and_comm]

/-! ### Potentials vanishing near infinity -/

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
  -- For `t ≥ T₀`, `F(t, ·)` is a nonvanishing multiple of `F(T₀, ·)`, which is continuous and
  -- nonzero at `s`.
  have key (F : ℝ → ℂ → ℂ) (hF : Continuous (F T₀)) (hs : F T₀ s ≠ 0)
      (hexp : ∀ t, T₀ ≤ t → ∀ z, F t z = exp (-I * z * (t - T₀)) * F T₀ z) (C : ℝ) :
      BddAbove (resonanceTimes F s fun _ ↦ C) := by
    refine bddAbove_resonanceTimes_of_forall_eq_zero hF.continuousAt hs ?_ C
    filter_upwards [eventually_ge_atTop T₀] with t ht z hz
    simpa [hexp t ht z] using hz
  exact isDiracResonanceFree_def.2 fun C _ ↦
    ⟨key _ (differentiable_diracHermiteBiehler hqu).continuous
      (diracHermiteBiehler_ne_zero hq h0 (by simp))
      (fun _ ht ↦ diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht) C,
    key _ (differentiable_diracHermiteBiehlerDirichlet hqu).continuous
      (diracHermiteBiehlerDirichlet_ne_zero hq h0 (by simp))
      (fun _ ht ↦ diracHermiteBiehlerDirichlet_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht) C⟩

end TauCeti
