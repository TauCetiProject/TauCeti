/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Steinhaus randomization including the initial value

Inserting an independent first sign absorbs the initial value of a Paley–Walsh path into
a zero-start path. This preserves the spatial Lᵖ seminorm of its Steinhaus moment when the
original initial value is randomized as a separate coordinate. The phase and spatial exponents
may differ. Consequently either
one-sided phase-randomized cube estimate holds with exactly the same constant for paths
with arbitrary initial value. In the upper estimate the initial randomized term can also
be suppressed. This is the symmetrization needed for generation-randomized Haar shifts.
Use the symmetrization identities by explicit rewriting, before simplifying the individual
Paley–Walsh increments.

The construction and the terminal-norm identity are those of
`TauCeti.Probability.Martingale.PaleyWalsh.InitialValue`; only the independent randomization
is changed from real signs to unit-circle phases. The one-sided equivalence and suppression
bound adapt the real-sign formalization in
`TauCeti.Analysis.Normed.Module.UMD.Randomized.InitialValue`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- At each spatial point, symmetrization preserves the phase moment of the initial value
and differences, even for an arbitrary bit realization. -/
theorem steinhausMoment_paleyWalshIncrement_symmetrized (r : ℕ → Ω → Bool)
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p : ℝ) (ω : Ω) :
    steinhausMoment p (fun i : Fin (n + 1) ↦
      paleyWalshIncrement r (paleyWalshSymmetrizedAmplitudes x v) i ω) =
    steinhausMoment p (Fin.cons x (fun i : Fin n ↦
      paleyWalshIncrement (fun k ↦ r (k + 1)) v i ω)) := by
  have heq : (fun i : Fin (n + 1) ↦
      paleyWalshIncrement r (paleyWalshSymmetrizedAmplitudes x v) i ω) =
      if r 0 ω then Fin.cons x (fun i : Fin n ↦
        paleyWalshIncrement (fun k ↦ r (k + 1)) v i ω)
      else -Fin.cons x (fun i : Fin n ↦
        paleyWalshIncrement (fun k ↦ r (k + 1)) v i ω) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, paleyWalshIncrement_apply,
        paleyWalshSymmetrizedAmplitudes_zero]
      cases r 0 ω <;> simp
    · simp only [Fin.val_succ, paleyWalshIncrement_symmetrized_succ]
      cases r 0 ω <;> simp
  rw [heq]
  split <;> simp only [steinhausMoment_neg]

/-- Absorbing the initial value preserves the spatial Lᵖ norm of the Steinhaus moment on
uniform Boolean cubes. The phase exponent and the spatial exponent may be different. -/
theorem eLpNorm_steinhausMoment_paleyWalsh_symmetrized
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin (n + 1) ↦
      paleyWalshIncrement (finiteWordBits (n + 1))
        (paleyWalshSymmetrizedAmplitudes x v) i ω))) q (uniformOn Set.univ) =
    eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (Fin.cons x (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) v i ω)))) q (uniformOn Set.univ) := by
  have hinc (ω : Fin (n + 1) → Bool) (i : Fin n) :
      paleyWalshIncrement (fun k ↦ finiteWordBits (n + 1) (k + 1)) v i ω =
        paleyWalshIncrement (finiteWordBits n) v i (Fin.tail ω) := by
    have hbit (k : ℕ) (hk : k < n) :
        finiteWordBits (n + 1) (k + 1) ω = finiteWordBits n k (Fin.tail ω) := by
      simp only [finiteWordBits_apply (by omega : k + 1 < n + 1),
        finiteWordBits_apply hk, Fin.tail]
      exact congrArg ω (Fin.ext (by simp))
    have hprefix : bitPrefix (fun k ↦ finiteWordBits (n + 1) (k + 1)) i ω =
        bitPrefix (finiteWordBits n) i (Fin.tail ω) := by
      funext j
      simpa only [bitPrefix_apply] using hbit j (j.isLt.trans i.isLt)
    simp only [paleyWalshIncrement_apply, hbit i i.isLt, hprefix]
  simp_rw [steinhausMoment_paleyWalshIncrement_symmetrized, hinc]
  have htail : MeasurePreserving (Fin.tail : (Fin (n + 1) → Bool) → (Fin n → Bool))
      (uniformOn Set.univ) (uniformOn Set.univ) := by
    simp_rw [Probability.uniformOn_univ_pi]
    exact measurePreserving_pi_comp_embedding
      (fun _ : Fin (n + 1) ↦ uniformOn (Set.univ : Set Bool)) (Fin.succEmb n)
  exact eLpNorm_comp_measurePreserving (g := fun ω : Fin n → Bool ↦
    ENNReal.ofReal (steinhausMoment p (Fin.cons x (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) v i ω)))) (.of_discrete) htail

/-- Either one-sided Steinhaus cube test on zero-start paths is equivalent to the test
which independently randomizes the initial value together with the differences.
The same constant works separately in each direction, with independent phase and spatial
exponents. -/
theorem paleyWalshCube_steinhaus_bound_zero_start_iff_with_initial_value
    (upper : Bool) (p : ℝ) (q C : ℝ≥0∞) :
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
      let D := eLpNorm (paleyWalshCube 0 v n) q (uniformOn Set.univ)
      let R := eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) v i ω))) q (uniformOn Set.univ)
      (if upper then R else D) ≤ C * (if upper then D else R)) ↔
    (∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E),
      let D := eLpNorm (paleyWalshCube x v n) q (uniformOn Set.univ)
      let R := eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (Fin.cons x
        (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i ω))))
          q (uniformOn Set.univ)
      (if upper then R else D) ≤ C * (if upper then D else R)) := by
  constructor
  · intro h n x v
    have ht := h (n + 1) (paleyWalshSymmetrizedAmplitudes x v)
    dsimp only at ht ⊢
    rwa [eLpNorm_paleyWalshCube_symmetrized,
      eLpNorm_steinhausMoment_paleyWalsh_symmetrized] at ht
  · intro h n v
    simpa only [steinhausMoment_fin_cons_zero] using h n 0 v

/-- An upper zero-start phase-randomized cube bound controls randomization of the
differences by the terminal norm of a path with arbitrary initial value, with no loss.
The phase and spatial exponents may be chosen independently. -/
theorem eLpNorm_steinhausMoment_paleyWalshIncrement_le_with_initial_value
    {p : ℝ} (hp : 1 ≤ p) {q C : ℝ≥0∞}
    (h : ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
      eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) v i ω))) q (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) q (uniformOn Set.univ))
    (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) v i ω))) q (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube x v n) q (uniformOn Set.univ) := by
  have ht :=
    (paleyWalshCube_steinhaus_bound_zero_start_iff_with_initial_value true p q C).mp h n x v
  refine le_trans (eLpNorm_mono_eNorm (.of_discrete) (fun ω ↦ ?_)) ht
  simpa only [eNorm_eq_self] using ENNReal.ofReal_le_ofReal
    (steinhausMoment_le_fin_cons hp (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) v i ω) x)

end TauCeti
