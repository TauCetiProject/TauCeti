/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import TauCeti.Analysis.SpecialFunctions.Appell.PrincipalDomains
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic continuations of the Appell series

The principal branches of Appell's `F₁`, `F₂` and `F₃` are analytic continuations of their double
series from the simplex `‖x‖ + ‖y‖ < 1`, where all three series converge, to the principal
domains `Complex.appellDomain1` (for `F₁` and `F₃`) and `Complex.appellDomain2` (for `F₂`). This
file defines what it means for a function of `(x, y)` to be such a continuation, and proves that
a continuation to a connected set containing the origin is unique there: this is what makes the
principal branches well defined, independently of the continuation chosen.

## Main definitions

* `Complex.IsAppellContinuation D s f`: `f` is analytic on `D` and equals `s` on the simplex.

## Main results

* `Complex.IsAppellContinuation.eqOn`: two continuations of the same function to a preconnected
  set containing `(0, 0)` agree on that set. This is the identity theorem for analytic functions
  on `ℂ × ℂ`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, applied at the origin, near
  which both continuations equal `s`.
* `Complex.IsAppellContinuation.eqOn_appellDomain1`,
  `Complex.IsAppellContinuation.eqOn_appellDomain2`: uniqueness on the two principal domains.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020.
-/

public section

open Set Topology

namespace Complex

/-- Induction for Appell contiguous relations that raise `b` and `c - b`. First raise
`Re b` until positive, then raise `Re (c - b)` until the pair lies in Euler's strip. -/
theorem appell_shift_induction_on {P : ℂ → ℂ → Prop} (b c : ℂ)
    (strip : ∀ b c : ℂ, 0 < b.re → b.re < c.re → P b c)
    (shift_b : ∀ b c : ℂ, b.re ≤ 0 →
      P (b + 1) c → P (b + 1) (c + 1) → P b c)
    (shift_c_sub_b : ∀ b c : ℂ, 0 < b.re → c.re ≤ b.re →
      P b (c + 1) → P (b + 1) (c + 2) → P b c) :
    P b c := by
  -- first raise `re b`; only then choose how many shifts of `c - b` are needed
  suffices pos : ∀ b c : ℂ, 0 < b.re → P b c by
    obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
    induction m generalizing b c with
    | zero => exact pos b c (by simpa using hm)
    | succ m ih =>
      rcases lt_or_ge 0 b.re with hb | hb
      · exact pos b c hb
      have hb₁ : -(b + 1).re < m := by
        rw [Nat.cast_succ] at hm
        simp only [add_re, one_re]
        linarith
      exact shift_b b c hb (ih _ _ hb₁) (ih _ _ hb₁)
  intro b c hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b.re - c.re)
  induction n generalizing b c with
  | zero => exact strip b c hb (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge b.re c.re with hbc | hbc
    · exact strip b c hb hbc
    rw [Nat.cast_succ] at hn
    refine shift_c_sub_b b c hb hbc (ih _ _ hb ?_) (ih _ _ ?_ ?_) <;>
      simp only [add_re, one_re, re_ofNat] <;> linarith

/-- `f` continues `s` analytically from the simplex `‖x‖ + ‖y‖ < 1` to `D`: it is analytic on `D`
and equals `s` on `appellSimplex`. When `D` is preconnected and contains the origin, such a
continuation is unique on `D` (`Complex.IsAppellContinuation.eqOn`). -/
structure IsAppellContinuation (D : Set (ℂ × ℂ)) (s f : ℂ × ℂ → ℂ) : Prop where
  /-- A continuation to `D` is analytic on `D`. -/
  analyticOnNhd : AnalyticOnNhd ℂ f D
  /-- A continuation equals the continued function on the simplex. -/
  eqOn_appellSimplex : EqOn f s appellSimplex

/-- `IsAppellContinuation D s f` unfolds to the conjunction of its two fields: `f` is analytic on
`D` and equals `s` on `appellSimplex`. -/
theorem isAppellContinuation_iff {D : Set (ℂ × ℂ)} {s f : ℂ × ℂ → ℂ} :
    IsAppellContinuation D s f ↔ AnalyticOnNhd ℂ f D ∧ EqOn f s appellSimplex :=
  ⟨fun h => ⟨h.analyticOnNhd, h.eqOn_appellSimplex⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsAppellContinuation

variable {D : Set (ℂ × ℂ)} {s f g : ℂ × ℂ → ℂ}

/-- A two-term linear relation on the simplex extends to any domain on which both
coefficients are analytic and both terms admit continuations. -/
theorem linearCombination {s₀ s₁ u v : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation D s₀ f) (hg : IsAppellContinuation D s₁ g)
    (hu : AnalyticOnNhd ℂ u D) (hv : AnalyticOnNhd ℂ v D)
    (hs : EqOn s (fun p => u p * s₀ p + v p * s₁ p) appellSimplex) :
    IsAppellContinuation D s (fun p => u p * f p + v p * g p) := by
  refine ⟨(hu.mul hf.analyticOnNhd).add (hv.mul hg.analyticOnNhd), fun p hp => ?_⟩
  simpa only [hf.eqOn_appellSimplex hp, hg.eqOn_appellSimplex hp] using (hs hp).symm

/-- A function that agrees on `D` with a continuation to `D` is a continuation to `D`, when `D`
is open and contains the simplex. -/
theorem congr (hf : IsAppellContinuation D s f) (hD : IsOpen D) (hS : appellSimplex ⊆ D)
    (h : EqOn f g D) : IsAppellContinuation D s g :=
  ⟨hf.analyticOnNhd.congr hD h, fun _ hp => (h (hS hp)).symm.trans (hf.eqOn_appellSimplex hp)⟩

/-- Uniqueness of continuations: two continuations of the same function to a preconnected set
containing the origin agree on that set. Both equal `s` on the simplex, a neighbourhood of the
origin, so the identity theorem on `ℂ × ℂ` applies. -/
theorem eqOn (hD : IsPreconnected D) (h₀ : (0 : ℂ × ℂ) ∈ D) (hf : IsAppellContinuation D s f)
    (hg : IsAppellContinuation D s g) : EqOn f g D :=
  hf.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg.analyticOnNhd hD h₀ <|
    (hf.eqOn_appellSimplex.trans hg.eqOn_appellSimplex.symm).eventuallyEq_of_mem <|
      isOpen_appellSimplex.mem_nhds (by simp)

/-- Uniqueness of continuations to `appellDomain1`, the principal domain of `F₁` and `F₃`. -/
theorem eqOn_appellDomain1 (hf : IsAppellContinuation appellDomain1 s f)
    (hg : IsAppellContinuation appellDomain1 s g) : EqOn f g appellDomain1 :=
  hf.eqOn isConnected_appellDomain1.isPreconnected zero_mem_appellDomain1 hg

/-- Uniqueness of continuations to `appellDomain2`, the principal domain of `F₂`. -/
theorem eqOn_appellDomain2 (hf : IsAppellContinuation appellDomain2 s f)
    (hg : IsAppellContinuation appellDomain2 s g) : EqOn f g appellDomain2 :=
  hf.eqOn isConnected_appellDomain2.isPreconnected zero_mem_appellDomain2 hg

end IsAppellContinuation

end Complex
