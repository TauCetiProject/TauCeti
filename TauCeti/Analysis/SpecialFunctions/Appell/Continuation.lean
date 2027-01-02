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
* `Complex.exists_analyticOnNhd_eqOn_of_three_terms`: a linear combination of three functions with
  analytic coefficients extends analytically when the three functions do.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020.
-/

public section

open Set Topology

namespace Complex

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

/-- A linear combination of three functions on `S`, with coefficients analytic on `D`, extends
analytically to `D` when the three functions do. This carries analytic continuations along a
contiguous relation. -/
theorem exists_analyticOnNhd_eqOn_of_three_terms {D S : Set (ℂ × ℂ)}
    {u v w s s₀ s₁ s₂ : ℂ × ℂ → ℂ} (hu : AnalyticOnNhd ℂ u D) (hv : AnalyticOnNhd ℂ v D)
    (hw : AnalyticOnNhd ℂ w D) (h₀ : ∃ f, AnalyticOnNhd ℂ f D ∧ EqOn f s₀ S)
    (h₁ : ∃ f, AnalyticOnNhd ℂ f D ∧ EqOn f s₁ S) (h₂ : ∃ f, AnalyticOnNhd ℂ f D ∧ EqOn f s₂ S)
    (hs : EqOn s (fun p => u p * s₀ p + v p * s₁ p + w p * s₂ p) S) :
    ∃ f, AnalyticOnNhd ℂ f D ∧ EqOn f s S := by
  obtain ⟨f, hf, ef⟩ := h₀
  obtain ⟨g, hg, eg⟩ := h₁
  obtain ⟨k, hk, ek⟩ := h₂
  refine ⟨fun p => u p * f p + v p * g p + w p * k p,
    ((hu.mul hf).add (hv.mul hg)).add (hw.mul hk), fun p hp => ?_⟩
  simpa only [ef hp, eg hp, ek hp] using (hs hp).symm

end Complex
