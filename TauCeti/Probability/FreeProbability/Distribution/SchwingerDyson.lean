/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.Covariance.Pseudo

/-!
# Limits of moments determined by the Schwinger–Dyson equations

Let `m w` be numbers indexed by the words `w` in two families of letters, invariant under cyclic
rotation of the word. The Schwinger–Dyson equations with coefficients `C`,

`m (a w) = ∑_{w = u b v} C a b m(u) m(v)`,

for the letters `a` and `b` of the first family, determine `m` from its values at the words in the
second family: a word that contains a letter of the first family can be rotated so that it begins
with that letter, and the words on the right are shorter.

This file proves the corresponding statement for limits. Let `X t w` be square integrable random
variables, such as the normalized traces of words in random matrices. Suppose that

* their expectations are invariant under cyclic rotation of the word;
* their expectations satisfy the equations with `E[X t u * X t v]` on the right, up to an error that
  tends to zero;
* their variances tend to zero;
* for the words in the second family, their expectations converge to `m`.

Then the expectation of `X t w` converges to `m w` for every word `w`. In applications to random
matrices, `m` consists of the joint moments of a semicircular system and a family free from it,
which satisfy the equations by `TauCeti.IsSemicircularSystem.apply_mul_list_prod`.

## Main result

* `TauCeti.tendsto_integral_of_schwingerDyson`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace TauCeti

/-- **The Schwinger–Dyson equations determine the limits.** Let `X t w` be square integrable random
variables indexed by the words `w` in two families of letters, on probability spaces that may
depend on `t`, whose expectations are invariant under cyclic rotation of the word and whose
variances tend to zero. Suppose that their expectations satisfy asymptotically the Schwinger–Dyson
equations with coefficients `C` in the letters of the first family, that `m` is invariant under
rotation and satisfies these equations exactly, and that the expectations of the words in the second
family converge to `m`. Then the expectation of every word converges to `m`. -/
theorem tendsto_integral_of_schwingerDyson {𝕜 T κ ι : Type*} [RCLike 𝕜] {l : Filter T}
    {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)] {X : ∀ t, List (κ ⊕ ι) → Ω t → 𝕜} {C : κ → κ → 𝕜}
    {m : List (κ ⊕ ι) → 𝕜} (hX : ∀ t w, MemLp (X t w) 2 (P t))
    (hXc : ∀ t u v, ∫ ω, X t (u ++ v) ω ∂P t = ∫ ω, X t (v ++ u) ω ∂P t)
    (hmc : ∀ u v, m (u ++ v) = m (v ++ u))
    (hXs : ∀ a w, Tendsto (fun t ↦ ∫ ω, X t (.inl a :: w) ω ∂P t -
      ∑ i : Fin w.length, Sum.elim (fun b ↦ C a b) 0 (w.get i) *
        ∫ ω, X t (w.take i) ω * X t (w.drop (i + 1)) ω ∂P t) l (𝓝 0))
    (hms : ∀ a w, m (.inl a :: w) = ∑ i : Fin w.length, Sum.elim (fun b ↦ C a b) 0 (w.get i) *
      (m (w.take i) * m (w.drop (i + 1))))
    (hvar : ∀ w, Tendsto (fun t ↦ ∫ ω, ‖X t w ω - ∫ ω', X t w ω' ∂P t‖ ^ 2 ∂P t) l (𝓝 0))
    (hd : ∀ u : List ι, Tendsto (fun t ↦ ∫ ω, X t (u.map .inr) ω ∂P t) l (𝓝 (m (u.map .inr))))
    (w : List (κ ⊕ ι)) : Tendsto (fun t ↦ ∫ ω, X t w ω ∂P t) l (𝓝 (m w)) := by
  induction hL : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
  by_cases h : ∃ a, .inl a ∈ w
  · -- Rotate the word so that it begins with a letter of the first family.
    obtain ⟨a, ha⟩ := h
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    simp only [hXc _ u, hmc u, List.cons_append]
    set w' := v ++ u with hw'
    have hlen : w'.length < L := by
      simp only [hw', List.length_append, List.length_cons] at hL ⊢
      omega
    rw [hms]
    have hprod (i : Fin w'.length) : Tendsto (fun t ↦
        ∫ ω, X t (w'.take i) ω * X t (w'.drop (i + 1)) ω ∂P t) l
          (𝓝 (m (w'.take i) * m (w'.drop (i + 1)))) := by
      have hcov : Tendsto (fun t ↦ ∫ ω, X t (w'.take i) ω * X t (w'.drop (i + 1)) ω ∂P t -
          (∫ ω, X t (w'.take i) ω ∂P t) * ∫ ω, X t (w'.drop (i + 1)) ω ∂P t) l (𝓝 0) := by
        simp only [← Probability.pseudoCovariance_eq_sub (hX _ _) (hX _ _)]
        exact squeeze_zero_norm
          (fun t ↦ Probability.norm_pseudoCovariance_le_add_integral_norm_sub_sq (hX t _) (hX t _))
          (by simpa using ((hvar (w'.take i)).add (hvar (w'.drop (i + 1)))).div_const 2)
      have h₁ := ih _ (lt_of_le_of_lt (by simp [i.isLt.le]) hlen) (w'.take i) rfl
      have h₂ := ih _ (lt_of_le_of_lt (by simp) hlen) (w'.drop (i + 1)) rfl
      simpa only [sub_add_cancel, zero_add] using hcov.add (h₁.mul h₂)
    simpa only [sub_add_cancel, zero_add] using
      (hXs a w').add (tendsto_finsetSum univ fun i _ ↦
        (hprod i).const_mul (Sum.elim (fun b ↦ C a b) 0 (w'.get i)))
  · -- A word in the second family alone.
    obtain ⟨u, rfl⟩ : w ∈ Set.range (List.map (Sum.inr : ι → κ ⊕ ι)) := by
      rw [Set.range_list_map]
      intro x hx
      rcases x with a | j
      · exact absurd ⟨a, hx⟩ h
      · exact ⟨j, rfl⟩
    exact hd u

end TauCeti
