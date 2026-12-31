/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniform entry of confined orbits into a neighbourhood of an invariant set

Let `φ s` be a family of real flows on a space `X`, jointly continuous in the parameter `s`, the
time and the point. Let `N` be a compact closed set and `W` an open set containing every complete
orbit of `φ s₀` that stays in `N`. For instance, `N` isolates a rest point `x` and `W` is a
neighbourhood of `x`. Then there is one time `T` such that, for all parameters `s` near `s₀`, a
point whose orbit under `φ s` stays in `N` during the time interval `[-T, T]` lies in `W`
(`Flow.exists_eventually_forall_mem_of_forall_mem_Icc`).

So forward orbits of `φ s` confined to `N` lie in `W` after time `T`, and backward orbits confined
to `N` lie in `W` before time `-T`, uniformly in the point and in the parameter. This is how
arguments near a hyperbolic rest point, valid for orbits in a small neighbourhood `W` only, are
applied to all orbits confined to a given isolating neighbourhood `N`.

## Main results

* `Flow.exists_eventually_forall_mem_of_forall_mem_Icc`: orbits in `N` on `[-T, T]` start in `W`.
* `Flow.exists_eventually_forall_apply_mem_of_forall_ge`: orbits in `N` from time `a` on are in `W`
  from time `a + T` on.
* `Flow.exists_eventually_forall_apply_mem_of_forall_le`: orbits in `N` up to time `a` are in `W`
  up to time `a - T`.
* `Flow.isClosed_setOf_forall_le_apply_mem_and_forall_ge_apply_mem`: the parameters and points whose
  orbit lies in given closed sets up to one time and from another time on form a closed set.

## References

* C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Regional Conference Series in
  Mathematics 38, AMS, 1978, for isolating neighbourhoods and their stability under perturbation.
-/

public section

open Filter Set Topology

namespace Flow

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {φ : S → Flow ℝ X} {s₀ : S}
  {N W : Set X}

/-- **Confinement for a long time forces entry.** Let `φ s` be a jointly continuous family of real
flows, `N` a compact closed set and `W` an open set such that every complete orbit of `φ s₀` in `N`
starts in `W`. Then there is a time `T` such that, for all `s` near `s₀`, every point whose orbit
under `φ s` stays in `N` during `[-T, T]` lies in `W`. -/
theorem exists_eventually_forall_mem_of_forall_mem_Icc
    (hφ : Continuous fun p : S × ℝ × X ↦ φ p.1 p.2.1 p.2.2) (hN : IsCompact N) (hNc : IsClosed N)
    (hW : IsOpen W) (hinv : ∀ x, (∀ t, φ s₀ t x ∈ N) → x ∈ W) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, (∀ t ∈ Icc (-T) T, φ s t x ∈ N) → x ∈ W := by
  -- On the compact set `N \ W` every orbit of `φ s₀` leaves `N` at some time, locally uniformly.
  suffices h : ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s in 𝓝 s₀, ∀ x ∈ N \ W, ∃ t ∈ Icc (-T) T, φ s t x ∉ N by
    obtain ⟨T, hT, h⟩ := h
    refine ⟨T, hT, h.mono fun s hs x hx ↦ by_contra fun hxW ↦ ?_⟩
    have hxN : x ∈ N := by
      simpa only [map_zero_apply] using hx 0 ⟨neg_nonpos.2 hT, hT⟩
    obtain ⟨t, ht, htN⟩ := hs x ⟨hxN, hxW⟩
    exact htN (hx t ht)
  refine (hN.diff hW).induction_on
    (p := fun C ↦ ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s in 𝓝 s₀, ∀ x ∈ C, ∃ t ∈ Icc (-T) T, φ s t x ∉ N)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro C D hCD ⟨T, hT, h⟩
    exact ⟨T, hT, h.mono fun s hs x hx ↦ hs x (hCD hx)⟩
  · rintro C D ⟨T, hT, h⟩ ⟨T', -, h'⟩
    refine ⟨max T T', hT.trans (le_max_left _ _), ?_⟩
    filter_upwards [h, h'] with s hs hs' x hx
    rcases hx with hx | hx
    · obtain ⟨t, ht, htN⟩ := hs x hx
      exact ⟨t, Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) ht, htN⟩
    · obtain ⟨t, ht, htN⟩ := hs' x hx
      exact ⟨t, Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _) ht, htN⟩
  · intro x hx
    obtain ⟨t, ht⟩ : ∃ t, φ s₀ t x ∉ N := by
      by_contra! h
      exact hx.2 (hinv x h)
    have hcont : Continuous fun p : S × X ↦ φ p.1 t p.2 :=
      hφ.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hev : ∀ᶠ p in 𝓝 s₀ ×ˢ 𝓝 x, φ p.1 t p.2 ∉ N := by
      rw [← nhds_prod_eq]
      exact (hNc.isOpen_compl.preimage hcont).mem_nhds ht
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hev
    exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, |t|, abs_nonneg t,
      hp.mono fun s hs y hy ↦ ⟨t, abs_le.1 le_rfl, hpq hs hy⟩⟩

/-- **Confined forward orbits enter uniformly.** Let `φ s` be a jointly continuous family of real
flows, `N` a compact closed set and `W` an open set such that every complete orbit of `φ s₀` in `N`
starts in `W`. Then there is a time `T` such that, for all `s` near `s₀`, every orbit of `φ s` that
stays in `N` from a time `a` on stays in `W` from time `a + T` on. -/
theorem exists_eventually_forall_apply_mem_of_forall_ge
    (hφ : Continuous fun p : S × ℝ × X ↦ φ p.1 p.2.1 p.2.2) (hN : IsCompact N) (hNc : IsClosed N)
    (hW : IsOpen W) (hinv : ∀ x, (∀ t, φ s₀ t x ∈ N) → x ∈ W) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s in 𝓝 s₀, ∀ x a, (∀ t, a ≤ t → φ s t x ∈ N) →
      ∀ t, a + T ≤ t → φ s t x ∈ W := by
  obtain ⟨T, hT, h⟩ := exists_eventually_forall_mem_of_forall_mem_Icc hφ hN hNc hW hinv
  refine ⟨T, hT, h.mono fun s hs x a hx t ht ↦ hs _ fun u hu ↦ ?_⟩
  rw [← map_add]
  exact hx _ (by linarith [hu.1])

/-- **Confined backward orbits enter uniformly.** Let `φ s` be a jointly continuous family of real
flows, `N` a compact closed set and `W` an open set such that every complete orbit of `φ s₀` in `N`
starts in `W`. Then there is a time `T` such that, for all `s` near `s₀`, every orbit of `φ s` that
stays in `N` up to a time `a` stays in `W` up to time `a - T`. -/
theorem exists_eventually_forall_apply_mem_of_forall_le
    (hφ : Continuous fun p : S × ℝ × X ↦ φ p.1 p.2.1 p.2.2) (hN : IsCompact N) (hNc : IsClosed N)
    (hW : IsOpen W) (hinv : ∀ x, (∀ t, φ s₀ t x ∈ N) → x ∈ W) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s in 𝓝 s₀, ∀ x a, (∀ t, t ≤ a → φ s t x ∈ N) →
      ∀ t, t ≤ a - T → φ s t x ∈ W := by
  obtain ⟨T, hT, h⟩ := exists_eventually_forall_mem_of_forall_mem_Icc hφ hN hNc hW hinv
  refine ⟨T, hT, h.mono fun s hs x a hx t ht ↦ hs _ fun u hu ↦ ?_⟩
  rw [← map_add]
  exact hx _ (by linarith [hu.2])

/-- **Confinement is a closed condition.** Let `φ s` be a jointly continuous family of real flows
and let `A` and `B` be closed sets. The pairs `(s, x)` such that the orbit of `x` under `φ s`, with
time shifted by `c`, lies in `A` up to time `a` and in `B` from time `b` on form a closed set. -/
theorem isClosed_setOf_forall_le_apply_mem_and_forall_ge_apply_mem
    (hφ : Continuous fun p : S × ℝ × X ↦ φ p.1 p.2.1 p.2.2) {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (a b c : ℝ) :
    IsClosed {p : S × X | (∀ t ≤ a, φ p.1 (t - c) p.2 ∈ A) ∧ ∀ t ≥ b, φ p.1 (t - c) p.2 ∈ B} := by
  have hev (t : ℝ) : Continuous fun p : S × X ↦ φ p.1 t p.2 :=
    hφ.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ hA.preimage (hev _)).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ hB.preimage (hev _))

end Flow
