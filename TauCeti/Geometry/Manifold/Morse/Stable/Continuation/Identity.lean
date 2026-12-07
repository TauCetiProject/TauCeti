/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space

/-!
# Continuation spaces along the identity with the same Morse data

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, and let `c₀` and `c₁` be families of levels. The continuation space along the
identity of `M` from `(f, X)` to itself, recorded on the levels `c₀` and `c₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`), from a critical point `p` to a critical
point `r`, consists of a broken half-trajectory of `X` leaving `p`
and a broken half-trajectory of `X` arriving at `r` that meet at a common end `y`. Its unbroken part
is a copy of `W^u(p) ∩ W^s(r)`.

Following the broken trajectory of `X` from `p` down to `y` and then on down to `r`, the Morse index
drops strictly across every critical point at which the configuration breaks, and across `y` unless
`y` is itself the critical point where the two halves meet, by the Morse–Smale condition. So the
continuation spaces along the identity are those of the identity matrix. In the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* the index of `r` is at most that of `p` whenever the space from `p` to `r` is nonempty
  (`manifoldMorseIndex_le_of_mem_morseContinuationSpace_id`);
* between distinct critical points with `ind p ≤ ind r` the space is empty
  (`morseContinuationSpace_id_eq_empty`);
* from a critical point to itself the space is the single constant configuration, both
  half-trajectories resting at `p` (`morseContinuationSpace_id_self`).

These are the continuation trajectories of the constant homotopy, which for the continuation map
of Morse homology form the identity matrix (Hutchings, §4, Exercise 1). The same statement for the
trajectories of the product continuation field of a constant path on `M × ℝ` is
`IsMorseSmale.isMIntegralCurve_constantContinuationField_and_tendsto_iff_of_le`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mk_self_mem_morseLatourCell`: the constant half-trajectory at a
  critical point lies in its Latour cell.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg`: a broken half-trajectory of `X`
  leaving `p` and one of `-X` leaving `r` with a common end have `ind r ≤ ind p`;
* `eq_of_mem_morseBrokenUnstableRecords_neg_of_le`: if moreover `ind p ≤ ind r`, then `r = p` and
  both half-trajectories are constant at `p`;
* `morseContinuationSpace_id_eq_empty` and `morseContinuationSpace_id_self`: the continuation
  spaces along the identity between critical points with `ind p ≤ ind r`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4, Exercise 1 (the continuation map of a constant homotopy
  is the identity).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι ι' : Type*}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

/-! ### Constant half-trajectories -/

/-- **A critical point records the constant half-trajectory**: on levels at most `f p`, the pair
`(p, fun _ ↦ p)` records the broken half-trajectory leaving `p` with no break that rests at `p`. -/
theorem mk_self_mem_morseBrokenUnstableRecords {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    {c : ι → ℝ} (hc : ∀ i, c i ≤ f p) :
    (p, fun _ ↦ p) ∈ hX.morseBrokenUnstableRecords p c :=
  hX.mem_morseBrokenUnstableRecords.2 ⟨0, fun _ ↦ p, Fin.elim0, rfl, fun _ ↦ hp, fun j ↦ j.elim0,
    fun j ↦ j.elim0, (hX.mem_unstableSet_inter_stableSet_self hp).1,
    fun i ↦ ⟨(max_eq_left (hc i)).symm, Or.inr ⟨0, Flow.map_zero_apply _ _⟩⟩⟩

variable (hX) in
/-- **The constant half-trajectory at a critical point lies in its Latour cell.** -/
theorem mk_self_mem_morseLatourCell (c : ι → ℝ) {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
    (p, fun _ ↦ p) ∈ hX.morseLatourCell c p :=
  mem_morseLatourCell.2 <| mk_self_mem_morseBrokenUnstableRecords hp fun i ↦ le_of_lt i.property

/-! ### Broken half-trajectories of `X` and of `-X` with a common end -/

namespace IsMorseSmale

/-- The end of a broken half-trajectory of `X` leaving `p` lies in the unstable manifold of a
critical point `a` of index at most that of `p`; if the index of `a` is that of `p`, the
half-trajectory has no break, `a = p`, and every recorded point lies on the orbit of the end. -/
private theorem exists_of_mem_morseBrokenUnstableRecords (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) :
    ∃ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 ∧ yw.1 ∈ hX.flow.unstableSet a ∧
      manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f p ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f a →
        a = p ∧ ∀ i, ∃ t, hX.flow t yw.1 = yw.2 i) := by
  obtain ⟨k, x, z, rfl, hcrit, hne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  have hanti := h.strictAnti_manifoldMorseIndex_of_chain hf hne hz
  refine ⟨x (Fin.last k), hcrit _, hy, hanti.antitone (Fin.zero_le _), fun hle ↦ ?_⟩
  -- Every break lowers the index, so a chain ending at the index of its start has no break.
  obtain rfl : k = 0 := by
    by_contra hk
    exact (hanti (Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero hk))).not_ge hle
  exact ⟨rfl, fun i ↦ ((hrec i).2.resolve_left fun ⟨j, _⟩ ↦ j.elim0)⟩

/-- The end of a broken half-trajectory of `-X` leaving `r` lies in the stable manifold for `X` of
a critical point `b` of index at least that of `r`; if the index of `b` is that of `r`, the
half-trajectory has no break, `b = r`, and every recorded point lies on the orbit of the end for
`-X`. -/
private theorem exists_of_mem_morseBrokenUnstableRecords_neg (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {r : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ (hX.neg hf).morseBrokenUnstableRecords r c) :
    ∃ b, yw.1 ∈ hX.flow.stableSet b ∧
      manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f b ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f b ≤ manifoldMorseIndex 𝓘(ℝ, E) f r →
        b = r ∧ ∀ i, ∃ t, (hX.neg hf).flow t yw.1 = yw.2 i) := by
  obtain ⟨k, x, z, rfl, -, hne, hz, hy, hrec⟩ := (hX.neg hf).mem_morseBrokenUnstableRecords.1 hyw
  -- Read backwards, each component of the chain of `-X` is a trajectory of `X`, along which the
  -- index drops, so the index rises along the chain.
  have hmono : StrictMono fun j ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x j) := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ h.manifoldMorseIndex_lt hf (hne j).symm ⟨z j, ?_⟩
    rw [hX.unstableSet_eq_stableSet_neg hf, hX.stableSet_eq_unstableSet_neg hf]
    exact (hz j).symm
  refine ⟨x (Fin.last k), by rwa [hX.stableSet_eq_unstableSet_neg hf],
    hmono.monotone (Fin.zero_le _), fun hle ↦ ?_⟩
  obtain rfl : k = 0 := by
    by_contra hk
    exact (hmono (Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero hk))).not_ge hle
  exact ⟨rfl, fun i ↦ ((hrec i).2.resolve_left fun ⟨j, _⟩ ↦ j.elim0)⟩

/-- **The index drops from `p` to `r` through a common end.** Under the Morse–Smale condition, if
a broken half-trajectory of `X` leaving `p` and a broken half-trajectory of `-X` leaving `r` end at
the same point, then the Morse index of `r` is at most that of `p`: together they form a broken
trajectory of `X` from `p` to `r`. -/
theorem manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p r y : M} {c : ι → ℝ} {c' : ι' → ℝ} {w : ι → M} {w' : ι' → M}
    (hu : (y, w) ∈ hX.morseBrokenUnstableRecords p c)
    (hv : (y, w') ∈ (hX.neg hf).morseBrokenUnstableRecords r c') :
    manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨a, -, ha, hap, -⟩ := h.exists_of_mem_morseBrokenUnstableRecords hf hu
  obtain ⟨b, hb, hrb, -⟩ := h.exists_of_mem_morseBrokenUnstableRecords_neg hf hv
  rcases eq_or_ne a b with rfl | hab
  · exact hrb.trans hap
  · exact hrb.trans ((h.manifoldMorseIndex_lt hf hab ⟨y, ha, hb⟩).le.trans hap)

/-- **Through a common end, the index can only stay constant along constant half-trajectories.**
Under the Morse–Smale condition, if a broken half-trajectory of `X` leaving `p` and a broken
half-trajectory of `-X` leaving `r` end at the same point `y`, and the index of `p` is at most that
of `r`, then `r = p`, `y = p`, and both half-trajectories are constant at `p`. -/
theorem eq_of_mem_morseBrokenUnstableRecords_neg_of_le (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p r y : M} {c : ι → ℝ} {c' : ι' → ℝ} {w : ι → M} {w' : ι' → M}
    (hu : (y, w) ∈ hX.morseBrokenUnstableRecords p c)
    (hv : (y, w') ∈ (hX.neg hf).morseBrokenUnstableRecords r c')
    (hle : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r) :
    r = p ∧ y = p ∧ w = (fun _ ↦ p) ∧ w' = fun _ ↦ p := by
  obtain ⟨a, hacrit, ha, hap, hpa⟩ := h.exists_of_mem_morseBrokenUnstableRecords hf hu
  obtain ⟨b, hb, hrb, hbr⟩ := h.exists_of_mem_morseBrokenUnstableRecords_neg hf hv
  -- The two ends meet at one critical point: otherwise the index would drop between them.
  obtain rfl : a = b := by
    by_contra hab
    have := h.manifoldMorseIndex_lt hf hab ⟨y, ha, hb⟩
    omega
  obtain ⟨rfl, hw⟩ := hpa (hle.trans hrb)
  obtain ⟨rfl, hw'⟩ := hbr (hap.trans hle)
  obtain rfl : y = a := hX.eq_of_mem_unstableSet_inter_stableSet ⟨ha, hb⟩
  refine ⟨rfl, rfl, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hw i
    exact ht.symm.trans (hX.flow_apply_of_mfderiv_eq_zero hacrit t)
  · obtain ⟨t, ht⟩ := hw' i
    exact ht.symm.trans
      ((hX.neg hf).flow_apply_of_mfderiv_eq_zero (mfderiv_neg_eq_zero_iff.2 hacrit) t)

end IsMorseSmale

/-! ### The continuation spaces along the identity -/

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c₀ c₁ : ι → ℝ}
include h

/-- **Continuation along the identity does not raise the index.** Under the Morse–Smale condition,
if the continuation space along the identity of `M` from `(f, X)` to itself is nonempty from `p` to
`r`, then the Morse index of `r` is at most that of `p`. -/
theorem manifoldMorseIndex_le_of_mem_morseContinuationSpace_id {p r : M}
    {uv : hX.morseLatourCell c₀ p × (hX.neg hf).morseLatourCell (-c₁) r}
    (huv : uv ∈ hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p r) :
    manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨⟨⟨y, w⟩, hu⟩, ⟨⟨y', w'⟩, hv⟩⟩ := uv
  obtain rfl : y = y' := mem_morseContinuationSpace.1 huv
  exact h.manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg hf
    (mem_morseLatourCell.1 hu) (mem_morseLatourCell.1 hv)

/-- **No continuation along the identity between distinct points of non-decreasing index.** Under
the Morse–Smale condition, the continuation space along the identity of `M` from `(f, X)` to itself
is empty from `p` to `r` when `p ≠ r` and the index of `p` is at most that of `r`. -/
theorem morseContinuationSpace_id_eq_empty {p r : M} (hpr : p ≠ r)
    (hle : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r) :
    hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p r = ∅ := by
  refine eq_empty_of_forall_notMem fun ⟨⟨⟨y, w⟩, hu⟩, ⟨⟨y', w'⟩, hv⟩⟩ huv ↦ ?_
  obtain rfl : y = y' := mem_morseContinuationSpace.1 huv
  exact hpr (h.eq_of_mem_morseBrokenUnstableRecords_neg_of_le hf
    (mem_morseLatourCell.1 hu) (mem_morseLatourCell.1 hv) hle).1.symm

/-- **Continuation along the identity from a critical point to itself is constant.** Under the
Morse–Smale condition, the continuation space along the identity of `M` from `(f, X)` to itself,
from a critical point `p` to itself, is the single configuration whose two half-trajectories rest
at `p`. -/
theorem morseContinuationSpace_id_self {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
    hX.morseContinuationSpace (ContinuousMap.id M) hX hf c₀ c₁ p p =
      {(⟨(p, fun _ ↦ p), hX.mk_self_mem_morseLatourCell c₀ hp⟩,
        ⟨(p, fun _ ↦ p), (hX.neg hf).mk_self_mem_morseLatourCell (-c₁)
          (mfderiv_neg_eq_zero_iff.2 hp)⟩)} := by
  refine eq_singleton_iff_unique_mem.2
    ⟨mem_morseContinuationSpace.2 rfl, fun ⟨⟨⟨y, w⟩, hu⟩, ⟨⟨y', w'⟩, hv⟩⟩ huv ↦ ?_⟩
  obtain rfl : y = y' := mem_morseContinuationSpace.1 huv
  obtain ⟨-, rfl, rfl, rfl⟩ := h.eq_of_mem_morseBrokenUnstableRecords_neg_of_le hf
    (mem_morseLatourCell.1 hu) (mem_morseLatourCell.1 hv) le_rfl
  rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
