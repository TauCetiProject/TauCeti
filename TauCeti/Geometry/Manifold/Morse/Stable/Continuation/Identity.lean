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
`y` is itself the critical point where the two halves meet, by the Morse–Smale condition
(`IsMorseSmale.manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg` and
`IsMorseSmale.eq_of_mem_morseBrokenUnstableRecords_neg_of_le` in
`TauCeti.IsAdaptedPseudoGradient`). So the continuation spaces along the identity are those of the
identity matrix. In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* the index of `r` is at most that of `p` whenever the space from `p` to `r` is nonempty
  (`manifoldMorseIndex_le_of_mem_morseContinuationSpace_id`);
* between distinct critical points with `ind p ≤ ind r` the space is empty
  (`morseContinuationSpace_id_eq_empty`);
* from a critical point to itself the space is the single constant configuration, both
  half-trajectories resting at `p` (`morseContinuationSpace_id_self_eq_singleton`), built from
  `TauCeti.IsAdaptedPseudoGradient.mk_self_mem_morseLatourCell`.

These are the continuation trajectories of the constant homotopy, which for the continuation map
of Morse homology form the identity matrix (Hutchings, §4, Exercise 1). The same statement for the
trajectories of the product continuation field of a constant path on `M × ℝ` is
`IsMorseSmale.isMIntegralCurve_constantContinuationField_and_tendsto_iff_of_le`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `manifoldMorseIndex_le_of_mem_morseContinuationSpace_id`: continuation along the identity does
  not raise the index;
* `morseContinuationSpace_id_eq_empty` and `morseContinuationSpace_id_self_eq_singleton`: the
  continuation spaces along the identity between critical points with `ind p ≤ ind r`.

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
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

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
theorem morseContinuationSpace_id_self_eq_singleton {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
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
