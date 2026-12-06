/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming.SpherePacking

/-!
# The sphere-packing bound in terms of minimum distance

When a code `C` has minimum Hamming distance strictly greater than `2 t`, any two distinct
codewords satisfy `2 * t < hammingDist x y` (`Set.hammingMinDist_le`), so the sphere-packing
bound and its equality characterization (`Set.IsPerfect`) apply directly in terms of
`Set.hammingMinDist`.

## Main results

* `TauCeti.natCard_mul_hammingBallVolume_le_of_lt_hammingMinDist`,
  `TauCeti.card_mul_hammingBallVolume_le_of_lt_hammingMinDist`: the sphere-packing bound when
  `2 * t < C.hammingMinDist`.
* `TauCeti.natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist`,
  `TauCeti.card_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist`: equality in the sphere-packing
  bound characterizes `Set.IsPerfect C t` when `2 * t < C.hammingMinDist`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 1.7.2 and
  Definition 1.7.3.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- **The sphere-packing bound** from minimum distance: if `2 * t < C.hammingMinDist`, then
`|C| · V_q(n, t) ≤ q^n`. -/
theorem natCard_mul_hammingBallVolume_le_of_lt_hammingMinDist [Finite α]
    {C : Set (ι → α)} {t : ℕ} (h : 2 * t < Set.hammingMinDist C) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t ≤
      Nat.card α ^ Fintype.card ι :=
  Set.natCard_mul_hammingBallVolume_le C t fun _ hx _ hy hxy ↦
    lt_of_lt_of_le h (Set.hammingMinDist_le hx hy hxy)

/-- Equality holds in the sphere-packing bound for a code with `2 * t < C.hammingMinDist` if and
only if the code is perfect of radius `t`. -/
theorem natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist [Finite α]
    {C : Set (ι → α)} {t : ℕ} (h : 2 * t < Set.hammingMinDist C) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t =
        Nat.card α ^ Fintype.card ι ↔ Set.IsPerfect C t :=
  Set.natCard_mul_hammingBallVolume_eq_iff C t fun _ hx _ hy hxy ↦
    lt_of_lt_of_le h (Set.hammingMinDist_le hx hy hxy)

/-- **The sphere-packing bound** from minimum distance for a `Finset` code: if
`2 * t < C.hammingMinDist`, then `#C · V_q(n, t) ≤ q^n`. -/
theorem card_mul_hammingBallVolume_le_of_lt_hammingMinDist [Fintype α]
    {C : Finset (ι → α)} {t : ℕ} (h : 2 * t < Set.hammingMinDist (C : Set (ι → α))) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι :=
  Finset.card_mul_hammingBallVolume_le C t fun _ hx _ hy hxy ↦
    lt_of_lt_of_le h (Set.hammingMinDist_le hx hy hxy)

/-- Equality holds in the sphere-packing bound for a `Finset` code with `2 * t < C.hammingMinDist`
if and only if the code is perfect of radius `t`. -/
theorem card_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist [Fintype α]
    {C : Finset (ι → α)} {t : ℕ} (h : 2 * t < Set.hammingMinDist (C : Set (ι → α))) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t =
        Fintype.card α ^ Fintype.card ι ↔ Set.IsPerfect (C : Set (ι → α)) t :=
  Finset.card_mul_hammingBallVolume_eq_iff C t fun _ hx _ hy hxy ↦
    lt_of_lt_of_le h (Set.hammingMinDist_le hx hy hxy)

end TauCeti
