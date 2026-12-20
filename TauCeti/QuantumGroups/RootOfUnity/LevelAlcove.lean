/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.QuantumGroups.RootOfUnity.Alcove
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing
import TauCeti.LinearAlgebra.RootSystem.Chamber

/-!
# The level-`ℓ` alcove as the fundamental alcove of the level-`ℓ` pairing

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field `K`, with a base `b`, a symmetrizer `d` and a level `ℓ > 0`, and let `P_ℓ` be the level-`ℓ`
pairing (`RootPairing.levelPairing`), with roots `β^∨/ℓ_β` acting on the weights `M` and the base
`b.levelPairing` with the same simple indices. Sawin's level-`ℓ` alcove `C_ℓ` is the set of
dominant integral weights `λ` such that `λ + ρ` lies in the open fundamental alcove
`RootPairing.fundamentalAlcove P_ℓ (b.levelPairing hd ℓ)` of `P_ℓ`.

That alcove is described by the roots of `P` alone: a weight `y` lies in it exactly when
`0 < ⟨y, β^∨⟩ < ℓ_β` for every positive root `β`
(`RootPairing.mem_fundamentalAlcove_levelPairing_iff`).
When every `d_β` is prime to `ℓ`, so that `ℓ_β = ℓ`, the largest of the `⟨y, β^∨⟩` is the pairing
with the highest coroot `θ_s^∨`, and the alcove is cut out by the simple coroots and
`⟨y, θ_s^∨⟩ < ℓ` (`RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_coprime`). When every `d_β`
divides `ℓ`, so that `ℓ_β d_β = ℓ`, and `d_β β^∨` is the image of `β` under a linear map, as for
the symmetrizer of an invariant form, the largest of the `d_β ⟨y, β^∨⟩` is `d_θ ⟨y, θ^∨⟩`, and the
alcove is cut out by the simple coroots and `d_θ ⟨y, θ^∨⟩ < ℓ`
(`RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_dvd`).

For a symmetrizer normalized so that `d_θ` is the lacing number `m`, `m` divides `ℓ` exactly in the
second case, and these are the two conditions defining `RootPairing.Base.levelAlcove`. So
`levelAlcove` is `{λ ∈ X⁺ : λ + ρ ∈ fundamentalAlcove P_ℓ}`
(`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime`,
`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`).

## Main results

* `RootPairing.mem_fundamentalAlcove_levelPairing_iff`: the fundamental alcove of `P_ℓ` is the set
  of weights `y` with `0 < ⟨y, β^∨⟩ < ℓ_β` for every positive root `β`.
* `RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_coprime`,
  `RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_dvd`: its walls in the two cases.
* `RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime`,
  `RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`:
  **`C_ℓ` is the set of dominant integral weights `λ` with `λ + ρ` in the fundamental alcove of
  `P_ℓ`.**

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι] (P : RootPairing ι K M N)
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {d : ι → ℕ} (hd : P.IsSymmetrizer d)
  (ℓ : ℕ) [NeZero ℓ] (b : P.Base)

/-- **The fundamental alcove of the level-`ℓ` pairing** is the set of weights `y` with
`0 < ⟨y, β^∨⟩ < ℓ_β` for every positive root `β`. -/
theorem mem_fundamentalAlcove_levelPairing_iff {y : M} :
    y ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
      ∀ j, b.IsPos j → 0 < P.coroot' j y ∧ P.coroot' j y < rootLevel d ℓ j := by
  rw [mem_fundamentalAlcove_iff_forall_isPos]
  refine forall_congr' fun j ↦ imp_congr (Base.isPos_levelPairing_iff hd ℓ b j) ?_
  have hl : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  rw [root'_levelPairing, mul_pos_iff_of_pos_left (inv_pos.mpr hl), inv_mul_lt_iff₀ hl, mul_one]

/-- **The walls of the level-`ℓ` alcove when every `d_β` is prime to `ℓ`**: the simple coroots and
`⟨y, θ_s^∨⟩ = ℓ`. -/
theorem mem_fundamentalAlcove_levelPairing_iff_of_coprime (h : ∀ i, ℓ.Coprime (d i)) {y : M} :
    y ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
      (∀ i ∈ b.support, 0 < P.coroot' i y) ∧ P.coroot' b.highestShortRoot y < ℓ := by
  simp only [mem_fundamentalAlcove_levelPairing_iff, rootLevel_of_coprime (h _)]
  refine ⟨fun H ↦ ⟨fun i hi ↦ (H i (b.isPos_of_mem_support hi)).1,
    (H _ b.isPos_highestShortRoot).2⟩, fun ⟨hy, hθ⟩ j hj ↦ ?_⟩
  exact ⟨coroot'_pos_of_mem_posRoots P b ((mem_openDominantChamber P b y).mpr hy)
      ((mem_posRoots P b j).mpr hj),
    (b.coroot'_le_coroot'_highestShortRoot (fun i hi ↦ (hy i hi).le) j).trans_lt hθ⟩

/-- **The walls of the level-`ℓ` alcove when every `d_β` divides `ℓ`**: if `d_β β^∨` is the image
of `β` under a linear map `ψ`, as for the symmetrizer of an invariant form, the walls are the
simple coroots and `d_θ ⟨y, θ^∨⟩ = ℓ`. -/
theorem mem_fundamentalAlcove_levelPairing_iff_of_dvd (h : ∀ i, d i ∣ ℓ) {ψ : M →ₗ[K] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i) {y : M} :
    y ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
      (∀ i ∈ b.support, 0 < P.coroot' i y) ∧
        (d b.highestRoot : K) * P.coroot' b.highestRoot y < ℓ := by
  have hlt : ∀ i, P.coroot' i y < rootLevel d ℓ i ↔ (d i : K) * P.coroot' i y < ℓ := fun i ↦ by
    have hd0 : (0 : K) < d i := by exact_mod_cast hd.pos i
    have hℓ : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h i)
    rw [← hℓ, mul_comm (d i : K), mul_lt_mul_iff_left₀ hd0]
  simp only [mem_fundamentalAlcove_levelPairing_iff, hlt]
  refine ⟨fun H ↦ ⟨fun i hi ↦ (H i (b.isPos_of_mem_support hi)).1,
    (H _ b.isPos_highestRoot).2⟩, fun ⟨hy, hθ⟩ j hj ↦ ⟨?_, ?_⟩⟩
  · exact coroot'_pos_of_mem_posRoots P b ((mem_openDominantChamber P b y).mpr hy)
      ((mem_posRoots P b j).mpr hj)
  · exact (b.mul_coroot'_le_mul_coroot'_highestRoot (d := fun i ↦ (d i : K)) hψ
      (fun i _ ↦ Nat.cast_nonneg _) (fun i hi ↦ (hy i hi).le) j).trans_lt hθ

end RootPairing

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Fintype ι] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] {b : P.Base}

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] in
/-- At a dominant integral weight `x`, every simple coroot is positive on `x + ρ`: a case of
`TauCeti.add_weylVector_mem_openDominantChamber`. -/
private theorem coroot'_add_weylVector_pos_of_integral [Finite ι] {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) :
    ∀ i ∈ b.support, 0 < P.coroot' i (x + weylVector P b) :=
  (mem_openDominantChamber P b _).mp <| add_weylVector_mem_openDominantChamber P b <|
    (mem_dominantChamber P b x).mpr fun i hi ↦ by obtain ⟨n, hn⟩ := hx i hi; rw [hn]; positivity

/-- **`C_ℓ` is `{λ ∈ X⁺ : λ + ρ ∈ fundamentalAlcove P_ℓ}` when the lacing number does not divide
`ℓ`**: if every `d_β` is prime to `ℓ`, a weight lies in `C_ℓ` exactly when it is dominant
integral and `λ + ρ` lies in the fundamental alcove of `P_ℓ`. -/
theorem mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime
    (hm : ¬b.lacingNumber ∣ (ℓ : ℤ)) (h : ∀ i, ℓ.Coprime (d i)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  rw [mem_levelAlcove_iff_of_not_dvd hm,
    P.mem_fundamentalAlcove_levelPairing_iff_of_coprime hd ℓ b h]
  exact ⟨fun ⟨hx, hθ⟩ ↦ ⟨hx, coroot'_add_weylVector_pos_of_integral hx, hθ⟩,
    fun ⟨hx, _, hθ⟩ ↦ ⟨hx, hθ⟩⟩

/-- **`C_ℓ` is `{λ ∈ X⁺ : λ + ρ ∈ fundamentalAlcove P_ℓ}` when the lacing number divides `ℓ`**:
if every `d_β` divides `ℓ`, `d_β β^∨` is the image of `β` under a linear map and `d_θ` is the
lacing number, a weight lies in `C_ℓ` exactly when it is dominant integral and `λ + ρ` lies in the
fundamental alcove of `P_ℓ`. -/
theorem mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd (h : ∀ i, d i ∣ ℓ)
    {ψ : M →ₗ[K] N} (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  have hm : b.lacingNumber ∣ (ℓ : ℤ) := hθ ▸ Int.natCast_dvd_natCast.mpr (h b.highestRoot)
  have hθ' : (d b.highestRoot : K) = (b.lacingNumber : K) := by exact_mod_cast hθ
  rw [mem_levelAlcove_iff_of_dvd hm, P.mem_fundamentalAlcove_levelPairing_iff_of_dvd hd ℓ b h hψ,
    hθ']
  exact ⟨fun ⟨hx, hθ⟩ ↦ ⟨hx, coroot'_add_weylVector_pos_of_integral hx, hθ⟩,
    fun ⟨hx, _, hθ⟩ ↦ ⟨hx, hθ⟩⟩

end RootPairing.Base
