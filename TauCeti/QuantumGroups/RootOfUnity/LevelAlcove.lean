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
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic

/-!
# The level-`ℓ` alcove as the fundamental alcove of the level-`ℓ` pairing

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field `K`, with a base `b`, a symmetrizer `d` and a level `ℓ > 0`, and let `P_ℓ` be the level-`ℓ`
pairing (`RootPairing.levelPairing`), with roots `β^∨/ℓ_β` acting on the weights `M` and the base
`b.levelPairing` with the same simple indices. The level-`ℓ` alcove of the roadmap is the set of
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
`levelAlcove` is the roadmap's alcove `{λ ∈ X⁺ : λ + ρ ∈ fundamentalAlcove P_ℓ}`
(`RootPairing.Base.mem_levelAlcove_iff_mem_fundamentalAlcove_of_coprime`,
`RootPairing.Base.mem_levelAlcove_iff_mem_fundamentalAlcove_of_dvd`).

## Main results

* `RootPairing.mem_fundamentalAlcove_levelPairing_iff`: the fundamental alcove of `P_ℓ` is the set
  of weights `y` with `0 < ⟨y, β^∨⟩ < ℓ_β` for every positive root `β`.
* `RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_coprime`,
  `RootPairing.mem_fundamentalAlcove_levelPairing_iff_of_dvd`: its walls in the two cases.
* `RootPairing.Base.mem_levelAlcove_iff_mem_fundamentalAlcove_of_coprime`,
  `RootPairing.Base.mem_levelAlcove_iff_mem_fundamentalAlcove_of_dvd`:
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

/-- On a weight at which every simple coroot is positive, every positive coroot is positive and
at most the highest coroot `θ_s^∨`. -/
private theorem coroot'_pos_and_le_of_isPos {y : M} (hy : ∀ i ∈ b.support, 0 < P.coroot' i y)
    {j : ι} (hj : b.IsPos j) :
    0 < P.coroot' j y ∧ P.coroot' j y ≤ P.coroot' b.highestShortRoot y := by
  -- the coroots of `P` are the roots of `P.flip`, and `θ_s` is the highest root of `P.flip`
  have hy' : ∀ i ∈ b.flip.support, 0 < P.flip.root' i y := fun i hi ↦ by
    rw [Base.flip_support] at hi
    exact hy i hi
  have hj' : b.flip.IsPos j := (b.isPos_flip_iff P j).mpr hj
  have hle := root'_le_root'_highestRoot (fun i hi ↦ (hy' i hi).le) j
  rw [← Base.highestShortRoot_def] at hle
  exact ⟨root'_pos_of_isPos hy' hj', hle⟩

/-- **The walls of the level-`ℓ` alcove when every `d_β` is prime to `ℓ`**: the simple coroots and
`⟨y, θ_s^∨⟩ = ℓ`. -/
theorem mem_fundamentalAlcove_levelPairing_iff_of_coprime (h : ∀ i, ℓ.Coprime (d i)) {y : M} :
    y ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
      (∀ i ∈ b.support, 0 < P.coroot' i y) ∧ P.coroot' b.highestShortRoot y < ℓ := by
  simp only [mem_fundamentalAlcove_levelPairing_iff, rootLevel_of_coprime (h _)]
  refine ⟨fun H ↦ ⟨fun i hi ↦ (H i (b.isPos_of_mem_support hi)).1,
    (H _ b.isPos_highestShortRoot).2⟩, fun ⟨hy, hθ⟩ j hj ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := P.coroot'_pos_and_le_of_isPos b hy hj
  exact ⟨hpos, hle.trans_lt hθ⟩

/-- **The walls of the level-`ℓ` alcove when every `d_β` divides `ℓ`**: if `d_β β^∨` is the image
of `β` under a linear map `ψ`, as for the symmetrizer of an invariant form, the walls are the
simple coroots and `d_θ ⟨y, θ^∨⟩ = ℓ`. -/
theorem mem_fundamentalAlcove_levelPairing_iff_of_dvd (h : ∀ i, d i ∣ ℓ) {ψ : M →ₗ[K] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i) {y : M} :
    y ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
      (∀ i ∈ b.support, 0 < P.coroot' i y) ∧
        (d b.highestRoot : K) * P.coroot' b.highestRoot y < ℓ := by
  -- `g = ⟨y, ψ ·⟩` takes the value `d_β ⟨y, β^∨⟩` at `β`, and `ℓ_β ⟨y, β^∨⟩ < ℓ_β` reads
  -- `d_β ⟨y, β^∨⟩ < ℓ`
  let g : M →ₗ[K] K := (P.toLinearMap y).comp ψ
  have hg : ∀ i, g (P.root i) = d i * P.coroot' i y := fun i ↦ by
    simp [g, hψ, coroot']
  have hlt : ∀ i, P.coroot' i y < rootLevel d ℓ i ↔ (d i : K) * P.coroot' i y < ℓ := fun i ↦ by
    have hd0 : (0 : K) < d i := by exact_mod_cast hd.pos i
    have hℓ : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h i)
    rw [← hℓ, mul_comm (d i : K), mul_lt_mul_iff_left₀ hd0]
  simp only [mem_fundamentalAlcove_levelPairing_iff, hlt]
  refine ⟨fun H ↦ ⟨fun i hi ↦ (H i (b.isPos_of_mem_support hi)).1,
    (H _ b.isPos_highestRoot).2⟩, fun ⟨hy, hθ⟩ j hj ↦ ⟨?_, ?_⟩⟩
  · exact (P.coroot'_pos_and_le_of_isPos b hy hj).1
  · -- `θ - β` is a natural combination of simple roots, at which `g` is nonnegative
    obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone j)
    have hnn : 0 ≤ g (P.root b.highestRoot - P.root j) := by
      rw [hf, map_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [map_nsmul, hg]
      have hd0 : (0 : K) ≤ d i := Nat.cast_nonneg _
      exact nsmul_nonneg (mul_nonneg hd0 (hy i hi).le) _
    rw [map_sub, hg, hg, sub_nonneg] at hnn
    exact hnn.trans_lt hθ

omit [Nonempty ι] [P.IsIrreducible] in
/-- At a dominant integral weight `x`, every simple coroot is positive on `x + ρ`. -/
private theorem coroot'_add_weylVector_pos [Invertible (2 : K)] {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) {i : ι} (hi : i ∈ b.support) :
    0 < P.coroot' i (x + weylVector P b) := by
  obtain ⟨n, hn⟩ := hx i hi
  rw [map_add, hn, coroot'_weylVector P b hi]
  positivity

end RootPairing

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Fintype ι] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] {b : P.Base}

/-- **The level-`ℓ` alcove is the roadmap's alcove when the lacing number does not divide `ℓ`**:
if every `d_β` is prime to `ℓ`, a weight lies in `C_ℓ` exactly when it is dominant integral and
`λ + ρ` lies in the fundamental alcove of `P_ℓ`. -/
theorem mem_levelAlcove_iff_mem_fundamentalAlcove_of_coprime (hm : ¬b.lacingNumber ∣ (ℓ : ℤ))
    (h : ∀ i, ℓ.Coprime (d i)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  rw [mem_levelAlcove_iff_of_not_dvd hm,
    P.mem_fundamentalAlcove_levelPairing_iff_of_coprime hd ℓ b h]
  exact ⟨fun ⟨hx, hθ⟩ ↦ ⟨hx, fun i hi ↦ P.coroot'_add_weylVector_pos b hx hi, hθ⟩,
    fun ⟨hx, _, hθ⟩ ↦ ⟨hx, hθ⟩⟩

/-- **The level-`ℓ` alcove is the roadmap's alcove when the lacing number divides `ℓ`**: if every
`d_β` divides `ℓ`, `d_β β^∨` is the image of `β` under a linear map and `d_θ` is the lacing number,
a weight lies in `C_ℓ` exactly when it is dominant integral and `λ + ρ` lies in the fundamental
alcove of `P_ℓ`. -/
theorem mem_levelAlcove_iff_mem_fundamentalAlcove_of_dvd (hm : b.lacingNumber ∣ (ℓ : ℤ))
    (h : ∀ i, d i ∣ ℓ) {ψ : M →ₗ[K] N} (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  have hθ' : (d b.highestRoot : K) = (b.lacingNumber : K) := by exact_mod_cast hθ
  rw [mem_levelAlcove_iff_of_dvd hm, P.mem_fundamentalAlcove_levelPairing_iff_of_dvd hd ℓ b h hψ,
    hθ']
  exact ⟨fun ⟨hx, hθ⟩ ↦ ⟨hx, fun i hi ↦ P.coroot'_add_weylVector_pos b hx hi, hθ⟩,
    fun ⟨hx, _, hθ⟩ ↦ ⟨hx, hθ⟩⟩

end RootPairing.Base
