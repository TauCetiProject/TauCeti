/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Basic
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Recognition
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Symmetrizer

/-!
# The highest root of the level-`ℓ` pairing

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field, `d` a symmetrizer and `ℓ > 0`. The roots of the level-`ℓ` pairing `P_ℓ` are the
`ℓ_β⁻¹ β^∨` with `ℓ_β = ℓ / gcd(ℓ, d_β)`. Its highest root is one of the following two:

* `θ_s`, the highest short root of `P`, if all the numbers `ℓ_β` are equal
  (`RootPairing.Base.highestRoot_levelPairing_of_forall_rootLevel_eq`);
* `θ`, the highest root of `P`, if all the products `ℓ_β d_β` are equal
  (`RootPairing.Base.highestRoot_levelPairing_of_forall_rootLevel_mul_eq`).

If `d = 1` on the short roots, the first case is that `ℓ` is prime to the lacing number or the
lacing number is `1`, and the second is that the lacing number divides `ℓ`. For every symmetrizer
one of the two cases holds
(`RootPairing.Base.highestRoot_levelPairing_eq_or`).

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {d : ι → ℕ} (hd : P.IsSymmetrizer d)
  {ℓ : ℕ} [NeZero ℓ] (b : P.Base)

/-- If `β = αⱼ` maximizes `ℓ_β⁻¹ ⟨y, β^∨⟩` for every dominant `y`, then it is the highest root of
`P_ℓ`. -/
private theorem highestRoot_levelPairing_eq {j : ι}
    (hj : ∀ y : M, (∀ i ∈ b.support, 0 ≤ P.coroot' i y) → ∀ i,
      (rootLevel d ℓ i : K)⁻¹ * P.coroot' i y ≤ (rootLevel d ℓ j : K)⁻¹ * P.coroot' j y) :
    (b.levelPairing hd ℓ).highestRoot = j := by
  -- take `y` with `⟨y, αᵢ^∨⟩ = ℓᵢ` for the simple roots `αᵢ`
  obtain ⟨y, hy⟩ := b.flip.exists_forall_root'_eq fun i ↦ (rootLevel d ℓ i : K)
  replace hy : ∀ i ∈ b.support, P.coroot' i y = rootLevel d ℓ i := fun i hi ↦
    (P.flip_root' i ▸ hy i (by simpa using hi) :)
  have hroot (i : ι) : (P.levelPairing hd ℓ).toLinearMap.flip y ((P.levelPairing hd ℓ).root i) =
      (rootLevel d ℓ i : K)⁻¹ * P.coroot' i y := by simp [coroot']
  refine highestRoot_eq_of_forall_apply_le ((P.levelPairing hd ℓ).toLinearMap.flip y) one_pos
    (fun i hi ↦ ?_) fun i ↦ ?_
  · rw [hroot, hy i (by simpa using hi), inv_mul_cancel₀ (rootLevel_cast_ne_zero i)]
  · rw [hroot, hroot]
    exact hj y (fun i hi ↦ by rw [hy i hi]; exact Nat.cast_nonneg _) i

/-- **If all the numbers `ℓ_β` are equal, the highest root of the level-`ℓ` pairing is the highest
short root of `P`**, for a finite, reduced, irreducible, crystallographic root pairing over a
linearly ordered field and `ℓ > 0`. -/
theorem highestRoot_levelPairing_of_forall_rootLevel_eq
    (h : ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot) :
    (b.levelPairing hd ℓ).highestRoot = b.highestShortRoot :=
  b.highestRoot_levelPairing_eq hd fun y hy i ↦ by
    rw [h i]
    exact mul_le_mul_of_nonneg_left (b.coroot'_le_coroot'_highestShortRoot hy i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **If all the products `ℓ_β d_β` are equal, the highest root of the level-`ℓ` pairing is the
highest root of `P`**, for a finite, reduced, irreducible, crystallographic root pairing over a
linearly ordered field and `ℓ > 0`. -/
theorem highestRoot_levelPairing_of_forall_rootLevel_mul_eq
    (h : ∀ i, rootLevel d ℓ i * d i = rootLevel d ℓ b.highestRoot * d b.highestRoot) :
    (b.levelPairing hd ℓ).highestRoot = b.highestRoot := by
  refine b.highestRoot_levelPairing_eq hd fun y hy i ↦ ?_
  obtain ⟨ψ, hψ, -⟩ := hd.exists_linearEquiv
  have key := b.mul_coroot'_le_mul_coroot'_highestRoot (ψ := ψ.toLinearMap)
    (d := fun i ↦ (d i : K)) hψ (fun i _ ↦ Nat.cast_nonneg _) hy i
  -- `ℓ_β⁻¹ = c⁻¹ d_β` for the common value `c` of the products
  have hinv (j : ι) : (rootLevel d ℓ j : K)⁻¹ =
      ((rootLevel d ℓ b.highestRoot * d b.highestRoot : ℕ) : K)⁻¹ * d j := by
    have hdj : (d j : K) ≠ 0 := Nat.cast_ne_zero.mpr (hd.pos j).ne'
    rw [← h j, Nat.cast_mul, mul_inv, inv_mul_cancel_right₀ hdj]
  rw [hinv i, hinv b.highestRoot, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **The highest root of the level-`ℓ` pairing is the highest short root or the highest root of
`P`**, for a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field and `ℓ > 0`. In the first case all the numbers `ℓ_β` are equal. In the second case these two
roots are different. -/
theorem highestRoot_levelPairing_eq_or :
    ((b.levelPairing hd ℓ).highestRoot = b.highestShortRoot ∧
        ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot) ∨
      (b.levelPairing hd ℓ).highestRoot = b.highestRoot ∧ b.highestShortRoot ≠ b.highestRoot := by
  have hor := hd.apply_eq_apply_highestShortRoot_or_eq_apply_highestRoot b
  have hlev {i j : ι} (h : d i = d j) : rootLevel d ℓ i = rootLevel d ℓ j := by
    rw [rootLevel_def, rootLevel_def, h]
  by_cases h : rootLevel d ℓ b.highestRoot = rootLevel d ℓ b.highestShortRoot
  · have hall (i : ι) : rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot :=
      (hor i).elim hlev fun hi ↦ (hlev hi).trans h
    exact .inl ⟨b.highestRoot_levelPairing_of_forall_rootLevel_eq hd hall, hall⟩
  · refine .inr ⟨b.highestRoot_levelPairing_of_forall_rootLevel_mul_eq hd fun i ↦ ?_,
      fun heq ↦ h (by rw [heq])⟩
    obtain ⟨p, hp, hdp⟩ : ∃ p : ℕ, p.Prime ∧ d b.highestRoot = p * d b.highestShortRoot := by
      have h1 := hd.apply_eq_or b.highestRoot b.highestShortRoot
      have h2 := hd.apply_highestShortRoot_le b b.highestRoot
      have h3 := hd.pos b.highestShortRoot
      have h4 : d b.highestRoot ≠ d b.highestShortRoot := fun h' ↦ h (hlev h')
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact absurd h1 h4
      · exact ⟨2, Nat.prime_two, h1⟩
      · exact ⟨3, Nat.prime_three, h1⟩
      all_goals omega
    have hs := (rootLevel_eq_or_eq_mul (ℓ := ℓ) hp hdp).resolve_left fun h' ↦ h h'.1
    rcases hor i with hi | hi
    · rw [hlev hi, hi, hs, hdp]
      ring
    · rw [hlev hi, hi]

end RootPairing.Base
