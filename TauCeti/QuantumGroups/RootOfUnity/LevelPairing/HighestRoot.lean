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
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The highest root of the level-`ℓ` pairing

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a field of
characteristic zero, `d` a symmetrizer and `ℓ > 0`. The roots of the level-`ℓ` pairing `P_ℓ` are the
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

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {d : ι → ℕ} (hd : P.IsSymmetrizer d)
  {ℓ : ℕ} [NeZero ℓ] (b : P.Base)

omit [Nonempty ι] [P.IsIrreducible] in
/-- At a weight `y` with `⟨y, αᵢ^∨⟩ = ℓᵢ` for the simple roots `αᵢ`, the number `ℓ_β⁻¹ ⟨y, β^∨⟩` is
the height of `β` in `P_ℓ`. -/
private theorem exists_height_levelPairing_eq :
    ∃ y : M, (∀ i ∈ b.support, P.coroot' i y = rootLevel d ℓ i) ∧
      ∀ i, ((b.levelPairing hd ℓ).height i : K) = (rootLevel d ℓ i : K)⁻¹ * P.coroot' i y := by
  obtain ⟨y, hy⟩ := b.flip.exists_forall_root'_eq fun i ↦ (rootLevel d ℓ i : K)
  replace hy : ∀ i ∈ b.support, P.coroot' i y = rootLevel d ℓ i := fun i hi ↦
    (P.flip_root' i ▸ hy i (by simpa using hi) :)
  have hroot (i : ι) : (P.levelPairing hd ℓ).toLinearMap.flip y ((P.levelPairing hd ℓ).root i) =
      (rootLevel d ℓ i : K)⁻¹ * P.coroot' i y := by simp [coroot']
  refine ⟨y, hy, fun i ↦ ?_⟩
  have h := (b.levelPairing hd ℓ).apply_root_eq_height_zsmul
    ((P.levelPairing hd ℓ).toLinearMap.flip y) (c := 1) (fun j hj ↦ by
      rw [hroot, hy j (by simpa using hj), inv_mul_cancel₀ (rootLevel_cast_ne_zero j)]) i
  rw [← hroot, h, zsmul_one]

/-- **If all the numbers `ℓ_β` are equal, the highest root of the level-`ℓ` pairing is the highest
short root of `P`**, for a finite, reduced, irreducible, crystallographic root pairing over a field
of characteristic zero and `ℓ > 0`. -/
theorem highestRoot_levelPairing_of_forall_rootLevel_eq
    (h : ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot) :
    (b.levelPairing hd ℓ).highestRoot = b.highestShortRoot := by
  have := P.flip_isReduced
  obtain ⟨y, hy, hht⟩ := b.exists_height_levelPairing_eq hd (ℓ := ℓ)
  rw [highestShortRoot_def]
  refine highestRoot_eq_of_forall_height_eq fun i ↦ ?_
  -- both heights are `ℓ_β⁻¹ ⟨y, β^∨⟩`
  have h1 := b.flip.apply_root_eq_height_zsmul (P.toLinearMap y)
    (c := (rootLevel d ℓ b.highestShortRoot : K))
    (fun j hj ↦ (hy j (by simpa using hj)).trans (by rw [h j])) i
  have h2 : P.coroot' i y = (b.flip.height i : K) * rootLevel d ℓ b.highestShortRoot := by
    simpa [coroot'] using h1
  have h3 := hht i
  rw [h2, h i, mul_comm, mul_inv_cancel_right₀ (rootLevel_cast_ne_zero _)] at h3
  exact_mod_cast h3

/-- **If all the products `ℓ_β d_β` are equal, the highest root of the level-`ℓ` pairing is the
highest root of `P`**, for a finite, reduced, irreducible, crystallographic root pairing over a
field of characteristic zero and `ℓ > 0`. -/
theorem highestRoot_levelPairing_of_forall_rootLevel_mul_eq
    (h : ∀ i, rootLevel d ℓ i * d i = rootLevel d ℓ b.highestRoot * d b.highestRoot) :
    (b.levelPairing hd ℓ).highestRoot = b.highestRoot := by
  obtain ⟨y, hy, hht⟩ := b.exists_height_levelPairing_eq hd (ℓ := ℓ)
  obtain ⟨ψ, hψ, -⟩ := hd.exists_linearEquiv
  refine highestRoot_eq_of_forall_height_eq fun i ↦ ?_
  -- `ψ β = d_β β^∨`, so with `c = ℓ_β d_β` both heights are `c⁻¹ ⟨y, ψ β⟩`
  have hval (j : ι) : (P.toLinearMap y ∘ₗ ψ.toLinearMap) (P.root j) = d j * P.coroot' j y := by
    simp [hψ, coroot']
  have h1 := b.apply_root_eq_height_zsmul (P.toLinearMap y ∘ₗ ψ.toLinearMap)
    (c := (rootLevel d ℓ i * d i : K)) (fun j hj ↦ by
      rw [hval, hy j hj, mul_comm]
      exact_mod_cast (h j).trans (h i).symm) i
  have hdi : (d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (hd.pos i).ne'
  have hli : (rootLevel d ℓ i : K) ≠ 0 := rootLevel_cast_ne_zero i
  rw [hval, zsmul_eq_mul] at h1
  have h2 : ((b.levelPairing hd ℓ).height i : K) = b.height i := by
    rw [hht i, inv_mul_eq_iff_eq_mul₀ hli]
    exact mul_left_cancel₀ hdi (h1.trans (by ring))
  exact_mod_cast h2

/-- **The highest root of the level-`ℓ` pairing is the highest short root or the highest root of
`P`**, for a finite, reduced, irreducible, crystallographic root pairing over a field of
characteristic zero and `ℓ > 0`. In the first case all the numbers `ℓ_β` are equal. In the
second case these two roots are different. -/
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
      have := Fintype.ofFinite ι
      have h1 := hd.apply_highestRoot b
      rcases b.lacingNumber_eq_one_or_two_or_three with hm | hm | hm <;> rw [hm] at h1
      · exact absurd (hlev (by exact_mod_cast h1.trans (one_mul _))) h
      · exact ⟨2, Nat.prime_two, by exact_mod_cast h1⟩
      · exact ⟨3, Nat.prime_three, by exact_mod_cast h1⟩
    have hs := (rootLevel_eq_or_eq_mul (ℓ := ℓ) hp hdp).resolve_left fun h' ↦ h h'.1
    rcases hor i with hi | hi
    · rw [hlev hi, hi, hs, hdp]
      ring
    · rw [hlev hi, hi]

end RootPairing.Base
