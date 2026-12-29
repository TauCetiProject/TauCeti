/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Recognizing the highest root, the highest short root and the lacing number

Let `P` be a finite, reduced, irreducible, crystallographic root pairing with a base. Its highest
root is the only root of largest height, and it is found by comparing the values of one additive
map: a map with the same value `c > 0` on every simple root takes the value `ht(α) c` at a root `α`.
Applied to the flipped pairing this recognizes the highest short root by an additive map on the
coroots. The lacing number is then the ratio of two Cartan integers.

## Main results

* `RootPairing.Base.highestRoot_eq_of_forall_apply_le`
* `RootPairing.Base.highestShortRoot_eq_of_forall_apply_le`
* `RootPairing.Base.highestRoot_eq_of_forall_height_eq`
* `RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul`
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [Finite ι] [Nonempty ι] [CommRing R] [CharZero R]
  [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {b : P.Base}
  {F A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] {c : A}

/-- **Recognizing the highest root**: let `P` be a finite, reduced, irreducible, crystallographic
root pairing over a domain of characteristic zero, and `f` an additive map to a partially
ordered commutative group, with the same value `c > 0` on every simple root. If `f(αᵢ) ≤ f(αⱼ)` for
every root `αᵢ`, then `αⱼ` is the highest root. -/
theorem highestRoot_eq_of_forall_apply_le [FunLike F M A] [AddMonoidHomClass F M A] {j : ι}
    (f : F) (hc : 0 < c) (hf : ∀ i ∈ b.support, f (P.root i) = c)
    (hj : ∀ i, f (P.root i) ≤ f (P.root j)) :
    b.highestRoot = j := by
  by_contra h
  have h1 := hj b.highestRoot
  simp only [b.apply_root_eq_height_zsmul f hf, zsmul_le_zsmul_iff_left hc] at h1
  exact h1.not_gt (b.height_lt_height_highestRoot (Ne.symm h))

/-- **Recognizing the highest short root**: let `P` be a finite, reduced, irreducible,
crystallographic root pairing over a domain of characteristic zero, and `f` an additive map to a
partially ordered commutative group, with the same value `c > 0` on every simple coroot. If
`f(αᵢ^∨) ≤ f(αⱼ^∨)` for every coroot `αᵢ^∨`, then `αⱼ` is the highest short root. -/
theorem highestShortRoot_eq_of_forall_apply_le [FunLike F N A] [AddMonoidHomClass F N A] {j : ι}
    (f : F) (hc : 0 < c) (hf : ∀ i ∈ b.support, f (P.coroot i) = c)
    (hj : ∀ i, f (P.coroot i) ≤ f (P.coroot j)) :
    b.highestShortRoot = j := by
  have := P.flip_isReduced
  rw [highestShortRoot_def]
  exact highestRoot_eq_of_forall_apply_le f hc (by simpa using hf) (by simpa using hj)

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- **The highest root depends only on the heights**: let two finite root pairings over rings of
characteristic zero have the same nonempty index set, the second one reduced, irreducible and
crystallographic over a domain. If every index has the same height for two bases, then the two
highest roots have the same index. The first pairing may be reducible, since its roots then have a
unique maximal height as well. -/
theorem highestRoot_eq_of_forall_height_eq {R₂ M₂ N₂ : Type*} [CommRing R₂] [CharZero R₂]
    [IsDomain R₂] [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    {P₂ : RootPairing ι R₂ M₂ N₂} [P₂.IsCrystallographic] [P₂.IsReduced] [P₂.IsIrreducible]
    {b₂ : P₂.Base} (h : ∀ i, b.height i = b₂.height i) : b.highestRoot = b₂.highestRoot := by
  by_contra hne
  have h1 := b₂.height_lt_height_highestRoot hne
  rw [← h, ← h] at h1
  exact h1.not_ge (b.height_le_height_highestRoot _)

omit [IsDomain R] [P.IsReduced] [P.IsIrreducible] in
/-- **The lacing number as a ratio of Cartan integers**: let `P` be a finite crystallographic root
pairing over a commutative ring of characteristic zero, with highest root `θ` and highest short root
`θ_s`. If `⟨θ, θ_s^∨⟩ = m ⟨θ_s, θ^∨⟩` and `⟨θ_s, θ^∨⟩ ≠ 0`, then the lacing number is `m`. -/
theorem lacingNumber_eq_of_pairingIn_eq_mul [Fintype ι] {m : ℤ}
    (h0 : P.pairingIn ℤ b.highestShortRoot b.highestRoot ≠ 0)
    (h : P.pairingIn ℤ b.highestRoot b.highestShortRoot =
      m * P.pairingIn ℤ b.highestShortRoot b.highestRoot) :
    b.lacingNumber = m := by
  have key := (P.posRootForm ℤ).pairingIn_mul_eq_pairingIn_mul_swap b.highestRoot
    b.highestShortRoot
  rw [h, mul_comm m, mul_assoc, mul_right_inj' h0] at key
  rw [lacingNumber_def, key, Int.mul_ediv_cancel _
    ((P.posRootForm ℤ).rootLength_pos b.highestShortRoot).ne']

end RootPairing.Base
