/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import Mathlib.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The highest short root and the lacing number

Let `b` be a base of a finite, reduced, irreducible, crystallographic root pairing `P`, with
highest root `θ` (`RootPairing.Base.highestRoot`). The coroots form a root pairing of their own,
the flip `P.flip`, and `b` is a base of it as well. The **highest short root** `θ_s` is the root
whose coroot is the highest root of the flipped pairing: `θ_s^∨` is the greatest coroot. It is the
highest root among the short roots, and equals `θ` exactly when all roots have the same length.

The pair `θ`, `θ_s` carries the length data of an irreducible root system. The highest root is
long (`RootPairing.Base.rootLength_le_rootLength_highestRoot`) and `θ_s` is short (Bourbaki,
Ch. VI, §1.8 and the plates), and the ratio of their squared lengths is the **lacing number**
`m ∈ {1, 2, 3}`: `1` in types `A`, `D`, `E`, `2` in types `B`, `C`, `F₄` and `3` in type `G₂`.
It is the maximal number of edges joining two nodes of the Dynkin diagram, and the largest of the
symmetrizers `dᵢ` once these are normalized to be `1` on the short simple roots.

These are the invariants through which the length data of a root system enter the geometry of
the affine Weyl group at a level `ℓ`: according to whether `m` divides `ℓ`, the walls of the
level-`ℓ` alcove are cut out by the coroot of `θ` or by that of `θ_s`, and the
condition that `0` lie in that alcove reads `ℓ ≥ m h^∨` or `ℓ ≥ h`, with `h^∨ - 1 = ⟨ρ, θ^∨⟩`
(`RootPairing.Base.coroot'_highestRoot_weylVector`) and `h - 1 = ⟨ρ, θ_s^∨⟩` the height of
`θ_s^∨`.

## Main definitions

* `RootPairing.Base.highestShortRoot`: the highest short root `θ_s`, the highest root of the
  flipped pairing.
* `RootPairing.Base.lacingNumber`: the ratio `m` of the squared lengths of `θ` and of `θ_s`, for
  Mathlib's canonical root-positive form `RootPairing.posRootForm`.

## Main results

* `RootPairing.Base.one_le_lacingNumber`: `m ≥ 1`, since the highest root is long.
* `RootPairing.Base.isPos_highestShortRoot`: `θ_s` is a positive root.
* `RootPairing.Base.coroot'_le_coroot'_highestShortRoot`: `θ_s^∨` is the largest coroot at a
  weight where the simple coroots are nonnegative.
* `RootPairing.Base.mul_coroot'_le_mul_coroot'_highestRoot`: for a symmetrizer `d` with
  `d_β β^∨ = ψ(β)` for a linear map `ψ`, `d_θ θ^∨` is the largest of the `d_β β^∨` at such a weight.
* `RootPairing.Base.lacingNumber_eq_one_of_support_eq_singleton`: in rank one, `θ = θ_s = α` and
  `m = 1`.
* `RootPairing.opposition_highestShortRoot`: the opposition involution `-w₀` fixes `θ_s`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.8 (the highest root and,
  applied to the inverse root system, the highest short root) and Plates I–IX.
* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 (the highest short root and the lacing number in the level-`ℓ` alcove).
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] (b : P.Base)

section Definitions

variable [Finite ι] [Nonempty ι]

/-- The **highest short root** `θ_s` of a base: the root whose coroot is the highest root of the
flipped pairing `P.flip`, for the base `b.flip`. For a reduced irreducible root system it is the
highest root among the short roots, and it is the highest root `θ` itself when all roots have the
same length. -/
noncomputable def highestShortRoot : ι :=
  b.flip.highestRoot

/-- The highest short root is the highest root of the flipped pairing. -/
theorem highestShortRoot_def : b.highestShortRoot = b.flip.highestRoot :=
  (rfl)

/-- The **lacing number** `m` of a base: the ratio of the squared length of the highest root `θ`
to that of the highest short root `θ_s`, measured with Mathlib's canonical root-positive form
`RootPairing.posRootForm`. For a reduced irreducible root system `θ` is long and `θ_s` short
(Bourbaki), so the ratio is the integer `1`, `2` or `3` (types `ADE`, types `BCF`, type `G₂`),
which the integer division reads off; it is then the lacing number
`TauCeti.DynkinType.lacingNumber` of the Cartan type of `b`. Of these facts this file proves
`1 ≤ m` (`RootPairing.Base.one_le_lacingNumber`) and `m = 1` in rank one. -/
noncomputable def lacingNumber [Fintype ι] [P.IsCrystallographic] : ℤ :=
  (P.posRootForm ℤ).rootLength b.highestRoot / (P.posRootForm ℤ).rootLength b.highestShortRoot

/-- The lacing number is the quotient of the lengths of the highest root and the highest short
root. -/
theorem lacingNumber_def [Fintype ι] [P.IsCrystallographic] :
    b.lacingNumber =
      (P.posRootForm ℤ).rootLength b.highestRoot /
        (P.posRootForm ℤ).rootLength b.highestShortRoot :=
  (rfl)

end Definitions

variable [Finite ι] [Nonempty ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The highest short root is positive.** -/
theorem isPos_highestShortRoot : b.IsPos b.highestShortRoot := by
  have := P.flip_isReduced
  exact (b.isPos_flip_iff P b.highestShortRoot).mp b.flip.isPos_highestRoot

section RankOne

/-! ### Semisimple rank one

When the base has a single simple root `α`, the only positive root is `α`: so `θ = θ_s = α`, and
the lacing number is `1`. -/

variable {b} {i : ι}

omit [P.IsCrystallographic] in
/-- **In rank one the highest short root is the simple root.** -/
theorem highestShortRoot_eq_of_support_eq_singleton (h : b.support = {i}) :
    b.highestShortRoot = i := by
  have := P.flip_isReduced
  exact highestRoot_eq_of_support_eq_singleton (b := b.flip) (by rwa [flip_support])

/-- **In rank one the lacing number is `1`**: the highest root and the highest short root are both
the simple root. -/
theorem lacingNumber_eq_one_of_support_eq_singleton [Fintype ι] (h : b.support = {i}) :
    b.lacingNumber = 1 := by
  rw [lacingNumber_def, highestRoot_eq_of_support_eq_singleton h,
    highestShortRoot_eq_of_support_eq_singleton h,
    Int.ediv_self ((P.posRootForm ℤ).rootLength_pos i).ne']

end RankOne

variable [P.IsIrreducible]

/-- **The lacing number is at least `1`**: the highest root is at least as long as every root, in
particular as the highest short root. -/
theorem one_le_lacingNumber [Fintype ι] : 1 ≤ b.lacingNumber := by
  have hpos := (P.posRootForm ℤ).rootLength_pos b.highestShortRoot
  have hle := b.rootLength_le_rootLength_highestRoot (P.posRootForm ℤ) b.highestShortRoot
  rw [lacingNumber_def, Int.le_ediv_iff_mul_le hpos, one_mul]
  exact hle

/-- **The lacing number is positive.** -/
theorem lacingNumber_pos [Fintype ι] : 0 < b.lacingNumber :=
  zero_lt_one.trans_le b.one_le_lacingNumber

section Order

variable {b}

/-- **The highest short coroot takes the largest value of all coroots** at a weight where every
simple coroot is nonnegative, since `θ_s^∨` is the highest root of the flipped pairing. -/
theorem coroot'_le_coroot'_highestShortRoot [Preorder R] [IsOrderedAddMonoid R] {y : M}
    (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) (j : ι) :
    P.coroot' j y ≤ P.coroot' b.highestShortRoot y := by
  have := P.flip_isReduced
  exact root'_le_root'_highestRoot (b := b.flip) (fun i hi ↦ hy i (by rwa [flip_support] at hi)) j

/-- **The symmetrized highest-root bound**: if `ψ` sends each root `β` to `d_β β^∨` and the `dᵢ`
of the simple roots are nonnegative, then at a weight `y` where every simple coroot is
nonnegative, `d_β ⟨y, β^∨⟩ ≤ d_θ ⟨y, θ^∨⟩` for every root `β`, since `θ - β` is a natural
combination of the simple roots. -/
theorem mul_coroot'_le_mul_coroot'_highestRoot [PartialOrder R] [IsOrderedRing R] {d : ι → R}
    {ψ : M →ₗ[R] N} (hψ : ∀ i, ψ (P.root i) = d i • P.coroot i)
    (hd : ∀ i ∈ b.support, 0 ≤ d i) {y : M} (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) (j : ι) :
    d j * P.coroot' j y ≤ d b.highestRoot * P.coroot' b.highestRoot y := by
  -- `g = ⟨y, ψ ·⟩` takes the value `d_β ⟨y, β^∨⟩` at `β` and is nonnegative on the simple roots
  let g : M →ₗ[R] R := (P.toLinearMap y).comp ψ
  have hg : ∀ i, g (P.root i) = d i * P.coroot' i y := fun i ↦ by simp [g, hψ, coroot']
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone j)
  have hnn : 0 ≤ g (P.root b.highestRoot - P.root j) := by
    rw [hf, map_sum]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [map_nsmul, hg]
    exact nsmul_nonneg (mul_nonneg (hd i hi) (hy i hi)) _
  rwa [map_sub, hg, hg, sub_nonneg] at hnn

end Order

end RootPairing.Base

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [CharZero R] [Finite ι] [Nonempty ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

/-- **The opposition involution fixes the highest short root**: the automorphism `-w₀` of `P`
induces an automorphism of the flipped pairing permuting the simple coroots in the same way, so
it fixes the highest root `θ_s` of the flipped pairing. -/
@[simp]
theorem opposition_highestShortRoot :
    opposition P b b.highestShortRoot = b.highestShortRoot := by
  have := P.flip_isReduced
  rw [← oppositionAut_indexEquiv_apply, ← Equiv.indexEquiv_autFlip]
  exact b.flip.indexEquiv_highestRoot _ fun j hj ↦ by
    rw [Equiv.indexEquiv_autFlip, oppositionAut_indexEquiv_apply]
    exact opposition_mem_support P b hj

end RootPairing
