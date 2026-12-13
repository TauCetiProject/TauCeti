/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.GroupTheory.Torsion
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.GroupTheory.Divisible.Torsion

/-!
# Divisibility of the torsion of an abelian variety

Let `A` be an abelian variety over an algebraically closed field `K`. For every `n` that is
nonzero in `K`, multiplication by `n` is an isogeny, so every rational point of `A` is an `n`-th
power of a rational point. Hence the subgroup `A.primeToCharTorsion` of rational points killed by
some `n` that is nonzero in `K`, and the `ℓ`-primary component of the rational points for a prime
`ℓ` that is nonzero in `K`, are divisible groups. In characteristic zero every positive integer is
nonzero in `K`, so `A.primeToCharTorsion` is then the whole torsion subgroup.

## Main definitions

* `AbelianVariety.primeToCharTorsion`: the rational points killed by some `n` nonzero in `K`.

## Main results

* `AbelianVariety.exists_pow_eq_of_natCast_ne_zero`: over an algebraically closed field, every
  rational point is an `n`-th power of a rational point when `n` is nonzero in `K`.
* `AbelianVariety.exists_mem_primeToCharTorsion_pow_eq`: `A.primeToCharTorsion` is divisible.
* `AbelianVariety.exists_mem_primaryComponent_pow_eq`: the `ℓ`-primary component of the rational
  points is divisible for every prime `ℓ` that is nonzero in `K`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- Over an algebraically closed field, every rational point of an abelian variety is an `n`-th
power of a rational point when `n` is nonzero in the field. -/
theorem exists_pow_eq_of_natCast_ne_zero [IsAlgClosed K] {n : ℕ} (hn : (n : K) ≠ 0)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : ∃ y, y ^ n = x := by
  -- `[n]` is an isogeny, so it is surjective.
  have h := isIsogeny_mulBy_of_ne_zero A (n := n) (by rwa [Int.cast_natCast])
  have := h.isFinite
  have := h.surjective
  have hx : x.left (IsLocalRing.closedPoint K) ∈
      (Hom.toOverHom (mulBy A n)).left '' (Set.univ : Set A.toOver.left) := by
    rw [Set.image_univ, Set.range_eq_univ.mpr (Hom.toSchemeHom (mulBy A n)).surjective]
    trivial
  obtain ⟨y, hy, -⟩ := (Hom.toOverHom (mulBy A n)).exists_point_comp_eq_of_mem_image
    isClosed_univ.isLocallyClosed x hx
  exact ⟨y, by rw [← zpow_natCast, ← comp_toOverHom_mulBy, hy]⟩

/-- The subgroup of rational points of `A` killed by some natural number `n` that is nonzero in
`K`, that is, the torsion points of order prime to the characteristic of `K`. In characteristic
zero every positive integer is nonzero in `K`, so this is the whole torsion subgroup. -/
def primeToCharTorsion : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) where
  carrier := {x | ∃ n : ℕ, (n : K) ≠ 0 ∧ x ^ n = 1}
  one_mem' := ⟨1, by rw [Nat.cast_one]; exact one_ne_zero, one_pow 1⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, by rw [Nat.cast_mul]; exact mul_ne_zero hm hn, ?_⟩
    simp [mul_pow, pow_mul x, hx, pow_mul' y, hy]
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by simp [inv_pow, hx]⟩

variable {A}

/-- A rational point lies in `A.primeToCharTorsion` exactly when some natural number that is
nonzero in `K` kills it. -/
@[simp]
theorem mem_primeToCharTorsion_iff {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} :
    x ∈ A.primeToCharTorsion ↔ ∃ n : ℕ, (n : K) ≠ 0 ∧ x ^ n = 1 :=
  Iff.rfl

variable [IsAlgClosed K]

/-- Over an algebraically closed field, `A.primeToCharTorsion` is a divisible group. -/
theorem exists_mem_primeToCharTorsion_pow_eq {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hx : x ∈ A.primeToCharTorsion) {m : ℕ} (hm : 0 < m) :
    ∃ y ∈ A.primeToCharTorsion, y ^ m = x := by
  refine exists_mem_pow_eq_of_forall_prime (fun r hr x hx ↦ ?_) hm x hx
  obtain ⟨k, hk, hxk⟩ := hx
  by_cases hrK : (r : K) = 0
  · -- `r` is the characteristic, so it is coprime to `k`.
    have hrk : r.Coprime k := (Nat.Prime.coprime_iff_not_dvd hr).2 fun hdvd ↦ by
      obtain ⟨c, rfl⟩ := hdvd
      exact hk (by rw [Nat.cast_mul, hrK, zero_mul])
    obtain ⟨m, hm⟩ := exists_pow_pow_eq_of_coprime hxk hrk
    exact ⟨x ^ m, A.primeToCharTorsion.pow_mem ⟨k, hk, hxk⟩ m, hm⟩
  · obtain ⟨y, rfl⟩ := exists_pow_eq_of_natCast_ne_zero A hrK x
    exact ⟨y, ⟨r * k, by rw [Nat.cast_mul]; exact mul_ne_zero hrK hk, by rw [pow_mul, hxk]⟩, rfl⟩

/-- Over an algebraically closed field, the `ℓ`-primary component of the rational points is a
divisible group for every prime `ℓ` that is nonzero in the field. -/
theorem exists_mem_primaryComponent_pow_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓK : (ℓ : K) ≠ 0)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} (hx : x ∈ CommGroup.primaryComponent _ ℓ)
    {m : ℕ} (hm : 0 < m) : ∃ y ∈ CommGroup.primaryComponent _ ℓ, y ^ m = x := by
  refine TauCeti.CommGroup.exists_mem_primaryComponent_pow_eq_of_surjective_prime_pow ℓ
    (fun q hq hqℓ y ↦ ?_) hm x hx
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hℓ.out).1 hqℓ
  exact exists_pow_eq_of_natCast_ne_zero A hℓK y

end TauCeti.AlgebraicGeometry.AbelianVariety
