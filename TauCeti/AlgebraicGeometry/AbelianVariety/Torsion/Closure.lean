/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# The closure of the torsion of an abelian variety is an abelian subvariety

Let `A` be an abelian variety over an algebraically closed field `K`. For every `n` that is
nonzero in `K`, multiplication by `n` is an isogeny, so it is surjective on rational points. Hence
the subgroup `A.primeToCharTorsion` of rational points killed by some `n` that is nonzero in `K`,
and the `ℓ`-primary component of the rational points for a prime `ℓ` that is nonzero in `K`, are
divisible groups. By
`AbelianVariety.range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq` their Zariski
closures are connected: each is the image of the abelian subvariety
`A.pointSubgroupClosureIdentityComponent H`. In particular each of these subgroups is dense in
`A` exactly when that abelian subvariety has the dimension of `A`.

This is the first half of the proof that the torsion points of order prime to the characteristic
are dense, Milne, *Abelian Varieties* (2022), §12, lemma on torsion density: the dimension of
the abelian subvariety is then compared with that of `A` by counting its `ℓ ^ r`-torsion points.

## Main results

* `AbelianVariety.exists_pow_eq_of_natCast_ne_zero`: over an algebraically closed field, every
  rational point is an `n`-th power of a rational point when `n` is nonzero in `K`.
* `AbelianVariety.primeToCharTorsion`: the rational points killed by some `n` nonzero in `K`.
* `AbelianVariety.dense_primeToCharTorsion_iff` and `AbelianVariety.dense_primaryComponent_iff`:
  these torsion subgroups are dense if and only if the identity component of their closure has
  the dimension of `A`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- If every element of a set `S` in a monoid has an `r`-th root in `S` for every prime `r`, then
every element of `S` has an `m`-th root in `S` for every `m > 0`. -/
private theorem exists_mem_pow_eq_of_forall_prime {G : Type*} [Monoid G] {S : Set G}
    (hS : ∀ r : ℕ, r.Prime → ∀ x ∈ S, ∃ y ∈ S, y ^ r = x) {m : ℕ} (hm : 0 < m) :
    ∀ x ∈ S, ∃ y ∈ S, y ^ m = x := by
  induction m using Nat.recOnMul with
  | zero => exact absurd hm (lt_irrefl 0)
  | one => exact fun x hx ↦ ⟨x, hx, pow_one x⟩
  | prime r hr => exact hS r hr
  | mul a b ha hb =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hb (Nat.pos_of_mul_pos_left hm) x hx
    obtain ⟨z, hz, rfl⟩ := ha (Nat.pos_of_mul_pos_right hm) y hy
    exact ⟨z, hz, pow_mul z a b⟩

/-- A torsion element `x` of a monoid with `x ^ k = 1` is an `r`-th power of a power of `x` when
`r` is coprime to `k`. -/
private theorem exists_pow_pow_eq_of_coprime {G : Type*} [Monoid G] {x : G} {k r : ℕ}
    (hx : x ^ k = 1) (hrk : r.Coprime k) : ∃ m : ℕ, (x ^ m) ^ r = x := by
  obtain ⟨m, hm⟩ :=
    exists_pow_eq_self_of_coprime (hrk.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx))
  exact ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm]⟩

/-- Over an algebraically closed field, every rational point of an abelian variety is an `n`-th
power of a rational point when `n` is nonzero in the field, since `[n]` is then an isogeny and
so surjective. -/
theorem exists_pow_eq_of_natCast_ne_zero [IsAlgClosed K] {n : ℕ} (hn : (n : K) ≠ 0)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : ∃ y, y ^ n = x := by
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
`K`, that is, the torsion points of order prime to the characteristic of `K`. -/
def primeToCharTorsion : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) where
  carrier := {x | ∃ n : ℕ, (n : K) ≠ 0 ∧ x ^ n = 1}
  one_mem' := ⟨1, by rw [Nat.cast_one]; exact one_ne_zero, one_pow 1⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, by rw [Nat.cast_mul]; exact mul_ne_zero hm hn, ?_⟩
    rw [mul_pow, pow_mul, hx, one_pow, pow_mul', hy, one_pow, one_mul]
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [inv_pow, hx, inv_one]⟩

variable {A}

/-- A rational point lies in `A.primeToCharTorsion` exactly when some natural number that is
nonzero in `K` kills it. -/
@[simp]
theorem mem_primeToCharTorsion_iff {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} :
    x ∈ A.primeToCharTorsion ↔ ∃ n : ℕ, (n : K) ≠ 0 ∧ x ^ n = 1 :=
  Iff.rfl

variable [IsAlgClosed K]

/-- Over an algebraically closed field, the torsion points of order prime to the characteristic
form a divisible group. -/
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
  refine exists_mem_pow_eq_of_forall_prime (fun r hr x hx ↦ ?_) hm x hx
  obtain ⟨k, hxk⟩ := CommGroup.mem_primaryComponent.1 hx
  obtain rfl | hrℓ := eq_or_ne r ℓ
  · obtain ⟨y, rfl⟩ := exists_pow_eq_of_natCast_ne_zero A hℓK x
    exact ⟨y, CommGroup.mem_primaryComponent.2 ⟨k + 1, by rw [pow_succ', pow_mul, hxk]⟩, rfl⟩
  · have hrk : r.Coprime (ℓ ^ k) :=
      ((Nat.coprime_primes hr hℓ.out).2 hrℓ).pow_right k
    obtain ⟨m, hm⟩ := exists_pow_pow_eq_of_coprime hxk hrk
    exact ⟨x ^ m, Subgroup.pow_mem _ hx m, hm⟩

variable (A)

/-- **The closure of the prime-to-characteristic torsion is connected.** Over an algebraically
closed field, the Zariski closure of the torsion points of order prime to the characteristic is the
image of the abelian subvariety `A.pointSubgroupClosureIdentityComponent A.primeToCharTorsion`. -/
theorem range_pointSubgroupClosureIdentityComponentι_primeToCharTorsion :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι A.primeToCharTorsion)) =
      closure (Over.pointValue '' (A.primeToCharTorsion :
        Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) :=
  range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq
    fun _ hx _ hn ↦ exists_mem_primeToCharTorsion_pow_eq hx hn

/-- Over an algebraically closed field, the torsion points of order prime to the characteristic
are dense exactly when the identity component of their closure has the dimension of `A`. -/
theorem dense_primeToCharTorsion_iff :
    Dense (Over.pointValue '' (A.primeToCharTorsion :
        Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent A.primeToCharTorsion).dim = A.dim :=
  dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    fun _ hx _ hn ↦ exists_mem_primeToCharTorsion_pow_eq hx hn

/-- **The closure of the `ℓ`-power torsion is connected.** Over an algebraically closed field in
which the prime `ℓ` is nonzero, the Zariski closure of the `ℓ`-power torsion points is the image of
the abelian subvariety cut out by the identity component of that closure. -/
theorem range_pointSubgroupClosureIdentityComponentι_primaryComponent {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓK : (ℓ : K) ≠ 0) :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι
        (CommGroup.primaryComponent _ ℓ))) =
      closure (Over.pointValue ''
        (CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ :
          Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) :=
  range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq
    fun _ hx _ hn ↦ exists_mem_primaryComponent_pow_eq hℓK hx hn

/-- Over an algebraically closed field in which the prime `ℓ` is nonzero, the `ℓ`-power torsion
points are dense exactly when the identity component of their closure has the dimension of
`A`. -/
theorem dense_primaryComponent_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓK : (ℓ : K) ≠ 0) :
    Dense (Over.pointValue ''
        (CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ :
          Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent (CommGroup.primaryComponent _ ℓ)).dim = A.dim :=
  dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    fun _ hx _ hn ↦ exists_mem_primaryComponent_pow_eq hℓK hx hn

end TauCeti.AlgebraicGeometry.AbelianVariety
