/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Divisibility
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.GroupTheory.Divisible.Torsion
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Divisibility of the prime-to-characteristic torsion of an abelian variety

Let `A` be an abelian variety over a separably closed field `K`. For every `n` that is
nonzero in `K`, multiplication by `n` is a surjective étale isogeny, so every rational point of
`A` is an `n`-th power of a rational point. Hence the subgroup `A.primeToCharTorsion` of rational
points killed by some `n` that is nonzero in `K`, and the `ℓ`-primary component of the rational
points for an `ℓ` that is nonzero in `K`, are divisible groups. In characteristic zero every
positive integer is nonzero in `K`, so `A.primeToCharTorsion` is then the whole torsion subgroup.

## Main definitions

* `AbelianVariety.primeToCharTorsion`: the rational points killed by some `n` nonzero in `K`.

## Main results

* `AbelianVariety.exists_pow_eq_of_natCast_ne_zero`: over a separably closed field, every
  rational point is an `n`-th power of a rational point when `n` is nonzero in `K`.
* `AbelianVariety.exists_pow_eq_of_ne_zero`: over an algebraically closed field this holds for
  every `n ≠ 0`.
* `AbelianVariety.Points.zsmul_surjective`: the points over an algebraically closed extension of
  `K` form a divisible group.
* `AbelianVariety.primeToCharTorsion_le_torsion`, `AbelianVariety.primeToCharTorsion_eq_torsion`
  and `AbelianVariety.primaryComponent_le_primeToCharTorsion`: `A.primeToCharTorsion` consists of
  torsion points, is all of the torsion in characteristic zero, and contains the `ℓ`-primary
  component for every `ℓ` that is nonzero in `K`.
* `AbelianVariety.isRootable_primeToCharTorsion`: `A.primeToCharTorsion` is rootable.
* `AbelianVariety.isRootable_primaryComponent`: the `ℓ`-primary component of the rational
  points is rootable for every `ℓ` that is nonzero in `K`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- Over a separably closed field, every rational point of an abelian variety is an `n`-th
power of a rational point when `n` is nonzero in the field. -/
theorem exists_pow_eq_of_natCast_ne_zero [IsSepClosed K] {n : ℕ} (hn : (n : K) ≠ 0)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : ∃ y, y ^ n = x := by
  -- `[n]` is a surjective étale isogeny, so geometric points are `n`-divisible.
  have hn' : ((n : ℤ) : K) ≠ 0 := by rwa [Int.cast_natCast]
  have := etale_mulBy_of_intCast_ne_zero A hn'
  -- The unit of `Over (Spec K)` is `Spec K` over itself, whose structure morphism is
  -- `Spec.map (CommRingCat.ofHom (algebraMap K K))` by definition. The type of `e` is written in
  -- this form, that of the points of `A`, because unification is slow with `Spec.algebraMap K K`.
  let e : 𝟙_ (Over (Spec (.of K))) ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K))) :=
    eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit K).symm
  obtain ⟨z, hz⟩ := exists_zpow_eq_of_isSepClosed A n (e.inv ≫ x)
  exact ⟨e.hom ≫ z, by rw [← MonObj.comp_pow, ← zpow_natCast, hz, Iso.hom_inv_id_assoc]⟩

/-- Over an algebraically closed field, every rational point of an abelian variety is an `n`-th
power of a rational point for every `n ≠ 0`, also when `n` is zero in the field. -/
theorem exists_pow_eq_of_ne_zero [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : ∃ y, y ^ n = x := by
  have : Surjective (Hom.toOverHom (mulBy A n)).left :=
    (isIsogeny_mulBy A (Int.natCast_ne_zero.mpr hn)).surjective
  have : LocallyOfFiniteType (Hom.toOverHom (mulBy A n)).left :=
    (isProper_toSchemeHom (mulBy A n)).toLocallyOfFiniteType
  obtain ⟨y, hy⟩ := (Hom.toOverHom (mulBy A n)).exists_point_comp_eq_of_surjective x
  exact ⟨y, by rw [← zpow_natCast, ← comp_toOverHom_mulBy, hy]⟩

/-- The points of an abelian variety over an algebraically closed extension `Ω` of the ground field
form a divisible group: multiplication by every integer `n ≠ 0` is surjective on `A(Ω)`, also when
`n` is zero in the ground field. -/
theorem Points.zsmul_surjective {A : AbelianVariety K} (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] {n : ℤ} (hn : n ≠ 0) : Function.Surjective fun P : A.Points Ω ↦ n • P := by
  intro P
  -- lift `P` along the surjective morphism `[n]`, which is of finite type
  have := (isIsogeny_mulBy A hn).surjective
  have := (isProper_toSchemeHom (mulBy A n)).toLocallyOfFiniteType
  obtain ⟨Q, hQ⟩ := ((Hom.toOverHom (mulBy A n)).exists_comp_eq_iff P.toMul).mpr <|
    ((Hom.toSchemeHom (mulBy A n)).exists_comp_eq_iff_mem_range P.toMul.left).mpr
      ((Hom.toSchemeHom (mulBy A n)).surjective _)
  exact ⟨.ofMul Q, (Points.mapHom_mulBy n _).symm.trans
    (Additive.toMul.injective (by rwa [Points.toMul_mapHom]))⟩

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

/-- Every point of `A.primeToCharTorsion` is a torsion point. -/
theorem primeToCharTorsion_le_torsion :
    A.primeToCharTorsion ≤ CommGroup.torsion (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_primeToCharTorsion_iff.1 hx
  exact (CommGroup.mem_torsion x).2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨n, Nat.pos_of_ne_zero fun h ↦ hn (by rw [h, Nat.cast_zero]), hxn⟩)

/-- In characteristic zero, `A.primeToCharTorsion` is the whole torsion subgroup. -/
theorem primeToCharTorsion_eq_torsion [CharZero K] :
    A.primeToCharTorsion = CommGroup.torsion (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) := by
  refine le_antisymm primeToCharTorsion_le_torsion fun x hx ↦ ?_
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion x).1 hx)
  exact mem_primeToCharTorsion_iff.2 ⟨n, Nat.cast_ne_zero.2 hn.ne', hxn⟩

/-- For every `ℓ` that is nonzero in `K`, the `ℓ`-primary component of the rational points lies in
`A.primeToCharTorsion`. -/
theorem primaryComponent_le_primeToCharTorsion {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) :
    CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ ≤ A.primeToCharTorsion := by
  intro x hx
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 hx
  exact mem_primeToCharTorsion_iff.2 ⟨ℓ ^ k, by rw [Nat.cast_pow]; exact pow_ne_zero k hℓK, hk⟩

variable [IsSepClosed K] (A)

/-- Over a separably closed field, `A.primeToCharTorsion` is rootable: each of its points is an
`m`-th power of one of its points for every `m ≠ 0`. -/
theorem isRootable_primeToCharTorsion : A.primeToCharTorsion.IsRootable := by
  refine Subgroup.isRootable_def.2 fun m hm ↦
    exists_mem_pow_eq_of_forall_prime (fun r hr x hx ↦ ?_) (Nat.pos_of_ne_zero hm)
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

/-- Over a separably closed field, the `ℓ`-primary component of the rational points is rootable
for every `ℓ` that is nonzero in the field. -/
theorem isRootable_primaryComponent {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) :
    (CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ).IsRootable := by
  refine TauCeti.CommGroup.isRootable_primaryComponent_of_surjective_prime_pow ℓ
    fun q _ hqℓ y ↦ ?_
  obtain ⟨c, rfl⟩ := hqℓ
  exact exists_pow_eq_of_natCast_ne_zero A (fun h ↦ hℓK (by rw [Nat.cast_mul, h, zero_mul])) y

end TauCeti.AlgebraicGeometry.AbelianVariety
