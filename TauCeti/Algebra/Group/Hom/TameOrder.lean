/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.GroupTheory.Index.PrimeQuotient
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.Ring.Pow
import TauCeti.GroupTheory.Index.Comap

/-!
# Tame homomorphisms on groups with an integer grading

Let `G` be a group with a homomorphism `ord : G →* Multiplicative ℤ` and let `φ : G →* M` be
*tame of exponent `d`* on `ord.ker` (`∀ u ∈ ord.ker, φ u ^ d = 1`). This file establishes power
identities, norm propagation and antitonicity, finite-index pullbacks of cyclic images, and the
unramifiedness / prime-quotient index-descent dichotomy.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.antitone_norm`,
`New.IsIwahoriEigen.finiteIndex_comap_zpowers`, `New.IsIwahoriEigen.order_eq_one_and_unramified`,
and `New.index_comap_lt_of_char_ne_one` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- Power relation `φ x ^ d = φ ϖ ^ (k * d)` for a tame homomorphism `φ` when `ord x = ord ϖ ^ k`
and `φ x` commutes with `φ ϖ`. -/
theorem pow_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {ϖ x : G} {k : ℤ} (hord : ord x = ord ϖ ^ k)
    (hcomm : Commute (φ x) (φ ϖ)) : φ x ^ d = φ ϖ ^ (k * (d : ℤ)) := by
  have hu : x * (ϖ ^ k)⁻¹ ∈ ord.ker := by simp [mem_ker, hord]
  have hpow : (φ x * (φ ϖ ^ k)⁻¹) ^ d = 1 := by
    simpa [map_mul, map_inv, map_zpow] using h_tame _ hu
  rwa [(hcomm.zpow_right k).inv_right.mul_pow, inv_pow, mul_inv_eq_one,
    ← zpow_natCast (φ ϖ ^ k), ← zpow_mul] at hpow

/-- Symmetric power relation `φ y ^ (toAdd (ord x) * d) = φ x ^ (toAdd (ord y) * d)` for a tame
homomorphism `φ` of exponent `d` on `ord.ker` when `φ y` commutes with `φ x`. -/
theorem zpow_mul_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ} (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1)
    {x y : G} (hcomm : Commute (φ y) (φ x)) :
    φ y ^ (Multiplicative.toAdd (ord x) * (d : ℤ)) =
      φ x ^ (Multiplicative.toAdd (ord y) * (d : ℤ)) := by
  set k : ℤ := Multiplicative.toAdd (ord x)
  set m : ℤ := Multiplicative.toAdd (ord y)
  have hu : y ^ k * (x ^ m)⁻¹ ∈ ord.ker := by
    rw [mem_ker, map_mul, map_inv, map_zpow, map_zpow, mul_inv_eq_one]
    exact Multiplicative.toAdd.injective (by simp [k, m, mul_comm])
  have hpow : (φ y ^ k * (φ x ^ m)⁻¹) ^ d = 1 := by
    simpa [map_mul, map_inv, map_zpow] using h_tame _ hu
  rwa [((hcomm.zpow_left k).zpow_right m).inv_right.mul_pow, inv_pow, mul_inv_eq_one,
    ← zpow_natCast (φ y ^ k), ← zpow_natCast (φ x ^ m), ← zpow_mul, ← zpow_mul] at hpow

/-- If `ξ : G →* Rˣ` kills `d`-th powers (`d ≠ 0`) on `ord.ker`, `ord x = ord ϖ ^ k` (`k : ℕ`),
and `ξ x` commutes with `ξ ϖ`, then `‖(ξ x : R)‖ = ‖(ξ ϖ : R)‖ ^ k`. -/
theorem norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one {G R : Type*} [Group G] [NormedRing R]
    [NormMulClass R] [NormOneClass R] (ord : G →* Multiplicative ℤ) (ξ : G →* Rˣ) {d : ℕ}
    (hd : d ≠ 0) (h_tame : ∀ u ∈ ord.ker, ξ u ^ d = 1) {ϖ x : G} {k : ℕ}
    (hord : ord x = ord ϖ ^ k) (hcomm : Commute (ξ x) (ξ ϖ)) :
    ‖(ξ x : R)‖ = ‖(ξ ϖ : R)‖ ^ k := by
  have hpow : ξ x ^ d = ξ ϖ ^ (k * d) := by
    simpa [← zpow_natCast] using pow_eq_zpow_of_apply_ker_pow_eq_one ord ξ h_tame
      (k := (k : ℤ)) (by simpa using hord) hcomm
  have hnorm := congrArg (fun u : Rˣ ↦ ‖(u : R)‖) hpow
  simp only [Units.val_pow_eq_pow_val, norm_pow, pow_mul] at hnorm
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hd).mp hnorm

/-- Antitonicity of norms of tame characters propagates from `ϖ` to `x` with `ord x = ord ϖ ^ k`. -/
theorem antitone_norm_of_apply_ker_pow_eq_one {G ι R : Type*} [Group G] [Preorder ι] [NormedRing R]
    [NormMulClass R] [NormOneClass R] (ord : G →* Multiplicative ℤ) (ξ : ι → G →* Rˣ) {d : ℕ}
    (hd : d ≠ 0) (h_tame : ∀ i u, u ∈ ord.ker → ξ i u ^ d = 1) {ϖ x : G} {k : ℕ}
    (hord : ord x = ord ϖ ^ k) (hcomm : ∀ i, Commute (ξ i x) (ξ i ϖ))
    (hanti : Antitone fun i ↦ ‖(ξ i ϖ : R)‖) : Antitone fun i ↦ ‖(ξ i x : R)‖ := by
  intro i j hij
  dsimp only
  rw [norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one ord (ξ i) hd (h_tame i) hord (hcomm i),
    norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one ord (ξ j) hd (h_tame j) hord (hcomm j)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hanti hij) k

/-- For commutative `G`, tame `φ` of exponent `d` on `ord.ker`, and `ord x = ofAdd (k : ℤ)`,
`(k * d)`-th powers lie in `(Subgroup.zpowers (φ x)).comap φ`. -/
theorem range_powMonoidHom_le_comap_zpowers {G M : Type*} [CommGroup G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d k : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {x : G} (hx : ord x = Multiplicative.ofAdd (k : ℤ)) :
    (powMonoidHom (α := G) (k * d)).range ≤ (Subgroup.zpowers (φ x)).comap φ := by
  rintro _ ⟨y, rfl⟩
  refine ⟨Multiplicative.toAdd (ord y) * (d : ℤ), ?_⟩
  have h := zpow_mul_eq_zpow_of_apply_ker_pow_eq_one ord φ h_tame
    (Commute.map (Commute.all y x) φ)
  simpa [hx, powMonoidHom_apply, map_pow, ← zpow_natCast] using h.symm

/-- Finite-index criterion for `(Subgroup.zpowers (φ x)).comap φ` from `(k * d)`-th powers. -/
theorem finiteIndex_comap_zpowers_of_apply_ker_pow_eq_one {G M : Type*} [CommGroup G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d k : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {x : G} (hx : ord x = Multiplicative.ofAdd (k : ℤ))
    [(powMonoidHom (α := G) (k * d)).range.FiniteIndex] :
    ((Subgroup.zpowers (φ x)).comap φ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (range_powMonoidHom_le_comap_zpowers ord φ h_tame hx)

/-- If `ord : G →* Multiplicative ℤ` is surjective and `(ord.prod φ).range` lies in
`Subgroup.zpowers ((ord.prod φ) x)`, then `ord x` has absolute value `1` and `ord.ker ≤ φ.ker`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (hord : Function.Surjective ord) (φ : G →* M) {x : G}
    (hgen : (ord.prod φ).range ≤ Subgroup.zpowers ((ord.prod φ) x)) :
    (Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker := by
  have hpow (y : G) :
      ∃ a : ℤ, a * Multiplicative.toAdd (ord x) = Multiplicative.toAdd (ord y) ∧
        φ x ^ a = φ y := by
    obtain ⟨a, ha⟩ := hgen ⟨y, rfl⟩
    exact ⟨a, by simpa [smul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Prod.fst) ha,
      congrArg Prod.snd ha⟩
  have h_abs : (Multiplicative.toAdd (ord x)).natAbs = 1 := by
    obtain ⟨ϖ, hϖ⟩ := hord (Multiplicative.ofAdd 1)
    obtain ⟨a, ha, -⟩ := hpow ϖ
    rw [hϖ, toAdd_ofAdd] at ha
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ha with h | h <;> simp [h]
  refine ⟨h_abs, fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hφ⟩ := hpow y
  have hx_ne : Multiplicative.toAdd (ord x) ≠ 0 := fun h0 ↦ by simp [h0] at h_abs
  have ha0 : a = 0 := by
    rw [mem_ker.mp hy, toAdd_one] at ha
    exact (mul_eq_zero.mp ha).resolve_right hx_ne
  rw [mem_ker, ← hφ, ha0, zpow_zero]

/-- Post-composition variant of `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers`
for an injective homomorphism `ι : Multiplicative ℤ →* A`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_ker_of_comp_prod_range_le_zpowers {G A M : Type*} [Group G]
    [Group A] [Group M] (ord : G →* Multiplicative ℤ) (hord : Function.Surjective ord)
    {ι : Multiplicative ℤ →* A} (hι : Function.Injective ι) (φ : G →* M) {x : G}
    (hgen : ((ι.comp ord).prod φ).range ≤ Subgroup.zpowers (((ι.comp ord).prod φ) x)) :
    (Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker := by
  refine natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers ord hord φ ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := hgen ⟨y, rfl⟩
  exact ⟨a, Prod.ext (hι (by simpa [map_zpow] using congrArg Prod.fst ha))
    (by simpa using congrArg Prod.snd ha)⟩

/-- Dichotomy for a finite-index pullback `D = (Subgroup.zpowers ((ord.prod φ) x)).comap
(ord.prod φ)` on a commutative group `G` with surjective `ord`: either `ord x` has absolute value
`1` and `ord.ker ≤ φ.ker`, or some prime `p ∣ D.index` admits a surjective character
`G →* Multiplicative (ZMod p)` trivial on `D`. -/
theorem unramified_or_exists_prime_quotient_of_finiteIndex_comap_zpowers {G M : Type*}
    [CommGroup G] [Group M] (ord : G →* Multiplicative ℤ) (hord : Function.Surjective ord)
    (φ : G →* M) (x : G) [((Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)).FiniteIndex] :
    ((Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker) ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ ((Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)).index ∧
        ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧
          (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ) ≤ χ.ker := by
  set D := (Subgroup.zpowers ((ord.prod φ) x)).comap (ord.prod φ)
  by_cases hD : D = ⊤
  · refine Or.inl (natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers ord hord φ ?_)
    rintro _ ⟨y, rfl⟩
    exact hD.ge (Subgroup.mem_top y)
  · have h_ne_one : D.index ≠ 1 := fun h1 ↦ hD (Subgroup.index_eq_one.mp h1)
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd h_ne_one
    exact Or.inr ⟨p, hp, hp_dvd, D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd⟩

/-- If `χ : G →* M` is trivial on a finite-index subgroup `D ≤ G` and on the range of
`N : G' →* G`, but nontrivial at some `x₀ : G`, then `D.comap N` has smaller index than `D`. -/
theorem index_comap_lt_of_apply_ne_one {G G' M : Type*} [Group G] [Group G'] [Monoid M]
    {D : Subgroup G} [D.FiniteIndex] {N : G' →* G} {χ : G →* M} {x₀ : G} (hχ₀ : χ x₀ ≠ 1)
    (hχD : D ≤ χ.ker) (hχN : N.range ≤ χ.ker) :
    (D.comap N).index < D.index :=
  D.index_comap_lt_of_range_le N hχD (fun htop ↦ hχ₀ (htop.ge (Subgroup.mem_top x₀))) hχN

end MonoidHom
