/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Geometry.Toric.Algebraic.FanRing.Cone

import Mathlib.Order.Preorder.Finite

/-!
# Strictly convex piecewise linear functions on a fan

An integral piecewise linear function on a fan is recorded by its values `φ : N → ℤ` on the lattice
points. It is *strictly convex* (`TauCeti.Toric.IsStrictlyConvexOnFan`) if it agrees on each cone
with an additive map `l : N →+ ℤ`, and for each maximal cone `σ` it exceeds every additive map that
agrees with it on `σ` at the lattice points of the support outside `σ`. This is the form in which
Gross and Siebert require the local representative of a polarization to be strictly convex at a
vertex, with the sign convention that convex functions are maxima of their linear pieces.

On a finite family of cones with convex support, strict convexity takes an *additive form*
(`TauCeti.Toric.IsStrictlyConvexAdditive`): the support is closed under addition, and on it
`φ (p + q) ≤ φ p + φ q`, with equality exactly when `p` and `q` lie in a common cone. The additive
form is stated for families of submonoids of `N`, the setting of the monoid ring of a fan. It is
what makes the monomials `z^(m, φ m)` of the local model of a toric degeneration multiply like the
monomials `z^m` of the fan ring.

## Main declarations

* `TauCeti.Toric.IsStrictlyConvexAdditive`: the additive form of strict convexity, for a family of
  submonoids.
* `TauCeti.Toric.IsStrictlyConvexOnFan`: strict convexity of an integral piecewise linear function
  on a family of cones, read on lattice points.
* `TauCeti.Toric.IsStrictlyConvexOnFan.isStrictlyConvexAdditive`: on a finite family of cones with
  convex support, strict convexity implies the additive form on the monoids of lattice points.

## References

* M. Gross, B. Siebert, *Mirror symmetry via logarithmic degeneration data I*, J. Differential
  Geom. **72** (2006), Definition 1.47.
* M. Gross, B. Siebert, *From real affine geometry to complex geometry*, Ann. of Math. **174**
  (2011), the paragraph before Construction 1.17.
* K. Chan, N. C. Leung, Z. N. Ma, *Smoothing, scattering and a conjecture of Fukaya*, Forum Math.
  Pi **13** (2025), arXiv:2205.09926v4, Definition 2.6.
-/

public section

namespace TauCeti.Toric

/-! ### The additive form -/

section Additive

variable {N : Type*} [AddCommMonoid N] {C : Set (AddSubmonoid N)} {φ : N → ℤ}
  {σ : AddSubmonoid N} {p q : N}

/-- The *additive form of strict convexity* of a function `φ : N → ℤ` on a family `C` of
submonoids, such as the lattice points of the cones of a fan with convex support: the support
`⋃ σ ∈ C, σ` is closed under addition, and for `p` and `q` in the support,
`φ (p + q) ≤ φ p + φ q`, with equality exactly when `p` and `q` lie in a common member of `C`. -/
structure IsStrictlyConvexAdditive (C : Set (AddSubmonoid N)) (φ : N → ℤ) : Prop where
  /-- The support of the family is closed under addition. -/
  add_mem_support ⦃p q : N⦄ (hp : ∃ σ ∈ C, p ∈ σ) (hq : ∃ σ ∈ C, q ∈ σ) : ∃ σ ∈ C, p + q ∈ σ
  /-- The function is subadditive on the support. -/
  apply_add_le ⦃p q : N⦄ (hp : ∃ σ ∈ C, p ∈ σ) (hq : ∃ σ ∈ C, q ∈ σ) : φ (p + q) ≤ φ p + φ q
  /-- On the support, the function is additive exactly on pairs lying in a common member. -/
  apply_add_eq_iff ⦃p q : N⦄ (hp : ∃ σ ∈ C, p ∈ σ) (hq : ∃ σ ∈ C, q ∈ σ) :
    φ (p + q) = φ p + φ q ↔ ∃ σ ∈ C, p ∈ σ ∧ q ∈ σ

namespace IsStrictlyConvexAdditive

/-- A function which is strictly convex in additive form is additive on each member. -/
theorem apply_add (hφ : IsStrictlyConvexAdditive C φ) (hσ : σ ∈ C) (hp : p ∈ σ) (hq : q ∈ σ) :
    φ (p + q) = φ p + φ q :=
  (hφ.apply_add_eq_iff ⟨σ, hσ, hp⟩ ⟨σ, hσ, hq⟩).2 ⟨σ, hσ, hp, hq⟩

/-- A function which is strictly convex in additive form on a nonempty family vanishes at `0`. -/
theorem apply_zero (hφ : IsStrictlyConvexAdditive C φ) (hC : C.Nonempty) : φ 0 = 0 := by
  obtain ⟨σ, hσ⟩ := hC
  have h := hφ.apply_add hσ (zero_mem σ) (zero_mem σ)
  rw [add_zero] at h
  omega

/-- A function which is strictly convex in additive form is strictly subadditive on pairs of points
of the support lying in no common member. -/
theorem apply_add_lt (hφ : IsStrictlyConvexAdditive C φ) (hp : ∃ σ ∈ C, p ∈ σ)
    (hq : ∃ σ ∈ C, q ∈ σ) (h : ∀ σ ∈ C, p ∈ σ → q ∉ σ) : φ (p + q) < φ p + φ q := by
  refine (hφ.apply_add_le hp hq).lt_of_ne fun heq ↦ ?_
  obtain ⟨σ, hσ, hpσ, hqσ⟩ := (hφ.apply_add_eq_iff hp hq).1 heq
  exact h σ hσ hpσ hqσ

end IsStrictlyConvexAdditive

end Additive

/-! ### Strictly convex functions on a family of cones -/

section Cones

variable {𝕜 N V : Type*} [AddCommMonoid N] [AddCommMonoid V] {i : N →+ V} {φ : N → ℤ}

section OrderedSemiring

variable [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Module 𝕜 V] {C : Set (PointedCone 𝕜 V)}

/-- An integer-valued function `φ` on the lattice `N` is a *strictly convex integral piecewise
linear function* on the family `C` of cones in the `𝕜`-module `V` of the lattice `i : N →+ V`
if it agrees on each cone with an additive map `N →+ ℤ`, and for every maximal cone `σ`
and every additive map `l` agreeing with `φ` on `σ`, `l m < φ m` at the lattice points `m` of the
support outside `σ`. This is strict convexity read on lattice points, in the sign convention in
which convex functions are maxima of their linear pieces. -/
structure IsStrictlyConvexOnFan (i : N →+ V) (C : Set (PointedCone 𝕜 V)) (φ : N → ℤ) : Prop where
  /-- The function agrees on each cone with an additive map. -/
  exists_addMonoidHom ⦃σ : PointedCone 𝕜 V⦄ (hσ : σ ∈ C) :
    ∃ l : N →+ ℤ, ∀ m : N, i m ∈ σ → φ m = l m
  /-- Off a maximal cone `σ`, the function exceeds every additive map agreeing with it on `σ`. -/
  lt_apply ⦃σ : PointedCone 𝕜 V⦄ (hσ : Maximal (· ∈ C) σ) (l : N →+ ℤ)
    (hl : ∀ m : N, i m ∈ σ → φ m = l m) ⦃m : N⦄ (hm : ∃ τ ∈ C, i m ∈ τ) (hmσ : i m ∉ σ) :
    l m < φ m

namespace IsStrictlyConvexOnFan

/-- A strictly convex function on a family of cones dominates every additive map which agrees with
it on a maximal cone, at the lattice points of the support. -/
theorem le_apply (hφ : IsStrictlyConvexOnFan i C φ) {σ : PointedCone 𝕜 V}
    (hσ : Maximal (· ∈ C) σ) {l : N →+ ℤ} (hl : ∀ m : N, i m ∈ σ → φ m = l m) {m : N}
    (hm : ∃ τ ∈ C, i m ∈ τ) : l m ≤ φ m := by
  by_cases hmσ : i m ∈ σ
  · exact (hl m hmσ).ge
  · exact (hφ.lt_apply hσ l hl hm hmσ).le

/-- An additive map which agrees with a strictly convex function on a maximal cone `σ` agrees with
it at a lattice point of the support exactly when the point lies in `σ`. -/
theorem apply_eq_iff (hφ : IsStrictlyConvexOnFan i C φ) {σ : PointedCone 𝕜 V}
    (hσ : Maximal (· ∈ C) σ) {l : N →+ ℤ} (hl : ∀ m : N, i m ∈ σ → φ m = l m) {m : N}
    (hm : ∃ τ ∈ C, i m ∈ τ) : φ m = l m ↔ i m ∈ σ :=
  ⟨fun h ↦ by_contra fun hmσ ↦ (hφ.lt_apply hσ l hl hm hmσ).ne' h, hl m⟩

end IsStrictlyConvexOnFan

end OrderedSemiring

/-- The support of a family of cones that is convex is closed under addition. -/
theorem exists_add_mem_of_convex {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 V] {C : Set (PointedCone 𝕜 V)}
    (hconv : Convex 𝕜 (⋃ σ ∈ C, (σ : Set V))) {x y : V} (hx : ∃ σ ∈ C, x ∈ σ)
    (hy : ∃ σ ∈ C, y ∈ σ) : ∃ σ ∈ C, x + y ∈ σ := by
  obtain ⟨σx, hσx, hx⟩ := hx
  obtain ⟨σy, hσy, hy⟩ := hy
  have hmid := hconv (Set.mem_iUnion₂.2 ⟨σx, hσx, hx⟩) (Set.mem_iUnion₂.2 ⟨σy, hσy, hy⟩)
    (one_div_nonneg.2 zero_le_two) (one_div_nonneg.2 zero_le_two) (add_halves 1)
  obtain ⟨σ, hσ, hmid⟩ := Set.mem_iUnion₂.1 hmid
  refine ⟨σ, hσ, ?_⟩
  have h2 := σ.smul_mem (zero_le_two : (0 : 𝕜) ≤ 2) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, one_smul] at h2

/-- **The additive form of strict convexity.** On a finite family of cones with convex support, a
strictly convex integral piecewise linear function `φ` satisfies `φ (p + q) ≤ φ p + φ q` at the
lattice points `p` and `q` of the support, with equality exactly when `p` and `q` lie in a common
cone. The cones need not meet in faces. -/
theorem IsStrictlyConvexOnFan.isStrictlyConvexAdditive {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 V] {C : Set (PointedCone 𝕜 V)}
    (hφ : IsStrictlyConvexOnFan i C φ) (hfin : C.Finite)
    (hconv : Convex 𝕜 (⋃ σ ∈ C, (σ : Set V))) :
    IsStrictlyConvexAdditive (latticePointsFamily i C) φ := by
  have hsupp {p : N} : (∃ τ ∈ latticePointsFamily i C, p ∈ τ) ↔ ∃ σ ∈ C, i p ∈ σ := by
    simp [exists_mem_latticePointsFamily]
  -- A maximal cone `σ` containing `p + q` and an additive map `l` agreeing with `φ` on it.
  have key {p q : N} (hpq : ∃ τ ∈ C, i (p + q) ∈ τ) : ∃ σ, Maximal (· ∈ C) σ ∧
      ∃ l : N →+ ℤ, (∀ m : N, i m ∈ σ → φ m = l m) ∧ φ (p + q) = l p + l q := by
    obtain ⟨τ, hτ, hpqτ⟩ := hpq
    obtain ⟨σ, hτσ, hσ⟩ := hfin.exists_le_maximal hτ
    obtain ⟨l, hl⟩ := hφ.exists_addMonoidHom hσ.prop
    exact ⟨σ, hσ, l, hl, by rw [hl _ (hτσ hpqτ), map_add]⟩
  have hadd {p q : N} (hp : ∃ σ ∈ C, i p ∈ σ) (hq : ∃ σ ∈ C, i q ∈ σ) :
      ∃ σ ∈ C, i (p + q) ∈ σ := by
    rw [map_add]
    exact exists_add_mem_of_convex hconv hp hq
  refine ⟨fun p q hp hq ↦ hsupp.2 (hadd (hsupp.1 hp) (hsupp.1 hq)), fun p q hp hq ↦ ?_,
    fun p q hp hq ↦ ?_⟩ <;> rw [hsupp] at hp hq
  · obtain ⟨σ, hσ, l, hl, hpq⟩ := key (hadd hp hq)
    have := hφ.le_apply hσ hl hp
    have := hφ.le_apply hσ hl hq
    omega
  simp only [exists_mem_latticePointsFamily, PointedCone.mem_latticePoints]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ, l, hl, hpq⟩ := key (hadd hp hq)
    have hlp := hφ.le_apply hσ hl hp
    have hlq := hφ.le_apply hσ hl hq
    exact ⟨σ, hσ.prop, (hφ.apply_eq_iff hσ hl hp).1 (by omega),
      (hφ.apply_eq_iff hσ hl hq).1 (by omega)⟩
  · rintro ⟨τ, hτ, hpτ, hqτ⟩
    obtain ⟨l, hl⟩ := hφ.exists_addMonoidHom hτ
    rw [hl p hpτ, hl q hqτ, hl _ (by rw [map_add]; exact add_mem hpτ hqτ), map_add]

end Cones

end TauCeti.Toric
