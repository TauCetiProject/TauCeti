/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.GroupTheory.GroupAction.Defs
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# Divisors on an orbit set and invariant divisors

Let `φ` be a permutation of a type `Y`, and let `r : Y → 𝕜` be a positive function with values in an
Archimedean linearly ordered semifield satisfying `ExistsAddOfLE`, such as `ℝ` or `ℝ≥0`,
such that `r (φ y) = q * r y` for a
constant `q > 1`. A *band* is a set `r ⁻¹' Set.Icc a b` with `0 < a`. Under these hypotheses,
pullback along the orbit map identifies the Weil divisors on the set of `φ`-orbits with the
`φ`-invariant integer functions on `Y` that have finite support in every band. This is the
description of divisors on a curve `Y / φ^ℤ` by divisors on `Y`.

Every orbit meets each half-open band `a ≤ r y < q * a` exactly once, so the weighted degree of a
divisor on the orbit set, for a weight on the orbits, is the weighted sum of the corresponding
invariant function over any such band. For the Fargues–Fontaine curve, `Y` is the set of classical
points of the punctured open disc, `r y = -log ‖y‖`, the weight is the degree of a point, and the
bands are the half-open annuli `ρ ^ q < ‖y‖ ≤ ρ`.

## Main definitions

* `Equiv.Perm.invariantLocallyFinite`: the group of `φ`-invariant integer functions with
  finite support in every band.
* `TauCeti.AlgebraicGeometry.WeilDivisor.orbitPullbackEquiv`: under the hypotheses above, the
  order isomorphism from the divisors on the orbit set to this group.

## Main results

* `TauCeti.AlgebraicGeometry.WeilDivisor.bijOn_orbitRel_mk_preimage_Ico`: every orbit meets the
  band `a ≤ r y < q * a` exactly once.
* `TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_orbitPullbackEquiv_symm`: the weighted
  degree of the divisor corresponding to an invariant function `f` is the sum of `f y * w [y]` over
  any such band.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406, Definition 6.2.2, Lemma 6.2.3, Definition 6.2.4 and Lemma 6.2.5.
-/

public section

namespace Equiv.Perm

variable {Y 𝕜 : Type*} [Zero 𝕜] [Preorder 𝕜]

/-- The group of `φ`-invariant integer functions on `Y` whose support meets each set
`r ⁻¹' Set.Icc a b` with `0 < a` in a finite set. -/
def invariantLocallyFinite (φ : Equiv.Perm Y) (r : Y → 𝕜) : AddSubgroup (Y → ℤ) where
  carrier := {f | (∀ y, f (φ y) = f y) ∧
    ∀ a b, 0 < a → (Function.support f ∩ r ⁻¹' Set.Icc a b).Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg :=
    ⟨fun y => by simp [hf.1 y, hg.1 y], fun a b ha =>
      ((hf.2 a b ha).union (hg.2 a b ha)).subset fun y hy =>
        (Function.support_add f g hy.1).imp (⟨·, hy.2⟩) (⟨·, hy.2⟩)⟩
  neg_mem' {f} hf :=
    ⟨fun y => by simp [hf.1 y], fun a b ha => by simpa using hf.2 a b ha⟩

/-- A function lies in `invariantLocallyFinite φ r` if and only if it is invariant under `φ` and has
finite support in every set `r ⁻¹' Set.Icc a b` with `0 < a`. -/
theorem mem_invariantLocallyFinite {φ : Equiv.Perm Y} {r : Y → 𝕜} {f : Y → ℤ} :
    f ∈ invariantLocallyFinite φ r ↔ (∀ y, f (φ y) = f y) ∧
      ∀ a b, 0 < a → (Function.support f ∩ r ⁻¹' Set.Icc a b).Finite :=
  Iff.rfl

/-- An element of `invariantLocallyFinite φ r` has the same value at `φ y` and at `y`. -/
@[simp]
theorem invariantLocallyFinite_apply_apply {φ : Equiv.Perm Y} {r : Y → 𝕜}
    (f : invariantLocallyFinite φ r) (y : Y) : (f : Y → ℤ) (φ y) = (f : Y → ℤ) y :=
  (mem_invariantLocallyFinite.mp f.property).1 y

end Equiv.Perm

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {Y 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [ExistsAddOfLE 𝕜]
  [Archimedean 𝕜] {φ : Equiv.Perm Y} {r : Y → 𝕜} {q : 𝕜}

/-- **Every orbit meets a half-open band exactly once.** Let `r` be positive with
`r (φ y) = q * r y` and `q > 1`. For `0 < a`, the orbit map is a bijection from the band
`a ≤ r y < q * a` onto the set of `φ`-orbits. -/
theorem bijOn_orbitRel_mk_preimage_Ico (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) {a : 𝕜} (ha : 0 < a) :
    Set.BijOn (Quotient.mk'' : Y → MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)
      (r ⁻¹' Set.Ico a (q * a)) Set.univ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  refine ⟨fun _ _ => Set.mem_univ _, fun y hy z hz h => ?_, fun x _ => ?_⟩
  · -- If `z = φ ^ n y` and both lie in the band, then `q⁻¹ < q ^ n < q`, so `n = 0`.
    obtain ⟨n, rfl⟩ := (φ.orbitRel_zpowers_apply.mp (Quotient.exact' h))
    simp only [Set.mem_preimage, Set.mem_Ico, apply_zpow_apply_eq_zpow_mul hq0 hφ] at hy hz
    have h1 : q ^ n < q ^ (1 : ℤ) := by
      rw [zpow_one]
      exact lt_of_mul_lt_mul_right (hz.2.trans_le (mul_le_mul_of_nonneg_left hy.1
        (zero_lt_one.trans hq).le)) (hr y).le
    have h2 : q ^ (0 : ℤ) < q ^ (n + 1) := by
      rw [zpow_zero, zpow_add_one₀ hq0]
      refine lt_of_mul_lt_mul_right ?_ (hr y).le
      calc 1 * r y < q * a := by rw [one_mul]; exact hy.2
        _ ≤ q * (q ^ n * r y) := mul_le_mul_of_nonneg_left hz.1 (zero_lt_one.trans hq).le
        _ = q ^ n * q * r y := by ring
    rw [zpow_lt_zpow_iff_right₀ hq] at h1 h2
    obtain rfl : n = 0 := by omega
    rfl
  · -- Move a representative `z` of the orbit into the band by a power of `φ`.
    induction x using Quotient.inductionOn with | h z =>
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (div_pos (hr z) ha) hq
    have hpos : (0 : 𝕜) < q ^ n := zpow_pos (zero_lt_one.trans hq) n
    refine ⟨(φ ^ (-n)) z, ?_, MulAction.orbitRel.Quotient.quotient_smul_eq
      (g := (⟨φ ^ (-n), Subgroup.zpow_mem_zpowers φ (-n)⟩ : Subgroup.zpowers φ))⟩
    rw [Set.mem_preimage, apply_zpow_apply_eq_zpow_mul hq0 hφ, zpow_neg, Set.mem_Ico,
      le_inv_mul_iff₀ hpos, inv_mul_lt_iff₀ hpos, ← mul_assoc, ← zpow_add_one₀ hq0]
    exact ⟨(le_div_iff₀ ha).1 hn.1, (div_lt_iff₀ ha).1 hn.2⟩

/-- The pullback of a divisor on the orbit set has finite support in every band. -/
private theorem finite_support_comp_orbit (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y)
    (D : WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y))
    (a b : 𝕜) (ha : 0 < a) :
    (Function.support (fun y => D (Quotient.mk'' y)) ∩ r ⁻¹' Set.Icc a b).Finite := by
  have horbit (x : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y) :
      {y | Quotient.mk'' y = x ∧ r y ∈ Set.Icc a b}.Finite := by
    induction x using Quotient.inductionOn with | h z =>
    refine ((finite_zpow_mul_mem_Icc (b := b) hq (hr z) ha).image
      fun n : ℤ => (φ ^ n) z).subset fun y hy => ?_
    obtain ⟨n, rfl⟩ := φ.sameCycle_iff_mem_orbit_zpowers.mpr (Quotient.exact' hy.1)
    exact ⟨n, by
      simpa [← apply_zpow_apply_eq_zpow_mul (zero_lt_one.trans hq).ne' hφ] using hy.2, rfl⟩
  exact (D.support.finite_toSet.biUnion fun x _ => horbit x).subset fun y hy =>
    Set.mem_biUnion (Finsupp.mem_support_iff.mpr hy.1) ⟨rfl, hy.2⟩

/-- A function on the orbit set whose pullback lies in `φ.invariantLocallyFinite r` has finite
support, since every orbit meets the band `1 ≤ r y ≤ q`. -/
private theorem finite_support_of_comp_orbit (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) (f : φ.invariantLocallyFinite r)
    (g : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y → ℤ)
    (hg : ∀ y, g (Quotient.mk'' y) = f.val y) : (Function.support g).Finite := by
  refine ((f.property.2 1 q one_pos).image Quotient.mk'').subset fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := (bijOn_orbitRel_mk_preimage_Ico hr hq hφ one_pos).surjOn (Set.mem_univ x)
  rw [mul_one] at hy
  exact ⟨y, ⟨by rwa [Function.mem_support, ← hg], Set.Ico_subset_Icc_self hy⟩, rfl⟩

/-- Let `r` be positive in an Archimedean linearly ordered semifield satisfying `ExistsAddOfLE`,
with `r (φ y) = q * r y` and `q > 1`. Pullback along the orbit map is an
order isomorphism from the Weil divisors on the set of `φ`-orbits to the `φ`-invariant integer
functions on `Y` with finite support in every band. -/
noncomputable def orbitPullbackEquiv (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) :
    WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y) ≃+o
      φ.invariantLocallyFinite r :=
  have hmk (y : Y) : (Quotient.mk'' (φ y) :
      MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y) = Quotient.mk'' y :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
      (g := (⟨φ, Subgroup.mem_zpowers φ⟩ : Subgroup.zpowers φ))
  let pull (D : WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)) :
      φ.invariantLocallyFinite r :=
    ⟨fun y => D (Quotient.mk'' y), fun y => congrArg D (hmk y),
      finite_support_comp_orbit hr hq hφ D⟩
  have hbij : Function.Bijective pull := by
    refine ⟨fun D E h => Finsupp.ext fun x => ?_, fun f => ?_⟩
    · induction x using Quotient.inductionOn with | h y =>
      exact congrFun (congrArg Subtype.val h) y
    let g : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y → ℤ :=
      Quotient.lift f.val fun _ _ h =>
        (φ.orbitRel_zpowers_apply.mp h).apply_eq_of_apply_eq f.property.1
    have hg := finite_support_of_comp_orbit hr hq hφ f g fun _ => rfl
    refine ⟨Finsupp.ofSupportFinite g hg, Subtype.ext (funext fun y ↦ ?_)⟩
    dsimp only [pull]
    rw [Finsupp.ofSupportFinite_coe]
    rfl
  { Equiv.ofBijective pull hbij with
    map_add' := fun D E ↦ Subtype.ext (funext fun y ↦ by
      dsimp only [pull]
      rw [AddSubgroup.coe_add, Pi.add_apply]
      exact add_apply D E _)
    map_le_map_iff' := fun {_ _} =>
      ⟨fun h x => Quotient.inductionOn x h, fun h _ => h _⟩ }

/-- The value of the pullback of `D` at `y` is the coefficient of `D` at the orbit of `y`. -/
@[simp]
theorem coe_orbitPullbackEquiv_apply (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y)
    (D : WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)) (y : Y) :
    (orbitPullbackEquiv hr hq hφ D : Y → ℤ) y = coeff D (Quotient.mk'' y) :=
  (rfl)

/-- The coefficient at the orbit of `y` of the divisor that corresponds to `f` is `f y`. -/
@[simp]
theorem coeff_orbitPullbackEquiv_symm_mk (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) (f : φ.invariantLocallyFinite r) (y : Y) :
    coeff ((orbitPullbackEquiv hr hq hφ).symm f) (Quotient.mk'' y) = (f : Y → ℤ) y := by
  rw [← coe_orbitPullbackEquiv_apply hr hq hφ, OrderAddMonoidIso.apply_symm_apply]

/-- **The weighted degree of an orbit divisor on a fundamental annulus.** Let `r` be positive with
`r (φ y) = q * r y` and `q > 1`, and let `w` be a weight on the `φ`-orbits. The weighted degree of
the divisor on the orbit set corresponding to a `φ`-invariant locally finite function `f` is the
sum of `f y * w [y]` over the band `a ≤ r y < q * a`, for any `0 < a`; in particular this sum does
not depend on `a`. For the classical points `y` of the period annulus, with
`r y = -log ‖y‖`, the band is the half-open annulus `ρ ^ q < ‖y‖ ≤ ρ`. -/
theorem weightedDegree_orbitPullbackEquiv_symm (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y)
    (w : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y → ℤ)
    (f : φ.invariantLocallyFinite r) {a : 𝕜} (ha : 0 < a) :
    weightedDegree w ((orbitPullbackEquiv hr hq hφ).symm f) =
      ∑ᶠ y ∈ r ⁻¹' Set.Ico a (q * a), (f : Y → ℤ) y * w (Quotient.mk'' y) := by
  rw [weightedDegree_eq_finsum_mem_of_bijOn (bijOn_orbitRel_mk_preimage_Ico hr hq hφ ha)]
  simp_rw [← coeff_eq_apply, coeff_orbitPullbackEquiv_symm_mk]

end WeilDivisor

end AlgebraicGeometry

end TauCeti
