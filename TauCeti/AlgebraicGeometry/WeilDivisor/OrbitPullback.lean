/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Divisors on an orbit set and invariant divisors

Let `φ` be a permutation of a type `Y`, and let `r : Y → 𝕜` be a positive function with values in
an Archimedean ordered field such that `r (φ y) = q * r y` for a constant `q > 1`. A *band* is a
set `r ⁻¹' Set.Icc a b` with `0 < a`. Under these hypotheses, pullback along the orbit map
identifies the Weil divisors on the set of `φ`-orbits with the `φ`-invariant integer functions on
`Y` that have finite support in every band. This is the description of divisors on a curve
`Y / φ^ℤ` by divisors on `Y`.

## Main definitions

* `TauCeti.AlgebraicGeometry.WeilDivisor.invariantLocallyFinite`: the group of `φ`-invariant
  integer functions with finite support in every band.
* `TauCeti.AlgebraicGeometry.WeilDivisor.orbitPullbackEquiv`: under the hypotheses above, the
  order isomorphism from the divisors on the orbit set to this group.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406, Definition 6.2.2 and Lemma 6.2.3.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {Y 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]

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

variable [IsStrictOrderedRing 𝕜] {φ : Equiv.Perm Y} {r : Y → 𝕜} {q : 𝕜}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem apply_zpow_apply (hq : q ≠ 0) (hφ : ∀ y, r (φ y) = q * r y) (n : ℤ) (y : Y) :
    r ((φ ^ n) y) = q ^ n * r y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hφ, zpow_add_one₀ hq, mul_assoc]
  | pred n ih =>
    have h : r (φ⁻¹ y) = q⁻¹ * r y := by
      rw [eq_inv_mul_iff_mul_eq₀ hq, ← hφ, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h, zpow_sub_one₀ hq, mul_assoc]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- A function invariant under `φ` is invariant under all integer powers of `φ`. -/
private theorem apply_zpow_of_invariant {f : Y → ℤ} (hf : ∀ y, f (φ y) = f y) (n : ℤ) (y : Y) :
    f ((φ ^ n) y) = f y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hf, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

variable [Archimedean 𝕜]

/-- Only finitely many integers `n` satisfy `q ^ n * c ∈ Set.Icc a b`, if `q > 1`, `c > 0` and
`a > 0`. -/
private theorem finite_zpow_mul_mem_Icc {a b c : 𝕜} (hq : 1 < q) (hc : 0 < c) (ha : 0 < a) :
    {n : ℤ | q ^ n * c ∈ Set.Icc a b}.Finite := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b / c) hq
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (c / a) hq
  refine (Set.finite_Icc (-(M : ℤ)) N).subset fun n hn => ⟨?_, ?_⟩
  · have h : q ^ (-(M : ℤ)) * c < q ^ n * c := by
      refine lt_of_lt_of_le ?_ hn.1
      rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ ha).mp hM
    exact ((zpow_lt_zpow_iff_right₀ hq).mp (lt_of_mul_lt_mul_right h hc.le)).le
  · have h : q ^ n * c < q ^ (N : ℤ) * c := by
      rw [zpow_natCast]
      exact hn.2.trans_lt ((div_lt_iff₀ hc).mp hN)
    exact ((zpow_lt_zpow_iff_right₀ hq).mp (lt_of_mul_lt_mul_right h hc.le)).le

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
    obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exact' hy.1
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨n, by simpa [← apply_zpow_apply (zero_lt_one.trans hq).ne' hφ] using hy.2, rfl⟩
  exact (D.support.finite_toSet.biUnion fun x _ => horbit x).subset fun y hy =>
    Set.mem_biUnion (Finsupp.mem_support_iff.mpr hy.1) ⟨rfl, hy.2⟩

/-- A function on the orbit set whose pullback lies in `invariantLocallyFinite φ r` has finite
support, since every orbit meets the band `1 ≤ r y ≤ q`. -/
private theorem finite_support_of_comp_orbit (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) (f : invariantLocallyFinite φ r)
    (g : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y → ℤ)
    (hg : ∀ y, g (Quotient.mk'' y) = f.val y) : (Function.support g).Finite := by
  refine ((f.property.2 1 q one_pos).image Quotient.mk'').subset fun x hx => ?_
  induction x using Quotient.inductionOn with | h y =>
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (hr y) hq
  have hmem : r ((φ ^ (-n)) y) ∈ Set.Icc 1 q := by
    have hpos : (0 : 𝕜) < q ^ n := zpow_pos (zero_lt_one.trans hq) n
    rw [apply_zpow_apply (zero_lt_one.trans hq).ne' hφ, zpow_neg]
    refine ⟨(le_inv_mul_iff₀ hpos).mpr (by simpa using hn.1),
      (inv_mul_le_iff₀ hpos).mpr ?_⟩
    rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne']
    exact hn.2.le
  refine ⟨(φ ^ (-n)) y, ⟨?_, hmem⟩, ?_⟩
  · rw [Function.mem_support, apply_zpow_of_invariant f.property.1, ← hg]
    exact hx
  · exact Quotient.sound' ⟨⟨φ ^ (-n), zpow_mem (Subgroup.mem_zpowers φ) _⟩, rfl⟩

/-- Let `r` be positive with `r (φ y) = q * r y` and `q > 1`. Pullback along the orbit map is an
order isomorphism from the Weil divisors on the set of `φ`-orbits to the `φ`-invariant integer
functions on `Y` with finite support in every band. -/
noncomputable def orbitPullbackEquiv (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) :
    WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y) ≃+o
      invariantLocallyFinite φ r :=
  have hmk (y : Y) : (Quotient.mk'' (φ y) :
      MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y) = Quotient.mk'' y :=
    Quotient.sound' ⟨⟨φ, Subgroup.mem_zpowers φ⟩, rfl⟩
  let pull (D : WeilDivisor (MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)) :
      invariantLocallyFinite φ r :=
    ⟨fun y => D (Quotient.mk'' y), fun y => congrArg D (hmk y),
      finite_support_comp_orbit hr hq hφ D⟩
  have hbij : Function.Bijective pull := by
    refine ⟨fun D E h => Finsupp.ext fun x => ?_, fun f => ?_⟩
    · induction x using Quotient.inductionOn with | h y =>
      exact congrFun (congrArg Subtype.val h) y
    let g : MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y → ℤ :=
      Quotient.lift f.val fun y z h => by
        obtain ⟨⟨s, hs⟩, rfl⟩ := h
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
        exact apply_zpow_of_invariant f.property.1 n z
    have hg := finite_support_of_comp_orbit hr hq hφ f g fun _ => rfl
    exact ⟨Finsupp.ofSupportFinite g hg, Subtype.ext (funext fun _ => rfl)⟩
  { Equiv.ofBijective pull hbij with
    map_add' := fun _ _ => rfl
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
    (hφ : ∀ y, r (φ y) = q * r y) (f : invariantLocallyFinite φ r) (y : Y) :
    coeff ((orbitPullbackEquiv hr hq hφ).symm f) (Quotient.mk'' y) = (f : Y → ℤ) y := by
  rw [← coe_orbitPullbackEquiv_apply hr hq hφ, OrderAddMonoidIso.apply_symm_apply]

end WeilDivisor

end AlgebraicGeometry

end TauCeti
