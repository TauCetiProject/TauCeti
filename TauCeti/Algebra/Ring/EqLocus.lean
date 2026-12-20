/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Action.Group
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Fixed subrings of finite-order ring endomorphisms

For a ring endomorphism `σ : R →+* R` of a ring `R`, this file records basic algebraic
infrastructure for the fixed subring `σ.eqLocus (RingHom.id R)`:

* `TauCeti.pow_apply_eq_self_of_mem_eqLocus`: every iterate `σ ^ i` fixes elements of
  `σ.eqLocus (RingHom.id R)`.
* `TauCeti.eqLocusRetraction`, `TauCeti.coe_eqLocusRetraction_apply`,
  `TauCeti.eqLocusRetraction_mul_left`, `TauCeti.eqLocusRetraction_coe`: when `σ ^ p = 1`, the
  trace map `x ↦ ∑ i ∈ range p, (σ ^ i) (e * x)` is an additive map into
  `σ.eqLocus (RingHom.id R)` that commutes with left multiplication by fixed elements and is a
  retraction when `∑ i ∈ range p, (σ ^ i) e = 1`.
* `TauCeti.dvd_eqLocus_of_coe_dvd`: divisibility between `σ`-fixed elements descends to
  `σ.eqLocus (RingHom.id R)` when `σ ^ p = 1` and `∑ i ∈ range p, (σ ^ i) e = 1`.
* `RingHom.restrictEqLocus`, `RingHom.coe_restrictEqLocus`: restriction of a commuting ring
  endomorphism `ρ` to `θ.eqLocus (RingHom.id R)`.
* `MulSemiringAction.algebraMapEqLocus`: when a group action on a `k`-algebra `R` commutes with
  `k`, the structure map `algebraMap k R` lands in the fixed subring of every group element.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {R : Type*} [Ring R]

/-- Every power `σ ^ i` fixes elements of `σ.eqLocus (RingHom.id R)`. -/
@[simp]
theorem pow_apply_eq_self_of_mem_eqLocus {σ : R →+* R} (x : σ.eqLocus (RingHom.id R)) (i : ℕ) :
    (σ ^ i) (x : R) = x := by
  rw [RingHom.coe_pow]
  exact Function.iterate_fixed x.property i

/-- For a ring endomorphism `σ : R →+* R` with `σ ^ p = 1` and an element `e : R`, the trace map
`x ↦ ∑ i < p, (σ ^ i) (e * x)` defines an additive homomorphism `R →+ σ.eqLocus (RingHom.id R)`. -/
def eqLocusRetraction {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e : R) :
    R →+ σ.eqLocus (RingHom.id R) where
  toFun x := ⟨∑ i ∈ Finset.range p, (σ ^ i) (e * x),
    Finset.map_sum_range_eq_self_of_periodic (σ : R →+ R) (fun i ↦ (σ ^ i) (e * x))
      (by rw [hσ, pow_zero]) fun i ↦ by simp [pow_succ']⟩
  map_zero' := by simp
  map_add' x y := Subtype.ext (by simp [mul_add, Finset.sum_add_distrib])

/-- Coercion of `eqLocusRetraction hσ e x` to `R`. -/
@[simp]
theorem coe_eqLocusRetraction_apply {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e x : R) :
    (eqLocusRetraction hσ e x : R) = ∑ i ∈ Finset.range p, (σ ^ i) (e * x) :=
  (rfl)

/-- When `∑ i < p, (σ ^ i) e = 1`, `eqLocusRetraction hσ e` is the identity on
`σ.eqLocus (RingHom.id R)`. -/
theorem eqLocusRetraction_coe {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) {e : R}
    (he : ∑ i ∈ Finset.range p, (σ ^ i) e = 1) (x : σ.eqLocus (RingHom.id R)) :
    eqLocusRetraction hσ e (x : R) = x := by
  refine Subtype.ext ?_
  simp only [coe_eqLocusRetraction_apply, map_mul, pow_apply_eq_self_of_mem_eqLocus,
    ← Finset.sum_mul, he, one_mul]

section CommRing

variable {R : Type*} [CommRing R]

/-- `eqLocusRetraction hσ e` commutes with left multiplication by `σ`-fixed elements. -/
theorem eqLocusRetraction_mul_left {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e : R)
    (m : σ.eqLocus (RingHom.id R)) (x : R) :
    eqLocusRetraction hσ e ((m : R) * x) = m * eqLocusRetraction hσ e x := by
  refine Subtype.ext ?_
  simp only [coe_eqLocusRetraction_apply, Subring.coe_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_assoc, mul_comm e m, mul_assoc, map_mul, pow_apply_eq_self_of_mem_eqLocus]

/-- If `σ ^ p = 1` and `∑ i < p, (σ ^ i) e = 1`, then divisibility between `σ`-fixed elements
descends to the fixed subring `σ.eqLocus (RingHom.id R)`. -/
theorem dvd_eqLocus_of_coe_dvd {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) {e : R}
    (he : ∑ i ∈ Finset.range p, (σ ^ i) e = 1) {m x : σ.eqLocus (RingHom.id R)}
    (hmx : (m : R) ∣ (x : R)) : m ∣ x := by
  obtain ⟨d, hd⟩ := hmx
  refine ⟨eqLocusRetraction hσ e d, ?_⟩
  rw [← eqLocusRetraction_mul_left hσ e m d, ← hd, eqLocusRetraction_coe hσ he]

end CommRing

end TauCeti

namespace RingHom

/-- Restriction of a ring endomorphism `ρ` to the fixed subring `θ.eqLocus (RingHom.id R)` of a
commuting endomorphism `θ`. -/
def restrictEqLocus {R : Type*} [Ring R] (ρ : R →+* R) {θ : R →+* R}
    (h_comm : θ.comp ρ = ρ.comp θ) :
    θ.eqLocus (RingHom.id R) →+* θ.eqLocus (RingHom.id R) :=
  ρ.restrict (θ.eqLocus (RingHom.id R)) (θ.eqLocus (RingHom.id R)) fun x (hx : θ x = x) ↦
    (RingHom.congr_fun h_comm x).trans (congrArg ρ hx)

/-- Coercion of `ρ.restrictEqLocus h_comm x` to `R` is `ρ x`. -/
@[simp]
theorem coe_restrictEqLocus {R : Type*} [Ring R] (ρ : R →+* R) {θ : R →+* R}
    (h_comm : θ.comp ρ = ρ.comp θ) (x : θ.eqLocus (RingHom.id R)) :
    (ρ.restrictEqLocus h_comm x : R) = ρ x :=
  RingHom.coe_restrict_apply _ _ _ _ x

end RingHom

namespace MulSemiringAction

variable {R : Type*} [Ring R] (G : Type*) (k : Type*) [Group G] [CommSemiring k] [Algebra k R]
  [MulSemiringAction G R] [SMulCommClass G k R]

/-- When the action of a group `G` on a `k`-algebra `R` commutes with `k`, the structure map
`algebraMap k R` lands in the fixed subring of the ring automorphism defined by any `g : G`. -/
def algebraMapEqLocus (g : G) :
    k →+* ((toRingEquiv G R g : R ≃+* R) : R →+* R).eqLocus (RingHom.id R) :=
  (algebraMap k R).codRestrict _ fun c ↦ RingHom.mem_eqLocus.mpr <| by
    -- The ring automorphism defined by `g` acts as `g • ·` on elements.
    change g • algebraMap k R c = algebraMap k R c
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

@[simp]
theorem coe_algebraMapEqLocus_apply (g : G) (c : k) :
    (algebraMapEqLocus (R := R) G k g c : R) = algebraMap k R c :=
  (rfl)

end MulSemiringAction

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* R} {τ : S →+* S}

/-- Restrict an intertwining homomorphism to the fixed subrings. -/
-- The restricted scalar action on subquotients must reduce to the original action.
@[expose]
def restrictEqLocusOfComm (f : R →+* S) (h : f.comp σ = τ.comp f) :
    σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S) :=
  f.restrict (σ.eqLocus (RingHom.id R)) (τ.eqLocus (RingHom.id S)) fun x (hx : σ x = x) ↦
    (RingHom.congr_fun h x).symm.trans (congrArg f hx)

/-- Restriction to fixed subrings acts by the original homomorphism. -/
@[simp] theorem coe_restrictEqLocusOfComm (f : R →+* S) (h : f.comp σ = τ.comp f)
    (a : σ.eqLocus (RingHom.id R)) : (restrictEqLocusOfComm f h a : S) = f a.val := (rfl)

end RingHom
