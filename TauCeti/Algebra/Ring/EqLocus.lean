/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
* `RingHom.eqLocusEquivOfFactor`, `RingHom.coe_eqLocusEquivOfFactor_apply`,
  `RingHom.coe_eqLocusEquivOfFactor_symm_apply`, `RingHom.map_eqLocus_eq_of_factor`: whenever two
  ring homomorphisms `ι : R →+* S` and `ψ : S →+* R` factor endomorphisms `φR = ψ ∘ ι` and
  `φS = ι ∘ ψ`, `ι` and `ψ` restrict to inverse ring isomorphisms between
  `φR.eqLocus (RingHom.id R)` and `φS.eqLocus (RingHom.id S)`.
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

/-- If `ι : R →+* S` and `ψ : S →+* R` factor two ring endomorphisms as `φS = ι.comp ψ` and
`φR = ψ.comp ι`, then `ι` and `ψ` restrict to inverse ring isomorphisms between the fixed subrings
`φR.eqLocus (RingHom.id R)` and `φS.eqLocus (RingHom.id S)`. No injectivity hypothesis is needed. -/
def eqLocusEquivOfFactor {R S : Type*} [Ring R] [Ring S] (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    φR.eqLocus (RingHom.id R) ≃+* φS.eqLocus (RingHom.id S) where
  toFun y := ⟨ι y, by
    have hy : ψ (ι y) = y := by simpa [← hψι] using y.property
    simpa [← hιψ] using congrArg ι hy⟩
  invFun x := ⟨ψ x, by
    have hx : ι (ψ x) = x := by simpa [← hιψ] using x.property
    simpa [← hψι] using congrArg ψ hx⟩
  left_inv y := Subtype.ext (by simpa [← hψι] using y.property)
  right_inv x := Subtype.ext (by simpa [← hιψ] using x.property)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_add' _ _ := Subtype.ext (map_add ι _ _)

/-- Coercion of `ι.eqLocusEquivOfFactor ψ hιψ hψι y` to `S` is `ι y`. -/
@[simp]
theorem coe_eqLocusEquivOfFactor_apply {R S : Type*} [Ring R] [Ring S] (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (y : φR.eqLocus (RingHom.id R)) :
    (ι.eqLocusEquivOfFactor ψ hιψ hψι y : S) = ι y := by
  simp [eqLocusEquivOfFactor]

/-- Coercion of `(ι.eqLocusEquivOfFactor ψ hιψ hψι).symm x` to `R` is `ψ x`. -/
@[simp]
theorem coe_eqLocusEquivOfFactor_symm_apply {R S : Type*} [Ring R] [Ring S] (ι : R →+* S)
    (ψ : S →+* R) {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (x : φS.eqLocus (RingHom.id S)) :
    ((ι.eqLocusEquivOfFactor ψ hιψ hψι).symm x : R) = ψ x := by
  simp [eqLocusEquivOfFactor]

/-- Under `ι.comp ψ = φS` and `ψ.comp ι = φR`, the image of `φR.eqLocus (RingHom.id R)` under `ι`
equals `φS.eqLocus (RingHom.id S)`. -/
theorem map_eqLocus_eq_of_factor {R S : Type*} [Ring R] [Ring S] (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    (φR.eqLocus (RingHom.id R)).map ι = φS.eqLocus (RingHom.id S) := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (ι.eqLocusEquivOfFactor ψ hιψ hψι ⟨y, hy⟩).property
  · exact ⟨_, ((ι.eqLocusEquivOfFactor ψ hιψ hψι).symm ⟨x, hx⟩).property,
      congrArg Subtype.val ((ι.eqLocusEquivOfFactor ψ hιψ hψι).apply_symm_apply ⟨x, hx⟩)⟩

end RingHom
