/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.Ideal.Maximal.Basic

/-!
# The quadratic radical of a bilinear norm modulo an element

For a bilinear form `B`, a submodule `S` and an element `d`, `quadraticRadicalMod B S d` is the
inverse image in `S` of Mathlib's `QuadraticMap.radical` of the norm `x ↦ B x x` restricted to `S`
and reduced modulo `d`. Its members are the `x ∈ S` with `d ∣ B x x` and `d ∣ B x y + B y x` for
every `y ∈ S` (`mem_quadraticRadicalMod`).

When the norm takes values in `π ^ n R` on `S`, its polar form takes values in `π ^ (n + 1) R`,
and every residue class modulo the maximal ideal `(π)` is a square, the norm modulo `π ^ (n + 1)`
is additive and Frobenius-semilinear. Its kernel then has codimension at most one in `S`
(`exists_quadraticRadicalMod_sup_span_singleton_eq`).

## Main results

* `mem_quadraticRadicalMod`: membership in the quadratic radical modulo `d`.
* `quadraticRadicalMod_sup_span_singleton_eq`: any vector of `S` outside the radical generates
  `S` over it.
* `exists_quadraticRadicalMod_sup_span_singleton_eq`: the radical has codimension at most one.
* `IsometryEquiv.map_quadraticRadicalMod`: isometries transport the radical.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : BilinForm R M)

section QuadraticRadicalMod

/-- The quadratic radical modulo `d` of the norm `x ↦ B x x` on `S`: the inverse image in `S` of
`QuadraticMap.radical` of the reduction modulo `d` of the restricted norm. -/
def quadraticRadicalMod (S : Submodule R M) (d : R) : Submodule R M :=
  ((Ideal.span {d}).mkQ.compQuadraticMap
    (LinearMap.BilinMap.toQuadraticMap (B.restrict S))).radical.map S.subtype

variable {B}

theorem mem_quadraticRadicalMod {S : Submodule R M} {d : R} {x : M} :
    x ∈ B.quadraticRadicalMod S d ↔ x ∈ S ∧ d ∣ B x x ∧ ∀ y ∈ S, d ∣ B x y + B y x := by
  have key {x : M} (h0 : d ∣ B x x) (y : M) :
      d ∣ B (x + y) (x + y) - B y y ↔ d ∣ B x y + B y x := by
    have h : B (x + y) (x + y) - B y y = B x x + (B x y + B y x) := by
      simp only [map_add, LinearMap.add_apply]
      ring
    rw [h, dvd_add_right h0]
  simp only [quadraticRadicalMod, Submodule.mem_map, QuadraticMap.mem_radical_iff',
    LinearMap.compQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, Subtype.forall, Submodule.subtype_apply,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, Submodule.coe_add,
    Subtype.exists, exists_and_right, exists_prop, and_assoc]
  constructor
  · rintro ⟨y, hy, h0, h, rfl⟩
    exact ⟨hy, h0, fun z hz ↦ (key h0 z).mp (h z hz)⟩
  · rintro ⟨hx, h0, h⟩
    exact ⟨x, hx, h0, fun z hz ↦ (key h0 z).mpr (h z hz), rfl⟩

theorem quadraticRadicalMod_le (S : Submodule R M) (d : R) : B.quadraticRadicalMod S d ≤ S :=
  fun _ hx ↦ (mem_quadraticRadicalMod.mp hx).1

/-- Let the norm take values in `π ^ n R` on `S`, with polar form in `π ^ (n + 1) R`, and let
every residue class modulo the maximal ideal `(π)` be a square. Then a single vector of `S`
outside the quadratic radical modulo `π ^ (n + 1)` generates `S` over that radical. -/
theorem quadraticRadicalMod_sup_span_singleton_eq {π : R} (hmax : (Ideal.span {π}).IsMaximal)
    (hsq : Function.Surjective fun a : R ⧸ Ideal.span {π} ↦ a ^ 2) {S : Submodule R M} {n : ℕ}
    (hS : ∀ x ∈ S, π ^ n ∣ B x x) (hpolar : ∀ x ∈ S, ∀ y ∈ S, π ^ (n + 1) ∣ B x y + B y x)
    {v : M} (hv : v ∈ S) (hv' : v ∉ B.quadraticRadicalMod S (π ^ (n + 1))) :
    B.quadraticRadicalMod S (π ^ (n + 1)) ⊔ R ∙ v = S := by
  refine le_antisymm (sup_le (quadraticRadicalMod_le S _)
    ((Submodule.span_singleton_le_iff_mem v S).mpr hv)) fun x hx ↦ ?_
  obtain ⟨u, hu⟩ := hS v hv
  obtain ⟨w, hw⟩ := hS x hx
  have hu0 : ¬π ∣ u := by
    intro h
    refine hv' (mem_quadraticRadicalMod.mpr ⟨hv, ?_, hpolar v hv⟩)
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ h
  -- Solve `w + a ^ 2 * u ≡ 0` modulo `π`: divide `-w` by `u`, then take a square root.
  obtain ⟨b, hb⟩ := hmax.exists_sub_mul_mem (mt Ideal.mem_span_singleton.mp hu0) (-w)
  rw [Ideal.mem_span_singleton] at hb
  obtain ⟨a', ha'⟩ := hsq (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  simp only at ha'
  rw [← map_pow, Ideal.Quotient.eq] at ha'
  have hdvd : π ∣ w + a ^ 2 * u := by
    have h : w + a ^ 2 * u = (a ^ 2 - b) * u - (-w - b * u) := by ring
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp ha') u) hb
  have hmem : x - a • v ∈ B.quadraticRadicalMod S (π ^ (n + 1)) := by
    refine mem_quadraticRadicalMod.mpr ⟨S.sub_mem hx (S.smul_mem a hv), ?_,
      fun y hy ↦ hpolar _ (S.sub_mem hx (S.smul_mem a hv)) y hy⟩
    have h : B (x - a • v) (x - a • v) = π ^ n * (w + a ^ 2 * u) - a * (B x v + B v x) := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hw, hu]
      ring
    rw [h]
    exact dvd_sub (pow_succ π n ▸ mul_dvd_mul_left _ hdvd)
      (dvd_mul_of_dvd_right (hpolar x hx v hv) a)
  exact Submodule.mem_sup.mpr ⟨x - a • v, hmem, a • v,
    Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel x _⟩

/-- Over a perfect residue field of characteristic two, the quadratic radical of a norm with
values in `π ^ n R` that is additive modulo `π ^ (n + 1)` has codimension at most one. -/
theorem exists_quadraticRadicalMod_sup_span_singleton_eq {π : R} (hmax : (Ideal.span {π}).IsMaximal)
    (hsq : Function.Surjective fun a : R ⧸ Ideal.span {π} ↦ a ^ 2) {S : Submodule R M} {n : ℕ}
    (hS : ∀ x ∈ S, π ^ n ∣ B x x) (hpolar : ∀ x ∈ S, ∀ y ∈ S, π ^ (n + 1) ∣ B x y + B y x) :
    ∃ v, B.quadraticRadicalMod S (π ^ (n + 1)) ⊔ R ∙ v = S := by
  by_cases h : S ≤ B.quadraticRadicalMod S (π ^ (n + 1))
  · refine ⟨0, ?_⟩
    rw [Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
    exact le_antisymm (quadraticRadicalMod_le S _) h
  · obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp h
    exact ⟨v, quadraticRadicalMod_sup_span_singleton_eq hmax hsq hS hpolar hv hv'⟩

variable {P : Type*} [AddCommGroup P] [Module R P] {C : BilinForm R P}

/-- Isometries transport quadratic radicals. -/
@[simp]
theorem IsometryEquiv.map_quadraticRadicalMod (e : B.IsometryEquiv C) (S : Submodule R M)
    (d : R) : (B.quadraticRadicalMod S d).map e.toLinearEquiv.toLinearMap =
      C.quadraticRadicalMod (S.map e.toLinearEquiv.toLinearMap) d := by
  ext x
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_quadraticRadicalMod,
    mem_quadraticRadicalMod, e.toLinearEquiv.surjective.forall]
  simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  simp only [IsometryEquiv.coe_toLinearEquiv, e.map_app]

end QuadraticRadicalMod

end LinearMap.BilinForm
