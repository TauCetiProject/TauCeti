/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial coefficient maps

For a ring endomorphism `σ : R →+* R`, raising `Polynomial.mapRingHom σ` to the `l`-th power
(`Polynomial.mapRingHom_pow`) and iterating it `l` times (`Polynomial.mapRingHom_iterate_apply`)
both equal mapping coefficients by `σ ^ l`.

An injective coefficient map detects constant polynomials: `p.map f = C (f a)` exactly when
`p = C a` (`Polynomial.map_eq_C_iff_of_injective`).

An injective coefficient map `f : R →+* S` preserves the multiplicity of every linear factor
`X - C a` (`Polynomial.multiplicity_X_sub_C_map`), in particular of `X`
(`Polynomial.multiplicity_X_map`).

If a coefficient map `f` kills only multiples of `m`, then a polynomial whose image under `f` is
zero is divisible by `C m` (`Polynomial.C_dvd_of_map_eq_zero`). If `f` kills exactly the multiples
of `m`, the converse also holds (`Polynomial.C_dvd_iff_map_hom_eq_zero`).

For a surjective coefficient map `f` whose kernel consists of the multiples of `m`, two polynomials
have coprime images exactly when they satisfy a Bézout relation modulo `m`
(`Polynomial.isCoprime_map_iff_exists_C_dvd`).

For a surjective coefficient map `f` with kernel `I`, the image of `a` divides the image of `b`
exactly when `b` lies in the ideal `(a, I)` (`Polynomial.map_dvd_map_iff_mem_span_sup`).
-/

public section

namespace Polynomial

/-- Raising `Polynomial.mapRingHom σ` to the `l`-th power maps coefficients by `σ ^ l`. -/
theorem mapRingHom_pow {R : Type*} [Semiring R] (σ : R →+* R) (l : ℕ) :
    mapRingHom σ ^ l = mapRingHom (σ ^ l) := by
  induction l with
  | zero => exact RingHom.ext fun f ↦ by simp [RingHom.one_def]
  | succ l ih =>
    exact RingHom.ext fun f ↦ by
      rw [pow_succ', pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, coe_mapRingHom,
        coe_mapRingHom, coe_mapRingHom, Polynomial.map_map, RingHom.mul_def]

/-- Iterating `Polynomial.mapRingHom σ` `l` times maps coefficients by `σ ^ l`. -/
theorem mapRingHom_iterate_apply {R : Type*} [Semiring R] (σ : R →+* R) (l : ℕ) (f : R[X]) :
    (mapRingHom σ)^[l] f = f.map (σ ^ l) := by
  rw [← RingHom.coe_pow, mapRingHom_pow, coe_mapRingHom]

/-- An injective coefficient map detects constant polynomials: `p.map f = C (f a)` exactly when
`p = C a`. -/
theorem map_eq_C_iff_of_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) {p : R[X]} {a : R} :
    p.map f = C (f a) ↔ p = C a := by
  rw [← map_C, (map_injective f hf).eq_iff]

section Multiplicity

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- An injective coefficient map preserves the multiplicity of the linear factor `X - C a`. -/
theorem multiplicity_X_sub_C_map (hf : Function.Injective f) (p : R[X]) (a : R) :
    multiplicity (X - C (f a)) (p.map f) = multiplicity (X - C a) p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h := eq_rootMultiplicity_map (p := p) hf a
  simpa [rootMultiplicity_eq_multiplicity, hp, Polynomial.map_eq_zero_iff hf, eq_comm] using h

/-- An injective coefficient map preserves the multiplicity of `X`. -/
theorem multiplicity_X_map (hf : Function.Injective f) (p : R[X]) :
    multiplicity (X : S[X]) (p.map f) = multiplicity X p := by
  simpa using multiplicity_X_sub_C_map hf p 0

end Multiplicity

/-- If every element of the kernel of `f : R →+* S` is divisible by `m`, then every polynomial
killed by `f` coefficientwise is divisible by `C m`. -/
theorem C_dvd_of_map_eq_zero {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S} {m : R}
    (hm : ∀ a, f a = 0 → m ∣ a) {p : R[X]} (hp : p.map f = 0) : C m ∣ p :=
  (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ hm _ (by rw [← coeff_map, hp, coeff_zero])

/-- If the kernel of `f : R →+* S` consists of the multiples of `m`, then the polynomials killed by
`f` coefficientwise are the multiples of `C m`. This is the analogue for `Polynomial` of
`MvPolynomial.C_dvd_iff_map_hom_eq_zero`. -/
theorem C_dvd_iff_map_hom_eq_zero {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S} {m : R}
    (hm : ∀ a, f a = 0 ↔ m ∣ a) {p : R[X]} : C m ∣ p ↔ p.map f = 0 := by
  refine ⟨?_, C_dvd_of_map_eq_zero fun a ↦ (hm a).mp⟩
  rintro ⟨q, rfl⟩
  simp [(hm m).mpr dvd_rfl]

/-- Let `f : R →+* S` be surjective, with the multiples of `m` as its kernel. The images of `g` and
`h` in `S[X]` are coprime exactly when `s g + t h ≡ 1` modulo `m` for some `s` and `t`. -/
theorem isCoprime_map_iff_exists_C_dvd {R S : Type*} [Ring R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) {m : R} (hm : ∀ a, f a = 0 ↔ m ∣ a) {g h : R[X]} :
    IsCoprime (g.map f) (h.map f) ↔ ∃ s t : R[X], C m ∣ s * g + t * h - 1 := by
  have hdvd (p : R[X]) : C m ∣ p - 1 ↔ p.map f = 1 := by
    rw [C_dvd_iff_map_hom_eq_zero hm, Polynomial.map_sub, Polynomial.map_one, sub_eq_zero]
  simp only [IsCoprime, hdvd, Polynomial.map_add, Polynomial.map_mul,
    (map_surjective f hf).exists]

/-- Let `f : R →+* S` be surjective with kernel `I`. The image of `a` divides the image of `b` in
`S[X]` exactly when `b` lies in the ideal `(a, I)` of `R[X]`. -/
theorem map_dvd_map_iff_mem_span_sup {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) {a b : R[X]} :
    a.map f ∣ b.map f ↔ b ∈ Ideal.span {a} ⊔ (RingHom.ker f).map C := by
  rw [← ker_mapRingHom, ← Ideal.comap_map_of_surjective' _ (map_surjective f hf), Ideal.mem_comap,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, coe_mapRingHom]

end Polynomial
