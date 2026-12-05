/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.RootQuotient
import Mathlib.Tactic.Group

/-!
# Twisted-conjugacy factorization from root quotients

Let `B` be a star algebra over a commutative semiring `S`, equipped with a star-preserving ring
endomorphism `τ : B →+* B` acting on scalars through `σ : S →+* S`. If `ν, δ ∈ unitary B` satisfy
`ν * δ = δ * τ ν` and `x = z₀ * (b.map σ * z)` evaluates to a unit at `ν`, then any unitary root
quotients `a`, `B_val`, `r` of `z₀`, `x`, `z` at `ν` such that `B_val` is also a root quotient of
`b` at `ν` satisfy `r⁻¹ * δ = B_val⁻¹ * (a * δ) * τ B_val`.

Across a star-preserving homomorphism `e : A →+* B` covering `φ : R →+* S` and a conjugacy-
invariant index map `q : unitary A → ι`, for every `ν` with `C (q ν)` the unique unitary root
quotients of `z₀ (q ν)` at `ν` and of `(z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))` at `e ν`
form maps `A_map : unitary A → unitary A` and `B_map : unitary A → unitary B` that are
conjugation-equivariant on the locus `C (q ν)` and realize this twisted-conjugacy factorization
for every `ν` with `C (q ν)` and every `δ` with `SemiconjBy δ (ω ν) ν`.

## Main results

* `Polynomial.IsRootQuotient.conj_unitary`: unitary conjugation transports a unitary root quotient
  along `SemiconjBy g ν ν'`.
* `Polynomial.IsRootQuotient.mul_twisted_conj_eq`: for `ν * δ = δ * τ ν`, a root quotient `B_val`
  of both `b` and `z₀ * (b.map σ * z)` at `ν` equals `a * (δ * τ B_val * δ⁻¹ * r)`.
* `Polynomial.IsRootQuotient.inv_mul_eq_twisted_conj`: equivalent twisted-conjugacy form
  `r⁻¹ * δ = B_val⁻¹ * (a * δ) * τ B_val`.
* `TauCeti.exists_conj_equivariant_twisted_conj`: constructs unitary root-quotient maps `A_map`
  and `B_map` that are conjugation-equivariant on `C (q ν)` and realize the factorization across
  `e : A →+* B` for every `ν` with `C (q ν)` and `SemiconjBy δ (ω ν) ν`.

## Provenance

Adapted and generalized from `New.exists_isRootQuotient_of_isNormRoot` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from rational and finite-adelic unitary
matrices over a CM field to arbitrary star algebras.
-/

public section

open Polynomial

private theorem coe_unitaryMap {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
    (f : A →+* B) (hf : ∀ y, f (star y) = star (f y)) (u : unitary A) :
    (Unitary.map ⟨f.toMonoidHom, hf⟩ u : B) = f u := by
  simp only [Unitary.coe_map, StarMonoidHom.coe_mk, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

private theorem mul_eq_mul_map_of_semiconjBy
    {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
    {e : A →+* B} (he_star : ∀ y, e (star y) = star (e y))
    {τ : B →+* B} (hτ_star : ∀ y, τ (star y) = star (τ y))
    {ω : unitary A →* unitary A}
    (he_ω : ∀ ν : unitary A,
      Unitary.map ⟨e.toMonoidHom, he_star⟩ (ω ν) =
        Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ (Unitary.map ⟨e.toMonoidHom, he_star⟩ ν))
    {ν δ : unitary A} (hδ : SemiconjBy δ (ω ν) ν) :
    (Unitary.map ⟨e.toMonoidHom, he_star⟩ ν : B) * Unitary.map ⟨e.toMonoidHom, he_star⟩ δ =
      Unitary.map ⟨e.toMonoidHom, he_star⟩ δ * τ (Unitary.map ⟨e.toMonoidHom, he_star⟩ ν) := by
  have h1 : (e ν : B) * e δ = e δ * e (ω ν) := by
    simpa only [Submonoid.coe_mul, map_mul] using congrArg (fun u : unitary A ↦ e u) hδ.eq.symm
  have h2 : e (ω ν : A) = τ (e ν) := by
    simpa only [coe_unitaryMap] using congrArg Subtype.val (he_ω ν)
  simpa only [coe_unitaryMap, h2] using h1

namespace Polynomial.IsRootQuotient

/-- Unitary conjugation transports a unitary root quotient along `SemiconjBy g ν ν'`. -/
theorem conj_unitary {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    {p : R[X]} {g ν ν' a : unitary A} (hg : SemiconjBy g ν ν')
    (ha : IsRootQuotient p (ν : A) a) :
    IsRootQuotient p (ν' : A) ((g * a * g⁻¹ : unitary A) : A) := by
  have hconj : (ν' : A) * g = g * ν := by
    simpa only [Submonoid.coe_mul] using congrArg Subtype.val hg.eq.symm
  simpa only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] using ha.conj hconj

section SingleAlgebra

variable {S B : Type*} [CommSemiring S] [Semiring B] [Algebra S B] [StarRing B]
  {σ : S →+* S} {τ : B →+* B}

/-- If `ν, δ ∈ unitary B` satisfy `ν * δ = δ * τ ν`, `a`, `B_val`, `r ∈ unitary B` are root
quotients of `z₀`, `z₀ * (b.map σ * z)`, and `z` at `ν`, `B_val` is also a root quotient of `b` at
`ν`, and `aeval ν (z₀ * (b.map σ * z))` is a unit, then `a * (δ * τ B_val * δ⁻¹ * r) = B_val`. -/
theorem mul_twisted_conj_eq (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) {z₀ b z : S[X]} {ν δ a B_val r : unitary B}
    (hcomm : (ν : B) * δ = δ * τ ν) (ha : IsRootQuotient z₀ (ν : B) a)
    (hB : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B) B_val)
    (hBb : IsRootQuotient b (ν : B) B_val) (hr : IsRootQuotient z (ν : B) r)
    (hunit : IsUnit (aeval (ν : B) (z₀ * (b.map σ * z)))) :
    a * (δ * Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ B_val * δ⁻¹ * r) = B_val := by
  have hσb : IsRootQuotient (b.map σ) (ν : B) (δ * τ B_val * star (δ : B)) :=
    (hBb.map hτ hτ_star).conj hcomm
  have hprod : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B)
      (a * (δ * τ B_val * star (δ : B) * r)) :=
    ha.mul (hσb.mul hr)
  refine Subtype.ext (eq_of_isUnit hunit ?_ hB)
  simpa only [Submonoid.coe_mul, coe_unitaryMap, ← Unitary.star_eq_inv, Unitary.coe_star]
    using hprod

/-- Twisted-conjugacy form of `Polynomial.IsRootQuotient.mul_twisted_conj_eq`: under the same
hypotheses, `r⁻¹ * δ = B_val⁻¹ * (a * δ) * τ B_val`. -/
theorem inv_mul_eq_twisted_conj (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) {z₀ b z : S[X]} {ν δ a B_val r : unitary B}
    (hcomm : (ν : B) * δ = δ * τ ν) (ha : IsRootQuotient z₀ (ν : B) a)
    (hB : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B) B_val)
    (hBb : IsRootQuotient b (ν : B) B_val) (hr : IsRootQuotient z (ν : B) r)
    (hunit : IsUnit (aeval (ν : B) (z₀ * (b.map σ * z)))) :
    r⁻¹ * δ = B_val⁻¹ * (a * δ) * Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ B_val := by
  have hprod := mul_twisted_conj_eq hτ hτ_star hcomm ha hB hBb hr hunit
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  calc B_val * (r⁻¹ * δ)
      = a * (δ * Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ B_val * δ⁻¹ * r) * (r⁻¹ * δ) :=
        congrArg (· * (r⁻¹ * δ)) hprod.symm
    _ = a * δ * Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ B_val := by group

end SingleAlgebra

end Polynomial.IsRootQuotient

namespace TauCeti

section EquivariantFamily

variable {R A S B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
  [CommSemiring S] [Semiring B] [Algebra S B] [StarRing B]
  {φ : R →+* S} {e : A →+* B} {σ : S →+* S} {τ : B →+* B}

/-- Given a star-preserving `e : A →+* B` covering `φ : R →+* S`, a star-preserving `τ : B →+* B`
covering `σ : S →+* S` compatible with `ω : unitary A →* unitary A`, and polynomial families `z₀`,
`b`, `z` indexed by a conjugacy-invariant `q : unitary A → ι` such that on `C (q ν)` both
`aeval ν (z₀ (q ν))` and `aeval (e ν) ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))` are units
and every root quotient of the product at `e ν` is a root quotient of `b (q ν)`, there exist maps
`A_map : unitary A → unitary A` and `B_map : unitary A → unitary B` sending each `ν` with `C (q ν)`
to the unitary root quotients of `z₀ (q ν)` at `ν` and of
`(z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))` at `e ν`, respectively, equivariant under
conjugation of `ν` with `C (q ν)`. Moreover, for every `ν` with `C (q ν)` and every `δ` with
`SemiconjBy δ (ω ν) ν`, `aeval (e ν) (z (q ν))` is a unit and there is a unitary root quotient `r`
of `z (q ν)` at `e ν` with `r⁻¹ * e δ = (B_map ν)⁻¹ * e (A_map ν * δ) * τ (B_map ν)`. -/
theorem exists_conj_equivariant_twisted_conj
    (he : (algebraMap S B).comp φ = e.comp (algebraMap R A))
    (he_star : ∀ y, e (star y) = star (e y))
    (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) (ω : unitary A →* unitary A)
    (he_ω : ∀ ν : unitary A,
      Unitary.map ⟨e.toMonoidHom, he_star⟩ (ω ν) =
        Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ (Unitary.map ⟨e.toMonoidHom, he_star⟩ ν))
    (q : unitary A → ι) (hq : ∀ {g ν ν' : unitary A}, SemiconjBy g ν ν' → q ν = q ν')
    (C : ι → Prop) (z₀ : ι → R[X]) (b z : ι → S[X])
    (hz₀_unit : ∀ ν : unitary A, C (q ν) → IsUnit (aeval (ν : A) (z₀ (q ν))))
    (hx_unit : ∀ ν : unitary A, C (q ν) →
      IsUnit (aeval (e ν : B) ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))))
    (hx_le : ∀ ν : unitary A, C (q ν) → ∀ a : B,
      IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))) (e ν) a →
        IsRootQuotient (b (q ν)) (e ν) a) :
    ∃ (A_map : unitary A → unitary A) (B_map : unitary A → unitary B),
      (∀ ν : unitary A, C (q ν) →
        IsRootQuotient (z₀ (q ν)) (ν : A) (A_map ν) ∧
        IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))) (e ν) (B_map ν)) ∧
      (∀ {ν ν' : unitary A} (g : unitary A), C (q ν) → SemiconjBy g ν ν' →
        C (q ν') ∧ A_map ν' = g * A_map ν * g⁻¹ ∧
        B_map ν' = Unitary.map ⟨e.toMonoidHom, he_star⟩ g * B_map ν *
          (Unitary.map ⟨e.toMonoidHom, he_star⟩ g)⁻¹) ∧
      ∀ {ν δ : unitary A}, C (q ν) → SemiconjBy δ (ω ν) ν →
        ∃ r : unitary B,
          IsUnit (aeval (e ν : B) (z (q ν))) ∧ IsRootQuotient (z (q ν)) (e ν) r ∧
          r⁻¹ * Unitary.map ⟨e.toMonoidHom, he_star⟩ δ =
            (B_map ν)⁻¹ * Unitary.map ⟨e.toMonoidHom, he_star⟩ (A_map ν * δ) *
              Unitary.map ⟨τ.toMonoidHom, hτ_star⟩ (B_map ν) := by
  classical
  have (ν : unitary A) : IsStarNormal (e ν : B) := by
    rw [← coe_unitaryMap e he_star ν]
    infer_instance
  choose! A_map hA hA_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (hz₀_unit ν hν)
  choose! B_map hB hB_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (hx_unit ν hν)
  refine ⟨A_map, B_map, fun ν hν ↦ ⟨hA ν hν, hB ν hν⟩,
    fun {ν ν'} g hν hg ↦ ?_, fun {ν δ} hν hδ ↦ ?_⟩
  · have hq_eq : q ν = q ν' := hq hg
    have hν' : C (q ν') := by rwa [← hq_eq]
    have hA_conj : IsRootQuotient (z₀ (q ν')) (ν' : A) ((g * A_map ν * g⁻¹ : unitary A) : A) := by
      rw [← hq_eq]
      exact (hA ν hν).conj_unitary hg
    have hB_ν : IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))
        (Unitary.map ⟨e.toMonoidHom, he_star⟩ ν : B) (B_map ν) := by
      rw [coe_unitaryMap]
      exact hB ν hν
    have hB_conj : IsRootQuotient ((z₀ (q ν')).map φ * ((b (q ν')).map σ * z (q ν')))
        (e ν' : B) ((Unitary.map ⟨e.toMonoidHom, he_star⟩ g * B_map ν *
          (Unitary.map ⟨e.toMonoidHom, he_star⟩ g)⁻¹ : unitary B) : B) := by
      rw [← hq_eq, ← coe_unitaryMap e he_star ν']
      exact hB_ν.conj_unitary (hg.map (Unitary.map ⟨e.toMonoidHom, he_star⟩).toMonoidHom)
    exact ⟨hν', (hA_uniq ν' hν' _ hA_conj).symm, (hB_uniq ν' hν' _ hB_conj).symm⟩
  · have hz_unit : IsUnit (aeval (e ν : B) (z (q ν))) :=
      (isUnit_aeval_mul_iff.mp (isUnit_aeval_mul_iff.mp (hx_unit ν hν)).2).2
    obtain ⟨r, hr, -⟩ := existsUnique_isRootQuotient hz_unit
    refine ⟨r, hz_unit, hr, ?_⟩
    have hcomm := mul_eq_mul_map_of_semiconjBy he_star hτ_star he_ω hδ
    have hA_map := (hA ν hν).map he he_star
    have hB_ν := hB ν hν
    have hBb_ν := hx_le ν hν _ hB_ν
    have hx_ν := hx_unit ν hν
    simp only [← coe_unitaryMap e he_star] at hA_map hB_ν hBb_ν hr hx_ν
    have hfac := IsRootQuotient.inv_mul_eq_twisted_conj
      (a := Unitary.map ⟨e.toMonoidHom, he_star⟩ (A_map ν)) hτ hτ_star hcomm
      hA_map hB_ν hBb_ν hr hx_ν
    simpa only [map_mul] using hfac

end EquivariantFamily

end TauCeti
