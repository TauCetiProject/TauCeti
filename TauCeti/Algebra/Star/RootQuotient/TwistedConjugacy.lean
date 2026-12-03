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
invariant index map `q : unitary A → ι`, the unique unitary root quotients of `z₀ (q ν)` at `ν`
and of `(z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))` at `e ν` form conjugation-equivariant maps
`A_map : unitary A → unitary A` and `B_map : unitary A → unitary B` realizing this twisted-
conjugacy factorization for every `δ` with `SemiconjBy δ (ω ν) ν`.

## Main results

* `Polynomial.IsRootQuotient.mul_twisted_conj_eq`: for `ν * δ = δ * τ ν`, a root quotient `B_val`
  of both `b` and `z₀ * (b.map σ * z)` at `ν` equals `a * (δ * τ B_val * δ⁻¹ * r)`.
* `Polynomial.IsRootQuotient.inv_mul_eq_twisted_conj`: equivalent twisted-conjugacy form
  `r⁻¹ * δ = B_val⁻¹ * (a * δ) * τ B_val`.
* `Polynomial.IsRootQuotient.exists_conj_equivariant_twisted_conj`: constructs conjugation-
  equivariant unitary root-quotient maps `A_map` and `B_map` realizing the factorization across
  `e : A →+* B`.

## Provenance

Adapted and generalized from `New.exists_isRootQuotient_of_isNormRoot` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from rational and finite-adelic unitary
matrices over a CM field to arbitrary star algebras.
-/

public section

open Polynomial

namespace Polynomial.IsRootQuotient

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
  simpa only [Submonoid.coe_mul, Unitary.coe_map, StarMonoidHom.coe_mk, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, ← Unitary.star_eq_inv, Unitary.coe_star] using hprod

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
  nth_rw 1 [← hprod]
  group

end SingleAlgebra

section EquivariantFamily

variable {R A S B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
  [CommSemiring S] [Semiring B] [Algebra S B] [StarRing B]
  {φ : R →+* S} {e : A →+* B} {σ : S →+* S} {τ : B →+* B}

/-- Given a star-preserving `e : A →+* B` covering `φ : R →+* S`, a star-preserving `τ : B →+* B`
covering `σ : S →+* S` compatible with `ω : unitary A →* unitary A`, and polynomial families `z₀`,
`b`, `z` indexed by a conjugacy-invariant `q : unitary A → ι` such that on `C (q ν)` both
`aeval ν (z₀ (q ν))` and `aeval (e ν) ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))` are units
and every root quotient of the product at `e ν` is a root quotient of `b (q ν)`, there exist
conjugation-equivariant `A_map : unitary A → unitary A` and `B_map : unitary A → unitary B`
sending each `ν` with `C (q ν)` to the unitary root quotients of `z₀ (q ν)` at `ν` and of
`(z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))` at `e ν`, respectively, and realizing the
twisted-conjugacy factorization whenever `SemiconjBy δ (ω ν) ν`. -/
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
  let eU : unitary A →* unitary B := (Unitary.map ⟨e.toMonoidHom, he_star⟩).toMonoidHom
  have heU (x : unitary A) : (eU x : B) = e x := rfl
  choose! A_map hA hA_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (hz₀_unit ν hν)
  choose! B_map hB hB_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (x := (eU ν : B)) (hx_unit ν hν)
  refine ⟨A_map, B_map, fun ν hν ↦ ⟨hA ν hν, hB ν hν⟩, fun {ν ν'} g hν hg ↦ ?_,
    fun {ν δ} hν hδ ↦ ?_⟩
  · have hq_eq : q ν = q ν' := hq hg
    have hν' : C (q ν') := hq_eq ▸ hν
    refine ⟨hν', (hA_uniq ν' hν' (g * A_map ν * g⁻¹) ?_).symm,
      (hB_uniq ν' hν' (eU g * B_map ν * (eU g)⁻¹) ?_).symm⟩
    · have hconj : (ν' : A) * g = g * ν := by
        simpa only [Submonoid.coe_mul] using congrArg Subtype.val hg.eq.symm
      simpa only [← hq_eq, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] using
        (hA ν hν).conj hconj
    · have hconj : (eU ν' : B) * eU g = eU g * eU ν := by
        simpa only [Submonoid.coe_mul] using congrArg Subtype.val (hg.map eU).eq.symm
      simpa only [← hq_eq, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] using
        (hB ν hν).conj hconj
  · have hmul_unit : IsUnit (aeval (e ν : B) ((z₀ (q ν)).map φ) *
        (aeval (e ν : B) ((b (q ν)).map σ) * aeval (e ν : B) (z (q ν)))) := by
      simpa only [map_mul] using hx_unit ν hν
    have hcomm₁ : Commute (aeval (e ν : B) ((z₀ (q ν)).map φ))
        (aeval (e ν : B) ((b (q ν)).map σ) * aeval (e ν : B) (z (q ν))) := by
      rw [← map_mul]; exact (Commute.all _ _).map (aeval (e ν : B))
    have hcomm₂ : Commute (aeval (e ν : B) ((b (q ν)).map σ)) (aeval (e ν : B) (z (q ν))) :=
      (Commute.all _ _).map (aeval (e ν : B))
    have hz_unit : IsUnit (aeval (eU ν : B) (z (q ν))) :=
      (hcomm₂.isUnit_mul_iff.mp (hcomm₁.isUnit_mul_iff.mp hmul_unit).right).right
    obtain ⟨r, hr, -⟩ := existsUnique_isRootQuotient hz_unit
    have hcomm_ν : (eU ν : B) * eU δ = eU δ * τ (eU ν) := by
      have h1 := congrArg eU hδ.eq.symm
      simp only [map_mul, eU, StarMonoidHom.coe_toMonoidHom, he_ω] at h1
      simpa only [Submonoid.coe_mul, Unitary.coe_map, StarMonoidHom.coe_mk,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, heU] using congrArg Subtype.val h1
    refine ⟨r, hz_unit, hr, ?_⟩
    have hfac := inv_mul_eq_twisted_conj (a := eU (A_map ν)) hτ hτ_star hcomm_ν
      ((hA ν hν).map he he_star) (hB ν hν) (hx_le ν hν _ (hB ν hν)) hr (hx_unit ν hν)
    simpa only [eU, map_mul, StarMonoidHom.coe_toMonoidHom] using hfac

end EquivariantFamily

end Polynomial.IsRootQuotient
