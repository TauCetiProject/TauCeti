/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Hom
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Set.Function

/-! # Genuine quotients by translation- and mode-stable ideals -/

/-!
Modified port of VOA/Maintained/Foundations/Commutative/PoissonVertexQuotient.lean
in jcguu95/Lean_VOA,
commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. The source authors are Fedor K. Popov
and Leonardo Rastelli. See their *Vertex Operator Algebras in Lean*, v1.1,
Definition 20.12, printed pages 1040–1041. This contribution was aided by Muse Spark
and Codex; Claude also assisted.
-/
public section

namespace TauCeti.PoissonVertexAlgebra
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {A : Type*} [CommRing A] [Algebra R A]
variable (P : TauCeti.PoissonVertexAlgebra R A) (I : Ideal A)
    (hT : ∀ a ∈ I, P.translation a ∈ I)
    (hL : ∀ n a, a ∈ I → ∀ b, P.mode n a b ∈ I)

include hT hL in
/-- Translation and left-mode stability imply right-mode stability by skew-symmetry. -/
theorem mode_mem_right (n : ℕ) (a b : A) (hb : b ∈ I) : P.mode n a b ∈ I := by
  rw [P.skew]
  refine finsum_induction (fun x : A => x ∈ I) I.zero_mem
    (fun _ _ hx hy => I.add_mem hx hy) ?_
  intro j
  apply (I.restrictScalars R).smul_mem
  apply (I.restrictScalars R).smul_mem
  change ((P.translation.toLinearMap ^ j) (P.mode (n + j) b a)) ∈ I
  have ht : Set.MapsTo P.translation (I : Set A) I := fun x hx => hT x hx
  simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe, SetLike.mem_coe] using
    ht.iterate j (hL (n + j) b hb a)

/-- The true bilinear operations descended through a two-sided mode-stable ideal. -/
def quotientMode (n : ℕ) : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  ((P.mode n).compr₂ (Ideal.Quotient.mkₐ R I).toLinearMap).liftQ₂
    (I.restrictScalars R) (I.restrictScalars R)
    (by
      intro a ha
      apply LinearMap.ext
      intro b
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hL n a ha b))
    (by
      intro b hb
      apply LinearMap.ext
      intro a
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mode_mem_right P I hT hL n a b hb))

@[simp] theorem quotientMode_mk (n : ℕ) (a b : A) :
    quotientMode P I hT hL n (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mkₐ R I (P.mode n a b) := by
  exact LinearMap.liftQ₂_mk _ _ a b

/-- The genuine derivation descended through the stable ideal. -/
def quotientTranslation : Derivation R (A ⧸ I) (A ⧸ I) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective R I)
    (d := P.translation) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (hT a (Ideal.Quotient.eq_zero_iff_mem.mp ha)))

@[simp] theorem quotientTranslation_mk (a : A) :
    quotientTranslation P I hT (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mkₐ R I (P.translation a) := by
  exact Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective R I)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (hT x (Ideal.Quotient.eq_zero_iff_mem.mp hx))) a

/-- Skew-symmetry descends to the genuine quotient modes and translation. -/
theorem quotientMode_skew (n : ℕ) (a b : A ⧸ I) :
    quotientMode P I hT hL n a b = ∑ᶠ j : ℕ,
      algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
        (((quotientTranslation P I hT).toLinearMap ^ j)
          (quotientMode P I hT hL (n + j) b a)) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientMode_mk, P.skew]
  have hfin := P.skew_finiteSupport n b a
  have hm := (Ideal.Quotient.mkₐ R I).toLinearMap.toAddMonoidHom.map_finsum hfin
  change Ideal.Quotient.mkₐ R I (∑ᶠ j : ℕ, _) = _ at hm
  rw [hm]
  apply finsum_congr
  intro j
  change Ideal.Quotient.mkₐ R I (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
    ((P.translation.toLinearMap ^ j) (P.mode (n + j) b a))) = _
  have hmap : ∀ x, Ideal.Quotient.mkₐ R I (P.translation x) =
      quotientTranslation P I hT (Ideal.Quotient.mkₐ R I x) :=
    fun x => by
      simpa only [Ideal.Quotient.mkₐ_eq_mk] using
        (quotientTranslation_mk P I hT x).symm
  have hpow : Ideal.Quotient.mkₐ R I
      ((P.translation.toLinearMap ^ j) (P.mode (n + j) b a)) =
      ((quotientTranslation P I hT).toLinearMap ^ j)
        (Ideal.Quotient.mkₐ R I (P.mode (n + j) b a)) := by
    simpa only [pow_apply_eq_iterate,
      Derivation.coeFn_coe] using
      Function.Semiconj.iterate_right hmap j (P.mode (n + j) b a)
  rw [map_smul, map_smul, quotientMode_mk, hpow]

/-- Every PVA law descends to the actual ideal quotient. -/
@[expose] def quotient : TauCeti.PoissonVertexAlgebra R (A ⧸ I) where
  translation := quotientTranslation P I hT
  mode := quotientMode P I hT hL
  locality a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨N, hN⟩ := P.locality a b
    exact ⟨N, fun n hn => by rw [quotientMode_mk, hN n hn, map_zero]⟩
  translation_left_zero a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientTranslation_mk, quotientMode_mk,
      map_zero] using congrArg (Ideal.Quotient.mkₐ R I) (P.translation_left_zero a b)
  translation_left_succ n a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h := congrArg (Ideal.Quotient.mkₐ R I) (P.translation_left_succ n a b)
    simp only [map_smul] at h
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientTranslation_mk, quotientMode_mk] using h
  translation_mode n a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h := congrArg (Ideal.Quotient.mkₐ R I) (P.translation_mode n a b)
    simp only [map_add] at h
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientTranslation_mk, quotientMode_mk] using h
  leibniz n a b c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, quotientMode_mk, P.leibniz, map_add, map_mul, map_mul,
      quotientMode_mk, quotientMode_mk]
    simp only [Ideal.Quotient.mkₐ_eq_mk]
  skew := quotientMode_skew P I hT hL
  jacobi m n a b c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h := congrArg (Ideal.Quotient.mkₐ R I) (P.jacobi m n a b c)
    simp only [map_sub, map_sum, map_smul] at h
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientMode_mk] using h

/-- The canonical projection to a translation- and product-stable ideal quotient. -/
@[expose] def quotientHom : Hom P (quotient P I hT hL) where
  toAlgHom := Ideal.Quotient.mkₐ R I
  map_translation a := by
    simpa only [quotient, Ideal.Quotient.mkₐ_eq_mk] using (quotientTranslation_mk P I hT a).symm
  map_mode n a b := by
    simpa only [quotient, Ideal.Quotient.mkₐ_eq_mk] using
      (quotientMode_mk P I hT hL n a b).symm

@[simp] theorem quotientHom_apply (a : A) :
    quotientHom P I hT hL a = Ideal.Quotient.mkₐ R I a := rfl

end
end TauCeti.PoissonVertexAlgebra
