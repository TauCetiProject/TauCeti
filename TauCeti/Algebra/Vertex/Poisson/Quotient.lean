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

/-!
# Quotients of Poisson vertex algebras by translation- and mode-stable ideals

An ideal stable under translation and under every mode in the first slot is stable in both
slots, and every PVA law descends to the quotient algebra. The projection `quotientHom` is a
PVA homomorphism, and every PVA homomorphism annihilating the ideal factors uniquely through
it (`quotientLift`, `quotientLift_comp_quotientHom`, `eq_quotientLift`).
-/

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
  rw [Submodule.restrictScalars_mem]
  have ht : Set.MapsTo P.translation (I : Set A) I := fun x hx => hT x hx
  simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe, SetLike.mem_coe] using
    ht.iterate j (hL (n + j) b hb a)

/-- The bilinear modes descended to `A ⧸ I`, for an ideal stable under translation and under
every mode in the first slot; stability in the second slot comes from `mode_mem_right`. -/
def quotientMode (n : ℕ) : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  ((P.mode n).compr₂ (Ideal.Quotient.mkₐ R I).toLinearMap).liftQ₂
    (I.restrictScalars R) (I.restrictScalars R)
    (by
      intro a ha
      rw [Submodule.restrictScalars_mem] at ha
      rw [LinearMap.mem_ker]
      ext b
      rw [LinearMap.compr₂_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hL n a ha b)
    (by
      intro b hb
      rw [Submodule.restrictScalars_mem] at hb
      rw [LinearMap.mem_ker]
      ext a
      rw [LinearMap.flip_apply, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact mode_mem_right P I hT hL n a b hb)

/-- The descended modes compute on representatives by the original modes. -/
@[simp] theorem quotientMode_mk (n : ℕ) (a b : A) :
    quotientMode P I hT hL n (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mkₐ R I (P.mode n a b) := by
  -- `quotientMode` is built on `A ⧸ I.restrictScalars R`, whose underlying type and projection
  -- `Submodule.Quotient.mk` are definitionally `A ⧸ I` and `Ideal.Quotient.mk I`; no rewrite
  -- turns one into the other, so `liftQ₂_mk` closes the goal up to this identification.
  exact LinearMap.liftQ₂_mk _ _ a b

include hT in
/-- Translation stability of `I`, stated for the algebra projection. -/
private theorem mkₐ_translation_eq_zero (a : A) (ha : Ideal.Quotient.mkₐ R I a = 0) :
    Ideal.Quotient.mkₐ R I (P.translation a) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
  exact hT a ha

/-- The translation derivation descended to `A ⧸ I`, for a translation-stable ideal. -/
def quotientTranslation : Derivation R (A ⧸ I) (A ⧸ I) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective R I)
    (d := P.translation) (mkₐ_translation_eq_zero P I hT)

/-- The descended translation computes on representatives by the original translation. -/
@[simp] theorem quotientTranslation_mk (a : A) :
    quotientTranslation P I hT (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mkₐ R I (P.translation a) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R I]
  exact Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective R I)
    (mkₐ_translation_eq_zero P I hT) a

/-- Skew-symmetry descends to the genuine quotient modes and translation. -/
theorem quotientMode_skew (n : ℕ) (a b : A ⧸ I) :
    quotientMode P I hT hL n a b = ∑ᶠ j : ℕ,
      algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
        (((quotientTranslation P I hT).toLinearMap ^ j)
          (quotientMode P I hT hL (n + j) b a)) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientMode_mk, ← AlgHom.toLinearMap_apply,
    P.map_skew _ (quotientTranslation P I hT) (fun x ↦ (quotientTranslation_mk P I hT x).symm)]
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, quotientMode_mk]

/-- Every PVA law descends to the actual ideal quotient. -/
def quotient : TauCeti.PoissonVertexAlgebra R (A ⧸ I) where
  translation := quotientTranslation P I hT
  mode := quotientMode P I hT hL
  locality a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨N, hN⟩ := P.locality a b
    exact ⟨N, fun n hn => by rw [quotientMode_mk, hN n hn, map_zero]⟩
  mode_zero_translation_left a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientTranslation_mk, quotientMode_mk,
      map_zero] using congrArg (Ideal.Quotient.mkₐ R I) (P.mode_zero_translation_left a b)
  mode_succ_translation_left n a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h := congrArg (Ideal.Quotient.mkₐ R I) (P.mode_succ_translation_left n a b)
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
    rw [← map_mul (Ideal.Quotient.mk I) b c, quotientMode_mk, P.leibniz]
    simp only [map_add, map_mul, quotientMode_mk, Ideal.Quotient.mkₐ_eq_mk]
  skew := quotientMode_skew P I hT hL
  jacobi m n a b c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h := congrArg (Ideal.Quotient.mkₐ R I) (P.jacobi m n a b c)
    simp only [map_sub, map_sum, map_smul] at h
    simpa only [Ideal.Quotient.mkₐ_eq_mk, quotientMode_mk] using h

/-- The translation of the quotient PVA is the descended translation. -/
@[simp] theorem quotient_translation :
    (quotient P I hT hL).translation = quotientTranslation P I hT :=
  (rfl)

/-- The modes of the quotient PVA are the descended modes. -/
@[simp] theorem quotient_mode (n : ℕ) :
    (quotient P I hT hL).mode n = quotientMode P I hT hL n :=
  (rfl)

/-- The canonical projection to a translation- and product-stable ideal quotient. -/
def quotientHom : Hom P (quotient P I hT hL) where
  toAlgHom := Ideal.Quotient.mkₐ R I
  map_translation a := by
    rw [quotient_translation, Ideal.Quotient.mkₐ_eq_mk, quotientTranslation_mk,
      Ideal.Quotient.mkₐ_eq_mk]
  map_mode n a b := by
    rw [quotient_mode, Ideal.Quotient.mkₐ_eq_mk, quotientMode_mk, Ideal.Quotient.mkₐ_eq_mk]

/-- The projection homomorphism acts by the quotient map. -/
@[simp] theorem quotientHom_apply (a : A) :
    quotientHom P I hT hL a = Ideal.Quotient.mk I a :=
  (rfl)

section Lift

variable {B : Type*} [CommRing B] [Algebra R B] {Q : TauCeti.PoissonVertexAlgebra R B}
    (f : Hom P Q) (hf : ∀ a ∈ I, f a = 0)

private theorem liftₐ_mk (a : A) :
    Ideal.Quotient.liftₐ I f.toAlgHom hf (Ideal.Quotient.mk I a) = f a := by
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I f.toAlgHom hf) a

/-- **The universal property of the quotient.** A PVA homomorphism that annihilates the ideal
factors through the quotient. -/
def quotientLift : Hom (quotient P I hT hL) Q where
  toAlgHom := Ideal.Quotient.liftₐ I f.toAlgHom hf
  map_translation x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotient_translation, quotientTranslation_mk, Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk,
      liftₐ_mk, f.map_translation]
  map_mode n x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [quotient_mode, quotientMode_mk, Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk, liftₐ_mk, liftₐ_mk,
      f.map_mode]

/-- The lift computes on representatives by the original homomorphism. -/
@[simp] theorem quotientLift_mk (a : A) :
    quotientLift P I hT hL f hf (Ideal.Quotient.mk I a) = f a :=
  liftₐ_mk P I f hf a

/-- The lift composed with the projection is the original homomorphism. -/
@[simp] theorem quotientLift_comp_quotientHom :
    (quotientLift P I hT hL f hf).comp (quotientHom P I hT hL) = f := by
  ext a
  rw [Hom.comp_apply, quotientHom_apply, quotientLift_mk]

/-- Homomorphisms out of the quotient agree if they agree after the projection. -/
theorem quotientHom_ext {g h : Hom (quotient P I hT hL) Q}
    (hgh : g.comp (quotientHom P I hT hL) = h.comp (quotientHom P I hT hL)) : g = h := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa only [Hom.comp_apply, quotientHom_apply] using congrArg (fun k : Hom P Q ↦ k a) hgh

/-- **Uniqueness of the factorization.** Any homomorphism out of the quotient whose
composite with the projection is `f` is the lift of `f`. -/
theorem eq_quotientLift {g : Hom (quotient P I hT hL) Q}
    (hg : g.comp (quotientHom P I hT hL) = f) : g = quotientLift P I hT hL f hf :=
  quotientHom_ext P I hT hL (by rw [hg, quotientLift_comp_quotientHom])

end Lift

end
end TauCeti.PoissonVertexAlgebra
