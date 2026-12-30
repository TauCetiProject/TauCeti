/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The Frobenius of an affine scheme

Let `f : A → B` be a homomorphism of rings of characteristic `p`, and let `T` be the pushout
`B ⊗_{A, F_A} A` of `f` along the Frobenius of `A`. The Frobenius twist of `Spec B` over `Spec A`
is `Spec T`, and the relative Frobenius is `Spec` of the homomorphism `T → B`, `b ⊗ a ↦ b ^ p f a`.

For an algebra `R` over a finite field `k` with `q` elements, the `q`-power Frobenius of `Spec R` is
`Spec` of the endomorphism `c ↦ c ^ q` of `R`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {A B T : CommRingCat.{u}} (f : A ⟶ B) {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0)

/-- **The Frobenius twist of an affine scheme** is `Spec` of the pushout along the Frobenius. -/
theorem isPullback_frobenius_Spec {i : B ⟶ T} {j : A ⟶ T}
    (h : IsPushout f (CommRingCat.ofHom (TauCeti.powRingHom A p hA)) i j) :
    IsPullback (Spec.map i) (Spec.map j) (Spec.map f)
      ((Spec A).frobenius p (by simpa using congr((ΓSpecIso A).inv $hA))) := by
  rw [← Spec_map_powRingHom A hA]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h

/-- **The relative Frobenius of an affine scheme** is `Spec` of the homomorphism `φ` from the
pushout given by `b ↦ b ^ p` on `B` and by `f` on `A`. -/
theorem relativeFrobenius_Spec_map {i : B ⟶ T} {j : A ⟶ T}
    (h : IsPushout f (CommRingCat.ofHom (TauCeti.powRingHom A p hA)) i j) {φ : T ⟶ B}
    (hi : i ≫ φ = CommRingCat.ofHom (TauCeti.powRingHom B p (by simpa using congr(f.hom $hA))))
    (hj : j ≫ φ = f) :
    (Spec.map f).relativeFrobenius p (by simpa using congr((ΓSpecIso A).inv $hA)) =
      Spec.map φ ≫ (isPullback_frobenius_Spec f hA h).isoPullback.hom := by
  ext1
  · rw [Hom.relativeFrobenius_fst, Category.assoc, IsPullback.isoPullback_hom_fst, ← Spec.map_comp,
      hi, Spec_map_powRingHom]
  · rw [Hom.relativeFrobenius_snd, Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp,
      hj]

variable {k : Type u} [Field k] [Fintype k] [CharP k p] {a : ℕ} (ha : Nat.card k = p ^ a)
  (R : Type u) [CommRing R] [Algebra k R]

open TauCeti.AlgebraicGeometry in
/-- The `q`-power Frobenius of the spectrum of an algebra `R` over a finite field `k` with `q`
elements is `Spec` of the `q`-power Frobenius of `R`. -/
theorem qPowerFrobeniusOver_eq_specOverMap :
    qPowerFrobeniusOver k a ha (Over.mk (Spec.algebraMap k R)) =
      specOverMap (FiniteField.frobeniusAlgHom k R) := by
  have : IsAffine (Over.mk (Spec.algebraMap k R)).left := inferInstanceAs (IsAffine (Spec _))
  ext1
  rw [qPowerFrobeniusOver_left, specOverMap_left]
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_))
  obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of R)).inv).surjective s
  have h := congr($(ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k R).toRingHom)) r)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FiniteField.frobeniusAlgHom_apply, map_pow,
    ← Nat.card_eq_fintype_card] at h
  exact (qPowerFrobenius_appTop_apply k _ a ha _).trans h

end AlgebraicGeometry.Scheme
