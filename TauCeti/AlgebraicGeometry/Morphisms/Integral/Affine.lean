/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal

/-!
# Integrality of a morphism of affine schemes, checked on functions

A morphism of affine schemes is integral when the functions upstairs are integral over the functions
downstairs. This file gives two ways to check this on fewer functions, or after pullback. It also
shows that functions on an affine scheme over `Spec R` are integral over `R` when they are pulled
back from a scheme universally closed over `Spec R`.

## Main results

* `AlgebraicGeometry.IsIntegralHom.of_comp_of_appTop_injective`: if `f ≫ g` is integral and
  functions inject along `f`, then `g` is integral.
* `AlgebraicGeometry.IsIntegralHom.of_isPullback_of_isIntegralElem`: a morphism from a fibre product
  `Spec R ×_K Spec T` to `Spec A`, over `Spec R`, is integral as soon as the functions coming from
  `T` are integral over `A`.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_specMap_of_isIntegralHom`: the base change of an
  integral morphism to the spectrum of a ring `R` is the spectrum of an integral `R`-algebra.
* `AlgebraicGeometry.isIntegralElem_of_universallyClosed`: if `Spec A ⟶ Spec C` factors
  through a scheme universally closed over `Spec R`, then the image of `C` in `A` is integral over
  `R`.
-/

public section

open CategoryTheory Limits Polynomial TensorProduct

namespace AlgebraicGeometry

universe u

/-- Let `g : Y ⟶ Z` be a morphism of affine schemes. If the composite of `g` with a morphism
`f : X ⟶ Y` is integral and pullback of global functions along `f` is injective, then `g` is
integral. -/
theorem IsIntegralHom.of_comp_of_appTop_injective {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsAffine Y] [IsAffine Z] (hf : Function.Injective f.appTop)
    [h : IsIntegralHom (f ≫ g)] : IsIntegralHom g := by
  rw [HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)] at h ⊢
  refine ⟨inferInstance, RingHom.IsIntegral.tower_bot _ f.appTop.hom hf ?_⟩
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop]
  exact h.2

/-- Let `X = Spec R ×_K Spec T`, and let `f : X ⟶ Spec A` be a morphism through which the first
projection factors. If the pullback to `X` of every element of `T` is integral over `A`, then `f` is
integral. -/
theorem IsIntegralHom.of_isPullback_of_isIntegralElem
    {K R T A : Type u} [CommRing K] [CommRing R] [CommRing T] [CommRing A] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of R)} {q : X ⟶ Spec (.of T)} {a : Spec (.of R) ⟶ Spec (.of K)}
    {b : Spec (.of T) ⟶ Spec (.of K)} (hX : IsPullback p q a b)
    (f : X ⟶ Spec (.of A)) (r : Spec (.of A) ⟶ Spec (.of R)) (hr : f ≫ r = p)
    (hq : ∀ t, f.specHomRingHom.IsIntegralElem (q.specHomRingHom t)) : IsIntegralHom f := by
  obtain ⟨α, rfl⟩ := Spec.map_surjective a
  obtain ⟨β, rfl⟩ := Spec.map_surjective b
  obtain ⟨ρ, rfl⟩ := Spec.map_surjective r
  algebraize [α.hom, β.hom]
  let e : Spec (.of (R ⊗[K] T)) ≅ X := (pullbackSpecIso K R T).symm ≪≫ hX.isoPullback.symm
  have he₁ : e.hom ≫ p = Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hX.isoPullback_inv_fst]
    exact pullbackSpecIso_inv_fst K R T
  have he₂ : e.hom ≫ q = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[K] R ⊗[K] T).toRingHom) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hX.isoPullback_inv_snd]
    exact pullbackSpecIso_inv_snd K R T
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ f)
  -- the ring map `Γ(X) → R ⊗ T` carrying the pullbacks along `f` and `q` to `φ` and `t ↦ 1 ⊗ t`
  let θ : Γ(X, ⊤) →+* R ⊗[K] T := (e.hom.appTop ≫ (Scheme.ΓSpecIso (.of (R ⊗[K] T))).hom).hom
  have hθ {A' : Type u} [CommRing A'] (g : X ⟶ Spec (.of A')) (ψ : .of A' ⟶ .of (R ⊗[K] T))
      (h : e.hom ≫ g = Spec.map ψ) : θ.comp g.specHomRingHom = ψ.hom := by
    rw [Scheme.Hom.specHomRingHom_def, ← CommRingCat.hom_comp, Category.assoc,
      ← Scheme.Hom.comp_appTop_assoc, h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hint (x : R ⊗[K] T) : φ.hom.IsIntegralElem x := by
    induction x with
    | add x y hx hy => exact hx.add _ hy
    | tmul x t =>
      have h₁ : φ.hom (ρ.hom x) = x ⊗ₜ 1 := by
        have h : Spec.map (ρ ≫ φ) =
            Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
          rw [Spec.map_comp, hφ, Category.assoc, hr, he₁]
        exact congrArg (fun g ↦ g.hom x) (Spec.map_injective h)
      have h₂ : φ.hom.IsIntegralElem (1 ⊗ₜ t) := by
        obtain ⟨P, hP, h⟩ := hq t
        refine ⟨P, hP, ?_⟩
        have ht : θ (q.specHomRingHom t) = 1 ⊗ₜ t := congrArg (· t) (hθ q _ he₂)
        rw [← ht, ← hθ f φ hφ.symm, ← hom_eval₂, h, map_zero]
      have h := (φ.hom.isIntegralElem_map (x := ρ.hom x)).mul _ h₂
      rwa [h₁, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  have : IsIntegralHom (e.hom ≫ f) := by rwa [← hφ, IsIntegralHom.SpecMap_iff]
  rw [← e.inv_hom_id_assoc f]
  infer_instance

/-- The base change of an integral morphism to the spectrum of a ring `R` is the spectrum of an
integral `R`-algebra. -/
theorem Scheme.Hom.exists_isPullback_specMap_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] {R : Type u} [CommRing R] (s : Spec (.of R) ⟶ Y) :
    ∃ (S : CommRingCat.{u}) (ρ : .of R ⟶ S) (i : Spec S ⟶ X),
      ρ.hom.IsIntegral ∧ IsPullback i (Spec.map ρ) f s := by
  have h : IsPullback ((pullback f s).isoSpec.inv ≫ pullback.fst f s)
      (Spec.map (Spec.preimage ((pullback f s).isoSpec.inv ≫ pullback.snd f s))) f s :=
    .of_iso' (.of_hasPullback f s) (pullback f s).isoSpec.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  exact ⟨_, _, _, IsIntegralHom.SpecMap_iff.mp (MorphismProperty.of_isPullback h ‹_›), h⟩

/-- Let `X` be a scheme universally closed over `Spec R`. If a morphism `Spec A ⟶ Spec C` factors
through a morphism `Spec A ⟶ X`, then the elements of `A` coming from `C` are integral over `R`,
where `A` is an `R`-algebra through `Spec A ⟶ X ⟶ Spec R`. -/
theorem isIntegralElem_of_universallyClosed {R A C : CommRingCat.{u}} {X : Scheme.{u}}
    {φ : C ⟶ A} {ψ : R ⟶ A} {p : Spec A ⟶ X} {f : X ⟶ Spec C} (s : X ⟶ Spec R)
    [UniversallyClosed s] (hf : p ≫ f = Spec.map φ) (hs : p ≫ s = Spec.map ψ) (c : C) :
    ψ.hom.IsIntegralElem (φ.hom c) := by
  -- Up to the isomorphism `i : A → Γ(Spec A)`, both ring maps factor through `Γ(X, ⊤)`.
  let i := Scheme.Hom.specHomRingHom (𝟙 (Spec A))
  have hi : Function.Injective i := by
    simp only [i, Scheme.Hom.specHomRingHom_def, Scheme.Hom.id_appTop, Category.comp_id]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1
  have key {B : CommRingCat.{u}} {g : X ⟶ Spec B} {χ : B ⟶ A} (h : p ≫ g = Spec.map χ) :
      p.appTop.hom.comp g.specHomRingHom = i.comp χ.hom := by
    rw [← Scheme.Hom.comp_specHomRingHom, h, ← Scheme.Hom.comp_SpecMap_specHomRingHom,
      Category.id_comp, CommRingCat.ofHom_hom]
  -- The ring `Γ(X, ⊤)` is integral over `R`.
  have hint : s.specHomRingHom.IsIntegral := by
    rw [Scheme.Hom.specHomRingHom_def]
    exact (RingHom.isIntegral_respectsIso.cancel_left_isIso _ _).mpr
      (isIntegral_appTop_of_universallyClosed s)
  obtain ⟨P, hP, h⟩ := (hint (f.specHomRingHom c)).map p.appTop.hom
  refine ⟨P, hP, hi ?_⟩
  rw [map_zero, hom_eval₂, ← key hs, ← h]
  exact congrArg (fun x ↦ eval₂ _ x P) (congr($(key hf) c)).symm

end AlgebraicGeometry
