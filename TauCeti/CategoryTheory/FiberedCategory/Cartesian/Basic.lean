/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.CategoryTheory.FiberedCategory.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# Basic lemmas on cartesian and cocartesian morphisms

Given a strictly commuting square `w : F ⋙ q = p ⋙ f` of functors, when `F` is full and
faithful and `f` is faithful, `F` reflects cartesian (`IsCartesian.of_map_of_comp_eq`) and
strongly cartesian (`IsStronglyCartesian.of_map_of_comp_eq`) morphisms. When `Fiber.mapSquare w R`
is also essentially surjective, `F` preserves and reflects cartesian morphisms over `R`
(`IsCartesian.map_of_comp_eq`, `IsCartesian.map_of_comp_eq_iff`), and when `F` is also
essentially surjective and `f` is full, `F` preserves and reflects strongly cartesian morphisms
(`IsStronglyCartesian.map_of_comp_eq`, `IsStronglyCartesian.map_of_comp_eq_iff`).

Being cocartesian over a morphism `u` of the base is unchanged by composing `u` with an equality of
objects (`isCocartesian_eqToHom_comp_iff`).

A morphism `φ` is strongly cocartesian over `p.map φ` exactly when the morphisms out of its target
are the pairs of a morphism out of its source and a compatible morphism of the base
(`isStronglyCocartesian_map_iff`).

If `ψ` is strongly cartesian over its image, a factorization of `p.map φ` through `p.map ψ` lifts to
a factorization of `φ` through `ψ` (`IsStronglyCartesian.exists_map_eq_comp_eq`).
-/

public section

open CategoryTheory Category IsHomLift

namespace CategoryTheory.Functor

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}

/-- Being cocartesian over `u` is unchanged by composing `u` with an equality of objects of `𝒮`. -/
@[simp]
lemma isCocartesian_eqToHom_comp_iff {R' R S : 𝒮} {a b : 𝒳} (h : R' = R) (u : R ⟶ S) (φ : a ⟶ b) :
    IsCocartesian p (eqToHom h ≫ u) φ ↔ IsCocartesian p u φ := by
  subst h
  simp

/-- A morphism `φ : a ⟶ b` is strongly cocartesian over its image `p.map φ` exactly when every
`φ' : a ⟶ b'` whose image factors as `p.map φ ≫ g` factors as `φ ≫ χ` for a unique lift `χ` of
`g`. -/
lemma isStronglyCocartesian_map_iff {a b : 𝒳} {φ : a ⟶ b} :
    p.IsStronglyCocartesian (p.map φ) φ ↔
      ∀ ⦃b' : 𝒳⦄ (g : p.obj b ⟶ p.obj b') (φ' : a ⟶ b'), p.map φ' = p.map φ ≫ g →
        ∃! χ : b ⟶ b', p.map χ = g ∧ φ ≫ χ = φ' := by
  simp only [← isHomLift_iff_map_eq]
  exact ⟨fun h _ _ _ _ ↦ h.universal_property' _ _,
    fun h ↦ { universal_property' g φ' hφ' := h g φ' hφ' }⟩

variable (p) in
/-- If `ψ` is strongly cartesian over its image, a factorization of `p.map φ` through `p.map ψ`
lifts to a factorization of `φ` through `ψ`. -/
lemma IsStronglyCartesian.exists_map_eq_comp_eq {x y z : 𝒳} (φ : x ⟶ z) (ψ : y ⟶ z)
    [p.IsStronglyCartesian (p.map ψ) ψ] (g : p.obj x ⟶ p.obj y) (h : g ≫ p.map ψ = p.map φ) :
    ∃ χ : x ⟶ y, p.map χ = g ∧ χ ≫ ψ = φ :=
  ⟨IsStronglyCartesian.map p (p.map ψ) ψ h.symm φ,
    (IsHomLift.eq_of_isHomLift p g _).symm, IsStronglyCartesian.fac p (p.map ψ) ψ h.symm φ⟩

/-- When `F` and `f` are faithful and `F` is full, a commuting square reflects cartesian
morphisms. -/
lemma IsCartesian.of_map_of_comp_eq [F.Full] [F.Faithful] [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ]
    [q.IsCartesian (f.map u) (F.map φ)] : p.IsCartesian u φ where
  universal_property {a'} φ' hφ' := by
    have : q.IsHomLift (f.map u) (F.map φ') := IsHomLift.map_of_comp_eq w u φ'
    let χ := IsCartesian.map q (f.map u) (F.map φ) (F.map φ')
    have : q.IsHomLift (f.map (𝟙 R)) (F.map (F.preimage χ)) := by
      simpa using (inferInstance : q.IsHomLift (𝟙 (f.obj R)) χ)
    have hlift : p.IsHomLift (𝟙 R) (F.preimage χ) :=
      IsHomLift.of_map_of_comp_eq w (𝟙 R) (F.preimage χ)
        (IsHomLift.domain_eq p u φ') (IsHomLift.domain_eq p u φ)
    refine ⟨F.preimage χ, ⟨hlift, F.map_injective (by simp [χ])⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    apply F.map_injective
    have : q.IsHomLift (𝟙 (f.obj R)) (F.map τ) := IsHomLift.map_lift_id_of_comp_eq w τ
    have huniq := IsCartesian.map_uniq q (f.map u) (F.map φ) (F.map φ') (F.map τ)
      (by rw [← F.map_comp, hτ₂])
    simpa [χ] using huniq

/-- When `F` is full and faithful, `f` is faithful, and `Fiber.mapSquare w R` is essentially
surjective, a commuting square preserves cartesian morphisms over `u : R ⟶ S`. -/
lemma IsCartesian.map_of_comp_eq [F.Full] [F.Faithful] [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ]
    [(Fiber.mapSquare w R).EssSurj] : q.IsCartesian (f.map u) (F.map φ) where
  toIsHomLift := IsHomLift.map_of_comp_eq w u φ
  universal_property {c} ψ hψ := by
    let c_fib : Fiber q (f.obj R) := Fiber.mk (IsHomLift.domain_eq q (f.map u) ψ)
    let a'_fib : Fiber p R := (Fiber.mapSquare w R).objPreimage c_fib
    let i : F.obj a'_fib.val ≅ c :=
      Fiber.fiberInclusion.mapIso ((Fiber.mapSquare w R).objObjPreimageIso c_fib)
    have hi_lift : q.IsHomLift (𝟙 (f.obj R)) i.hom :=
      ((Fiber.mapSquare w R).objObjPreimageIso c_fib).hom.property
    let ψ' : a'_fib.val ⟶ b := F.preimage (i.hom ≫ ψ)
    have hψ' : F.map ψ' = i.hom ≫ ψ := F.map_preimage (i.hom ≫ ψ)
    have hq_ψ' : q.IsHomLift (f.map u) (F.map ψ') := by
      have hcomp : q.IsHomLift (𝟙 (f.obj R) ≫ f.map u) (i.hom ≫ ψ) := inferInstance
      simpa [hψ'] using hcomp
    have hp_ψ' : p.IsHomLift u ψ' :=
      IsHomLift.of_map_of_comp_eq w u ψ' a'_fib.property (IsHomLift.codomain_eq p u φ)
    let χ₀ : a'_fib.val ⟶ a := IsCartesian.map p u φ ψ'
    have hq_χ₀ : q.IsHomLift (f.map (𝟙 R)) (F.map χ₀) :=
      IsHomLift.map_of_comp_eq w (𝟙 R) χ₀
    have hq_inv : q.IsHomLift (𝟙 (f.obj R)) i.inv := by
      have : q.IsHomLift (Iso.refl (f.obj R)).hom i.hom := hi_lift
      exact IsHomLift.inv_lift_inv q (Iso.refl (f.obj R)) i
    have hχlift : q.IsHomLift (𝟙 (f.obj R)) (i.inv ≫ F.map χ₀) := by
      have hcomp : q.IsHomLift (𝟙 (f.obj R) ≫ f.map (𝟙 R)) (i.inv ≫ F.map χ₀) := inferInstance
      simpa using hcomp
    have hχfac : (i.inv ≫ F.map χ₀) ≫ F.map φ = ψ := by
      have hfac : F.map χ₀ ≫ F.map φ = i.hom ≫ ψ := by
        rw [← F.map_comp, IsCartesian.fac p u φ ψ', hψ']
      simp [assoc, hfac]
    refine ⟨i.inv ≫ F.map χ₀, ⟨hχlift, hχfac⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    let τ' : a'_fib.val ⟶ a := F.preimage (i.hom ≫ τ)
    have hτ' : F.map τ' = i.hom ≫ τ := F.map_preimage (i.hom ≫ τ)
    have hq_τ' : q.IsHomLift (f.map (𝟙 R)) (F.map τ') := by
      have hcomp : q.IsHomLift (𝟙 (f.obj R) ≫ 𝟙 (f.obj R)) (i.hom ≫ τ) := inferInstance
      simpa [hτ'] using hcomp
    have hp_τ' : p.IsHomLift (𝟙 R) τ' :=
      IsHomLift.of_map_of_comp_eq w (𝟙 R) τ' a'_fib.property (IsHomLift.domain_eq p u φ)
    have huniq : τ' = χ₀ :=
      IsCartesian.map_uniq p u φ ψ' τ'
        (F.map_injective (by simp [F.map_comp, hτ', assoc, hτ₂, hψ']))
    simpa [hτ'] using congrArg (fun k => i.inv ≫ F.map k) huniq

/-- When `F` is full and faithful, `f` is faithful, and `Fiber.mapSquare w R` is essentially
surjective, a commuting square preserves and reflects cartesian morphisms over `u : R ⟶ S`. -/
lemma IsCartesian.map_of_comp_eq_iff [F.Full] [F.Faithful] [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ]
    [(Fiber.mapSquare w R).EssSurj] : q.IsCartesian (f.map u) (F.map φ) ↔ p.IsCartesian u φ :=
  ⟨fun _ => IsCartesian.of_map_of_comp_eq w u φ, fun _ => IsCartesian.map_of_comp_eq w u φ⟩

/-- When `F` and `f` are faithful and `F` is full, a commuting square reflects strongly cartesian
morphisms. -/
lemma IsStronglyCartesian.of_map_of_comp_eq [F.Full] [F.Faithful] [f.Faithful]
    (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ]
    [q.IsStronglyCartesian (f.map u) (F.map φ)] : p.IsStronglyCartesian u φ where
  universal_property' {a'} g φ' hφ' := by
    have : q.IsHomLift (f.map g ≫ f.map u) (F.map φ') := by
      rw [← f.map_comp]
      exact IsHomLift.map_of_comp_eq w (g ≫ u) φ'
    let χ := IsStronglyCartesian.map q (f.map u) (F.map φ) (f' := f.map g ≫ f.map u) rfl (F.map φ')
    have : q.IsHomLift (f.map g) (F.map (F.preimage χ)) := by
      simpa using (inferInstance : q.IsHomLift (f.map g) χ)
    have hlift : p.IsHomLift g (F.preimage χ) :=
      IsHomLift.of_map_of_comp_eq w g (F.preimage χ) rfl (IsHomLift.domain_eq p u φ)
    refine ⟨F.preimage χ, ⟨hlift, F.map_injective (by simp [χ])⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    apply F.map_injective
    have : q.IsHomLift (f.map g) (F.map τ) := IsHomLift.map_of_comp_eq w g τ
    have huniq := IsStronglyCartesian.map_uniq q (f.map u) (F.map φ) (g := f.map g) rfl
      (F.map φ') (F.map τ) (by rw [← F.map_comp, hτ₂])
    simpa [χ] using huniq

/-- When `F` is full, faithful, and essentially surjective and `f` is full and faithful, a
commuting square preserves strongly cartesian morphisms. -/
lemma IsStronglyCartesian.map_of_comp_eq [F.Full] [F.Faithful] [F.EssSurj] [f.Full] [f.Faithful]
    (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b)
    [p.IsStronglyCartesian u φ] : q.IsStronglyCartesian (f.map u) (F.map φ) where
  toIsHomLift := IsHomLift.map_of_comp_eq w u φ
  universal_property' {c} g ψ hψ := by
    let a' : 𝒳 := F.objPreimage c
    let i : F.obj a' ≅ c := F.objObjPreimageIso c
    let g₀ : f.obj (p.obj a') ⟶ f.obj R := eqToHom (Functor.congr_obj w a').symm ≫ q.map i.hom ≫ g
    let g' : p.obj a' ⟶ R := f.preimage g₀
    have hg' : f.map g' = g₀ := f.map_preimage g₀
    let ψ' : a' ⟶ b := F.preimage (i.hom ≫ ψ)
    have hψ' : F.map ψ' = i.hom ≫ ψ := F.map_preimage (i.hom ≫ ψ)
    have hq_i : q.IsHomLift (eqToHom (Functor.congr_obj w a').symm ≫ q.map i.hom) i.hom :=
      IsHomLift.of_commsq q _ i.hom (Functor.congr_obj w a') rfl (by simp)
    have hq_ψ' : q.IsHomLift (f.map (g' ≫ u)) (F.map ψ') := by
      have hcomp : q.IsHomLift ((eqToHom (Functor.congr_obj w a').symm ≫ q.map i.hom) ≫
          (g ≫ f.map u)) (i.hom ≫ ψ) := inferInstance
      simpa [f.map_comp, hg', g₀, hψ', assoc] using hcomp
    have hp_ψ' : p.IsHomLift (g' ≫ u) ψ' :=
      IsHomLift.of_map_of_comp_eq w (g' ≫ u) ψ' rfl (IsHomLift.codomain_eq p u φ)
    let χ₀ : a' ⟶ a := IsStronglyCartesian.map p u φ (f' := g' ≫ u) rfl ψ'
    have hq_χ₀ : q.IsHomLift (f.map g') (F.map χ₀) := IsHomLift.map_of_comp_eq w g' χ₀
    have hq_inv : q.IsHomLift (q.map i.inv ≫ eqToHom (Functor.congr_obj w a')) i.inv :=
      IsHomLift.of_commsq q _ i.inv rfl (Functor.congr_obj w a') (by simp)
    have hχlift : q.IsHomLift g (i.inv ≫ F.map χ₀) := by
      have hcomp : q.IsHomLift ((q.map i.inv ≫ eqToHom (Functor.congr_obj w a')) ≫ f.map g')
          (i.inv ≫ F.map χ₀) := inferInstance
      simpa [hg', g₀, assoc, ← q.map_comp_assoc] using hcomp
    have hχfac : (i.inv ≫ F.map χ₀) ≫ F.map φ = ψ := by
      have hfac : F.map χ₀ ≫ F.map φ = i.hom ≫ ψ := by
        rw [← F.map_comp, IsStronglyCartesian.fac p u φ rfl ψ', hψ']
      simp [assoc, hfac]
    refine ⟨i.inv ≫ F.map χ₀, ⟨hχlift, hχfac⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    let τ' : a' ⟶ a := F.preimage (i.hom ≫ τ)
    have hτ' : F.map τ' = i.hom ≫ τ := F.map_preimage (i.hom ≫ τ)
    have hq_τ' : q.IsHomLift (f.map g') (F.map τ') := by
      have hcomp : q.IsHomLift ((eqToHom (Functor.congr_obj w a').symm ≫ q.map i.hom) ≫ g)
          (i.hom ≫ τ) := inferInstance
      simpa [hg', g₀, hτ', assoc] using hcomp
    have hp_τ' : p.IsHomLift g' τ' :=
      IsHomLift.of_map_of_comp_eq w g' τ' rfl (IsHomLift.domain_eq p u φ)
    have huniq : τ' = χ₀ :=
      IsStronglyCartesian.map_uniq p u φ rfl ψ' τ'
        (F.map_injective (by simp [F.map_comp, hτ', assoc, hτ₂, hψ']))
    simpa [hτ'] using congrArg (fun k => i.inv ≫ F.map k) huniq

/-- When `F` is full, faithful, and essentially surjective and `f` is full and faithful, a
commuting square preserves and reflects strongly cartesian morphisms. -/
lemma IsStronglyCartesian.map_of_comp_eq_iff [F.Full] [F.Faithful] [F.EssSurj] [f.Full]
    [f.Faithful] (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b)
    [p.IsHomLift u φ] : q.IsStronglyCartesian (f.map u) (F.map φ) ↔ p.IsStronglyCartesian u φ :=
  ⟨fun _ => IsStronglyCartesian.of_map_of_comp_eq w u φ,
    fun _ => IsStronglyCartesian.map_of_comp_eq w u φ⟩

end CategoryTheory.Functor
