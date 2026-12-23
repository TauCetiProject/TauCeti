/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import TauCeti.AlgebraicGeometry.Morphisms.Immersion

/-!
# Descending morphisms along local sections

A morphism admitting Zariski local sections is a regular epimorphism. A morphism
out of a reduced scheme descends along it if it identifies all field-valued points
in the same fibre.

## Main results

* `Scheme.Hom.epi_of_openCover_sections` and `Scheme.Hom.isRegularEpi_of_openCover_sections`:
  morphisms with local sections are epimorphisms and regular epimorphisms.
* `Scheme.Hom.existsUnique_comp_eq_of_openCover_sections`: descent when the factorizations
  agree on the inverse images of the covering opens.
* `Scheme.Hom.existsUnique_comp_eq_of_openCover_sections_of_field_points`: descent by
  field-valued fibre equality for a reduced source.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u v

variable {X Y Z : Scheme.{u}}

/-- Local sections on an open cover jointly detect equality of morphisms out of the target. -/
theorem epi_of_openCover_sections (p : X ⟶ Y) (𝒰 : Y.OpenCover.{v})
    (s : ∀ i, 𝒰.X i ⟶ X) (hs : ∀ i, s i ≫ p = 𝒰.f i) : Epi p := by
  constructor
  intro Z f g hfg
  apply 𝒰.hom_ext
  intro i
  rw [← hs i, Category.assoc, Category.assoc, hfg]

/-- If a map agrees with the proposed local factorizations on the pulled-back open cover,
the local factorizations glue to a unique factorization. -/
theorem existsUnique_comp_eq_of_openCover_sections (p : X ⟶ Y) (g : X ⟶ Z)
    (𝒰 : Y.OpenCover.{v}) (s : ∀ i, 𝒰.X i ⟶ X) (hs : ∀ i, s i ≫ p = 𝒰.f i)
    (h : ∀ i, pullback.fst p (𝒰.f i) ≫ g = pullback.snd p (𝒰.f i) ≫ s i ≫ g) :
    ∃! d : Y ⟶ Z, p ≫ d = g := by
  let k (i : 𝒰.I₀) := s i ≫ g
  have hk (i j : 𝒰.I₀) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ k i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ k j := by
    let a := pullback.fst (𝒰.f i) (𝒰.f j) ≫ s i
    let b := pullback.snd (𝒰.f i) (𝒰.f j)
    let q : pullback (𝒰.f i) (𝒰.f j) ⟶ pullback p (𝒰.f j) :=
      pullback.lift a b (by simp only [a, b, Category.assoc, hs, pullback.condition])
    calc
      _ = q ≫ pullback.fst p (𝒰.f j) ≫ g := by simp [q, a, k]
      _ = q ≫ pullback.snd p (𝒰.f j) ≫ s j ≫ g := by rw [h]
      _ = _ := by simp [q, b, k]
  let d := 𝒰.glueMorphisms k hk
  have hd (i : 𝒰.I₀) : 𝒰.f i ≫ d = s i ≫ g := 𝒰.ι_glueMorphisms k hk i
  have hfac : p ≫ d = g := by
    apply Cover.hom_ext (𝒰.pullback₁ p)
    -- The pullback cover has the same index type and first pullback projections as its maps.
    change ∀ i : 𝒰.I₀, pullback.fst p (𝒰.f i) ≫ (p ≫ d) = pullback.fst p (𝒰.f i) ≫ g
    intro i
    rw [← Category.assoc, pullback.condition, Category.assoc, hd, h]
  have : Epi p := epi_of_openCover_sections p 𝒰 s hs
  exact ⟨d, hfac, fun d' hd' ↦ (cancel_epi p).mp (hd'.trans hfac.symm)⟩

/-- A morphism admitting Zariski local sections is a regular epimorphism. -/
theorem isRegularEpi_of_openCover_sections (p : X ⟶ Y) (𝒰 : Y.OpenCover.{v})
    (s : ∀ i, 𝒰.X i ⟶ X) (hs : ∀ i, s i ≫ p = 𝒰.f i) : IsRegularEpi p := by
  have : Epi p := epi_of_openCover_sections p 𝒰 s hs
  apply IsRegularEpi.of_epi_of_exists
  intro Z g hg
  apply ExistsUnique.exists
  apply existsUnique_comp_eq_of_openCover_sections p g 𝒰 s hs
  intro i
  let a := pullback.fst p (𝒰.f i)
  let b := pullback.snd p (𝒰.f i)
  let q : pullback p (𝒰.f i) ⟶ pullback p p :=
    pullback.lift a (b ≫ s i) (by simp only [a, b, Category.assoc, hs, pullback.condition])
  calc
    _ = q ≫ pullback.fst p p ≫ g := by simp [q, a]
    _ = q ≫ pullback.snd p p ≫ g := by rw [hg]
    _ = _ := by simp [q, b]

private theorem comp_eq_of_field_points (p : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ (K : Type u) [Field K] (a b : Spec (.of K) ⟶ X),
      a ≫ p = b ≫ p → a ≫ g = b ≫ g)
    {T : Scheme.{u}} [IsReduced T] (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) : a ≫ g = b ≫ g := by
  apply ext_of_forall_fromSpecResidueField_eq
  intro x
  simpa only [Category.assoc] using h (T.residueField x)
    (T.fromSpecResidueField x ≫ a) (T.fromSpecResidueField x ≫ b)
    (by simp only [Category.assoc, hab])

/-- A map from a reduced scheme factors uniquely through a morphism admitting Zariski local
sections if it identifies all field-valued points in the same fibre. -/
theorem existsUnique_comp_eq_of_openCover_sections_of_field_points [IsReduced X]
    (p : X ⟶ Y) (g : X ⟶ Z)
    (𝒰 : Y.OpenCover.{v}) (s : ∀ i, 𝒰.X i ⟶ X) (hs : ∀ i, s i ≫ p = 𝒰.f i)
    (h : ∀ (K : Type u) [Field K] (a b : Spec (.of K) ⟶ X),
      a ≫ p = b ≫ p → a ≫ g = b ≫ g) :
    ∃! d : Y ⟶ Z, p ≫ d = g := by
  apply existsUnique_comp_eq_of_openCover_sections p g 𝒰 s hs
  intro i
  have : IsReduced (pullback p (𝒰.f i)) := isReduced_of_isOpenImmersion (pullback.fst p (𝒰.f i))
  simpa only [Category.assoc] using comp_eq_of_field_points p g h
    (pullback.fst p (𝒰.f i)) (pullback.snd p (𝒰.f i) ≫ s i)
    (by simp only [Category.assoc, hs, pullback.condition])

end AlgebraicGeometry.Scheme.Hom
