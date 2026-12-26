/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.RingTheory.Henselian.SmoothSection

/-!
# Lifting residue-field points along smooth morphisms over henselian local rings

Let `R` be a henselian local ring with residue field `κ` and `f : X ⟶ Spec R` a smooth morphism.
Every `κ`-point of the special fibre of `f` extends to a section of `f`
(`CommRingCat.exists_lift_localClosedPoint`). More generally, for a smooth morphism `f : X ⟶ Y`
and a morphism `j : Spec R ⟶ Y`, every lift to `X` of the restriction of `j` to `Spec κ` extends to
a lift of `j` (`CommRingCat.exists_lift_localClosedPoint_comp`).

In contrast to the étale case (`CommRingCat.existsUnique_lift_localClosedPoint`), the lift is not
unique: the sections of the affine line over `R` through a given point of its special fibre are
the elements of `R` with a given residue.

## References

* [Stacks Project, Lemma 07M7](https://stacks.math.columbia.edu/tag/07M7)
* A. Grothendieck, *EGA IV₄*, Théorème 18.5.17.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace CommRingCat

/-- **Hensel's lemma for smooth schemes.** Over a henselian local ring `R`, every residue-field
point of a smooth `R`-scheme `X` lifts to a section of `X`. -/
theorem exists_lift_localClosedPoint (R : CommRingCat.{u}) [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [Smooth f]
    (x : Spec (.of (ResidueField R)) ⟶ X) (hx : x ≫ f = localClosedPoint R) :
    ∃ s : Spec R ⟶ X, s ≫ f = 𝟙 _ ∧ localClosedPoint R ≫ s = x := by
  -- The point `x` factors through an affine open `j : Spec B ⟶ X`, and `B` is smooth over `R`.
  obtain ⟨B, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x default) (U := ⊤) (by simp)
  have hxj : Set.range x ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift j x hxj)
  have hψj : Spec.map ψ ≫ j = x := by rw [hψ, IsOpenImmersion.lift_fac]
  have hφψ : φ ≫ ψ = CommRingCat.ofHom (residue R) := Spec.map_injective <| by
    rw [Spec.map_comp, hφ, reassoc_of% hψj, hx, localClosedPoint_def]
  let : Algebra R B := φ.hom.toAlgebra
  have : Algebra.Smooth R B := by
    have : Smooth (Spec.map φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 this
  -- Lift the `R`-algebra map `B → κ` of the point `x` to an `R`-algebra map `B → R`.
  obtain ⟨σ, hσ⟩ := TauCeti.HenselianLocalRing.comp_surjective_of_smooth (R := R) (A := B)
    { toRingHom := ψ.hom, commutes' := fun r ↦ congr($(hφψ).hom r) }
  have hφσ : φ ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext σ.commutes)
  have hσψ : CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom (residue R) = ψ :=
    CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hσ))
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, hφσ, Spec.map_id]
  · rw [localClosedPoint_def, ← Category.assoc, ← Spec.map_comp, hσψ, hψj]

/-- A morphism `j : Spec R ⟶ Y` from the spectrum of a henselian local ring lifts through a smooth
morphism `f : X ⟶ Y` along any point `x` of `X` over `localClosedPoint R ≫ j`. -/
theorem exists_lift_localClosedPoint_comp (R : CommRingCat.{u}) [HenselianLocalRing R]
    {X Y : Scheme.{u}} (j : Spec R ⟶ Y) (f : X ⟶ Y) [Smooth f]
    (x : Spec (.of (ResidueField R)) ⟶ X) (hx : x ≫ f = localClosedPoint R ≫ j) :
    ∃ s : Spec R ⟶ X, s ≫ f = j ∧ localClosedPoint R ≫ s = x := by
  obtain ⟨s, hs, hs'⟩ := R.exists_lift_localClosedPoint (Limits.pullback.snd f j)
    (Limits.pullback.lift x (localClosedPoint R) hx) (Limits.pullback.lift_snd ..)
  refine ⟨s ≫ Limits.pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, Limits.pullback.condition, reassoc_of% hs]
  · rw [reassoc_of% hs', Limits.pullback.lift_fst]

end CommRingCat
