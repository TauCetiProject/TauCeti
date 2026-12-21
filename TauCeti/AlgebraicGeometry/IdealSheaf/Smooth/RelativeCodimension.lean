/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Smooth relative codimension of closed subschemes

A closed subscheme smooth over a base has smooth relative codimension `k` when the smooth
relative dimensions of the ambient scheme and the closed subscheme differ by `k` near each
point of the closed subscheme. This describes the strata of a relatively transverse family.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S) (k : ℕ)

/-- The closed subscheme of `I` is smooth over `S` of relative codimension `k` if, near each of
its points, both the ambient scheme and the closed subscheme are smooth over `S` with relative
dimensions differing by `k`. -/
def IsSmoothOfRelativeCodimension : Prop :=
  Smooth (I.subschemeι ≫ f) ∧
  ∀ y : I.subscheme, ∃ (U : X.Opens) (n m : ℕ),
    I.subschemeι y ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f) ∧
    SmoothOfRelativeDimension m ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι ≫ f) ∧ n = m + k

/-- Smooth relative codimension is expressed by smoothness of the closed subscheme over the
base and the difference of the two relative dimensions near each of its points. -/
theorem isSmoothOfRelativeCodimension_iff :
    I.IsSmoothOfRelativeCodimension f k ↔
      Smooth (I.subschemeι ≫ f) ∧
      ∀ y : I.subscheme, ∃ (U : X.Opens) (n m : ℕ),
        I.subschemeι y ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι ≫ f) ∧ n = m + k :=
  Iff.rfl

/-- Given smooth ambient and closed subschemes, a dimension difference of `k` for smooth
open neighbourhoods of each point gives smooth relative codimension `k`. -/
theorem isSmoothOfRelativeCodimension_of_local_dimensions {X S : Scheme.{u}}
    (I : X.IdealSheafData) (f : X ⟶ S) [Smooth f] [Smooth (I.subschemeι ≫ f)] {k : ℕ}
    (hdim : ∀ (y : I.subscheme) (U₁ : X.Opens) (V₁ : I.subscheme.Opens) (n m : ℕ),
      I.subschemeι y ∈ U₁ → y ∈ V₁ →
      SmoothOfRelativeDimension n (U₁.ι ≫ f) →
      SmoothOfRelativeDimension m (V₁.ι ≫ I.subschemeι ≫ f) → n = m + k) :
    I.IsSmoothOfRelativeCodimension f k := by
  refine ⟨‹_›, fun y ↦ ?_⟩
  obtain ⟨U₁, n, hyU₁, hn⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (I.subschemeι y)
  obtain ⟨V₁, m, hyV₁, hm⟩ :=
    (I.subschemeι ≫ f).exists_smoothOfRelativeDimension_ι_comp_of_smooth y
  let hf := I.subschemeι.isClosedEmbedding.isInducing
  let U₂ := hf.functorObj V₁
  have hyU₂ : I.subschemeι y ∈ U₂ := (hf.mem_functorObj_iff V₁).mpr hyV₁
  refine ⟨U₁ ⊓ U₂, n, m, ⟨hyU₁, hyU₂⟩, ?_, ?_, hdim y U₁ V₁ n m hyU₁ hyV₁ hn hm⟩
  · exact IsZariskiLocalAtSource.ι_comp_of_le hn inf_le_left
  · exact IsZariskiLocalAtSource.ι_comp_of_le hm (hf.le_functorObj_iff.mp inf_le_right)

private theorem exists_smoothOfRelativeDimension_etale_image {Y : Scheme.{u}}
    (u : Y ⟶ X) [Etale u] (W : Y.Opens) (f : X ⟶ S) {d : ℕ}
    (hdW : SmoothOfRelativeDimension d (W.ι ≫ u ≫ f)) :
    ∃ U : X.Opens, (U : Set X) = Set.range (W.ι ≫ u) ∧
      SmoothOfRelativeDimension d (U.ι ≫ f) := by
  let g := W.ι ≫ u
  have : Etale g := inferInstanceAs (Etale (W.ι ≫ u))
  let U : X.Opens := ⟨Set.range g, g.isOpenMap.isOpen_range⟩
  have h : W ≤ u ⁻¹ᵁ U := fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  let p := u.resLE U W h
  have : Etale p := inferInstanceAs (Etale (u.resLE U W h))
  have : Surjective p := ⟨fun z ↦ by
    obtain ⟨w, hw⟩ : z.val ∈ Set.range g := z.property
    exact ⟨w, Subtype.ext ((u.coe_resLE_apply h w).trans hw)⟩⟩
  have hd : SmoothOfRelativeDimension d (p ≫ U.ι ≫ f) := by
    rw [← Category.assoc, u.resLE_comp_ι h, Category.assoc]
    exact hdW
  have : Smooth (p ≫ U.ι ≫ f) := SmoothOfRelativeDimension.smooth d _
  have : LocallyOfFinitePresentation (U.ι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective p (U.ι ≫ f)
  have : SmoothOfRelativeDimension (0 + d) (p ≫ U.ι ≫ f) := by rwa [zero_add]
  exact ⟨U, rfl, SmoothOfRelativeDimension.of_comp_surjective (m := 0) p (U.ι ≫ f)⟩

/-- Relative codimension descends through a commuting square with an étale map of
ambient schemes and a surjective étale map of closed subschemes. -/
theorem isSmoothOfRelativeCodimension_of_etale
    {Y : Scheme.{u}} (I : X.IdealSheafData) {J : Y.IdealSheafData} {f : X ⟶ S}
    {n : ℕ} (u : Y ⟶ X) [Etale u] (v : J.subscheme ⟶ I.subscheme) [Etale v] [Surjective v]
    (hw : J.subschemeι ≫ u = v ≫ I.subschemeι)
    (hI : J.IsSmoothOfRelativeCodimension (u ≫ f) n) :
    I.IsSmoothOfRelativeCodimension f n := by
  obtain ⟨hs, hdim⟩ := (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mp hI
  have hcomp : v ≫ I.subschemeι ≫ f = J.subschemeι ≫ u ≫ f := by
    rw [← Category.assoc, ← hw, Category.assoc]
  have hcomp_sm : Smooth (v ≫ I.subschemeι ≫ f) := hcomp ▸ hs
  have : LocallyOfFinitePresentation (I.subschemeι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective v (I.subschemeι ≫ f)
  have : Smooth (I.subschemeι ≫ f) := Smooth.of_comp_surjective v (I.subschemeι ≫ f)
  refine ⟨‹Smooth (I.subschemeι ≫ f)›, fun y ↦ ?_⟩
  obtain ⟨y', rfl⟩ := v.surjective y
  obtain ⟨W, d, m, hyW, hdW, hmW, hdm⟩ := hdim y'
  obtain ⟨U, hU, hdU⟩ := exists_smoothOfRelativeDimension_etale_image u W f hdW
  obtain ⟨V, hV, hmV⟩ := exists_smoothOfRelativeDimension_etale_image v
    (J.subschemeι ⁻¹ᵁ W) (I.subschemeι ≫ f) (hcomp ▸ hmW)
  have hyU : I.subschemeι (v y') ∈ U := by
    rw [← SetLike.mem_coe, hU]
    refine ⟨⟨J.subschemeι y', hyW⟩, ?_⟩
    exact congrFun (congrArg (fun q : J.subscheme ⟶ X ↦ (q : J.subscheme → X)) hw) y'
  have hyV : v y' ∈ V := by
    rw [← SetLike.mem_coe, hV]
    exact ⟨⟨y', J.subschemeι.mem_preimage.mpr hyW⟩, rfl⟩
  let hf := I.subschemeι.isClosedEmbedding.isInducing
  let U' := hf.functorObj V
  have hyU' : I.subschemeι (v y') ∈ U' := (hf.mem_functorObj_iff V).mpr hyV
  exact ⟨U ⊓ U', d, m, ⟨hyU, hyU'⟩, IsZariskiLocalAtSource.ι_comp_of_le hdU inf_le_left,
    IsZariskiLocalAtSource.ι_comp_of_le hmV (hf.le_functorObj_iff.mp inf_le_right), hdm⟩

end AlgebraicGeometry.Scheme.IdealSheafData
