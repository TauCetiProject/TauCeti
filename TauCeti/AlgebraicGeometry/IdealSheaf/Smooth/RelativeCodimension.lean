/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Restrict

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
  obtain ⟨U₂s, hU₂o, hU₂pre⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V₁.isOpen
  let U₂ : X.Opens := ⟨U₂s, hU₂o⟩
  have hyU₂ : I.subschemeι y ∈ U₂ := (Set.ext_iff.mp hU₂pre y).mpr hyV₁
  refine ⟨U₁ ⊓ U₂, n, m, ⟨hyU₁, hyU₂⟩, ?_, ?_, hdim y U₁ V₁ n m hyU₁ hyV₁ hn hm⟩
  · exact IsZariskiLocalAtSource.ι_comp_of_le hn inf_le_left
  · have hle : I.subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) ≤ V₁ := fun z hz ↦ (Set.ext_iff.mp hU₂pre z).mp hz.right
    exact IsZariskiLocalAtSource.ι_comp_of_le hm hle

end AlgebraicGeometry.Scheme.IdealSheafData
