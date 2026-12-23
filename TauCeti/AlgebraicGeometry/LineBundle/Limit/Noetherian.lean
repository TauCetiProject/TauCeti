/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Noetherian models of proper families with a line-bundle class

A proper family `f : X ⟶ S` of finite presentation over an affine scheme is the base change of a
proper family over a Noetherian affine scheme
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_finitePresentation_of_isProper`). A
line-bundle class on `X` need not come from that model, but it does after replacing the Noetherian
base by an affine scheme of finite type over it. So statements about line bundles on proper families
over an arbitrary base reduce to a Noetherian base.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_noetherian_lineBundleClass_pullback_eq`: a
  Noetherian model of `f` carrying a class that pulls back to a given class on `X`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Noetherian models with a line-bundle class.** A proper family of finite presentation over an
affine scheme, with a line-bundle class on its source, is the base change of a proper family over a
Noetherian affine scheme, and the class is pulled back from the source of that family. -/
theorem exists_isPullback_over_noetherian_lineBundleClass_pullback_eq {X S : Scheme.{u}}
    [IsAffine S] (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f] (a : LineBundleClass X) :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : IsNoetherian S₀) (X₀ : Scheme.{u})
      (_ : IsNoetherian X₀) (f₀ : X₀ ⟶ S₀) (_ : IsProper f₀) (_ : LocallyOfFinitePresentation f₀)
      (h : X ⟶ X₀) (q : S ⟶ S₀) (b : LineBundleClass X₀),
      IsPullback h f f₀ q ∧ LineBundleClass.pullback h b = a := by
  obtain ⟨T, _, _, _, Y, _, g, _, _, p, r, H⟩ :=
    f.exists_isPullback_over_finitePresentation_of_isProper
  -- Descend the class along the affine morphism `r : S ⟶ T` to a stage `U` of finite type over `T`.
  let e : X ≅ pullback r g := H.flip.isoPullback
  obtain ⟨U, _, _, ι, b, hb⟩ :=
    exists_lineBundleClass_pullback_finiteType g r (LineBundleClass.pullback e.inv a)
  have : IsAffine U.left := isAffine_of_isAffineHom U.hom
  have : IsNoetherian U.left := isNoetherian_of_finiteType U.hom
  let m := ((Over.pullback g).map ι).left
  have hfst : m ≫ pullback.fst U.hom g = pullback.fst r g ≫ ι.left := by simp [m]
  have hsnd : m ≫ pullback.snd U.hom g = pullback.snd r g := by simp [m]
  refine ⟨U.left, ‹_›, ‹_›, pullback U.hom g, isNoetherian_of_finiteType (pullback.fst U.hom g),
    pullback.fst U.hom g, inferInstance, inferInstance, e.hom ≫ m, ι.left, b, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := pullback.snd U.hom g) (v₁₃ := g) (h₂₂ := U.hom) ?_ ?_
      (IsPullback.of_hasPullback _ _).flip
    · have hr : ι.left ≫ U.hom = r := Over.w ι
      rwa [Category.assoc, hsnd, H.flip.isoPullback_hom_snd, hr]
    · rw [Category.assoc, hfst, H.flip.isoPullback_hom_fst_assoc]
  · rw [← LineBundleClass.pullback_comp, hb, LineBundleClass.pullback_comp, e.hom_inv_id,
      LineBundleClass.pullback_id]

end AlgebraicGeometry.Scheme.Hom
