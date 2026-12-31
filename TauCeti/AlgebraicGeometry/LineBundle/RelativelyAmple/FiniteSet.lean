/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Finite sets of points of a family with a relatively ample class

Let `f : X ⟶ S` be a morphism locally of finite type with a relatively ample line-bundle class.
Over an affine open of `S` a power of the ample class immerses `X` into projective space, so a
finite set of points over that affine open has a common affine neighborhood, inside any prescribed
open containing it (`LineBundleClass.IsRelativelyAmple.exists_isAffineOpen_superset`).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f] {a : LineBundleClass X}

/-- If a morphism locally of finite type has a relatively ample line-bundle class, every finite set
of points over an affine open of the target lies in an affine open of the source, inside any
prescribed open containing the set. -/
theorem LineBundleClass.IsRelativelyAmple.exists_isAffineOpen_superset (ha : a.IsRelativelyAmple f)
    {V : S.Opens} (hV : IsAffineOpen V) {A : Set X} (hA : A.Finite) (hAV : A ⊆ f ⁻¹ᵁ V)
    {W : X.Opens} (hAW : A ⊆ W) : ∃ U : X.Opens, IsAffineOpen U ∧ A ⊆ U ∧ U ≤ W := by
  let _ := f.preimageOverAffineOpen hV
  have : LocallyOfFiniteType ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))) := by
    rw [f.preimageOverAffineOpen_over hV]
    infer_instance
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback (f ⁻¹ᵁ V).ι a)
  obtain ⟨-, -, M, -, J, _, t, ht, _⟩ := L.exists_isImmersion_projectiveMap_of_isAmple
    (hL ▸ ha.isAmple_pullback V hV) ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V)))
  obtain ⟨U, hU, hAU, hUW⟩ := Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion_proj
    (M.projectiveMap t ((Scheme.ΓSpecIso (.of Γ(S, V))).inv ≫
      ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))).appTop).hom ht)
    (hA.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.injective.injOn)
    (W := (f ⁻¹ᵁ V).ι ⁻¹ᵁ W) (Set.preimage_mono hAW)
  refine ⟨(f ⁻¹ᵁ V).ι ''ᵁ U, hU.image_of_isOpenImmersion _, fun x hx ↦ ?_, ?_⟩
  · exact ⟨⟨x, hAV hx⟩, hAU hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hUW hy

end TauCeti.AlgebraicGeometry
