/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf

/-!
# Pulling back linear equations under a projective map

The zero ideal of a linear form pulls back to that of its evaluation on the sections.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {J R : Type u} [CommRing R]
  (s : J → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R

/-- The scheme cut out by a linear form pulls back to the zero scheme of the
corresponding linear combination of the defining sections. -/
theorem comap_zeroIdealSheaf_projectiveMap (p : 𝒜 1) :
    (zeroIdealSheaf ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
      (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤ p)).comap
        (L.projectiveMap s c hc) = L.zeroIdealSheaf (L.evalProjectiveLinearForm s c p) := by
  let T : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  let g := L.projectiveMap s c hc
  rw [L.evalProjectiveLinearForm_apply s c hc, Scheme.Hom.pullbackSectionsLE_top,
    ← zeroIdealSheaf_pullbackSections]
  -- The bundled pullback unfolds to the module pullback in the domain of the iso.
  -- Rewriting the domain alone would also require transporting its dependent section.
  exact (zeroIdealSheaf_hom_app ((pullback g).obj T)
    (L.projectiveMapPullbackTwistingSheafIso s c hc) _).symm

/-- The coordinate hyperplane pulls back to the zero scheme of the indexed section. -/
@[simp]
theorem comap_zeroIdealSheaf_projectiveMap_coordinate (i : J) :
    (zeroIdealSheaf ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
      (Proj.polynomialCoordinateSection ⊤ i)).comap (L.projectiveMap s c hc) =
      L.zeroIdealSheaf (s i) := by
  rw [Proj.polynomialCoordinateSection_def]
  simpa only [evalProjectiveLinearForm_X] using L.comap_zeroIdealSheaf_projectiveMap s c hc
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule _⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
