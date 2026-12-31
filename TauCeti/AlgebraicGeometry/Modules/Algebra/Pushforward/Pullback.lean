/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality

/-!
# Scalar multiplication on iterated direct images

For a triangle of schemes over a base, the comparison of direct images transports
scalar multiplication by pulling back functions from the intermediate scheme.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- Under the identification of iterated and composite direct images, multiplying a
section by a function on the intermediate scheme acts through the induced
map of function algebras on the base. -/
theorem pushforwardComp_app_smul (p : Y ⟶ X) (g : Z ⟶ Y)
    (N : Z.Modules) {U : X.Opens}
    {r : Z ⟶ X} (w : g ≫ p = r) (x : Γ(p.pushforwardStructureAlgebra.X, U)) (s : Γ(N, r ⁻¹ᵁ U)) :
    let e := (Modules.pushforwardComp g p).app N ≪≫ (Modules.pushforwardCongr w).app N
    let t : Γ((Modules.pushforward g).obj N, p ⁻¹ᵁ U) :=
      N.presheaf.map (homOfLE (show g ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ r ⁻¹ᵁ U by
        rw [← w, Hom.comp_preimage])).op s
    e.hom.app U (p.pushforwardStructureAlgebraSectionsRingEquiv U x • t) =
      r.pushforwardStructureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom (Hom.pushforwardStructureAlgebraMap g w) U x) • s := by
  subst r
  dsimp only
  erw [Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    Hom.appLE_eq_app g, Modules.pushforwardCongr_refl]
  erw [N.presheaf.map_id (Opposite.op (g ⁻¹ᵁ (p ⁻¹ᵁ U)))]
  -- On sections the composition isomorphism and the reflexive transport act by identity.
  exact pushforward_obj_smul g N
    (p.pushforwardStructureAlgebraSectionsRingEquiv U x) s

end AlgebraicGeometry.Scheme.Hom
