/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Scalar multiplication on iterated direct images

For a triangle of schemes over a base, the comparison of direct images transports
multiples of pulled-back sections by pulling back the scalar through the map of
function algebras. This describes the comparison on generators when computing
direct images by extension of scalars.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- Under the identification of iterated and composite direct images, multiplying a
pulled-back section by a function on the intermediate scheme acts through the induced
map of function algebras on the base. -/
theorem pushforwardComp_app_smul_pullbackSectionsLE (p : Y ⟶ X) (g : Z ⟶ Y)
    (M : X.Modules) {U : X.Opens}
    {r : Z ⟶ X} (w : g ≫ p = r) (x : Γ(p.pushforwardStructureAlgebra.X, U)) (s : Γ(M, U)) :
    let N := (Modules.pullback r).obj M
    let e := (Modules.pushforwardComp g p).app N ≪≫ (Modules.pushforwardCongr w).app N
    let t : Γ((Modules.pushforward g).obj N, p ⁻¹ᵁ U) :=
      r.pullbackSectionsLE M U (g ⁻¹ᵁ (p ⁻¹ᵁ U)) (by rw [← w, Hom.comp_preimage]) s
    e.hom.app U (p.pushforwardStructureAlgebraSectionsRingEquiv U x • t) =
      r.pushforwardStructureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom (Hom.pushforwardStructureAlgebraMap g w) U x) •
          r.pullbackSections M U s := by
  subst r
  dsimp only
  erw [Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    Hom.pullbackSectionsLE_self, Hom.appLE_eq_app g, Modules.pushforwardCongr_refl]
  -- On sections the composition isomorphism and the reflexive transport act by identity.
  exact pushforward_obj_smul g ((Modules.pullback (g ≫ p)).obj M)
    (p.pushforwardStructureAlgebraSectionsRingEquiv U x) ((g ≫ p).pullbackSections M U s)

end AlgebraicGeometry.Scheme.Hom
