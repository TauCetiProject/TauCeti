/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of sections of tensor powers of line bundles

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`, and let `e : f^* L ≅ M` identify the
pullback of a line bundle `L` on `Y` with a line bundle `M` on `X`. A global section of `L^{⊗m}`
pulls back along `f` to a global section of `f^* (L^{⊗m})`, which the `m`-th tensor power of `e`
(`pullbackTensorPowIsoOfIso`) carries to a global section of `M^{⊗m}`. This gives an `R`-linear map
`Γ(Y, L^{⊗m}) →ₗ[R] Γ(X, M^{⊗m})` (`pullbackTensorPowSectionsOfIso`), and the nonvanishing locus
of the image of a section is the preimage of the nonvanishing locus of the section
(`nonvanishingLocus_pullbackTensorPowSectionsOfIso`).

Taking for `e` a comparison of twisted canonical lines, this is the pullback of pluriforms along
a morphism with invertible cotangent map, and their restriction to a smooth fiber.

## Main declarations

* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso`: pullback of sections of tensor
  powers along an identification `f^* L ≅ M` of line bundles.
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_pullbackTensorPowSectionsOfIso`: its nonvanishing
  locus is the preimage of that of the section.
-/

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {L : InvertibleSheaf Y}
  {M : InvertibleSheaf X} (e : (InvertibleSheaf.pullback f).obj L ≅ M)

/-- **Pullback of sections of tensor powers along an identification of line bundles.** For a
morphism `f : X ⟶ Y` over `Spec R` and `e : f^* L ≅ M`, a global section of `L^{⊗m}` pulls back
to a global section of `M^{⊗m}`: its pullback as a section, transported by
`pullbackTensorPowIsoOfIso`. -/
def pullbackTensorPowSectionsOfIso (m : ℕ) :
    Γ(TauCeti.tensorPow L.obj m, ⊤) →ₗ[R] Γ(TauCeti.tensorPow M.obj m, ⊤) where
  toFun s := (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
    (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s)
  map_add' s t := by
    rw [map_add, map_add]
  map_smul' r s := by
    have h := Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R f
      f.preimage_top.ge r
    simp only [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom] at h
    rw [base_smul_globalSections, map_smulₛₗ, Hom.app_smul, RingHom.id_apply,
      base_smul_globalSections, h]

/-- The pullback of a section of `L^{⊗m}` along `e : f^* L ≅ M` is its pullback as a section,
transported by `pullbackTensorPowIsoOfIso`. -/
lemma pullbackTensorPowSectionsOfIso_apply {m : ℕ} (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m s =
      (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
        (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s) :=
  (rfl)

/-- **The nonvanishing locus of a pulled-back section is the preimage** of the nonvanishing locus
of the section. -/
@[simp]
theorem nonvanishingLocus_pullbackTensorPowSectionsOfIso {m : ℕ}
    (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    (TauCeti.tensorPow M.obj m).nonvanishingLocus (pullbackTensorPowSectionsOfIso R f e m s) =
      f ⁻¹ᵁ (TauCeti.tensorPow L.obj m).nonvanishingLocus s := by
  rw [pullbackTensorPowSectionsOfIso_apply, nonvanishingLocus_hom_app,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

end

end TauCeti.AlgebraicGeometry
