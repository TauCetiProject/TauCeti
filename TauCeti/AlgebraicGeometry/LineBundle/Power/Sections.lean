/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Sections of tensor powers of line bundles: products and pullback

The product of sections of tensor powers of a line bundle
(`AlgebraicGeometry.Scheme.Modules.mulTensorPowSections`) vanishes nowhere exactly where both
factors vanish nowhere, and on a reduced irreducible scheme a product of nonzero sections is
nonzero.

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`, and let `e : f^* L ≅ M` identify the
pullback of a line bundle `L` on `Y` with a line bundle `M` on `X`. A global section of `L^{⊗m}`
pulls back along `f` to a global section of `f^* (L^{⊗m})`, which the `m`-th tensor power of `e`
(`pullbackTensorPowIsoOfIso`) carries to a global section of `M^{⊗m}`. This is a lift of `f` to
global sections (`AlgebraicGeometry.Scheme.Hom.IsSectionLift`), so it is an `R`-linear map
`Γ(Y, L^{⊗m}) →ₗ[R] Γ(X, M^{⊗m})` (`pullbackTensorPowSectionsOfIso`), and the nonvanishing locus
of the image of a section is the preimage of the nonvanishing locus of the section
(`nonvanishingLocus_pullbackTensorPowSectionsOfIso`).

Taking for `e` a comparison of twisted canonical lines, this is the pullback of pluriforms along
a morphism with invertible cotangent map, and their restriction to a smooth fiber.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_mulTensorPowSections`: the nonvanishing
  locus of a product is the intersection of those of the factors.
* `AlgebraicGeometry.Scheme.Modules.mulTensorPowSections_ne_zero`: a product of nonzero sections
  on a reduced irreducible scheme is nonzero.
* `TauCeti.AlgebraicGeometry.pullbackTensorPowSectionsOfIso`: pullback of sections of tensor
  powers along an identification `f^* L ≅ M` of line bundles.
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_pullbackTensorPowSectionsOfIso`: its nonvanishing
  locus is the preimage of that of the section.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- **A product of sections of tensor powers vanishes nowhere exactly where both factors vanish
nowhere.** -/
@[simp]
theorem nonvanishingLocus_mulTensorPowSections {U : X.Opens} {m n : ℕ}
    (s : Γ(TauCeti.tensorPow M m, U)) (t : Γ(TauCeti.tensorPow M n, U)) :
    (TauCeti.tensorPow M (n + m)).nonvanishingLocus (mulTensorPowSections s t) =
      (TauCeti.tensorPow M m).nonvanishingLocus s ⊓
        (TauCeti.tensorPow M n).nonvanishingLocus t := by
  rw [mulTensorPowSections_def, nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight]

/-- **Sections of tensor powers on a reduced irreducible scheme have no zero divisors**: the
product of nonzero sections is nonzero (`tmulRight_ne_zero`). -/
theorem mulTensorPowSections_ne_zero [IsReduced X] [IrreducibleSpace X] {U : X.Opens} {m n : ℕ}
    {s : Γ(TauCeti.tensorPow M m, U)} {t : Γ(TauCeti.tensorPow M n, U)} (hs : s ≠ 0)
    (ht : t ≠ 0) : mulTensorPowSections s t ≠ 0 := by
  rw [mulTensorPowSections_def, Ne, ← nonvanishingLocus_eq_bot_iff, nonvanishingLocus_hom_app,
    nonvanishingLocus_eq_bot_iff]
  exact tmulRight_ne_zero hs ht

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {L : InvertibleSheaf Y}
  {M : InvertibleSheaf X} (e : (InvertibleSheaf.pullback f).obj L ≅ M)

/-- **Pullback of sections of tensor powers along an identification of line bundles.** For a
morphism `f : X ⟶ Y` over `Spec R` and `e : f^* L ≅ M`, a global section of `L^{⊗m}` pulls back
to a global section of `M^{⊗m}`: its pullback as a section, transported by
`pullbackTensorPowIsoOfIso`. This is the `R`-linear map of the section lift
`AlgebraicGeometry.Scheme.Hom.isSectionLift_of_iso` along that isomorphism. -/
def pullbackTensorPowSectionsOfIso (m : ℕ) :
    Γ(TauCeti.tensorPow L.obj m, ⊤) →ₗ[R] Γ(TauCeti.tensorPow M.obj m, ⊤) :=
  (f.isSectionLift_of_iso (pullbackTensorPowIsoOfIso f e m)).linearMap R

/-- The pullback of a section of `L^{⊗m}` along `e : f^* L ≅ M` is its pullback as a section,
transported by `pullbackTensorPowIsoOfIso`. -/
lemma pullbackTensorPowSectionsOfIso_apply {m : ℕ} (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    pullbackTensorPowSectionsOfIso R f e m s =
      (pullbackTensorPowIsoOfIso f e m).hom.app ⊤
        (f.pullbackSectionsLE (TauCeti.tensorPow L.obj m) ⊤ ⊤ f.preimage_top.ge s) :=
  congrFun (Scheme.Hom.IsSectionLift.coe_linearMap _) s

/-- **The nonvanishing locus of a pulled-back section is the preimage** of the nonvanishing locus
of the section. -/
@[simp]
theorem nonvanishingLocus_pullbackTensorPowSectionsOfIso {m : ℕ}
    (s : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    (TauCeti.tensorPow M.obj m).nonvanishingLocus (pullbackTensorPowSectionsOfIso R f e m s) =
      f ⁻¹ᵁ (TauCeti.tensorPow L.obj m).nonvanishingLocus s := by
  rw [pullbackTensorPowSectionsOfIso_apply]
  exact (f.isSectionLift_of_iso (pullbackTensorPowIsoOfIso f e m)).nonvanishingLocus_apply s

end

end TauCeti.AlgebraicGeometry
