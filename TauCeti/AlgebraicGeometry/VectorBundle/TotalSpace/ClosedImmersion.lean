/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Subbundle
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Exact
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.ClosedImmersion

/-!
# Total spaces of subbundles are closed subschemes

A subbundle inclusion induces a closed immersion of geometric total spaces. No splitting
on global sections is needed: local extension of linear forms makes the dual map surjective,
and symmetric algebra followed by relative spectrum gives the closed immersion.

In particular, this applies to the finite locally free intersection of two subbundles of a
finite locally free sheaf on a reduced Jacobson scheme, when their fibre intersections have
locally constant dimension.

## References

* The Stacks Project, Section 27.6, Tag 01M1.
* C. Breuil, E. Hellmann, B. Schraen, *A local model for the trianguline variety and applications*,
  Publ. Math. IHÉS 130 (2019), Lemma 2.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- A map of finite locally free sheaves with surjective dual induces a closed immersion
of geometric total spaces. -/
theorem isClosedImmersion_totalSpaceScheme_map_of_epi_dual
    {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    [ha : Epi (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom] :
    IsClosedImmersion ((totalSpaceScheme X).map a).left := by
  have : Epi ((FiniteLocallyFreeSheaf.toQuasicoherent X).map
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op)).hom := by
    rw [FiniteLocallyFreeSheaf.toQuasicoherent_map_hom]
    exact ha
  exact isClosedImmersion_relativeSpec_symmetricAlgebra_map
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).map
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op))

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

open TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {E : FiniteLocallyFreeSheaf X}

/-- The total space of a locally split submodule is a closed subscheme of the total space
of the ambient finite locally free sheaf. -/
theorem isClosedImmersion_totalSpace (D : E.obj.AffineSubmoduleData) (hD : D.IsLocallySplit) :
    IsClosedImmersion ((totalSpaceScheme X).map
      (ObjectProperty.homMk D.ι :
        (⟨D.sheaf, isFiniteLocallyFree_sheaf E.property hD⟩ :
          FiniteLocallyFreeSheaf X) ⟶ E)).left := by
  let S : ShortComplex X.Modules := ShortComplex.mk D.ι D.π D.ι_π
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel D.isColimit }
  have hQ := (isLocallySplit_iff_isFiniteLocallyFree_quotient E.property).mp hD
  have hN := isFiniteLocallyFree_sheaf E.property hD
  have := hN.2
  let a : (⟨D.sheaf, hN⟩ : FiniteLocallyFreeSheaf X) ⟶ E := ObjectProperty.homMk D.ι
  have : Epi (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom := by
    rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    exact Scheme.Modules.epi_pre_of_shortExact hS hQ (𝟙_ X.Modules)
  exact isClosedImmersion_totalSpaceScheme_map_of_epi_dual a

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
