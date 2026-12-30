/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Images
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType

/-!
# Images of quasicoherent sheaves

The image, in the abelian category of all sheaves of modules on a scheme, of a morphism between
quasicoherent sheaves is quasicoherent. In an abelian category the image of `f` is the kernel of
the projection onto the cokernel of `f`, and both kernels and cokernels of morphisms between
quasicoherent sheaves are quasicoherent. No finiteness, separation, or Noetherian hypothesis is
needed. If the source is of finite type, it need not be quasicoherent: locally the image is then the
image of a morphism out of a free sheaf.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.7.
* The Stacks Project, Section 26.24 (Tag 01LA).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The ambient image of a morphism of quasicoherent sheaves on any scheme is quasicoherent. -/
instance isQuasicoherent_image {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (image f).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (Abelian.imageIsoImage f)
    (isQuasicoherent_kernel (cokernel.π f))

/-- If the source and image are quasicoherent, the image inclusion on sections over an affine
open has the same range as the original morphism. -/
theorem Hom.range_image_ι_app {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] (f : M ⟶ N) [(image f).IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) :
    Set.range ((image.ι f).app V) = Set.range (f.app V) := by
  have hs := (factorThruImage f).app_surjective_of_epi_of_isAffineOpen V hV
  have hfac (s : Γ(M, V)) : (image.ι f).app V ((factorThruImage f).app V s) = f.app V s := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, image.fac]
  exact (hs.range_comp ((image.ι f).app V)).symm.trans (congrArg Set.range (funext hfac))

/-- A sheaf of modules which is both a quotient of a quasicoherent sheaf and a subsheaf of a
quasicoherent sheaf is quasicoherent. -/
theorem isQuasicoherent_of_epi_of_mono {X : Scheme.{u}} {M N P : X.Modules} (p : M ⟶ P)
    (i : P ⟶ N) [Epi p] [Mono i] [M.IsQuasicoherent] [N.IsQuasicoherent] : P.IsQuasicoherent :=
  have := strongEpi_of_epi p
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (image.isoStrongEpiMono p i rfl).symm (isQuasicoherent_image (p ≫ i))

/-- The ambient image of a morphism from a sheaf of finite type to a quasicoherent sheaf is
quasicoherent. The source need not be quasicoherent. -/
instance isQuasicoherent_image_of_isFiniteType {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [M.IsFiniteType] [N.IsQuasicoherent] : (image f).IsQuasicoherent := by
  choose U hU I _ π hπ using M.exists_epi_free_restrict
  refine (isQuasicoherent_iff_of_iSup_eq_top _ U
    (top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩)).mpr fun x ↦ ?_
  let F := restrictFunctor (U x).ι
  -- The free module and `π x` live in the category of sheaves of modules on the ringed site, which
  -- agrees with `Modules` by definition.
  let G : (U x).toScheme.Modules := SheafOfModules.free (I x)
  let q : G ⟶ F.obj M := π x
  have : G.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.free (R := (U x).toScheme.ringCatSheaf) (I x)).IsQuasicoherent
  have : Epi q := hπ x
  have := F.map_mono (image.ι f)
  have := F.map_epi (factorThruImage f)
  exact isQuasicoherent_of_epi_of_mono (q ≫ F.map (factorThruImage f)) (F.map (image.ι f))

end AlgebraicGeometry.Scheme.Modules
