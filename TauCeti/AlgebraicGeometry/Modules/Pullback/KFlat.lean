/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.KFlat

/-!
# Pullback of K-flat complexes of scheme modules

Pullback along an arbitrary morphism of schemes `f : X ⟶ Y` sends acyclic K-flat complexes of
module sheaves to acyclic complexes
(`AlgebraicGeometry.Scheme.Modules.acyclic_mapHomologicalComplex_pullback_of_isKFlat`), and
quasi-isomorphisms between K-flat complexes to quasi-isomorphisms
(`AlgebraicGeometry.Scheme.Modules.quasiIso_mapHomologicalComplex_pullback_of_isKFlat`). Every
complex has a K-flat resolution whose pullback is again K-flat
(`AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKFlat_mapHomologicalComplex_pullback`). The
morphism need not be flat, and the complexes may be unbounded with terms that are not
quasi-coherent. These are the results for ringed spaces of
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.KFlat`, where the references are given.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Pullback of acyclic K-flat complexes.** For every morphism of schemes `f`, the functor `f^*`
sends acyclic K-flat complexes of module sheaves to acyclic complexes. -/
theorem acyclic_mapHomologicalComplex_pullback_of_isKFlat {K : CochainComplex Y.Modules ℤ}
    [K.IsKFlat] (hK : K.Acyclic) :
    (((pullback f).mapHomologicalComplex (.up ℤ)).obj K).Acyclic :=
  -- By definition, `Y.Modules` is the category of sheaves of modules over `Y.ringCatSheaf`.
  let K' : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := K
  have : K'.IsKFlat := ‹K.IsKFlat›
  TauCeti.SheafOfModules.acyclic_mapHomologicalComplex_pullback_of_isKFlat
    (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) f.toRingCatSheafHom (K := K') hK

/-- **Pullback of quasi-isomorphisms between K-flat complexes.** For every morphism of schemes `f`,
the functor `f^*` sends quasi-isomorphisms between K-flat complexes of module sheaves to
quasi-isomorphisms. -/
instance quasiIso_mapHomologicalComplex_pullback_of_isKFlat {K L : CochainComplex Y.Modules ℤ}
    [K.IsKFlat] [L.IsKFlat] (g : K ⟶ L) [QuasiIso g] :
    QuasiIso (((pullback f).mapHomologicalComplex (.up ℤ)).map g) :=
  -- As above, regard `g` as a morphism of complexes of sheaves of modules over `Y.ringCatSheaf`.
  let K' : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := K
  let L' : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := L
  let g' : K' ⟶ L' := g
  have : K'.IsKFlat := ‹K.IsKFlat›
  have : L'.IsKFlat := ‹L.IsKFlat›
  have : QuasiIso g' := ‹QuasiIso g›
  TauCeti.SheafOfModules.quasiIso_mapHomologicalComplex_pullback_of_isKFlat
    (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) f.toRingCatSheafHom g'

/-- **K-flat resolutions with K-flat pullback.** For every morphism of schemes `f : X ⟶ Y`, every
complex `K` of module sheaves on `Y` receives a quasi-isomorphism from a K-flat complex `P` whose
pullback `f^* P` is again K-flat. -/
theorem exists_quasiIso_isKFlat_mapHomologicalComplex_pullback (K : CochainComplex Y.Modules ℤ) :
    ∃ (P : CochainComplex Y.Modules ℤ) (π : P ⟶ K) (_ : QuasiIso π) (_ : P.IsKFlat),
      CochainComplex.IsKFlat (((pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  -- As above, regard `K` as a complex of sheaves of modules over `Y.ringCatSheaf`.
  TauCeti.SheafOfModules.exists_quasiIso_isKFlat_mapHomologicalComplex_pullback
    (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) f.toRingCatSheafHom K

end AlgebraicGeometry.Scheme.Modules
