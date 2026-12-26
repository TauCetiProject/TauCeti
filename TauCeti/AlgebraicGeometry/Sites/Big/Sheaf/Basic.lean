/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The big fpqc sheaf of a quasi-coherent module

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module. This file proves that the presheaf of
modules `AlgebraicGeometry.Scheme.Modules.bigPresheaf F : (T, h) ↦ Γ(T, h^* F)` on the big site
`Over S` is a sheaf for the fpqc topology
(`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_fpqcTopology`; Stacks, Lemma 35.8.1), and
hence for every coarser topology, such as the Zariski, étale and fppf topologies
(`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_of_le`). This defines the module
`F^a = bigSheaf F` over the big structure sheaf `T ↦ Γ(T, 𝒪_T)`, and the functor
`bigSheafFunctor S` from quasi-coherent `𝒪_S`-modules to these big-site modules.

The criterion `AlgebraicGeometry.Scheme.isSheaf_fpqcTopology_over_of_isSheafFor_singleton`
(Stacks, Tag 022H, through Mathlib's `AlgebraicGeometry.isSheaf_type_propQCTopology_iff`) reduces
the fpqc sheaf property to the Zariski sheaf property
(`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_zariskiTopology`) and descent along a
single faithfully flat map of affine `S`-schemes
(`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_flat_of_surjective`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_fpqcTopology`: `bigPresheaf F` is a
  sheaf for the fpqc topology on `Over S`.
* `AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology`: the same for
  the underlying presheaf of sets, as a `Presieve.IsSheaf` statement.
* `AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_of_le`: the same for every topology
  coarser than the fpqc topology.
* `AlgebraicGeometry.Scheme.Modules.bigSheaf`: the module `F^a` on the big fpqc site of `S`, an
  object of `SheafOfModules (bigRingCatSheaf S)`.
* `AlgebraicGeometry.Scheme.bigSheafFunctor`: the functor `F ↦ F^a` on quasi-coherent
  `𝒪_S`-modules.

## References

* The Stacks Project, Section 35.8, *Quasi-coherent sheaves and topologies*,
  [Lemma 35.8.1 (023M)](https://stacks.math.columbia.edu/tag/023M), and
  [Tag 022H](https://stacks.math.columbia.edu/tag/022H).
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent]

/-- For a quasi-coherent `𝒪_S`-module `F`, the presheaf of sets `(T, h) ↦ Γ(T, h^* F)` underlying
`bigPresheaf F` satisfies the sheaf condition for every fpqc covering sieve of the big site
`Over S`. -/
theorem isSheaf_bigPresheaf_comp_forget_fpqcTopology :
    Presieve.IsSheaf (fpqcTopology.over S)
      (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
  isSheaf_fpqcTopology_over_of_isSheafFor_singleton _
    ((isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (isSheaf_bigPresheaf_zariskiTopology F)))
    fun _ _ g _ _ _ _ ↦ isSheafFor_bigPresheaf_singleton_of_flat_of_surjective F g

/-- **fpqc descent of sections of quasi-coherent modules.** For a quasi-coherent `𝒪_S`-module `F`,
the presheaf `(T, h) ↦ Γ(T, h^* F)` underlying `bigPresheaf F` is a sheaf for the fpqc topology on
the big site `Over S` (Stacks, Lemma 35.8.1). -/
theorem isSheaf_bigPresheaf_fpqcTopology :
    Presheaf.IsSheaf (fpqcTopology.over S) F.bigPresheaf.presheaf :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u})
    ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_bigPresheaf_comp_forget_fpqcTopology F))

/-- For a quasi-coherent `𝒪_S`-module `F`, the presheaf `(T, h) ↦ Γ(T, h^* F)` underlying
`bigPresheaf F` is a sheaf for every topology on schemes coarser than the fpqc topology, such as
the Zariski, étale and fppf topologies. -/
theorem isSheaf_bigPresheaf_of_le {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology) :
    Presheaf.IsSheaf (J.over S) F.bigPresheaf.presheaf :=
  fun E ↦ Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono hJ S)
    (isSheaf_bigPresheaf_fpqcTopology F E)

/-- The module `F^a : (T, h) ↦ Γ(T, h^* F)` on the big fpqc site of `S` attached to a
quasi-coherent `𝒪_S`-module `F`, a module over the big structure sheaf `T ↦ Γ(T, 𝒪_T)`. -/
-- Exposed so that the morphisms of `bigSheafFunctor` have the underlying presheaf types.
@[expose]
noncomputable def bigSheaf : SheafOfModules.{u} (bigRingCatSheaf S) where
  val := F.bigPresheaf
  isSheaf := isSheaf_bigPresheaf_fpqcTopology F

/-- The underlying presheaf of modules of `bigSheaf F` is `bigPresheaf F`. -/
@[simp]
lemma bigSheaf_val : (bigSheaf F).val = F.bigPresheaf :=
  rfl

end Modules

open TauCeti.AlgebraicGeometry in
/-- The functor `F ↦ F^a = bigSheaf F` from quasi-coherent `𝒪_S`-modules to modules over the big
structure sheaf of `S` on the big fpqc site. A morphism `φ : F ⟶ G` acts on `Γ(T, h^* F)` through
`h^* φ`. -/
-- Exposed so that `bigSheafFunctor_map_val` compares morphisms of the same presheaves.
@[expose]
noncomputable def bigSheafFunctor (S : Scheme.{u}) :
    QuasicoherentSheaf S ⥤ SheafOfModules.{u} (bigRingCatSheaf S) where
  obj F := Modules.bigSheaf F.obj
  map φ := ⟨(bigPresheafFunctor S).map φ.hom⟩
  map_id F := SheafOfModules.Hom.ext ((bigPresheafFunctor S).map_id F.obj)
  map_comp φ ψ := SheafOfModules.Hom.ext ((bigPresheafFunctor S).map_comp φ.hom ψ.hom)

open TauCeti.AlgebraicGeometry in
/-- The value of `bigSheafFunctor S` on a quasi-coherent module `F` is `bigSheaf F`. -/
@[simp]
lemma bigSheafFunctor_obj (S : Scheme.{u}) (F : QuasicoherentSheaf S) :
    (bigSheafFunctor S).obj F = Modules.bigSheaf F.obj :=
  rfl

open TauCeti.AlgebraicGeometry in
/-- A morphism `φ : F ⟶ G` of quasi-coherent modules acts on the big-site modules through
`bigPresheafFunctor`, that is, through `h^* φ` on `Γ(T, h^* F)`. -/
@[simp]
lemma bigSheafFunctor_map_val {S : Scheme.{u}} {F G : QuasicoherentSheaf S} (φ : F ⟶ G) :
    ((bigSheafFunctor S).map φ).val = (bigPresheafFunctor S).map φ.hom :=
  rfl

end AlgebraicGeometry.Scheme
