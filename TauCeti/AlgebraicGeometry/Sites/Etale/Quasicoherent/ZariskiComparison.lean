/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
public import TauCeti.AlgebraicGeometry.Sites.Etale.Quasicoherent
public import TauCeti.AlgebraicGeometry.Sites.TopologyComparison
public import TauCeti.CategoryTheory.Functor.KanExtension.Adjunction
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic

import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Quasicoherent
import TauCeti.Topology.Sheaves.Stalks

/-!
# Zariski and étale cohomology of a quasi-coherent module

Let `F` be a quasi-coherent `𝒪_S`-module and
`AlgebraicGeometry.Scheme.Modules.etaleSheaf F : W ↦ Γ(W, W.hom^* F)` the abelian sheaf `F^a` it
defines on the small étale site of `S`. This file proves that the cohomology of `F` on the Zariski
site of `S` is the étale cohomology of `F^a`:

`Hⁿ(S_Zar, F) ≅ Hⁿ(S_ét, F^a)` for every `n`
(`AlgebraicGeometry.Scheme.Modules.cohomologyEquivEtale`),

where the left side is `TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n`. This is the
Zariski–étale part of Stacks, Proposition 35.9.3 (03DW).

The isomorphism is the Leray edge map `Hⁿ(S_Zar, π_* F^a) ⟶ Hⁿ(S_ét, F^a)` of the comparison
morphism `π : S_ét → S_Zar`, induced by `AlgebraicGeometry.Scheme.opensToEtale S`, composed with
two inputs:

* the direct image `π_* F^a`, the restriction of `F^a` to the open subschemes of `S`, is the
  underlying abelian sheaf of `F`, since `Γ(V, ι_V^* F) = Γ(F, V)` for an open `V` of `S`
  (`AlgebraicGeometry.Scheme.Modules.etaleToZariskiPushforwardObjEtaleSheafIso`);
* the higher direct images `R^{q+1} π_* F^a` vanish
  (`AlgebraicGeometry.Scheme.Modules.isZero_sheafHigherDirectImage_opensToEtale_etaleSheaf_succ`).
  They are the sheafifications of `V ↦ H^{q+1}(V_ét, F^a)`, which vanish on the affine opens `V`
  (`AlgebraicGeometry.Scheme.Modules.subsingleton_H'_etaleSheaf_succ_of_isAffine`), and these form
  a basis of the topology of `S`.

Leray's acyclicity theorem (`CategoryTheory.Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective`)
then makes the edge map bijective in every degree
(`AlgebraicGeometry.Scheme.Modules.lerayEdge_etaleSheaf_bijective`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.etaleToZariskiPushforwardObjEtaleSheafIso`: `π_* F^a ≅ F` as
  abelian sheaves on the Zariski site.
* `AlgebraicGeometry.Scheme.Modules.isZero_sheafHigherDirectImage_opensToEtale_etaleSheaf_succ`:
  `R^{q+1} π_* F^a = 0`.
* `AlgebraicGeometry.Scheme.Modules.lerayEdge_etaleSheaf_bijective`: the edge map
  `Hⁿ(S_Zar, π_* F^a) ⟶ Hⁿ(S_ét, F^a)` is bijective.
* `AlgebraicGeometry.Scheme.Modules.cohomologyEquivEtale`: `Hⁿ(S_Zar, F) ≃+ Hⁿ(S_ét, F^a)`.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), *Quasi-coherent sheaves and topologies*, and
  Theorem 59.22.4 (tag 03P2), *Cohomology of quasi-coherent sheaves* on the étale site.
* The Stacks Project, Lemma 21.14.6 (tag 0733), for Leray's acyclicity theorem.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

universe u

namespace Modules

variable {S : Scheme.{u}}

/-- **The restriction of `F^a` to the Zariski site is `F`.** For a quasi-coherent `𝒪_S`-module
`F`, the direct image of the étale sheaf `F^a` along the comparison morphism `S_ét → S_Zar`, whose
sections over an open `V` of `S` are `Γ(V, ι_V^* F)`, is the underlying abelian sheaf of `F`. Over
`V`, the isomorphism inverts `bigPresheafOpensAddEquiv`, which pulls a section of `F` over `V` back
along the inclusion `ι_V`. -/
def etaleToZariskiPushforwardObjEtaleSheafIso (F : S.Modules) [F.IsQuasicoherent] :
    (etaleToZariskiPushforward S AddCommGrpCat.{u}).obj (etaleSheaf F) ≅
      (SheafOfModules.toSheaf S.ringCatSheaf).obj F :=
  ((fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}).preimageIso
    (X := (SheafOfModules.toSheaf S.ringCatSheaf).obj F)
    (Y := (etaleToZariskiPushforward S AddCommGrpCat.{u}).obj (etaleSheaf F)) <|
    NatIso.ofComponents (fun V ↦ (F.bigPresheafOpensAddEquiv V.unop).toAddCommGrpIso)
      fun {V W} i ↦ by
        -- The restriction map of the direct image along `W ≤ V` is, by definition of
        -- `opensToEtale` and `etaleSheaf`, the restriction map of `bigPresheaf F` along
        -- `Over.homMk (S.homOfLE _)`, which `bigPresheaf_map_bigPresheafOpensAddEquiv` computes.
        ext s
        exact (F.bigPresheaf_map_bigPresheafOpensAddEquiv i.unop.le s).symm).symm

/-- Over an open `V` of `S`, the inverse of `etaleToZariskiPushforwardObjEtaleSheafIso F` pulls a
section of `F` over `V` back along the inclusion of `V`. -/
@[simp]
lemma etaleToZariskiPushforwardObjEtaleSheafIso_inv_hom_app_apply (F : S.Modules)
    [F.IsQuasicoherent] (V : S.Opens) (s : Γ(F, V)) :
    (etaleToZariskiPushforwardObjEtaleSheafIso F).inv.hom.app (op V) s =
      F.bigPresheafOpensAddEquiv V s :=
  (rfl)

/-- Over an open `V` of `S`, `etaleToZariskiPushforwardObjEtaleSheafIso F` sends a global section
of the pullback of `F` to `V` to the section of `F` over `V` it comes from. -/
@[simp]
lemma etaleToZariskiPushforwardObjEtaleSheafIso_hom_hom_app_apply (F : S.Modules)
    [F.IsQuasicoherent] (V : S.Opens) (s : Γ((pullback V.ι).obj F, ⊤)) :
    (etaleToZariskiPushforwardObjEtaleSheafIso F).hom.hom.app (op V) s =
      (F.bigPresheafOpensAddEquiv V).symm s :=
  (rfl)

/-- **The higher direct images of `F^a` to the Zariski site vanish.** For a quasi-coherent
`𝒪_S`-module `F`, the higher direct images `R^{q+1} π_* F^a` of the étale sheaf `F^a` along the
comparison morphism `π : S_ét → S_Zar` are zero: they are the sheafifications of the presheaves
`V ↦ H^{q+1}(V_ét, F^a)`, which vanish on the affine opens `V` of `S`. -/
theorem isZero_sheafHigherDirectImage_opensToEtale_etaleSheaf_succ (F : S.Modules)
    [F.IsQuasicoherent] (q : ℕ) :
    IsZero (((opensToEtale S).sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology S) (smallEtaleTopology S) (q + 1)).obj (etaleSheaf F)) := by
  refine IsZero.of_iso ?_ ((opensToEtale S).sheafHigherDirectImageObjIsoSheafify _ _
    (etaleSheaf F) (q + 1))
  -- A section of the presheaf `V ↦ H^{q+1}(V_ét, F^a)` restricts to zero on every affine open,
  -- and the affine opens form a basis of the topology of `S`.
  refine (TopCat.Presheaf.isZero_presheafToSheaf_obj_iff _).2 fun x U s hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  -- The underlying scheme of `(opensToEtale S).obj V` is the open subscheme `V`, which is affine.
  have : IsAffine ((opensToEtale S).obj V).left := by rw [opensToEtale_obj_left]; exact hV
  have := subsingleton_H'_etaleSheaf_succ_of_isAffine q F ((opensToEtale S).obj V)
  exact ⟨V, hVU, hxV, Subsingleton.elim _ _⟩

/-- **Leray's acyclicity theorem for `F^a`.** For a quasi-coherent `𝒪_S`-module `F`, the edge map
`Hⁿ(S_Zar, π_* F^a) ⟶ Hⁿ(S_ét, F^a)` of the comparison morphism `π : S_ét → S_Zar` is bijective in
every degree, since the higher direct images of `F^a` vanish. -/
theorem lerayEdge_etaleSheaf_bijective (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Function.Bijective (Sheaf.H.lerayEdge
      ((opensToEtale S).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (smallEtaleTopology S))
      ((opensToEtale S).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (smallEtaleTopology S)
        (AddCommGrpCat.of (ULift ℤ))).inv (etaleSheaf F) n) :=
  Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective _
    (isZero_sheafHigherDirectImage_opensToEtale_etaleSheaf_succ F) n

/-- **Zariski and étale cohomology of a quasi-coherent module agree.** For a quasi-coherent
`𝒪_S`-module `F` and every `n`, the cohomology `Hⁿ(S_Zar, F)` of `F` on the Zariski site is the
étale cohomology `Hⁿ(S_ét, F^a)` of the étale sheaf `F^a : W ↦ Γ(W, W.hom^* F)` (Stacks,
Proposition 35.9.3 (03DW)). The isomorphism identifies `F` with the restriction `π_* F^a` of `F^a`
to the Zariski site and then applies the Leray edge map of `π : S_ét → S_Zar`
(`AlgebraicGeometry.Scheme.Modules.cohomologyEquivEtale_apply`). -/
def cohomologyEquivEtale (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n ≃+ (etaleSheaf F).H.{u} n :=
  ((Sheaf.functorH (Opens.grothendieckTopology S) n).mapIso
      (etaleToZariskiPushforwardObjEtaleSheafIso F).symm).addCommGroupIsoToAddEquiv.trans
    (AddEquiv.ofBijective _ (lerayEdge_etaleSheaf_bijective F n))

/-- The isomorphism `cohomologyEquivEtale F n` is the map induced by the identification of `F` with
`π_* F^a`, followed by the Leray edge map of `π : S_ét → S_Zar`. -/
lemma cohomologyEquivEtale_apply (F : S.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n) :
    cohomologyEquivEtale F n x =
      Sheaf.H.lerayEdge
        ((opensToEtale S).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology S) (smallEtaleTopology S))
        ((opensToEtale S).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology S) (smallEtaleTopology S)
          (AddCommGrpCat.of (ULift ℤ))).inv (etaleSheaf F) n
        (Sheaf.H.map (etaleToZariskiPushforwardObjEtaleSheafIso F).inv n x) :=
  (rfl)

end Modules

end AlgebraicGeometry.Scheme
