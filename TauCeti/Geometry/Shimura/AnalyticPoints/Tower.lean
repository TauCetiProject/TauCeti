/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Level
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation

/-!
# The tower of analytic points of a Shimura variety

Let `D = (G, X)` be a pure Shimura datum. The spaces `Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)` for the
levels `K` of `D`, that is, the compact open subgroups of `G(𝔸_f)`, form a tower: a functor from
the category of levels `TauCeti.Shimura.PureDatum.Level D` to topological spaces, which sends the
inclusion `K' ≤ K` to the change-of-level map `[x, a]_{K'} ↦ [x, a]_K`.

The group `G(𝔸_f)` acts on this tower from the right. An element `g` moves the level `K` to
`g⁻¹ K g`, and right translation `[x, a]_K ↦ [x, a g]` is an isomorphism from the tower to its
reindexing along this automorphism of the category of levels. Translation by `1` is the identity,
and translation by `g` followed by translation by `h` is translation by `g h`. Since the levels
`h⁻¹ (g⁻¹ K g) h` and `(g h)⁻¹ K (g h)` are equal but not identical expressions, these two laws are
stated with the transition map between them.

## Main definitions

* `TauCeti.Shimura.PureDatum.analyticTower D`: the functor `K ↦ Sh_K(G, X)`.
* `TauCeti.Shimura.PureDatum.analyticTowerTranslation D g`: right translation by `g`, as an
  isomorphism of functors.

## Main results

* `TauCeti.Shimura.PureDatum.analyticTowerTranslation_hom_app`: at the level `K`, right translation
  by `g` on the tower is `TauCeti.AdelicPoints.LocallySymmetricSpace.rightTranslation g`.
* `TauCeti.Shimura.PureDatum.analyticTowerTranslation_one_hom`,
  `TauCeti.Shimura.PureDatum.analyticTowerTranslation_mul_hom`: the action laws.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–59
  and 5.29, p. 65.
-/

public section

open CategoryTheory
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable (D : PureDatum)

/-- **The tower of analytic points**: the functor `K ↦ Sh_K(G, X)` from the levels of `D` to
topological spaces. An inclusion `K' ≤ K` induces the change-of-level map
`[x, a]_{K'} ↦ [x, a]_K`. -/
abbrev analyticTower : D.Level ⥤ TopCat.{0} where
  obj K := TopCat.of (AnalyticPoints D K.toSubgroup)
  map f := TopCat.ofHom ⟨LocallySymmetricSpace.levelMap (leOfHom f),
    (LocallySymmetricSpace.isOpenQuotientMap_levelMap _).continuous⟩

/-- **Right translation on the tower** by `g ∈ G(𝔸_f)`: the isomorphism from the tower to its
reindexing along `K ↦ g⁻¹ K g`, given at the level `K` by `[x, a] ↦ [x, a g]`. -/
def analyticTowerTranslation (g : D.FiniteAdelicPoints) :
    D.analyticTower ≅ (CompactOpenSubgroup.rightConjEquivalence g).functor ⋙ D.analyticTower :=
  NatIso.ofComponents (fun K ↦ TopCat.isoOfHomeo <| LocallySymmetricSpace.translate g
    fun _ ↦ CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.symm) fun f ↦ by
      ext s
      simp

variable {D}

/-- At the level `K`, right translation by `g` on the tower is the right translation
`Sh_K(G, X) → Sh_{g⁻¹ K g}(G, X)`. -/
@[simp]
theorem analyticTowerTranslation_hom_app (g : D.FiniteAdelicPoints) (K : D.Level) :
    (D.analyticTowerTranslation g).hom.app K =
      TopCat.ofHom ⟨LocallySymmetricSpace.rightTranslation g fun _ ↦
          CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.2,
        (LocallySymmetricSpace.isOpenQuotientMap_rightTranslation _).continuous⟩ := by
  ext s
  simp [analyticTowerTranslation]

/-- At the level `g⁻¹ K g`, the inverse of right translation by `g` on the tower is the right
translation `Sh_{g⁻¹ K g}(G, X) → Sh_K(G, X)` by `g⁻¹`. -/
@[simp]
theorem analyticTowerTranslation_inv_app (g : D.FiniteAdelicPoints) (K : D.Level) :
    (D.analyticTowerTranslation g).inv.app K =
      TopCat.ofHom ⟨LocallySymmetricSpace.rightTranslation g⁻¹ fun _ hk ↦ by simpa using hk,
        (LocallySymmetricSpace.isOpenQuotientMap_rightTranslation _).continuous⟩ := by
  ext s
  simp [analyticTowerTranslation]

/-- **Right translation by `1` on the tower** is the identity, once `1⁻¹ K 1` is identified with
`K`. -/
theorem analyticTowerTranslation_one_hom :
    (D.analyticTowerTranslation 1).hom = D.analyticTower.leftUnitor.inv ≫
      Functor.whiskerRight (eqToHom CompactOpenSubgroup.rightConjEquivalence_functor_one.symm)
        D.analyticTower := by
  ext K s
  simp

/-- **Right translation on the tower is a right action.** Translation by `g` followed by translation
by `h` is translation by `g h`, once `h⁻¹ (g⁻¹ K g) h` is identified with `(g h)⁻¹ K (g h)`. -/
theorem analyticTowerTranslation_mul_hom (g h : D.FiniteAdelicPoints) :
    (D.analyticTowerTranslation (g * h)).hom = (D.analyticTowerTranslation g).hom ≫
      Functor.whiskerLeft _ (D.analyticTowerTranslation h).hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (eqToHom (CompactOpenSubgroup.rightConjEquivalence_functor_comp g h))
          D.analyticTower := by
  ext K s
  simp

end

end TauCeti.Shimura.PureDatum
