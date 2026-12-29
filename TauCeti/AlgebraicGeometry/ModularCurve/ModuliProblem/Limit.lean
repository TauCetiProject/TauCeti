/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Limit
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

/-!
# Spreading out level structures along cofiltered limits

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of schemes with affine transition maps, and
let `𝒫` be a moduli problem over `Ell/B` which is relatively representable by schemes locally of
finite presentation over the bases, for instance the naive full level problem `[Γ(N)]`
(`ModuliProblem.hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData`). This file shows
that, given a quasi-compact quasi-separated member `Dᵢ₀`, `𝒫`-structures on elliptic curves over
`S` come from some `Dⱼ` over `Dᵢ₀`, and that `𝒫`-structures on a curve defined at a quasi-compact
stage which agree over `S` agree at a later stage.

* For an object `X = (E/T)` of `Ell/B` and a morphism `Dᵢ ⟶ T` from a quasi-compact
  quasi-separated member, every `𝒫`-structure on the base change `E_S` comes from a
  `𝒫`-structure on `E_{Dⱼ}`, for some `j ⟶ i`
  (`ModuliProblem.RelRepData.exists_map_baseChangeFunctor_map_eq_of_isLimit`). Two
  `𝒫`-structures on `E_{Dⱼ}` which agree on `E_S` agree on some `E_{Dₖ}`; for this the
  representing schemes need only be locally of finite type, and `Dⱼ` quasi-compact
  (`ModuliProblem.RelRepData.exists_map_baseChangeFunctor_map_eq_map_of_isLimit`).
* Combined with the spreading out of elliptic curves themselves
  (`EllipticCurveGeom.exists_isPullback_of_isLimit`): let `Dᵢ₀` be a quasi-compact
  quasi-separated member with a morphism `b : Dᵢ₀ ⟶ B`, and view `S` over `B` through
  `S ⟶ Dᵢ₀ ⟶ B`. Then every elliptic curve over `S` with a `𝒫`-structure is the base change, by
  an arrow of `Ell/B`, of an elliptic curve with a `𝒫`-structure over some member `Dⱼ` with
  `j ⟶ i₀`, viewed over `B` through `Dⱼ ⟶ Dᵢ₀ ⟶ B`
  (`ModuliProblem.RelRepData.exists_map_op_eq_of_isLimit`).

The `𝒫`-structures over `T` correspond to morphisms to the representing scheme, so these are
instances of the spreading out of morphisms to schemes locally of finite presentation
(`CategoryTheory.Limits.IsLimit.exists_map_op_homMk_eq_of_representableBy` and
`CategoryTheory.Limits.IsLimit.exists_map_op_homMk_eq_map_op_homMk_of_representableBy`). Beyond
relative representability by schemes locally of finite presentation (resp. locally of finite type),
nothing is assumed of `𝒫`: no level need be invertible on the base, and the bases may be
nonreduced.

## Main results

* `ModuliProblem.RelRepData.exists_map_baseChangeFunctor_map_eq_of_isLimit`: level structures on
  base changes of a fixed elliptic curve spread out.
* `ModuliProblem.RelRepData.exists_map_baseChangeFunctor_map_eq_map_of_isLimit`: equalities of
  level structures spread out.
* `ModuliProblem.RelRepData.exists_map_op_eq_of_isLimit`: elliptic curves with a level structure
  spread out.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.2 (relatively representable moduli problems).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} (R : P.RelRepData)
  {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}

/-- **Level structures spread out along cofiltered limits.** Let `S = lim Dⱼ` be a cofiltered
limit of schemes with affine transition maps, and let `𝒫` be relatively representable by schemes
locally of finite presentation over the bases. For an object `X = (E/T)` of `Ell/B` and a morphism
`e : Dᵢ ⟶ T` from a quasi-compact quasi-separated member, every `𝒫`-structure on the base change
of `E` to `S` is, for some `j ⟶ i`, the pull-back of a `𝒫`-structure on the base change of `E` to
`Dⱼ`. -/
theorem exists_map_baseChangeFunctor_map_eq_of_isLimit
    (hR : R.HasProperty @LocallyOfFinitePresentation) (hc : IsLimit c) (X : EllObj B) {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] (e : D.obj i ⟶ X.base)
    (a : P.obj (op (X.baseChangeFunctor.obj (Over.mk (c.π.app i ≫ e))))) :
    ∃ (j : I) (g : j ⟶ i) (a' : P.obj (op (X.baseChangeFunctor.obj (Over.mk (D.map g ≫ e))))),
      P.map (X.baseChangeFunctor.map (Over.homMk (c.π.app j) (c.w_assoc g e) :
        Over.mk (c.π.app i ≫ e) ⟶ Over.mk (D.map g ≫ e))).op a' = a := by
  have : LocallyOfFinitePresentation (R.rep X).hom := R.hasProperty_iff.1 hR X
  -- the fibre of `𝒫` over `X` is `T ↦ 𝒫(E_T)`, with `P.map (X.baseChangeFunctor.map k).op` as
  -- restriction maps (`fibre_map`)
  obtain ⟨j, g, a', ha'⟩ := hc.exists_map_op_homMk_eq_of_representableBy e (R.representableBy X) a
  exact ⟨j, g, a', ha'⟩

/-- **Equalities of level structures spread out along cofiltered limits.** Let `S = lim Dⱼ` be a
cofiltered limit of schemes with affine transition maps, and let `𝒫` be relatively representable by
schemes locally of finite type over the bases. For an object `X = (E/T)` of `Ell/B` and a morphism
`s : Dⱼ ⟶ T` from a quasi-compact member, two `𝒫`-structures on the base change of `E` to `Dⱼ`
whose pull-backs to `S` agree have equal pull-backs to `Dₖ`, for some `k ⟶ j`. -/
theorem exists_map_baseChangeFunctor_map_eq_map_of_isLimit
    (hR : R.HasProperty @LocallyOfFiniteType) (hc : IsLimit c) (X : EllObj B) {j : I}
    [CompactSpace (D.obj j)] (s : D.obj j ⟶ X.base)
    {a a' : P.obj (op (X.baseChangeFunctor.obj (Over.mk s)))}
    (h : P.map (X.baseChangeFunctor.map
        (Over.homMk (c.π.app j) : Over.mk (c.π.app j ≫ s) ⟶ Over.mk s)).op a =
      P.map (X.baseChangeFunctor.map
        (Over.homMk (c.π.app j) : Over.mk (c.π.app j ≫ s) ⟶ Over.mk s)).op a') :
    ∃ (k : I) (g : k ⟶ j),
      P.map (X.baseChangeFunctor.map
          (Over.homMk (D.map g) : Over.mk (D.map g ≫ s) ⟶ Over.mk s)).op a =
        P.map (X.baseChangeFunctor.map
          (Over.homMk (D.map g) : Over.mk (D.map g ≫ s) ⟶ Over.mk s)).op a' := by
  have : LocallyOfFiniteType (R.rep X).hom := R.hasProperty_iff.1 hR X
  -- as above, the restriction maps of the fibre of `𝒫` over `X` are those of `𝒫` (`fibre_map`)
  obtain ⟨k, g, hg⟩ :=
    hc.exists_map_op_homMk_eq_map_op_homMk_of_representableBy s (R.representableBy X) h
  exact ⟨k, g, hg⟩

/-- **Elliptic curves with a level structure spread out along cofiltered limits.** Let
`S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, one of whose members
`Dᵢ₀` is quasi-compact, quasi-separated and a scheme over `B`, and let `𝒫` be relatively
representable by schemes locally of finite presentation over the bases. Every elliptic curve `E`
over `S` with a `𝒫`-structure `a` is the base change of an elliptic curve `E'` over some member
`Dⱼ` with a `𝒫`-structure `a'`, for some `j ⟶ i₀`: there is an arrow `(E/S) ⟶ (E'/Dⱼ)` of
`Ell/B` over `S ⟶ Dⱼ` along which `a'` pulls back to `a`. -/
theorem exists_map_op_eq_of_isLimit (hR : R.HasProperty @LocallyOfFinitePresentation)
    (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    (b : D.obj i₀ ⟶ B) (E : EllipticCurveGeom c.pt)
    (a : P.obj (op (⟨c.pt, c.π.app i₀ ≫ b, E⟩ : EllObj B))) :
    ∃ (j : I) (g : j ⟶ i₀) (E' : EllipticCurveGeom (D.obj j))
      (f : (⟨c.pt, c.π.app i₀ ≫ b, E⟩ : EllObj B) ⟶ ⟨D.obj j, D.map g ≫ b, E'⟩)
      (a' : P.obj (op (⟨D.obj j, D.map g ≫ b, E'⟩ : EllObj B))),
      f.base = c.π.app j ∧ P.map f.op a' = a := by
  -- the curve `E` is the base change of an elliptic curve `E'` over some `Dᵢ`
  obtain ⟨i, ti, E', gt, hgt, hz⟩ := EllipticCurveGeom.exists_isPullback_of_isLimit E hc i₀
  have : CompactSpace (D.obj i) := QuasiCompact.compactSpace_of_compactSpace (D.map ti)
  have : QuasiSeparatedSpace (D.obj i) := quasiSeparatedSpace_of_quasiSeparated (D.map ti)
  let X : EllObj B := ⟨D.obj i, D.map ti ≫ b, E'⟩
  let f₀ : (⟨c.pt, c.π.app i₀ ≫ b, E⟩ : EllObj B) ⟶ X :=
    { base := c.π.app i
      base_structureMap := c.w_assoc ti b
      total := gt
      isPullback := hgt
      zero_total := hz }
  -- `f₀` identifies `(E/S)` with the base change of `X` along `S ⟶ Dᵢ`, written as
  -- `S ⟶ Dᵢ ⟶ Dᵢ` to match the fibre statement
  let ι := EllObj.isoBaseChange f₀ ≪≫ X.baseChangeFunctor.mapIso
    ((Over.mapId (D.obj i)).app (Over.mk (c.π.app i))).symm
  -- the transported structure spreads out from `S` to some `Dⱼ` over `Dᵢ`
  obtain ⟨j, g, a', ha'⟩ := R.exists_map_baseChangeFunctor_map_eq_of_isLimit hR hc X
    (𝟙 (D.obj i)) (P.map ι.inv.op a)
  let f₂ := X.baseChangeFunctor.map (Over.homMk (c.π.app j) (c.w_assoc g (𝟙 (D.obj i))) :
    Over.mk (c.π.app i ≫ 𝟙 (D.obj i)) ⟶ Over.mk (D.map g ≫ 𝟙 (D.obj i)))
  refine ⟨j, g ≫ ti, E'.baseChange (D.map g ≫ 𝟙 (D.obj i)), ?_⟩
  -- the base change of `X` along `Dⱼ ⟶ Dᵢ` lies over `B` through `(D.map g ≫ 𝟙) ≫ D.map ti ≫ b`;
  -- it is the object `⟨D.obj j, (D.map g ≫ 𝟙) ≫ D.map ti ≫ b, E'.baseChange _⟩` by the definition
  -- of `EllObj.baseChangeFunctor`
  rw [show D.map (g ≫ ti) ≫ b = (D.map g ≫ 𝟙 (D.obj i)) ≫ D.map ti ≫ b by simp]
  -- the morphisms of bases of `ι.hom` and `f₂` are `𝟙 S` and `S ⟶ Dⱼ`
  -- (`EllObj.isoBaseChange_hom_base`, `EllObj.baseChangeFunctor_map_base`)
  refine ⟨ι.hom ≫ f₂, a', ?_, ?_⟩
  · have hι : ι.hom.base = 𝟙 _ := by
      simp only [ι, Iso.trans_hom, EllObj.comp_base, EllObj.isoBaseChange_hom_base,
        Functor.mapIso_hom, EllObj.baseChangeFunctor_map_base, Iso.symm_hom, Iso.app_inv,
        Over.mapId_inv_app_left, Over.mk_left]
      -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition, so `simp` cannot
      -- remove the identity
      exact Category.id_comp _
    refine (EllObj.comp_base ι.hom f₂).trans ?_
    rw [hι, EllObj.baseChangeFunctor_map_base]
    -- as above, the base of `X.baseChangeFunctor.obj T` is `T.left` by definition
    exact Category.id_comp _
  · calc P.map (ι.hom ≫ f₂).op a' = P.map ι.hom.op (P.map f₂.op a') :=
          Functor.map_comp_apply P f₂.op ι.hom.op a'
      _ = P.map ι.hom.op (P.map ι.inv.op a) := congrArg (P.map ι.hom.op) ha'
      _ = a := (P.mapIso ι.op).inv_hom_id_apply a

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
