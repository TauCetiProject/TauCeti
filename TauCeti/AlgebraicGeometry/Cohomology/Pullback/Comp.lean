/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Comp

/-!
# Pullback on the cohomology of opens along a composite

Let `a : Z ⟶ W` and `b : W ⟶ X` be morphisms of schemes and `M` a sheaf of modules on `X`. This
file proves that pullback on the cohomology of opens
(`AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback`) is functorial: pulling back `Hⁿ(U, M)`
along `a ≫ b` is pulling back along `b` and then along `a`, followed by the isomorphism
`a^* b^* M ≅ (a ≫ b)^* M` of `Scheme.Modules.pullbackComp`.

At the level of underlying abelian sheaves this is the compatibility of the comparison
`g⁻¹ M ⟶ g^* M` with composition (`AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison_comp`),
and the functoriality of pullback of cohomology over objects of a site
(`CategoryTheory.Sheaf.H'.pullback_comp_pullback_sheafPullback`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_comp`: pullback on cohomology along a
  composite;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_comp_cohomologyOnPullback_of_comp_eq`:
  pullback on cohomology around a commutative square `a ≫ b = a' ≫ b'`, with the restriction
  along `TauCeti.AlgebraicGeometry.preimage_preimage_eq_of_comp_eq`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι`:
  the case of the square `g.resLE U U' hle ≫ U.ι = U'.ι ≫ g` of open subschemes, comparing
  pullback along `g` with pullback along its restriction `U' ⟶ U`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyResLETransport`: the bijective identification
  (`AlgebraicGeometry.Scheme.Hom.bijective_cohomologyResLETransport`, computed by
  `AlgebraicGeometry.Scheme.Hom.cohomologyResLETransport_apply`) of the cohomology of the open
  subscheme `U'` with coefficients in `(g.resLE U U' hle)^* (M|_U)` and in `(g^* M)|_{U'}`, and
  `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullbackι_cohomologyOnRes_cohomologyOnPullback`, the
  previous square read elementwise through it;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullbackι_cohomologyOnPullback_smul`: consequently,
  pullback along `g` respects the action of functions on `U`, which act on `Hⁿ(U, M)` through the
  open subscheme `U` (`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι`) and on
  `Hⁿ(U', g^* M)` through `g.resLE U U' hle`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_comp_cohomologyOnPullback_injective`:
  pulling back along `g` and then along a section `s` of `g` is injective on cohomology.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (preimage_preimage_eq_of_comp_eq)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X W Z : Scheme.{u}}

/-- **Pullback on cohomology along a composite.** Pulling back the cohomology of an open along
`a ≫ b` is pulling back along `b` and then along `a`, followed by the isomorphism
`a^* b^* M ≅ (a ≫ b)^* M` on coefficients. -/
@[reassoc]
theorem cohomologyOnPullback_comp (a : Z ⟶ W) (b : W ⟶ X) (M : X.Modules) (n : ℕ)
    (U : X.Opens) :
    (a ≫ b).cohomologyOnPullback M n U =
      b.cohomologyOnPullback M n U ≫
        a.cohomologyOnPullback ((Scheme.Modules.pullback b).obj M) n (b ⁻¹ᵁ U) ≫
          cohomologyOnMap ((Scheme.Modules.pullbackComp a b).hom.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U) := by
  rw [cohomologyOnPullback_def, cohomologyOnPullback_def, cohomologyOnPullback_def]
  refine (congrArg (· ≫ _) (CategoryTheory.Sheaf.H'.pullback_comp_pullback_sheafPullback
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology W)
    (L := Opens.grothendieckTopology Z) (Opens.map b.base) (Opens.map a.base)
    ((toSheaf X).obj M) n (𝟙 _) (𝟙 _)).symm).trans ?_
  -- Read every factor through the packaged forgetful functors, so that the composite is
  -- well typed and the naturality lemmas apply.
  change (_ ≫ _ ≫ _) ≫ _ = CategoryTheory.Sheaf.H'.pullback
      ((Opens.map b.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology W))
      ((Opens.map b.base).freeYonedaSheafToSheafPullback _ _) ((toSheaf X).obj M) n (𝟙 _) ≫
    ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
      ((toSheafPullbackComparison b).app M)).app (op (b ⁻¹ᵁ U)) ≫
    CategoryTheory.Sheaf.H'.pullback
      ((Opens.map a.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z))
      ((Opens.map a.base).freeYonedaSheafToSheafPullback _ _)
      ((Scheme.Modules.pullback b ⋙ toSheaf W).obj M) n (𝟙 _) ≫
    ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
      ((toSheafPullbackComparison a).app ((Scheme.Modules.pullback b).obj M))).app
        (op (a ⁻¹ᵁ b ⁻¹ᵁ U)) ≫
    ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
      ((toSheaf Z).map ((Scheme.Modules.pullbackComp a b).hom.app M))).app
        (op (a ⁻¹ᵁ b ⁻¹ᵁ U))
  rw [CategoryTheory.Sheaf.H'.pullback_naturality_assoc]
  -- The rest needs `erw`: on the left the last two factors are evaluated at `a⁻¹ b⁻¹ U` and at
  -- `(a ≫ b)⁻¹ U`, and on the right the pullback along `a` takes `(toSheaf X ⋙ b⁻¹).obj M` for
  -- `b⁻¹ ((toSheaf X).obj M)` and evaluates at `a⁻¹ (b⁻¹ U)`. These agree only up to unfolding
  -- `Functor.comp_obj` and `Opens.map`, so `rw` cannot reassociate or regroup the evaluated maps,
  -- and the closing `rfl` identifies the two sides after `toSheafPullbackComparison_comp`.
  erw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    toSheafPullbackComparison_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app]
  rfl

/-- On whole-scheme cohomology, pulling back along a composite first pulls back along each
morphism and then applies the composition isomorphism on the coefficients. -/
theorem cohomologyPullback_comp_apply (a : Z ⟶ W) (b : W ⟶ X)
    (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    (a ≫ b).cohomologyPullback M n x =
      cohomologyMap ((pullbackComp a b).hom.app M) n
        (a.cohomologyPullback ((Scheme.Modules.pullback b).obj M) n
          (b.cohomologyPullback M n x)) := by
  let y := (cohomologyOnTopIso M n).inv x
  have hy : (cohomologyOnTopIso M n).hom y = x := Iso.inv_hom_id_apply _ _
  have hcomposite := (a ≫ b).cohomologyOnTopIso_hom_cohomologyOnPullback M n y
  have hfirst := b.cohomologyOnTopIso_hom_cohomologyOnPullback M n y
  rw [hy] at hcomposite hfirst
  -- These pullbacks of the top open are top, so the whole-scheme comparison applies.
  let z : cohomologyOn ((Scheme.Modules.pullback b).obj M) n ⊤ := b.cohomologyOnPullback M n ⊤ y
  let w : cohomologyOn
      ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M)) n ⊤ :=
    a.cohomologyOnPullback _ n ⊤ z
  let c := (pullbackComp a b).hom.app M
  have hsecond := a.cohomologyOnTopIso_hom_cohomologyOnPullback
    ((Scheme.Modules.pullback b).obj M) n z
  have hcoeff := cohomologyOnTopIso_hom_cohomologyOnMap _ c n w
  simp only [cohomologyFunctor_map] at hcoeff
  calc
    _ = (cohomologyOnTopIso _ n).hom ((a ≫ b).cohomologyOnPullback M n ⊤ y) :=
      hcomposite.symm
    _ = (cohomologyOnTopIso _ n).hom (cohomologyOnMap c n ⊤ w) :=
      congrArg ((cohomologyOnTopIso _ n).hom : _ → _)
        (ConcreteCategory.congr_hom (cohomologyOnPullback_comp a b M n ⊤) y)
    _ = cohomologyMap c n ((cohomologyOnTopIso _ n).hom w) := hcoeff
    _ = cohomologyMap c n (a.cohomologyPullback _ n ((cohomologyOnTopIso _ n).hom z)) :=
      congrArg (cohomologyMap c n) hsecond
    _ = _ := congrArg (fun v ↦ cohomologyMap c n (a.cohomologyPullback _ n v)) hfirst

/-- Pullback on cohomology along equal morphisms `f = g`: pulling back along `f`, identifying
`f^* M` with `g^* M` and restricting from `f⁻¹ U` to `g⁻¹ U = f⁻¹ U` is pulling back along `g`. -/
lemma cohomologyOnPullback_congr {f g : Z ⟶ X} (h : f = g) (M : X.Modules) (n : ℕ)
    (U : X.Opens) :
    f.cohomologyOnPullback M n U ≫
        cohomologyOnMap ((Scheme.Modules.pullbackCongr h).hom.app M) n _ ≫
          cohomologyOnRes _ n (congrArg (· ⁻¹ᵁ U) h).ge =
      g.cohomologyOnPullback M n U := by
  subst h
  simp [Scheme.Modules.pullbackCongr, cohomologyOnRes_refl]

/-- **Pullback on cohomology around a commutative square.** For `a ≫ b = a' ≫ b'`, pulling back
along `b` and then `a`, identifying `a^* b^* M` with `a'^* b'^* M` and restricting to
`a'⁻¹ b'⁻¹ U = a⁻¹ b⁻¹ U` is pulling back along `b'` and then `a'`. -/
@[reassoc]
theorem cohomologyOnPullback_comp_cohomologyOnPullback_of_comp_eq {W' : Scheme.{u}}
    {a : Z ⟶ W} {b : W ⟶ X} {a' : Z ⟶ W'} {b' : W' ⟶ X} (h : a ≫ b = a' ≫ b')
    (M : X.Modules) (n : ℕ) (U : X.Opens) :
    b.cohomologyOnPullback M n U ≫
        a.cohomologyOnPullback ((Scheme.Modules.pullback b).obj M) n (b ⁻¹ᵁ U) ≫
          cohomologyOnMap ((Scheme.Modules.pullbackComp a b).hom.app M ≫
            (Scheme.Modules.pullbackCongr h).hom.app M ≫
              (Scheme.Modules.pullbackComp a' b').inv.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U) ≫
            cohomologyOnRes _ n (preimage_preimage_eq_of_comp_eq h U).le =
      b'.cohomologyOnPullback M n U ≫
        a'.cohomologyOnPullback ((Scheme.Modules.pullback b').obj M) n (b' ⁻¹ᵁ U) := by
  have hres := (cohomologyOnRes_comp_cohomologyOnMap
    ((Scheme.Modules.pullbackComp a' b').inv.app M) n (preimage_preimage_eq_of_comp_eq h U).le).symm
  have hc : ((a ≫ b).cohomologyOnPullback M n U ≫
      cohomologyOnMap ((Scheme.Modules.pullbackCongr h).hom.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U)) ≫
        cohomologyOnRes _ n (preimage_preimage_eq_of_comp_eq h U).le =
      (a' ≫ b').cohomologyOnPullback M n U :=
    (Category.assoc _ _ _).trans (cohomologyOnPullback_congr h M n U)
  calc _ = (b.cohomologyOnPullback M n U ≫
        a.cohomologyOnPullback ((Scheme.Modules.pullback b).obj M) n (b ⁻¹ᵁ U) ≫
          cohomologyOnMap ((Scheme.Modules.pullbackComp a b).hom.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U)) ≫
        cohomologyOnMap ((Scheme.Modules.pullbackCongr h).hom.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U) ≫
          cohomologyOnMap ((Scheme.Modules.pullbackComp a' b').inv.app M) n
            (a ⁻¹ᵁ b ⁻¹ᵁ U) ≫ cohomologyOnRes _ n (preimage_preimage_eq_of_comp_eq h U).le := by
        simp only [cohomologyOnMap_comp, Category.assoc]
    _ = (((a ≫ b).cohomologyOnPullback M n U ≫
        cohomologyOnMap ((Scheme.Modules.pullbackCongr h).hom.app M) n (a ⁻¹ᵁ b ⁻¹ᵁ U)) ≫
          cohomologyOnRes _ n (preimage_preimage_eq_of_comp_eq h U).le) ≫
            cohomologyOnMap ((Scheme.Modules.pullbackComp a' b').inv.app M) n
              (a' ⁻¹ᵁ b' ⁻¹ᵁ U) := by
        rw [← cohomologyOnPullback_comp, hres]
        exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    _ = _ := by
        rw [hc, cohomologyOnPullback_comp, Category.assoc, Category.assoc,
          ← cohomologyOnMap_comp, Iso.hom_inv_id_app, cohomologyOnMap_id]
        -- The identity is on `Hⁿ(a'⁻¹ b'⁻¹ U)` while the composite ends at `Hⁿ((a' ≫ b')⁻¹ U)`;
        -- these opens agree definitionally but not syntactically.
        erw [Category.comp_id]

/-- **Pullback on cohomology and open subschemes.** Let `g : X' ⟶ X`, and let `U'` and `U` be
opens of `X'` and `X` with `U' ≤ g⁻¹ U`, so that `g` restricts to `g.resLE U U' hle : U' ⟶ U`.
Pulling back from `U` to `g⁻¹ U` along `g`, restricting to `U'` and pulling back to the open
subscheme `U'` is pulling back to the open subscheme `U` and then along `g.resLE U U' hle`,
followed by the identification `(g.resLE U U' hle)^* (M|_U) ≅ (g^* M)|_{U'}`. -/
@[reassoc]
theorem cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι {X' : Scheme.{u}}
    (g : X' ⟶ X) (M : X.Modules) (n : ℕ) (U : X.Opens) (U' : X'.Opens) (hle : U' ≤ g ⁻¹ᵁ U) :
    g.cohomologyOnPullback M n U ≫ cohomologyOnRes _ n hle ≫
        U'.ι.cohomologyOnPullback ((Scheme.Modules.pullback g).obj M) n U' ≫
          cohomologyOnRes _ n U'.ι_preimage_self.ge =
      U.ι.cohomologyOnPullback M n U ≫ cohomologyOnRes _ n U.ι_preimage_self.ge ≫
        (g.resLE U U' hle).cohomologyOnPullback ((Scheme.Modules.pullback U.ι).obj M) n ⊤ ≫
          cohomologyOnMap ((Scheme.Modules.pullbackComp (g.resLE U U' hle) U.ι).hom.app M ≫
            (Scheme.Modules.pullbackCongr (g.resLE_comp_ι hle)).hom.app M ≫
              (Scheme.Modules.pullbackComp U'.ι g).inv.app M) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤) ≫
            cohomologyOnRes _ n (g.resLE U U' hle).preimage_top.ge := by
  rw [cohomologyOnRes_comp_cohomologyOnPullback_assoc,
    cohomologyOnRes_comp_cohomologyOnPullback_assoc,
    ← cohomologyOnPullback_comp_cohomologyOnPullback_of_comp_eq_assoc (g.resLE_comp_ι hle)]
  rw [cohomologyOnRes_comp_cohomologyOnMap_assoc]
  simp only [cohomologyOnRes_comp, Functor.comp_obj]

section Transport

variable {X' : Scheme.{u}} (g : X' ⟶ X) (M : X.Modules) (n : ℕ) {U : X.Opens} {U' : X'.Opens}
  (hle : U' ≤ g ⁻¹ᵁ U)

/-- The identification of the cohomology of the open subscheme `U'` with coefficients in
`(g.resLE U U' hle)^* (M|_U)` with that with coefficients in `(g^* M)|_{U'}`, along the
isomorphism of coefficients induced by `g.resLE U U' hle ≫ U.ι = U'.ι ≫ g`. -/
def cohomologyResLETransport :
    cohomologyOn ((Scheme.Modules.pullback (g.resLE U U' hle)).obj
        ((Scheme.Modules.pullback U.ι).obj M)) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤) →+
      cohomologyOn ((Scheme.Modules.pullback U'.ι).obj ((Scheme.Modules.pullback g).obj M)) n ⊤ :=
  (cohomologyOnRes _ n (g.resLE U U' hle).preimage_top.ge).hom.comp
    (cohomologyOnMap ((Scheme.Modules.pullbackComp (g.resLE U U' hle) U.ι).hom.app M ≫
      (Scheme.Modules.pullbackCongr (g.resLE_comp_ι hle)).hom.app M ≫
        (Scheme.Modules.pullbackComp U'.ι g).inv.app M) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤)).hom

/-- `cohomologyResLETransport` applies the isomorphism of coefficients induced by
`g.resLE U U' hle ≫ U.ι = U'.ι ≫ g` and then restricts along `(g.resLE U U' hle)⁻¹ ⊤ = ⊤`. -/
lemma cohomologyResLETransport_apply
    (z : cohomologyOn ((Scheme.Modules.pullback (g.resLE U U' hle)).obj
      ((Scheme.Modules.pullback U.ι).obj M)) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤)) :
    g.cohomologyResLETransport M n hle z =
      cohomologyOnRes _ n (g.resLE U U' hle).preimage_top.ge
        (cohomologyOnMap ((Scheme.Modules.pullbackComp (g.resLE U U' hle) U.ι).hom.app M ≫
          (Scheme.Modules.pullbackCongr (g.resLE_comp_ι hle)).hom.app M ≫
            (Scheme.Modules.pullbackComp U'.ι g).inv.app M) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤) z) :=
  (rfl)

/-- `cohomologyResLETransport` is bijective: it is induced by an isomorphism of coefficients and
the restriction between the equal opens `(g.resLE U U' hle)⁻¹ ⊤ = ⊤`. -/
lemma bijective_cohomologyResLETransport :
    Function.Bijective (g.cohomologyResLETransport M n hle) := by
  have : IsIso (cohomologyOnRes ((Scheme.Modules.pullback U'.ι).obj
      ((Scheme.Modules.pullback g).obj M)) n (g.resLE U U' hle).preimage_top.ge) :=
    ⟨cohomologyOnRes _ n le_top, by rw [cohomologyOnRes_comp, cohomologyOnRes_refl],
      by rw [cohomologyOnRes_comp, cohomologyOnRes_refl]⟩
  rw [cohomologyResLETransport, AddMonoidHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso
    ((cohomologyOnFunctor _ n _).mapIso
      ((Scheme.Modules.pullbackComp (g.resLE U U' hle) U.ι).app M ≪≫
        (Scheme.Modules.pullbackCongr (g.resLE_comp_ι hle)).app M ≪≫
          ((Scheme.Modules.pullbackComp U'.ι g).app M).symm)).hom)

/-- `cohomologyResLETransport` is linear over the base ring of `U'`. -/
lemma cohomologyResLETransport_smul {R : Type u} [CommRing R]
    [U'.toScheme.Over (Spec (.of R))] (r : R)
    (z : cohomologyOn ((Scheme.Modules.pullback (g.resLE U U' hle)).obj
      ((Scheme.Modules.pullback U.ι).obj M)) n ((g.resLE U U' hle) ⁻¹ᵁ ⊤)) :
    g.cohomologyResLETransport M n hle (r • z) = r • g.cohomologyResLETransport M n hle z := by
  rw [base_smul_cohomologyOn, base_smul_cohomologyOn, cohomologyResLETransport_apply,
    cohomologyResLETransport_apply, ← cohomologyOnMapLinear_apply, LinearMap.map_smul,
    cohomologyOnMapLinear_apply, ← cohomologyOnResLinear_apply, LinearMap.map_smul,
    cohomologyOnResLinear_apply]

/-- The elementwise form of `cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι`:
pulling back a class on `U` along `g`, restricting to `U'` and passing to the open subscheme `U'`
is passing to the open subscheme `U`, pulling back along `g.resLE U U' hle` and transporting the
coefficients. -/
lemma cohomologyOnPullbackι_cohomologyOnRes_cohomologyOnPullback (c : cohomologyOn M n U) :
    U'.cohomologyOnPullbackι _ n (cohomologyOnRes _ n hle (g.cohomologyOnPullback M n U c)) =
      g.cohomologyResLETransport M n hle
        ((g.resLE U U' hle).cohomologyOnPullback _ n ⊤ (U.cohomologyOnPullbackι M n c)) := by
  have hsq := ConcreteCategory.congr_hom
    (g.cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι M n U U' hle) c
  simp only [ConcreteCategory.comp_apply, ← Scheme.Opens.cohomologyOnPullbackι_apply] at hsq
  exact hsq

end Transport

/-- **Pullback on cohomology respects functions on opens.** Functions on an open `U` of `X` act on
`Hⁿ(U, M)` through the cohomology of the open subscheme `U`
(`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι`). If `x` is `r` times `y` in this sense,
then the pullbacks of `x` and `y` along `g`, restricted to an open `U' ≤ g⁻¹ U`, differ by the
function `(g.resLE U U' hle)^* r` on `U'` in the same sense. -/
theorem cohomologyOnPullbackι_cohomologyOnPullback_smul {X' : Scheme.{u}} (g : X' ⟶ X)
    (M : X.Modules) (n : ℕ) (U : X.Opens) (U' : X'.Opens) (hle : U' ≤ g ⁻¹ᵁ U)
    (r : Γ(U.toScheme, ⊤)) (x y : cohomologyOn M n U)
    (hxy : U.cohomologyOnPullbackι M n x = r • U.cohomologyOnPullbackι M n y) :
    U'.cohomologyOnPullbackι ((Scheme.Modules.pullback g).obj M) n
        (cohomologyOnRes _ n hle (g.cohomologyOnPullback M n U x)) =
      (g.resLE U U' hle).appTop r •
        U'.cohomologyOnPullbackι ((Scheme.Modules.pullback g).obj M) n
          (cohomologyOnRes _ n hle (g.cohomologyOnPullback M n U y)) := by
  simp only [cohomologyOnPullbackι_cohomologyOnRes_cohomologyOnPullback, hxy,
    cohomologyOnPullback_smul, cohomologyResLETransport_apply]
  rw [← cohomologyOnMapLinear_apply, LinearMap.map_smul, cohomologyOnMapLinear_apply,
    ← cohomologyOnResLinear_apply, LinearMap.map_smul, cohomologyOnResLinear_apply]

/-- **Pullback along a retraction is injective on cohomology.** If `s ≫ g = 𝟙 X`, then pulling
back the cohomology `Hⁿ(U, M)` of an open `U` of `X` along `g` and then along `s` is injective. In
particular pullback along `g` is injective. -/
theorem cohomologyOnPullback_comp_cohomologyOnPullback_injective {s : X ⟶ W} {g : W ⟶ X}
    (h : s ≫ g = 𝟙 X) (M : X.Modules) (n : ℕ) (U : X.Opens) :
    Function.Injective (g.cohomologyOnPullback M n U ≫
      s.cohomologyOnPullback ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U)) := by
  -- Pullback along `U.ι = (U.ι ≫ s) ≫ g`, injective after restricting to the open subscheme `U`,
  -- factors through pullback along `g` and then along `s`.
  have h' : (U.ι ≫ s) ≫ g = U.ι := by rw [Category.assoc, h, Category.comp_id]
  have e₀ := fun z ↦ ConcreteCategory.congr_hom (cohomologyOnPullback_congr h' M n U) z
  simp only [ConcreteCategory.comp_apply] at e₀
  have e₁ (z : cohomologyOn M n U) : ((U.ι ≫ s) ≫ g).cohomologyOnPullback M n U z =
      cohomologyOnMap ((Scheme.Modules.pullbackComp (U.ι ≫ s) g).hom.app M) n _
        ((U.ι ≫ s).cohomologyOnPullback _ n (g ⁻¹ᵁ U) (g.cohomologyOnPullback M n U z)) :=
    ConcreteCategory.congr_hom (cohomologyOnPullback_comp (U.ι ≫ s) g M n U) z
  have e₂ (z) : (U.ι ≫ s).cohomologyOnPullback ((Scheme.Modules.pullback g).obj M) n (g ⁻¹ᵁ U) z =
      cohomologyOnMap ((Scheme.Modules.pullbackComp U.ι s).hom.app _) n _
        (U.ι.cohomologyOnPullback _ n (s ⁻¹ᵁ g ⁻¹ᵁ U) (s.cohomologyOnPullback _ n (g ⁻¹ᵁ U) z)) :=
    ConcreteCategory.congr_hom (cohomologyOnPullback_comp U.ι s _ n (g ⁻¹ᵁ U)) z
  intro x y hxy
  apply U.cohomologyOnPullbackι_injective M n
  rw [Scheme.Opens.cohomologyOnPullbackι_apply, Scheme.Opens.cohomologyOnPullbackι_apply, ← e₀ x,
    ← e₀ y, e₁ x, e₁ y, e₂, e₂]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
  rw [hxy]

/-- Pullback along a morphism with a section is injective on whole-scheme cohomology. -/
theorem cohomologyPullback_injective_of_comp_eq_id {s : X ⟶ W} {g : W ⟶ X}
    (h : s ≫ g = 𝟙 X) (M : X.Modules) (n : ℕ) :
    Function.Injective (g.cohomologyPullback M n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hzero ↦ ?_
  have htop := (g.cohomologyOnPullback_cohomologyOnTopIso_inv_eq_zero_iff M n x).2 hzero
  have htop_zero : (cohomologyOnTopIso M n).inv x = 0 := by
    apply cohomologyOnPullback_comp_cohomologyOnPullback_injective h M n ⊤
    simp only [ConcreteCategory.comp_apply, htop, map_zero]
  apply (ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso M n).inv).1
  simpa only [map_zero] using htop_zero

end AlgebraicGeometry.Scheme.Hom
