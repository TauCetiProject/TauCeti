/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Coproduct
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell

/-!
# Coproducts in the category `Ell/B`

The category `Ell/B` of elliptic curves over `B`-schemes has all small coproducts: the coproduct of
a family of objects `(E i / S i)` is the elliptic curve `∐ E i` over `∐ S i`
(`TauCeti.AlgebraicGeometry.EllObj.sigma`), and the inclusions, which are cartesian squares, make
it a coproduct in `Ell/B` (`TauCeti.AlgebraicGeometry.EllObj.isColimitSigmaCofan`).

The point is that arrows of `Ell/B` are *cartesian* squares: a family of cartesian squares from
`E i / S i` to a fixed `E / S` assembles to a cartesian square from `∐ E i / ∐ S i`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.sigma`: the coproduct of a family of objects of `Ell/B`.
* `TauCeti.AlgebraicGeometry.EllObj.sigmaι`: the inclusions.
* `TauCeti.AlgebraicGeometry.EllObj.sigmaDesc`: the arrow out of the coproduct given by a family of
  arrows.
* `TauCeti.AlgebraicGeometry.EllObj.isColimitSigmaCofan`: `sigma X` is the coproduct in `Ell/B`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

variable {B : Scheme.{u}} {ι : Type u} (X : ι → EllObj B)

/-- The **coproduct** in `Ell/B` of a family of objects `(E i / S i)`: the elliptic curve `∐ E i`
over the `B`-scheme `∐ S i`. -/
-- An `abbrev`, so that its base and its curve are reducibly coproducts, and morphisms out of
-- coproducts of schemes compose with them.
noncomputable abbrev sigma : EllObj B where
  base := ∐ fun i ↦ (X i).base
  structureMap := Sigma.desc fun i ↦ (X i).structureMap
  curve := EllipticCurveGeom.sigma fun i ↦ (X i).curve

/-- The inclusion of a member of a family of objects of `Ell/B` in the coproduct. -/
noncomputable def sigmaι (i : ι) : X i ⟶ sigma X where
  base := Sigma.ι (fun i ↦ (X i).base) i
  base_structureMap := Sigma.ι_comp_desc _ _
  total := Sigma.ι (fun i ↦ (X i).curve.carrier) i
  isPullback := EllipticCurveGeom.isPullback_sigmaι (fun i ↦ (X i).curve) i
  zero_total := EllipticCurveGeom.zero_sigmaι (fun i ↦ (X i).curve) i

@[simp]
theorem sigmaι_base (i : ι) : (sigmaι X i).base = Sigma.ι (fun i ↦ (X i).base) i :=
  (rfl)

@[simp]
theorem sigmaι_total (i : ι) : (sigmaι X i).total = Sigma.ι (fun i ↦ (X i).curve.carrier) i :=
  (rfl)

variable {X} {Y : EllObj B}

-- The square of `sigmaDesc` is cartesian since it is so over each member of the open cover of
-- `∐ S i` by the `S i`.
private theorem isPullback_sigmaDesc (f : ∀ i, X i ⟶ Y) :
    IsPullback (Sigma.desc fun i ↦ (f i).total)
      (Limits.Sigma.map fun i ↦ (X i).curve.structureMap) Y.curve.structureMap
      (Sigma.desc fun i ↦ (f i).base) := by
  refine (Scheme.isPullback_of_openCover _ _ _ _ (sigmaOpenCover fun i ↦ (X i).base)
    fun i ↦ ?_).flip
  have h : IsPullback _ _ (Limits.Sigma.map fun i ↦ (X i).curve.structureMap) _ :=
    (sigmaι X i).isPullback
  refine (f i).isPullback.flip.of_iso h.isoPullback (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans h.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans <| (Sigma.ι_comp_desc (fun i ↦ (f i).total) i).symm.trans
      (h.isoPullback_hom_fst_assoc _).symm
  · exact (Category.comp_id _).trans <| (Sigma.ι_comp_desc (fun i ↦ (f i).base) i).symm.trans
      (Category.id_comp _).symm
  · simp

/-- The arrow out of the coproduct in `Ell/B` given by a family of arrows. -/
noncomputable def sigmaDesc (f : ∀ i, X i ⟶ Y) : sigma X ⟶ Y where
  base := Sigma.desc fun i ↦ (f i).base
  base_structureMap := Sigma.hom_ext _ _ fun i ↦ by
    simp
  total := Sigma.desc fun i ↦ (f i).total
  isPullback := isPullback_sigmaDesc f
  zero_total := Sigma.hom_ext _ _ fun i ↦ by
    simp

@[simp]
theorem sigmaDesc_base (f : ∀ i, X i ⟶ Y) : (sigmaDesc f).base = Sigma.desc fun i ↦ (f i).base :=
  (rfl)

@[simp]
theorem sigmaDesc_total (f : ∀ i, X i ⟶ Y) :
    (sigmaDesc f).total = Sigma.desc fun i ↦ (f i).total :=
  (rfl)

/-- An arrow out of the coproduct restricts to the given arrows. -/
@[reassoc (attr := simp)]
theorem sigmaι_sigmaDesc (f : ∀ i, X i ⟶ Y) (i : ι) : sigmaι X i ≫ sigmaDesc f = f i :=
  hom_ext (Sigma.ι_comp_desc _ _)

/-- Two arrows out of a coproduct in `Ell/B` are equal if they agree on its members. -/
theorem sigma_hom_ext {f g : sigma X ⟶ Y} (h : ∀ i, sigmaι X i ≫ f = sigmaι X i ≫ g) : f = g :=
  hom_ext <| Sigma.hom_ext _ _ fun i ↦ congrArg Hom.total (h i)

variable (X) in
/-- The object `sigma X`, with its inclusions, is the coproduct in `Ell/B`. -/
noncomputable def isColimitSigmaCofan : IsColimit (Cofan.mk (sigma X) (sigmaι X)) :=
  Cofan.IsColimit.mk _ (fun c ↦ sigmaDesc c.inj) (fun _ _ ↦ sigmaι_sigmaDesc _ _)
    fun _ _ hm ↦ sigma_hom_ext fun i ↦ (hm i).trans (sigmaι_sigmaDesc _ _).symm

/-- `Ell/B` has all small coproducts. -/
instance : HasCoproducts.{u} (EllObj B) :=
  hasCoproducts_of_colimit_cofans _ fun X ↦ isColimitSigmaCofan X

end TauCeti.AlgebraicGeometry.EllObj
