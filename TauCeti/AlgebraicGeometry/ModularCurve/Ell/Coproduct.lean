/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Coproduct
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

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

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.isIso_sigmaDesc_iff`: a family of arrows to `Y` makes `Y` the
  coproduct of its sources if and only if it does so on bases.
* `TauCeti.AlgebraicGeometry.EllObj.isIso_sigmaDesc_baseChangeFunctor_map`: base change of a fixed
  object of `Ell/B` takes disjoint unions of schemes to coproducts.
* `TauCeti.AlgebraicGeometry.EllObj.exists_iso_sigma_comp_eq`: an arrow into a coproduct decomposes
  its source as a coproduct.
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

/-- The arrow `sigmaDesc f` is an isomorphism if and only if its morphism of bases, which is given
by the morphisms of bases of the `f i`, is. -/
theorem isIso_sigmaDesc_iff (f : ∀ i, X i ⟶ Y) :
    IsIso (sigmaDesc f) ↔ IsIso (Sigma.desc fun i ↦ (f i).base) := by
  rw [isIso_iff_isIso_base, sigmaDesc_base]

/-- **Base change of a fixed object takes disjoint unions to coproducts**: if the scheme `T'` over
the base of `Y` is the disjoint union of the schemes `T i` through `t i : T i ⟶ T'`, then the base
change of `Y` to `T'` is the coproduct in `Ell/B` of its base changes to the `T i`. -/
theorem isIso_sigmaDesc_baseChangeFunctor_map {T : ι → Over Y.base} {T' : Over Y.base}
    (t : ∀ i, T i ⟶ T') [h : IsIso (Sigma.desc fun i ↦ (t i).left)] :
    IsIso (sigmaDesc fun i ↦ Y.baseChangeFunctor.map (t i)) :=
  -- the base of `Y.baseChangeFunctor.obj (T i)` is `(T i).left` by definition
  (isIso_sigmaDesc_iff _).mpr h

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

/-- The inclusions into a coproduct in `Ell/B` are monomorphisms. -/
instance mono_sigmaι (i : ι) : Mono (sigmaι X i) where
  right_cancellation f g h := hom_ext_of_comp (sigmaι X i) h <| by
    have h' := congrArg Hom.base h
    rw [comp_base, comp_base, sigmaι_base] at h'
    exact (cancel_mono _).mp h'

/-- **An arrow into a coproduct in `Ell/B` decomposes its source.** Every arrow `a : Y ⟶ sigma X` is
isomorphic to the coproduct of a family of arrows `b i : Z i ⟶ X i`. -/
-- `Z i` is the restriction of `Y` to the open and closed subscheme of its base over that of `X i`.
theorem exists_iso_sigma_comp_eq (a : Y ⟶ sigma X) :
    ∃ (Z : ι → EllObj B) (e : sigma Z ≅ Y) (b : ∀ i, Z i ⟶ X i),
      ∀ i, sigmaι Z i ≫ e.hom ≫ a = b i ≫ sigmaι X i := by
  let f (i : ι) := pullback.fst a.base (Sigma.ι (fun i ↦ (X i).base) i)
  let p (i : ι) : Y.baseChangeFunctor.obj (Over.mk (f i)) ⟶ Y :=
    Y.baseChangeFunctorHom (Over.mk (f i))
  have : IsIso (Sigma.desc (Sigma.ι fun i ↦ (X i).base)) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ (Sigma.ι _))).mp
      ⟨coproductIsCoproduct _⟩
  have hf : IsIso (Sigma.desc f) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk Y.base f)).mp
      (nonempty_isColimit_cofanMk_of_isPullback fun i ↦ .of_hasPullback a.base (Sigma.ι _ i))
  have : IsIso (sigmaDesc p) := (isIso_sigmaDesc_iff p).mpr <| by
    simp only [p, baseChangeFunctorHom_base]
    -- the base of `Y.baseChangeFunctor.obj T` is `T.left` by definition
    exact hf
  have hb (i : ι) : pullback.snd a.base (Sigma.ι (fun i ↦ (X i).base) i) ≫ (sigmaι X i).base =
      (p i ≫ a).base := by
    rw [comp_base, sigmaι_base, baseChangeFunctorHom_base]
    exact pullback.condition.symm
  refine ⟨_, asIso (sigmaDesc p), fun i ↦ Hom.lift (sigmaι X i) (p i ≫ a) _ (hb i), fun i ↦ ?_⟩
  rw [asIso_hom, sigmaι_sigmaDesc_assoc]
  exact (Hom.lift_comp _ _ _ _).symm

/-- `Ell/B` has all small coproducts. -/
instance : HasCoproducts.{u} (EllObj B) :=
  hasCoproducts_of_colimit_cofans _ fun X ↦ isColimitSigmaCofan X

end TauCeti.AlgebraicGeometry.EllObj
