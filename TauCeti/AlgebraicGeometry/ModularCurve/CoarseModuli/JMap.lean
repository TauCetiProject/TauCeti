/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# The `j`-map of a coarse moduli scheme

Let `R` be a ring and let `𝒫` be a moduli problem on `Ell/R` with coarse moduli scheme `M(𝒫)`. The
`j`-invariant of an elliptic curve with level structure does not depend on the level structure, and
it defines a morphism `M(𝒫) ⟶ Spec R[X]` to the affine line on which `X` is the `j`-invariant. This
file defines this morphism and proves that it is compatible with morphisms of moduli problems and
with change of the ring `R`. It is finite if `𝒫` is finite over `Ell/R` and `R` is noetherian: see
`TauCeti/AlgebraicGeometry/ModularCurve/CoarseModuli/FiniteOverJLine.lean`.

## Main definitions

* `TauCeti.AlgebraicGeometry.CoarseModuliData.toJLine`: the morphism from a coarse moduli scheme
  over `R` to `Spec R[X]` given by the `j`-invariant.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.classify_toJLine`: on the base of an elliptic curve
  with level structure, the `j`-map is the `j`-invariant of the curve.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.exists_classify_eq_of_comp_toJLine_eq`: the points of
  the coarse moduli scheme over the `j`-invariant of an elliptic curve `E` over an algebraically
  closed field come from level structures on `E`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_toJLine`: the `j`-map is compatible with
  change of the ring `R`, when the coarse moduli scheme is.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isSMulRegular_map_appTop_comp_toJLine`: if the `j`-map
  is flat, then monic polynomials in `j` are nonzerodivisors on every base change of the coarse
  moduli scheme.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §8.2.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.CoarseModuliData

variable {R : Type u} [CommRing R] {P : ModuliProblem (Spec (.of R))} (C : CoarseModuliData P)

private theorem base_comp_toJLine {X Y : EllObj (Spec (.of R))} (f : X ⟶ Y) :
    f.base ≫ Y.curve.toJLine Y.structureMap = X.curve.toJLine X.structureMap := by
  rw [EllipticCurveGeom.comp_toJLine _ f.isPullback, f.base_structureMap]

/-- **The `j`-map of a coarse moduli scheme** over a ring `R`: the morphism to the affine line
`Spec R[X]` over `R` which sends the point classifying a level structure on an elliptic curve to the
`j`-invariant of the curve. -/
noncomputable def toJLine : C.M ⟶ Spec (.of R[X]) :=
  C.desc (fun X _ ↦ X.curve.toJLine X.structureMap) fun f _ ↦ (base_comp_toJLine f).symm

/-- The defining property of `toJLine`: on the base of an elliptic curve with level structure it is
the `j`-invariant of the curve. -/
@[reassoc (attr := simp)]
theorem classify_toJLine (X : EllObj (Spec (.of R))) (α : P.obj (op X)) :
    C.classify X α ≫ C.toJLine = X.curve.toJLine X.structureMap :=
  C.classify_desc _ (fun f _ ↦ (base_comp_toJLine f).symm) X α

/-- The `j`-map is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem toJLine_comp_SpecMap_C :
    C.toJLine ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) = C.structureMap :=
  C.hom_ext fun X α ↦ by simp

/-- **The geometric fibres of the `j`-map.** Let `E` be an elliptic curve over an algebraically
closed field. Every point of the coarse moduli scheme over the point `j(E)` of the affine line
classifies a level structure on `E` itself, since `j` determines `E`. -/
theorem exists_classify_eq_of_comp_toJLine_eq {K : Type u} [Field K] [IsAlgClosed K]
    {s : Spec (.of K) ⟶ Spec (.of R)} {E : EllipticCurveGeom (Spec (.of K))}
    {t : Spec (.of K) ⟶ C.M} (h : t ≫ C.toJLine = E.toJLine s) :
    ∃ α : P.obj (op ⟨_, s, E⟩), C.classify ⟨_, s, E⟩ α = t := by
  obtain ⟨s', F, β, rfl⟩ := C.surjective_algClosed K t
  rw [classify_toJLine] at h
  obtain rfl : s' = s := by
    simpa using congr($h ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
  obtain ⟨e, he, hz⟩ := (EllipticCurveGeom.toJLine_eq_iff_exists_iso s' E F).mp h.symm
  exact ⟨P.map (EllObj.isoOfPointedIso s' e he hz).hom.op β,
    by rw [C.classify_natural, EllObj.isoOfPointedIso_hom_base, Category.id_comp]⟩

/-- If a coarse moduli scheme over `R` is affine over `Spec R`, it is affine over the `j`-line. -/
instance isAffineHom_toJLine [IsAffineHom C.structureMap] : IsAffineHom C.toJLine := by
  have : IsAffineHom (C.toJLine ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) := by
    rw [toJLine_comp_SpecMap_C]
    infer_instance
  exact .of_comp _ (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))

/-- The morphisms of coarse moduli schemes induced by morphisms of moduli problems are morphisms
over the `j`-line. -/
@[reassoc (attr := simp)]
theorem map_toJLine {P' : ModuliProblem (Spec (.of R))} (C' : CoarseModuliData P') (φ : P ⟶ P') :
    C.map C' φ ≫ C'.toJLine = C.toJLine :=
  C.hom_ext fun X α ↦ by simp

/-- A property of morphisms holds for the `j`-map of a coarse moduli scheme of `𝒫` if and only if it
holds for that of an isomorphic moduli problem. -/
theorem morphismProperty_toJLine_iff {P' : ModuliProblem (Spec (.of R))} (C' : CoarseModuliData P')
    (e : P ≅ P') (W : MorphismProperty Scheme.{u}) [W.RespectsIso] :
    W C.toJLine ↔ W C'.toJLine := by
  rw [← C.map_toJLine C' e.hom, ← mapIso_hom]
  exact W.cancel_left_of_respectsIso _ _

/-- The `j`-map of a fine moduli scheme is the `j`-map of its universal elliptic curve. -/
theorem ofRepresentableBy_toJLine {V : EllObj (Spec (.of R))} (r : P.RepresentableBy V) :
    (ofRepresentableBy r).toJLine = V.curve.toJLine V.structureMap := by
  have h := (ofRepresentableBy r).classify_toJLine V (r.homEquiv (𝟙 V))
  rw [ofRepresentableBy_classify_homEquiv_id] at h
  -- the scheme `(ofRepresentableBy r).M` is `V.base`, by `ofRepresentableBy_M`
  exact (Category.id_comp _).symm.trans h

/-- **The `j`-map commutes with change of the base ring.** Let `φ : R →+* R'` be a ring homomorphism
and let `C'` be a coarse moduli scheme for a problem `P'` over `Ell/R'` with a morphism `ψ` to the
restriction of `P`. Suppose that `C'` is the base change of `C`, compatibly with the classifying
morphisms. Then the `j`-map of `C'` is the base change of the `j`-map of `C` along
`Spec R'[X] ⟶ Spec R[X]`. -/
theorem isPullback_toJLine {R' : Type u} [CommRing R'] (φ : R →+* R')
    {P' : ModuliProblem (Spec (.of R'))} (C' : CoarseModuliData P')
    (ψ : P' ⟶ P.restrict (Spec.map (CommRingCat.ofHom φ))) {ι : C'.M ⟶ C.M}
    (h : IsPullback ι C'.structureMap C.structureMap (Spec.map (CommRingCat.ofHom φ)))
    (hι : ∀ X α, C'.classify X α ≫ ι = C.classify ((EllObj.map _).obj X) (ψ.app _ α)) :
    IsPullback ι C'.toJLine C.toJLine (Spec.map (CommRingCat.ofHom (mapRingHom φ))) := by
  algebraize [φ]
  refine .of_bot (by simpa using h) (C'.hom_ext fun X α ↦ ?_) (isPullback_SpecMap_polynomial R R')
  rw [reassoc_of% hι]
  refine (C.classify_toJLine ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X) _).trans ?_
  rw [classify_toJLine_assoc, EllipticCurveGeom.toJLine_comp_SpecMap_mapRingHom]
  -- `(EllObj.map p).obj X` is by definition `X` with its structure morphism composed with `p`
  rfl

/-- **Monic polynomials in the `j`-invariant stay regular after base change.** Suppose that the
`j`-map of a coarse moduli scheme `C` over `R` is flat, and let `O` be the base change of `C` along
a homomorphism `φ : R →+* R'`. Then for every monic polynomial `f` over `R`, the function `f(j)` on
`O` is a nonzerodivisor on every affine open. -/
theorem isSMulRegular_map_appTop_comp_toJLine [Flat C.toJLine] {R' : Type u} [CommRing R']
    (φ : R →+* R') {O : Scheme.{u}} {i : O ⟶ C.M} {t : O ⟶ Spec (.of R')}
    (h : IsPullback i t C.structureMap (Spec.map (CommRingCat.ofHom φ))) {f : R[X]} (hf : f.Monic)
    (W : O.affineOpens) :
    IsSMulRegular Γ(O, W) (O.presheaf.map (homOfLE (le_top : W.val ≤ ⊤)).op
      ((i ≫ C.toJLine).appTop ((Scheme.ΓSpecIso (.of R[X])).inv f))) := by
  algebraize [φ]
  -- `O` is flat over the affine line over `R'`
  have hpoly := isPullback_SpecMap_polynomial R R'
  let t' : O ⟶ Spec (.of R'[X]) := hpoly.lift (i ≫ C.toJLine) t (by simpa using h.w)
  have ht' : IsPullback i t' C.toJLine
      (Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R R')))) :=
    .of_bot (by simpa [t'] using h) (hpoly.lift_fst _ _ _).symm hpoly
  have : Flat t' := MorphismProperty.of_isPullback ht' ‹_›
  -- the function `f(j)` on `O` is the pullback of the image of `f` in `R'[X]`
  rw [ht'.w, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv]
  exact t'.isSMulRegular_map_appTop (Scheme.isSMulRegular_ΓSpecIso_inv
    (hf.map (algebraMap R R')).isRegular.left.isSMulRegular) W

end TauCeti.AlgebraicGeometry.CoarseModuliData
