/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.CodimensionOne
public import TauCeti.AlgebraicGeometry.SpecialFiber.Weight
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# The weight of the exceptional curve of a point blowup

Let `X` be a locally Noetherian scheme over a local ring `R` with residue field `k`, and let `p` be
a closed point of the special fibre of `X` whose local ring is regular of dimension two, such as a
closed point of the special fibre of a regular model of a curve over a discrete valuation ring.
The special fibre of the blowup `π : Bl_p X ⟶ X` has a new component, the exceptional curve
`E ≅ ℙ¹_{κ(p)}` (`AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv`). This file
computes its weight `w = dim_k H⁰(E, 𝒪_E)`
(`AlgebraicGeometry.Scheme.Hom.specialFiberWeight`), the quantity in the intersection matrix of
the blowup (`AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_none_none`):
it is the residue degree `[κ(p) : k]` of `p`.

The identification `E ≅ ℙ¹_{κ(p)}` of
`AlgebraicGeometry.Scheme.IdealSheafData.exists_blowupExceptionalIsoProjectiveLine_of_closedPoint`
exhibits `E` as the fibre of `π` over `Spec κ(p) ⟶ X`.
Both `k`-structures on `E`, the one through the special fibre and the one through
`κ(p) ⊇ k`, agree after composing with the closed immersion `Spec k ⟶ Spec R`, so the
identification is one of schemes over `k`, and `H⁰(ℙ¹_{κ(p)}, 𝒪) = κ(p)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specialFiberWeight_pointBlowup_none`: the weight of the
  exceptional component of `Bl_p X` is the residue degree of `p` over `R`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for the exceptional divisor of
  the blowup of a regular fibred surface at a closed point.
* [The Stacks Project, Lemma 54.3.1](https://stacks.math.columbia.edu/tag/0AGQ), for the
  exceptional curve of the blowup of a regular point of dimension two.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
  {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]

/-- The exceptional divisor `E` of the blowup at `p`, regarded as a scheme over the residue field
`k` of `R` through the special fibre, has `dim_k H⁰(E, 𝒪_E) = [κ(p) : k]`. -/
private theorem finrank_cohomology_zero_trivial_exceptional_eq_residueDegree
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hpc : toBase p = closedPoint R)
    (h : (specialFiberι R ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase)).ker ≤
      (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase) :
    letI := subschemeOverResidueField h
    Module.finrank (ResidueField R) (Scheme.Modules.Cohomology (InvertibleSheaf.trivial
      ((X.fromSpecResidueField p).ker.comap
        (X.fromSpecResidueField p).ker.blowupToBase).subscheme).obj 0) =
      toBase.residueDegree p := by
  let := subschemeOverResidueField h
  obtain ⟨e, he, -⟩ :=
    IdealSheafData.exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  let κ := X.residueField p
  let k := ResidueField R
  -- The residue field of `R` maps to `κ(p)` through the residue field of `Spec R` at `toBase p`.
  let i : k ≃+* (Spec (.of R)).residueField (toBase p) :=
    (localResidueFieldEquiv (.of R)).trans
      ((Spec (.of R)).residueFieldCongr hpc.symm).commRingCatIsoToRingEquiv
  let := ((toBase.residueFieldMap p).hom.comp i.toRingHom).toAlgebra
  let q := projectiveLine κ ↘ Spec (.of κ)
  let : (projectiveLine κ).Over (Spec (.of k)) :=
    ⟨q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))⟩
  have htower : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (projectiveLine κ ↘ Spec (.of k)) := (rfl)
  have hL : Spec.map (CommRingCat.ofHom (localResidueFieldEquiv (.of R)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) =
        (Spec (.of R)).fromSpecResidueField (closedPoint R) := by
    refine Eq.trans ?_ (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact localResidueFieldEquiv_algebraMap (.of R) r
  have hi : Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) =
        (Spec (.of R)).fromSpecResidueField (toBase p) := by
    have : CommRingCat.ofHom i.toRingHom =
        CommRingCat.ofHom (localResidueFieldEquiv (.of R)).toRingHom ≫
          ((Spec (.of R)).residueFieldCongr hpc.symm).hom := rfl
    rw [this, Spec.map_comp, Category.assoc, hL]
    exact Scheme.residueFieldCongr_fromSpecResidueField _
  have heOver : e.hom.IsOver (Spec (.of k)) := by
    constructor
    have := IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (algebraMap R (ResidueField R))) Ideal.Quotient.mk_surjective
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))),
      Category.assoc, subschemeOverResidueField_comp, ← htower]
    have hw := he.w
    simp only [Category.assoc] at hw ⊢
    rw [reassoc_of% hw, ← Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← hi]
    have : CommRingCat.ofHom (algebraMap k κ) =
        CommRingCat.ofHom i.toRingHom ≫ toBase.residueFieldMap p := rfl
    rw [this, Spec.map_comp, Category.assoc]
  rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
    Scheme.Modules.finrank_cohomology_eq_finrank_mul htower,
    projectiveLine.finrank_cohomology_zero_trivial, mul_one]
  let := (toBase.residueFieldMap p).hom.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl κ) rfl

/-- **The weight of the exceptional curve is the residue degree of the centre.** Let `p` be a
closed point of the special fibre of a locally Noetherian scheme `X` over a local ring `R`, with
local ring regular of dimension two. The exceptional curve `E` of the blowup `Bl_p X` has weight
`dim_k H⁰(E, 𝒪_E) = [κ(p) : k]` over the residue field `k` of `R`. -/
theorem specialFiberWeight_pointBlowup_none
    [IsLocallyNoetherian X] (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (hpc : toBase p = closedPoint R) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberWeight
        (x := ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none : _))
        (by simpa using hpc) =
      toBase.residueDegree p := by
  rw [specialFiberWeight_def]
  have key (J : (X.fromSpecResidueField p).ker.blowup.IdealSheafData)
      (hJ : J = (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase)
      (h : (specialFiberι R ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase)).ker ≤ J) :
      letI := subschemeOverResidueField h
      Module.finrank (ResidueField R) (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial J.subscheme).obj 0) = toBase.residueDegree p := by
    subst hJ
    exact finrank_cohomology_zero_trivial_exceptional_eq_residueDegree toBase hp hdim hpc h
  exact key _ (Scheme.vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_none hp hdim)
    _

end AlgebraicGeometry.Scheme.Hom
