/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.CodimensionOne
public import TauCeti.AlgebraicGeometry.SpecialFiber.Weight
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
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
  have hk : CommRingCat.ofHom (algebraMap k κ) =
      (localResidueFieldEquiv (.of R)).toCommRingCatIso.hom ≫
        ((Spec (.of R)).residueFieldCongr hpc.symm).hom ≫ toBase.residueFieldMap p := by
    ext a
    simp [RingHom.algebraMap_toAlgebra, i]
  have hL : Spec.map (localResidueFieldEquiv (.of R)).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R k)) =
        (Spec (.of R)).fromSpecResidueField (closedPoint R) := by
    refine Eq.trans ?_ (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact localResidueFieldEquiv_algebraMap (.of R) r
  rw [projectiveLine.finrank_cohomology_zero_trivial_of_iso e ?_]
  · dsimp only [residueDegree]
    let := (toBase.residueFieldMap p).hom.toAlgebra
    refine Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl κ) ?_
    rw [RingEquiv.toRingHom_refl', RingHom.id_comp, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra]
  -- Both `k`-structures on `E` agree after the closed immersion `Spec k ⟶ Spec R`.
  have := isClosedImmersion_Spec_map_residue R
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R k))), Category.assoc,
    subschemeOverResidueField_comp, hk]
  have hw := he.w
  simp only [Category.assoc, Spec.map_comp] at hw ⊢
  rw [reassoc_of% hw, ← Hom.SpecMap_residueFieldMap_fromSpecResidueField, hL]
  congr 2
  exact (Scheme.residueFieldCongr_fromSpecResidueField _).symm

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
  -- Transport the helper along
  -- `vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_none`: a direct `rw` fails
  -- because the `Over` instance on the subscheme depends on the inclusion `h`.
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
