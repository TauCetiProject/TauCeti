/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Complex conjugation of isogenies of complex tori

Complex conjugation `conj : ℂ → ℂ` carries the Weierstrass curve `E_Λ` of a lattice `Λ` to the
conjugate curve `E_Λ.map conj`, and an isogeny `φ : E_Λ → E_{Λ'}` to its base change
`φ.map conj : E_Λ.map conj → E_{Λ'}.map conj` (`TauCeti.Isogeny.map`). On the analytic side
the conjugate curve is the curve of the conjugate lattice: `E_Λ.map conj = E_{conj Λ}`
(`PeriodPair.weierstrassCurve_star`), and the conjugate of the point of `z` is the point of
`conj z` (`PeriodPair.mk_map_conj_weierstrassPoint`).

This file packages that identification as the degree-one isogeny
`PeriodPair.mapConjIsogeny Λ : E_Λ.map conj → E_{conj Λ}` of the trivial change of variables, and
shows that it carries the conjugate of the scalar isogeny `z ↦ c z` of `c Λ ⊆ Λ'` to the scalar
isogeny `z ↦ conj c · z` of `conj c · conj Λ ⊆ conj Λ'` (`PeriodPair.scalarIsogeny_map_conj`).
In other words, complex conjugation of complex tori `ℂ / Λ → ℂ / conj Λ` and of their scalar
isogenies is the base change of curves and isogenies along `conj`. This is how complex
conjugation acts on CM curves and on their cyclic isogenies, for instance on Heegner points.

## Main definitions

* `PeriodPair.mapConjIsogeny`: the isomorphism `E_Λ.map conj → E_{conj Λ}`.

## Main results

* `PeriodPair.pointMap_ofIsogeny_mapConjIsogeny`: it sends the conjugate of the point of `z` to
  the point of `conj z`.
* `PeriodPair.scalarIsogeny_map_conj`: the conjugate of a scalar isogeny is the scalar isogeny of
  the conjugate scalar between the conjugate lattices.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §I.4 and §II.2.
-/

public noncomputable section

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- The identification of the conjugate `E_Λ.map conj` of the curve of a lattice `Λ` with the
curve `E_{conj Λ}` of the conjugate lattice, as the isogeny of the trivial change of variables
along `PeriodPair.weierstrassCurve_star`. -/
def mapConjIsogeny :
    Isogeny (L.weierstrassCurve.toAffine.map (starRingEnd ℂ)) (star L).weierstrassCurve.toAffine :=
  variableChangeIsogeny 1 (by rw [one_smul]; exact L.weierstrassCurve_star.symm)

/-- The identification `E_Λ.map conj → E_{conj Λ}` is the isogeny of the trivial change of
variables. -/
theorem mapConjIsogeny_def :
    L.mapConjIsogeny =
      variableChangeIsogeny 1 (by rw [one_smul]; exact L.weierstrassCurve_star.symm) :=
  (rfl)

/-- The identification of the conjugate curve with the curve of the conjugate lattice is an
isomorphism. -/
@[simp]
theorem degree_mapConjIsogeny : L.mapConjIsogeny.degree = 1 := by
  rw [mapConjIsogeny_def, degree_variableChangeIsogeny]

/-- The identification `E_Λ.map conj → E_{conj Λ}` sends the conjugate of the point of `z` to the
point of `conj z`. -/
@[simp]
theorem pointMap_ofIsogeny_mapConjIsogeny (z : ℂ) :
    (Hom.ofIsogeny L.mapConjIsogeny).pointMap
        ((L.weierstrassPoint z).mapAlong (starRingEnd ℂ) (starRingEnd ℂ).injective) =
      (star L).weierstrassPoint (conj z) := by
  have key := L.mk_map_conj_weierstrassPoint z
  rw [← one_smul (VariableChange ℂ) (⟨_, _⟩ : PointedWeierstrassCurve ℂ),
    PointedWeierstrassCurve.smul_mk] at key
  obtain ⟨-, h⟩ := PointedWeierstrassCurve.mk.inj key
  rw [mapConjIsogeny_def, VariableChange.pointMap_ofIsogeny_variableChangeIsogeny,
    AddEquiv.cast_apply, Point.coe_addEquivVariableChange_symm]
  exact cast_eq_iff_heq.mpr h

variable {L} {L' : PeriodPair} (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice)

include h in
/-- If `c Λ ⊆ Λ'`, then `conj c · conj Λ ⊆ conj Λ'`. -/
theorem coe_star_mul_mem_lattice_star {z : ℂ} (hz : z ∈ (star L).lattice) :
    ((star c : ℂˣ) : ℂ) * z ∈ (star L').lattice := by
  rw [mem_lattice_star_iff] at hz ⊢
  simpa [Units.coe_star] using h _ hz

/-- **Complex conjugation of a scalar isogeny.** Under the identifications
`E_Λ.map conj = E_{conj Λ}`, the conjugate of the scalar isogeny `z ↦ c z` from `E_Λ` to
`E_{Λ'}` is the scalar isogeny `z ↦ conj c · z` from `E_{conj Λ}` to `E_{conj Λ'}`. -/
theorem scalarIsogeny_map_conj :
    L'.mapConjIsogeny.comp ((scalarIsogeny c h).map (starRingEnd ℂ)) =
      (scalarIsogeny (star c) fun _ ↦ coe_star_mul_mem_lattice_star c h).comp L.mapConjIsogeny := by
  apply Hom.ofIsogeny_injective
  refine Hom.ext_pointMap fun P ↦ ?_
  -- Every point of the conjugate curve is the conjugate of the point of some `z`.
  obtain ⟨Q, rfl⟩ := Point.mapAlong_surjective _ (starRingEnd ℂ).injective
    (starRingEnd ℂ).surjective P
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective Q
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    Hom.comp_pointMap, ← Hom.ofIsogeny_map, Hom.pointMap_map, pointMap_ofIsogeny_scalarIsogeny,
    scalarPointHom_weierstrassPoint, pointMap_ofIsogeny_mapConjIsogeny,
    pointMap_ofIsogeny_mapConjIsogeny, pointMap_ofIsogeny_scalarIsogeny,
    scalarPointHom_weierstrassPoint, map_mul, Units.coe_star, starRingEnd_apply]

end PeriodPair
