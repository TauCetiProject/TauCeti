/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.RegularModel.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Orders of functions along the fibres of a Weierstrass model

Let `W` be a Weierstrass curve over a commutative ring `R`, with affine coordinate ring `R[W]`. The
fibres of the projective model `projModel W ⟶ Spec R` are irreducible, and the generic point of the
fibre over a prime `p` is the point of the affine chart `D₊(Z)` given by the prime ideal `p R[W]`.
Over a noetherian domain it follows that an element of `R[W]` which is nonzero modulo `p` has order
zero along the fibre over `p`. In particular so do the coordinate functions `x` and `y`, along every
fibre.

If the projective model is regular, it is a regular proper model of the curve over the fraction
field (`WeierstrassCurve.regularProperModel`), and the statement gives the orders along its fibres
of rational functions on the curve.

## Main results

* `WeierstrassCurve.exists_tautologicalPoint_eq_of_isFiberGenericPoint`: the generic point of the
  fibre over `p` is the point `p R[W]` of the affine chart.
* `WeierstrassCurve.ord_projModelFunctionFieldEquiv_symm_algebraMap_eq_zero`: an element of `R[W]`
  outside `p R[W]` has order zero at the generic point of the fibre over `p`.
* `WeierstrassCurve.ord_functionFieldEquiv_regularProperModel_eq_zero`: the corresponding statement
  for rational functions on the generic fibre of the regular proper model.
* `WeierstrassCurve.ord_functionFieldEquiv_regularProperModel_genericX_eq_zero` and
  `WeierstrassCurve.ord_functionFieldEquiv_regularProperModel_genericY_eq_zero`: the coordinate
  functions `x` and `y` have order zero along every fibre.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section Fiber

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- **The generic points of the fibres.** The generic point of the fibre of the projective model
over a prime `p` is the point of the affine chart given by the prime ideal `p R[W]`. -/
theorem exists_tautologicalPoint_eq_of_isFiberGenericPoint {y : W.projModel}
    (hy : W.projModelOver.IsFiberGenericPoint y) :
    ∃ P : Spec (.of W.toAffine.CoordinateRing), W.tautologicalPoint P = y ∧
      P.asIdeal = (W.projModelOver y).asIdeal.map (algebraMap R W.toAffine.CoordinateRing) := by
  have := (W.projModelOver y).isPrime
  have : Nontrivial R := (W.projModelOver y).nontrivial
  let P : Spec (.of W.toAffine.CoordinateRing) :=
    ⟨(W.projModelOver y).asIdeal.map (algebraMap R W.toAffine.CoordinateRing), inferInstance⟩
  have hP : W.projModelOver (W.tautologicalPoint P) = W.projModelOver y :=
    PrimeSpectrum.ext ((W.asIdeal_projModelOver_tautologicalPoint P).trans
      (Ideal.comap_map_eq_self_of_faithfullyFlat (B := W.toAffine.CoordinateRing) _))
  have hs : y ⤳ W.tautologicalPoint P := hy.specializes hP
  obtain ⟨Q, rfl⟩ := hs.mem_open W.tautologicalPoint.isOpenEmbedding.isOpen_range ⟨P, rfl⟩
  have hQP : Q.asIdeal ≤ P.asIdeal := (PrimeSpectrum.le_iff_specializes Q P).mpr
    (W.tautologicalPoint.isOpenEmbedding.isInducing.specializes_iff.mp hs)
  exact ⟨Q, rfl, hQP.antisymm
    (Ideal.map_le_iff_le_comap.mpr (W.asIdeal_projModelOver_tautologicalPoint Q).le)⟩

variable [IsDomain R] [IsNoetherianRing R]

/-- A function `r ∈ R[W]` that does not vanish at a point of the affine chart has order zero there.
-/
theorem ord_projModelFunctionFieldEquiv_symm_algebraMap_tautologicalPoint_eq_zero
    {P : Spec (.of W.toAffine.CoordinateRing)} {r : W.toAffine.CoordinateRing}
    (hr : r ∉ P.asIdeal) :
    W.projModel.ord (W.projModelFunctionFieldEquiv.symm (algebraMap _ _ r))
      (W.tautologicalPoint P) = 0 := by
  have hr0 : r ≠ 0 := fun h ↦ hr (h ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr0)
  let j := Spec.map (CommRingCat.ofHom (algebraMap W.toAffine.CoordinateRing
    (Localization.Away r)))
  have : IsDominant (j ≫ W.tautologicalPoint) := inferInstance
  refine (j ≫ W.tautologicalPoint).ord_eq_zero_of_functionFieldMap_eq_algebraMap
    (IsLocalization.Away.algebraMap_isUnit r)
    (W.functionFieldMap_projModelFunctionFieldEquiv_symm_algebraMap _ r) ?_
  obtain ⟨q, hq⟩ : P ∈ Set.range j :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hr
  exact ⟨q, by rw [Scheme.Hom.comp_apply, hq]⟩

/-- **Functions of order zero along a fibre.** An element `r` of the coordinate ring that is nonzero
modulo `p`, as an element of `R[W] ⧸ p R[W]`, has order zero at the generic point of the fibre of
the projective model over `p`. -/
theorem ord_projModelFunctionFieldEquiv_symm_algebraMap_eq_zero {y : W.projModel}
    (hy : W.projModelOver.IsFiberGenericPoint y) {r : W.toAffine.CoordinateRing}
    (hr : r ∉ (W.projModelOver y).asIdeal.map (algebraMap R W.toAffine.CoordinateRing)) :
    W.projModel.ord (W.projModelFunctionFieldEquiv.symm (algebraMap _ _ r)) y = 0 := by
  obtain ⟨P, rfl, hP⟩ := W.exists_tautologicalPoint_eq_of_isFiberGenericPoint hy
  exact W.ord_projModelFunctionFieldEquiv_symm_algebraMap_tautologicalPoint_eq_zero (hP ▸ hr)

end Fiber

section Model

variable {O : Type u} [CommRing O] [IsDomain O] (W : WeierstrassCurve O) {F : Type u} [Field F]
  [Algebra O F] [IsFractionRing O F]
  [∀ x : W.projModel, IsRegularLocalRing (W.projModel.presheaf.stalk x)]

/-- The rational function on the generic fibre given by the image of `r ∈ O[W]` in `F[W]` is, as a
rational function on the regular proper model, the one given by `r`. -/
theorem functionFieldEquiv_regularProperModel (r : W.toAffine.CoordinateRing) :
    (W.regularProperModel F).functionFieldEquiv
        ((W.map (algebraMap O F)).projModelFunctionFieldEquiv.symm (algebraMap _ _
          (Affine.CoordinateRing.map W.toAffine (algebraMap O F) r))) =
      W.projModelFunctionFieldEquiv.symm (algebraMap _ _ r) := by
  have := W.isDominant_projModelBaseChange (IsFractionRing.injective O F)
  rw [← functionFieldMap_projModelBaseChange]
  simp only [← genericFibreInclusion_regularProperModel]
  exact (W.regularProperModel F).functionFieldEquiv_functionFieldMap _

variable [IsNoetherianRing O] {y : (W.regularProperModel F).X}
  (hy : (W.regularProperModel F).toBase.IsFiberGenericPoint y)

include hy

/-- **Functions of order zero along the fibres of the regular proper model.** Let `W` be a
Weierstrass curve over `O` with regular projective model. At the generic point of the fibre over a
prime `p`, the rational function on the generic fibre given by an element `r` of `O[W]` outside
`p O[W]` has order zero. -/
theorem ord_functionFieldEquiv_regularProperModel_eq_zero {r : W.toAffine.CoordinateRing}
    (hr : r ∉ ((W.regularProperModel F).toBase y).asIdeal.map
      (algebraMap O W.toAffine.CoordinateRing)) :
    (W.regularProperModel F).X.ord ((W.regularProperModel F).functionFieldEquiv
        ((W.map (algebraMap O F)).projModelFunctionFieldEquiv.symm (algebraMap _ _
          (Affine.CoordinateRing.map W.toAffine (algebraMap O F) r)))) y = 0 := by
  rw [functionFieldEquiv_regularProperModel]
  -- the model is `projModel W` with its structure morphism, by definition
  exact W.ord_projModelFunctionFieldEquiv_symm_algebraMap_eq_zero hy hr

/-- **The coordinate function `x` has order zero along every fibre** of the regular proper model of
a Weierstrass equation. -/
theorem ord_functionFieldEquiv_regularProperModel_genericX_eq_zero :
    (W.regularProperModel F).X.ord ((W.regularProperModel F).functionFieldEquiv
      ((W.map (algebraMap O F)).projModelFunctionFieldEquiv.symm (Affine.genericX _))) y = 0 := by
  have h := W.ord_functionFieldEquiv_regularProperModel_eq_zero hy
    (Affine.CoordinateRing.XClass_notMem_map_algebraMap W.toAffine (PrimeSpectrum.isPrime _).ne_top
      0)
  simpa [Affine.CoordinateRing.map_XClass] using h

/-- **The coordinate function `y` has order zero along every fibre** of the regular proper model of
a Weierstrass equation. -/
theorem ord_functionFieldEquiv_regularProperModel_genericY_eq_zero :
    (W.regularProperModel F).X.ord ((W.regularProperModel F).functionFieldEquiv
      ((W.map (algebraMap O F)).projModelFunctionFieldEquiv.symm (Affine.genericY _))) y = 0 := by
  have h := W.ord_functionFieldEquiv_regularProperModel_eq_zero hy
    (Affine.CoordinateRing.YClass_notMem_map_algebraMap W.toAffine (PrimeSpectrum.isPrime _).ne_top
      0)
  simpa [Affine.CoordinateRing.map_YClass, Affine.CoordinateRing.YClass, Affine.genericY_def]
    using h

end Model

end WeierstrassCurve
