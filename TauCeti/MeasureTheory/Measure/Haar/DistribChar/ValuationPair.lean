/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.RingTheory.Valuation.Pair
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
import TauCeti.MeasureTheory.Measure.Haar.ResidueClass

/-!
# The Haar character of the general linear group over a ring with a compact open valuation pair

Let `A` be a locally compact second countable commutative ring with a compact open subring `R` that
is a valuation pair in `A` (`Subring.IsValuationPair`). Examples are a nonarchimedean local field
with its integers, a finite product of these, and the finite adeles of a number field with the
integral finite adeles. Then an invertible matrix `g` over `A` scales additive Haar measure on
`ι → A` by the factor by which its determinant scales additive Haar measure on `A`. These rings
have zero divisors in general. This is the analogue of
`MeasureTheory.distribHaarChar_eq_distribHaarChar_det`, which is about locally compact fields; the
two overlap in the nonarchimedean local fields only, as `ℝ` and `ℂ` have no compact open subring.
For the finite adeles of a Dedekind domain it gives
`Matrix.GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det`.

The proof writes `g = k d k'` with `k, k' ∈ GL_ι(R)` and `d` diagonal
(`Subring.IsValuationPair.exists_eq_mul_diagonal_mul`). The matrices `k`, `k'` and their
determinants have Haar character one, as `R` is compact and open
(`MeasureTheory.distribHaarChar_unitsMap_subtype` for the determinants).

## Main results

* `Subring.IsValuationPair.distribHaarChar_eq_distribHaarChar_det`: the Haar character of `g` on
  `ι → A` is the Haar character of `det g` on `A`.
* `Subring.IsValuationPair.map_mulVec_eq_inv_distribHaarChar_smul`: a matrix whose determinant is
  a unit `u` carries an additive Haar measure to `(distribHaarChar A u)⁻¹` times itself.

## References

* A. Weil, *Basic Number Theory*, Chapter I, §2 (the module of an automorphism over a locally
  compact field is the module of its determinant).
-/

public section

open MeasureTheory Matrix

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] {R : Subring A}

namespace Subring.IsValuationPair

variable [SecondCountableTopology A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Haar character of `GL_n` is that of the determinant.** Let `A` be a locally compact second
countable commutative ring with a compact open subring `R` that is a valuation pair in `A`. An
invertible matrix `g` over `A` scales additive Haar measure on `ι → A` by the factor by which
multiplication by `det g` scales additive Haar measure on `A`. -/
theorem distribHaarChar_eq_distribHaarChar_det (hRv : R.IsValuationPair)
    (hR : IsCompact (R : Set A)) (hRo : IsOpen (R : Set A)) (g : GL ι A) :
    distribHaarChar (ι → A) g = distribHaarChar A (GeneralLinearGroup.det g) := by
  obtain ⟨k, k', d, hd⟩ := hRv.exists_eq_mul_diagonal_mul (g : Matrix ι ι A)
  -- The diagonal entries are units, since `g`, `k` and `k'` are invertible.
  have hdu : IsUnit (diagonal d) := by
    have h := g.isUnit
    rwa [hd, Units.isUnit_mul_units, Units.isUnit_units_mul] at h
  choose u hu using Pi.isUnit_iff.1 (isUnit_diagonal.1 hdu)
  have hg : g = GeneralLinearGroup.map R.subtype k * GeneralLinearGroup.diagonal u *
      GeneralLinearGroup.map R.subtype k' := by
    refine Units.ext ?_
    have hD : (GeneralLinearGroup.diagonal u : Matrix ι ι A) = diagonal d := by
      ext i j
      simp [diagonal_apply, hu]
    rw [Units.val_mul, Units.val_mul, hD, hd]
  have hdet (V : GL ι R) :
      distribHaarChar A (GeneralLinearGroup.det (GeneralLinearGroup.map R.subtype V)) = 1 := by
    rw [GeneralLinearGroup.map_det, distribHaarChar_unitsMap_subtype hR hRo]
  have hdiag : GeneralLinearGroup.det (GeneralLinearGroup.diagonal u) = ∏ i, u i :=
    Units.ext (by simp)
  simp only [hg, map_mul, distribHaarChar_map_subtype hR hRo, hdet, hdiag, distribHaarChar_diagGL,
    map_prod]

/-- **Change of variables by a matrix with unit determinant.** Let `A` be a locally compact second
countable commutative ring with a compact open subring `R` that is a valuation pair in `A`. A matrix
`M` whose determinant is a unit `u` carries an additive Haar measure on `ι → A` to
`(distribHaarChar A u)⁻¹` times itself. -/
theorem map_mulVec_eq_inv_distribHaarChar_smul (hRv : R.IsValuationPair)
    (hR : IsCompact (R : Set A)) (hRo : IsOpen (R : Set A)) [MeasurableSpace (ι → A)]
    [BorelSpace (ι → A)] (μ : Measure (ι → A)) [μ.IsAddHaarMeasure]
    {M : Matrix ι ι A} {u : Aˣ} (hM : M.det = u) :
    μ.map M.mulVec = (distribHaarChar A u)⁻¹ • μ := by
  let g : GL ι A := ((isUnit_iff_isUnit_det M).2 (hM ▸ u.isUnit)).unit
  have hg : GeneralLinearGroup.det g = u := Units.ext hM
  have h := Measure.map_smul_eq_inv_distribHaarChar_smul μ g
  rw [hRv.distribHaarChar_eq_distribHaarChar_det hR hRo, hg] at h
  have hgM : M.mulVec = (g • · : (ι → A) → ι → A) := funext fun v ↦ by
    rw [Units.smul_def, smul_eq_mulVec, IsUnit.unit_spec]
  rwa [hgM]

end Subring.IsValuationPair
