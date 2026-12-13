/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Haar
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Splitting

/-!
# Covolumes and the determinant of a splitting

Concatenate bases of two complementary subspaces by transporting their product basis
along addition. The covolume of the resulting lattice is the product of the two covolumes
times the splitting coefficient (`ZLattice.covolume_span_prodEquivOfIsCompl`). This applies
in particular to coroot bases in Arthur's splitting formula.

In arbitrary bases the coefficient is the absolute determinant of the matrix of addition,
multiplied by the ambient basis covolume and divided by the two source basis covolumes
(`Submodule.addHaarSplittingCoeff_eq_abs_det_mul_div`). This calculation also works for
singular square matrices, with no direct sum hypothesis.
-/

public section

open MeasureTheory Module Submodule ZSpan

variable {ι κ E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The half-open fundamental domain of a product basis is the product of the two
half-open fundamental domains. -/
@[simp] theorem ZSpan.fundamentalDomain_prod {K : Type*} [NormedField K] [LinearOrder K]
    [NormedSpace K E] [NormedSpace K F] (b : Basis ι K E) (c : Basis κ K F) :
    fundamentalDomain (b.prod c) = fundamentalDomain b ×ˢ fundamentalDomain c := by
  ext
  simp [Sum.forall]

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace ZLattice

variable {p q : Submodule ℝ E} (μ : Measure E) (ν : Measure p) (ρ : Measure q)
  [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]

/-- Concatenating bases of complementary subspaces multiplies their lattice covolumes
with the splitting coefficient as correction factor. -/
theorem covolume_span_prodEquivOfIsCompl [Finite ι] [Finite κ] (h : IsCompl p q)
    (b : Basis ι ℝ p) (c : Basis κ ℝ q) :
    have := ((b.prod c).map (p.prodEquivOfIsCompl q h)).finiteDimensional_of_finite
    covolume (span ℤ (Set.range ((b.prod c).map (p.prodEquivOfIsCompl q h)))) μ =
      p.addHaarSplittingCoeff q μ ν ρ *
        (covolume (span ℤ (Set.range b)) ν * covolume (span ℤ (Set.range c)) ρ) := by
  extract_lets
  rw [covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ μ),
    covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b ν),
    covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain c ρ),
    ← map_fundamentalDomain, fundamentalDomain_prod, ← measureReal_prod_prod]
  simp only [measureReal_def, addHaar_image_prodEquivOfIsCompl p q μ ν ρ h,
    ENNReal.toReal_mul, ENNReal.coe_toReal]

end ZLattice

namespace Submodule

open ZLattice

variable (p q : Submodule ℝ E) [Fintype ι] [Fintype κ] [DecidableEq (ι ⊕ κ)]

/-- Compute the splitting coefficient in any three bases with matching dimensions.
The determinant is zero for a singular addition map. The covolume factors allow all
three Haar measures to be chosen independently of the bases. -/
theorem addHaarSplittingCoeff_eq_abs_det_mul_div (μ : Measure E) (ν : Measure p) (ρ : Measure q)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]
    (a : Basis (ι ⊕ κ) ℝ E) (b : Basis ι ℝ p) (c : Basis κ ℝ q) :
    have := a.finiteDimensional_of_finite
    (p.addHaarSplittingCoeff q μ ν ρ : ℝ) =
      |(LinearMap.toMatrix (b.prod c) a (p.subtype.coprod q.subtype)).det| *
        covolume (span ℤ (Set.range a)) μ /
          (covolume (span ℤ (Set.range b)) ν * covolume (span ℤ (Set.range c)) ρ) := by
  extract_lets
  by_cases h : IsCompl p q
  · let d := (b.prod c).map (p.prodEquivOfIsCompl q h)
    have hd : a.toMatrix d = LinearMap.toMatrix (b.prod c) a (p.subtype.coprod q.subtype) := by
      ext
      simp [d, Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rw [eq_div_iff (mul_ne_zero (covolume_ne_zero _ ν) (covolume_ne_zero _ ρ)),
      ← covolume_span_prodEquivOfIsCompl μ ν ρ h b c,
      covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain d μ),
      covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain a μ),
      measureReal_fundamentalDomain d μ a, Basis.det_apply, hd]
  · have hz := (p.addHaarSplittingCoeff_eq_zero_iff q μ ν ρ).mpr h
    have hdet : (LinearMap.toMatrix (b.prod c) a (p.subtype.coprod q.subtype)).det = 0 := by
      by_contra hn
      apply (p.addHaarSplittingCoeff_ne_zero_iff_bijective q μ ν ρ).mpr _ hz
      rw [← LinearEquiv.coe_ofIsUnitDet (isUnit_iff_ne_zero.mpr hn)]
      exact (LinearEquiv.ofIsUnitDet _).bijective
    simp [hz, hdet]

/-- With the Haar measures normalized by the bases, the coefficient is precisely the
absolute determinant of the matrix whose columns are the two lists of basis vectors. -/
theorem addHaarSplittingCoeff_addHaar (a : Basis (ι ⊕ κ) ℝ E) (b : Basis ι ℝ p) (c : Basis κ ℝ q) :
    have := a.finiteDimensional_of_finite
    (p.addHaarSplittingCoeff q a.addHaar b.addHaar c.addHaar : ℝ) =
      |(LinearMap.toMatrix (b.prod c) a (p.subtype.coprod q.subtype)).det| := by
  simpa using p.addHaarSplittingCoeff_eq_abs_det_mul_div q a.addHaar b.addHaar c.addHaar a b c

end Submodule
