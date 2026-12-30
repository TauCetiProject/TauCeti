/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.FormalDegree
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Irreducible
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OpenSubgroup.ProperMap
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Irreducible
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup

/-!
# The discrete series of `GL(2, ℝ)` are square integrable modulo the centre

Let `Z` be the centre of `GL(2, ℝ)`, and take a Haar measure on `GL(2, ℝ) ⧸ Z`. For `n ≥ 2` the
representation `D_n(μ)` (`TauCeti.gl2DiscreteSeries`) is square integrable modulo `Z` exactly when
`re μ = 0`, that is, exactly when it is unitary, and it is essentially square integrable modulo `Z`
for every complex number `μ`.

For `re μ = 0` the representation is unitary and topologically irreducible, and the Haar measures of
`GL(2, ℝ) ⧸ Z` are invariant under inversion, so it is enough to find one nonzero square integrable
coefficient. In the model of `D_n(μ)` as an induced representation, take a function supported on
`GL(2, ℝ)⁺` with value `v ≠ 0` at the identity. Its coefficient with itself vanishes off
`GL(2, ℝ)⁺`, and on `SL(2, ℝ)` it is the coefficient `⟪π_n(g) v, v⟫` of the holomorphic discrete
series, which is square integrable. Square integrability passes to `GL(2, ℝ) ⧸ Z` because the
homomorphism `SL(2, ℝ) → GL(2, ℝ) ⧸ Z` is proper with open range, the image of `GL(2, ℝ)⁺`.

## Main results

* `TauCeti.isSquareIntegrableMod_gl2DiscreteSeries`: `D_n(μ)` is square integrable modulo the centre
  when `n ≥ 2` and `re μ = 0`.
* `TauCeti.isSquareIntegrableMod_gl2DiscreteSeries_iff`: for `n ≥ 2` this holds only when
  `re μ = 0`.
* `TauCeti.isEssentiallySquareIntegrableMod_gl2DiscreteSeries`: `D_n(μ)` is essentially square
  integrable modulo the centre for `n ≥ 2` and every `μ`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §§1–2, pp. 395–400.
-/

public section

open Matrix MeasureTheory ContRepresentation
open scoped InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ} {μ : ℂ}

/-- For `re μ = 0` the coefficients of `D_n(μ)` have the same absolute values as those of the
induced representation: they differ by a power of `|det g|` with imaginary exponent. -/
private theorem norm_inner_gl2DiscreteSeries (hμ : μ.re = 0) (g : GL (Fin 2) ℝ)
    (f f' : gl2DiscreteSeriesSpace n) :
    ‖⟪gl2DiscreteSeries n μ g f, f'⟫_ℂ‖ = ‖⟪induced (gl2PosDiscreteSeries n) g f, f'⟫_ℂ‖ := by
  have hdet : 0 < |g.det.val| := abs_pos.2 g.det.ne_zero
  rw [gl2DiscreteSeries_apply, inner_smul_left (𝕜 := ℂ) (E := gl2DiscreteSeriesSpace n), norm_mul,
    RCLike.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hdet, Complex.div_ofNat_re, hμ, zero_div,
    Real.rpow_zero, one_mul]

variable (ν : Measure (GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ))) [ν.IsHaarMeasure]

/-- **The discrete series of `GL(2, ℝ)` is square integrable modulo the centre**: for `n ≥ 2` and
`re μ = 0`, the absolute values of the matrix coefficients of `D_n(μ)` are square integrable on
`GL(2, ℝ) ⧸ Z`, for every Haar measure. -/
theorem isSquareIntegrableMod_gl2DiscreteSeries (hn : 2 ≤ n) (hμ : μ.re = 0) :
    (gl2DiscreteSeries n μ).IsSquareIntegrableMod (Subgroup.center (GL (Fin 2) ℝ)) ν := by
  have hirr := isTopologicallyIrreducible_gl2DiscreteSeries hn μ
  have hu : (gl2DiscreteSeries n μ).IsUnitary := isUnitary_gl2DiscreteSeries hμ
  have h := hirr.hasUnitaryCentralCharacter hu (le_refl (Subgroup.center (GL (Fin 2) ℝ)))
  have : BorelSpace (GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ)) := QuotientGroup.borelSpace
  have : ν.IsMulRightInvariant := Measure.isMulRightInvariant_of_modularCharacter_eq_one ν
    (DFunLike.congr_fun (GeneralLinearGroup.modularCharacter_quotient_eq_one _))
  have : ν.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant ν
  let v := discreteSeriesKernelI n
  have hv : inducedSingle (gl2PosDiscreteSeries n) 1 v ≠ 0 := fun h0 ↦
    discreteSeriesKernelI_ne_zero hn <|
      (inducedEval_inducedSingle_self (gl2PosDiscreteSeries n) 1 v).symm.trans
        ((congrArg _ h0).trans (map_zero _))
  rw [hirr.isSquareIntegrableMod_iff_memLp hu continuous_gl2DiscreteSeries_apply h hv hv]
  -- `PGL(2, ℝ)` is by definition the quotient of `GL(2, ℝ)` by its centre.
  let q : SL(2, ℝ) →* GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ) := SpecialLinearGroup.toPGL
  have hq : IsProperMap q := SpecialLinearGroup.isProperMap_toPGL
  have hrange : IsOpen (Set.range q) := SpecialLinearGroup.isOpen_range_toPGL
  refine (q.memLp_comp_iff_of_isProperMap hq hrange volume ν
    (h.continuous_normCoeffMod continuous_gl2DiscreteSeries_apply _ _).aestronglyMeasurable
    fun x hx ↦ ?_).1 ?_
  · -- off the image of `GL(2, ℝ)⁺` the coefficient vanishes
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hg : g ∉ GL(2, ℝ)⁺ := fun hg ↦
        hx (SpecialLinearGroup.range_toPGL.symm.subset ⟨g, hg, rfl⟩)
      rw [h.normCoeffMod_mk, norm_inner_gl2DiscreteSeries hμ,
        inner_induced_inducedSingle_one_of_notMem _ hg, norm_zero]
  · -- on `SL(2, ℝ)` it is a coefficient of `π_n`
    have hcoeff : h.normCoeffMod (inducedSingle (gl2PosDiscreteSeries n) 1 v)
        (inducedSingle (gl2PosDiscreteSeries n) 1 v) ∘ q =
          fun g ↦ ‖⟪holomorphicDiscreteSeries n g v, v⟫_ℂ‖ := by
      ext g
      have hqg : q g = ((SpecialLinearGroup.toGLPos g : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) := by
        rw [SpecialLinearGroup.coe_toGLPos_eq_toGL]
        rfl
      rw [Function.comp_apply, hqg, h.normCoeffMod_mk, norm_inner_gl2DiscreteSeries hμ,
        inner_induced_inducedSingle_one isUnitary_gl2PosDiscreteSeries,
        gl2PosDiscreteSeries_toGLPos]
    rw [hcoeff]
    exact (memLp_congr_ae (.of_forall fun g ↦ norm_inner_symm _ _)).1
      (memLp_inner_discreteSeriesKernelI v).norm

/-- For `n ≥ 2`, the representation `D_n(μ)` is square integrable modulo the centre exactly when
`μ` is imaginary. -/
theorem isSquareIntegrableMod_gl2DiscreteSeries_iff (hn : 2 ≤ n) :
    (gl2DiscreteSeries n μ).IsSquareIntegrableMod (Subgroup.center (GL (Fin 2) ℝ)) ν ↔
      μ.re = 0 := by
  refine ⟨fun h ↦ ?_, isSquareIntegrableMod_gl2DiscreteSeries ν hn⟩
  have := nontrivial_gl2DiscreteSeriesSpace hn
  obtain ⟨f, hf⟩ := exists_ne (0 : gl2DiscreteSeriesSpace n)
  obtain ⟨ψ, hψ⟩  := hasUnitaryCentralCharacter_iff.1 h.hasUnitaryCentralCharacter
  -- the scalar matrix `2` acts by a scalar of absolute value `2 ^ re μ`
  let a : ℝˣ := Units.mk0 2 two_ne_zero
  have h2 := congrArg norm (hψ ⟨GeneralLinearGroup.scalar (Fin 2) a, scalar_mem_center a⟩ f)
  rw [gl2DiscreteSeries_scalar, norm_smul, norm_smul, mul_left_inj' (norm_ne_zero_iff.2 hf),
    CStarRing.norm_coe_unitary] at h2
  simp only [a, Units.val_mk0, sign_pos (two_pos : (0 : ℝ) < 2), SignType.coe_one, one_pow, one_mul,
    abs_two, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h2
  exact (Real.rpow_right_inj two_pos (by norm_num)).1 (h2.trans (Real.rpow_zero 2).symm)

/-- **`D_n(μ)` is essentially square integrable modulo the centre** for `n ≥ 2` and every complex
number `μ`. -/
theorem isEssentiallySquareIntegrableMod_gl2DiscreteSeries (hn : 2 ≤ n) (μ : ℂ) :
    (gl2DiscreteSeries n μ).IsEssentiallySquareIntegrableMod
      (Subgroup.center (GL (Fin 2) ℝ)) ν := by
  -- `D_n(μ)` is the twist by `|det| ^ (μ / 2)` of `D_n(0)`, which is unitary and square integrable
  -- modulo the centre.
  rw [← add_zero μ, gl2DiscreteSeries_add, isEssentiallySquareIntegrableMod_charTwist_iff
    (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2)).continuous,
    (isUnitary_gl2DiscreteSeries Complex.zero_re).isEssentiallySquareIntegrableMod_iff]
  exact isSquareIntegrableMod_gl2DiscreteSeries ν hn Complex.zero_re

end TauCeti
