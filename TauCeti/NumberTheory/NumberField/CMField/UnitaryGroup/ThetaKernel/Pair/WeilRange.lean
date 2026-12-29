/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.TorusMajorant

/-!
# Integrability of theta in Weil's range

Let `E` be a CM field with Weil data and primitive fourth and seventh roots of unity. Suppose
the source hermitian space is split, the target has rank zero or rank greater than the source
rank, and the continuous linear form on the data is invariant under the rational vectors. For
any source point, the theta kernel is integrable for the quotient measure induced by a
left-invariant measure on the target group that is finite on compact sets. Its integral is a
continuous linear form of the datum. In Weil’s range, this gives the integral side of the
Siegel–Weil formula comparing it with the sum of Lagrangian zero terms.

## Attribution

The integrability argument follows `New.SiegelWeil.integrable_theta_splitWeil` in
`grh/src/Lib/SiegelWeil/Formula/WeilRange.lean`
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the theta functional can be any continuous
linear form invariant under the rational vectors, the Weil characters `a` and `b` are arbitrary,
and the source point `g` can be any adelic source point.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*,
  Acta Math. 113 (1965), 1–87.
-/

public section
noncomputable section

open MeasureTheory NumberField
open TauCeti.FramedHermitianSpace TauCeti.ReproducingModel
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ENNReal

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p n' : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) [IsEmpty n₀]
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]
  (μ : Measure (adelicUnitaryGroup E s')) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  (hp : Nonempty n' → 2 * Fintype.card p < Fintype.card n')
  (a b : normOneAutomorphicCharacters E) (g : adelicUnitaryGroup E s)

include D hθ hp

/-- Let `E` be a CM field with Weil data and primitive fourth and seventh roots of unity, and
let `θ` be invariant under the rational vectors. For a splitting with zero core, the theta
kernel is integrable at every source point over the target quotient if the target has rank zero
or rank greater than twice the number of hyperbolic planes. The quotient measure is induced by
a left-invariant measure on the target group that is finite on compact sets. -/
theorem integrable_apply_pairWeilRep_of_isEmpty (f : W.spaceOfData (pairSigns s' s)) :
    Integrable (fun h ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))
      (T.rationalPoints.cutoffMeasure μ) := by
  obtain ⟨N, hN, hN_fin, h_bound⟩ :=
    D.exists_lintegral_ne_top_enorm_apply_pairWeilRep_dyadicDiagonal_le T W hθ h₄ h₇ μ hp
  let ω := W.pairWeilRep s s' a b h₄ h₇
  have h_levi : D.adelicLevi (dyadicDiagonal E (0 : p → ℤ), 1) = 1 := by
    rw [dyadicDiagonal_zero, Prod.mk_one_one, map_one]
  have h_translate (h : adelicUnitaryGroup E s') :
      (1, h) * (g, 1) = (g, h) := by simp
  have h_le (h : adelicUnitaryGroup E s') :
      ‖θ (ω (g, h) f)‖ₑ ≤ N h * ‖ω (g, 1) f‖ₑ := by
    rw [← h_translate h, map_mul, mul_apply_eq_comp]
    simpa only [Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def, h_levi, Finset.sum_const_zero,
      mul_zero, pow_zero, one_mul] using h_bound a b h 0 (ω (g, 1) f)
  have h_cont : Continuous fun h : adelicUnitaryGroup E s' ↦ θ (ω (g, h) f) :=
    θ.continuous.comp ((ω.continuous_orbit f).comp (continuous_const.prodMk continuous_id))
  refine ⟨h_cont.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (lintegral_mono h_le).trans_lt ?_
  rw [lintegral_mul_const _ hN]
  exact ENNReal.mul_lt_top hN_fin.lt_top eNorm_lt_top

/-- Under the hypotheses of `integrable_apply_pairWeilRep_of_isEmpty`, including rational-vector
invariance of `θ`, the theta integral over the target quotient agrees with a continuous linear
form of the datum. -/
theorem exists_continuousLinearMap_thetaIntegral_of_isEmpty :
    ∃ L : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ, ∀ f,
      (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral (T.rationalPoints.cutoffMeasure μ) f g =
        L f := by
  let ω := W.pairWeilRep s s' a b h₄ h₇
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.exists_apply_eq_integral
      (F := fun h ↦ θ.comp (ω.toContRepresentation (g, h))) fun f ↦ by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply, ω]
          using D.integrable_apply_pairWeilRep_of_isEmpty T W hθ h₄ h₇ μ hp a b g f
  refine ⟨L, fun f ↦ ?_⟩
  simpa only [ThetaKernel.thetaIntegral_def, WeilData.pairThetaKernel_omega,
    WeilData.pairThetaKernel_theta, ContinuousLinearMap.comp_apply,
    ContinuousRep.toContRepresentation_apply, ω] using (hL f).symm

end TauCeti.IsotropicSplitting
