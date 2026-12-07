/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThreeCover
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# The base of the pointed full level-three family

The ring of the level-three normal form is standard smooth of relative dimension one
over the integers. Adding a point of exact order prime to the residue characteristics
gives an étale cover of this smooth curve.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace WeierstrassCurve.UniversalLevelThree

/-- The level-three normal form has a standard smooth coefficient ring of relative
dimension one over the integers. -/
instance isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension 1 ℤ Ring := by
  let F : MvPolynomial (Fin 2) ℤ := X 1 ^ 2 + X 1 + 1
  let d : PolyRing := Ideal.Quotient.mk (Ideal.span {F}) (pderiv 1 F)
  let A := Localization.Away d
  let T := Localization.Away (algebraMap PolyRing A polyCurve.Δ)
  have h₁ : Algebra.IsStandardSmoothOfRelativeDimension 1 ℤ A :=
    MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv F 1
  have h₀ : Algebra.IsStandardSmoothOfRelativeDimension 0 A T :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (algebraMap PolyRing A polyCurve.Δ)
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 ℤ T :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℤ A T
  have h₃ : IsUnit (3 : Ring) := (isElliptic_levelThreeNormalForm_iff parameter).mp
    (curve_eq ▸ inferInstanceAs curve.IsElliptic) |>.1
  let f : MvPolynomial (Fin 2) ℤ →+* Ring :=
    (algebraMap PolyRing Ring).comp (Ideal.Quotient.mk (Ideal.span {F}))
  have hF : f F = 0 := by
    change algebraMap PolyRing Ring (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F), map_zero]
  have hζ : f (X 1) ^ 2 + f (X 1) + 1 = 0 := by
    simpa only [F, map_add, map_pow, map_one] using hF
  have hu : IsUnit (algebraMap PolyRing Ring d) := by
    change IsUnit (f (pderiv 1 F))
    rw [show pderiv 1 F = 2 * X 1 + 1 by simp [F], map_add, map_mul, map_ofNat, map_one]
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [show (2 * f (X 1) + 1) ^ 2 = -3 by linear_combination 4 * hζ]
    exact h₃.neg
  have : IsLocalization.Away (d * polyCurve.Δ) Ring :=
    IsLocalization.Away.mul_of_isUnit' _ _ hu
  have : IsLocalization.Away (d * polyCurve.Δ) T :=
    IsLocalization.Away.mul' A T d polyCurve.Δ
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (R := ℤ) (S := T)
    ((IsLocalization.algEquiv (.powers (d * polyCurve.Δ)) T Ring).restrictScalars ℤ)

/-- The level-three coefficient scheme is smooth of relative dimension one over the
terminal scheme. -/
instance smoothOfRelativeDimension_terminal_from :
    SmoothOfRelativeDimension 1 (terminal.from (Spec (.of (ULift.{u} Ring)))) :=
  SmoothOfRelativeDimension.terminal_from_Spec_ulift 1

end WeierstrassCurve.UniversalLevelThree

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The universal full level-three parameter is smooth of relative dimension one over the
base. -/
instance smoothOfRelativeDimension_universalLevelThree_structureMap :
    SmoothOfRelativeDimension 1 (EllObj.universalLevelThree B).structureMap :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance

/-- The base of the universal curve carrying a point of order `N` and a level-three basis
is affine over the base scheme for positive `N`. -/
instance isAffineHom_gammaOneLevelThreeFamily_structureMap [NeZero N] :
    IsAffineHom (gammaOneLevelThreeFamily B N).structureMap := by
  let U := EllObj.universalLevelThree B
  have : IsFinite ((gammaOneRelRepData B N).rep U).hom :=
    (gammaOneRelRepData B N).hasProperty_iff.mp (hasProperty_isFinite_gammaOneRelRepData B N) U
  change IsAffineHom (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap)
  infer_instance

/-- With `N` invertible, the base of the universal pointed full level-three curve is
smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    SmoothOfRelativeDimension 1 (gammaOneLevelThreeFamily B N).structureMap := by
  let U := EllObj.universalLevelThree B
  have : Etale ((gammaOneRelRepData B N).rep U).hom :=
    (gammaOneRelRepData B N).hasProperty_iff.mp (hasProperty_etale_gammaOneRelRepData B N hN) U
  change SmoothOfRelativeDimension 1 (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap)
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
    (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))

/-- Over a Noetherian base the parameter scheme of the pointed full level-three family
is Noetherian for positive `N`. -/
instance isNoetherian_gammaOneLevelThreeFamily_base [NeZero N] [IsNoetherian B] :
    IsNoetherian (gammaOneLevelThreeFamily B N).base := by
  let U := EllObj.universalLevelThree B
  have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian U.base := isNoetherian_of_finiteType U.structureMap
  have : IsFinite ((gammaOneRelRepData B N).rep U).hom :=
    (gammaOneRelRepData B N).hasProperty_iff.mp (hasProperty_isFinite_gammaOneRelRepData B N) U
  change IsNoetherian ((gammaOneRelRepData B N).rep U).left
  exact isNoetherian_of_finiteType ((gammaOneRelRepData B N).rep U).hom

end TauCeti.AlgebraicGeometry.ModuliProblem
