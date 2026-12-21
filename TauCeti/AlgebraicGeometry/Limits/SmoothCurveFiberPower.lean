/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.DistinctFiberPower
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Distinct fibre powers of smooth curves

For a separated smooth relative curve over a locally Noetherian base, the distinct locus of
every fibre power contains all its component generic points. The pair projections are flat,
and the diagonal is an effective Cartier divisor, which contains no component generic point.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Set TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

/-- Every component generic point of a fibre power of a separated smooth relative curve is
in the open locus of pairwise distinct coordinates. -/
theorem genericPoints_subset_distinctFiberPowerOpens {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsSeparated f] [SmoothOfRelativeDimension 1 f] (n : ℕ) :
    genericPoints (tensorPow (Over.mk f) n).left ⊆ distinctFiberPowerOpens f n := by
  intro x hx
  -- Flat pair projections preserve component generic points, which avoid the Cartier diagonal.
  rw [SetLike.mem_coe, mem_distinctFiberPowerOpens_iff]
  intro i j hij
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Flat (fiberPowerPairProj f n i j) :=
    fiberPowerPairProj_of_hom f (P := @Flat) inferInstance n i j hij
  have hGen := (Scheme.Hom.isMaximallyDominating_iff _).mp
    (fiberPowerPairProj f n i j).isMaximallyDominating_of_flat x hx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian (pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f f)
  have : SmoothOfRelativeDimension 1 (pullback.snd f f) := inferInstance
  have hD := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (pullback.diagonal f) (pullback.diagonal_snd f)).isEffectiveCartier
  exact fun hm ↦ Scheme.Opens.genericPoints_subset_of_dense
    (Scheme.Hom.ker (pullback.diagonal f)).support.compl hD.dense_support_compl hGen
    ((pullback.diagonal f).range_subset_ker_support hm)

end TauCeti.AlgebraicGeometry
