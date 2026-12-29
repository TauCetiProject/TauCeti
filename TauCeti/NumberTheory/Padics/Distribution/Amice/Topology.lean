/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Convolution
public import TauCeti.NumberTheory.Padics.Distribution.Topology
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Topology

/-!
# The Amice transform is an isomorphism of Fréchet algebras

Let `K` be a complete ultrametric normed `ℚ_p`-algebra which is a field, with contractive
`ℤ_p`-action. By Amice's theorem the Amice transform `μ ↦ ∑ₙ μ((x choose n)) Tⁿ` is a `K`-algebra
isomorphism `TauCeti.LocallyAnalyticDistribution.amiceTransformAlgEquiv` from the locally analytic
distributions on `ℤ_p` under convolution onto the power series converging on the open unit disc.
This file shows that it is also a homeomorphism, for the projective-limit topology of the stage
seminorms on distributions (`TauCeti.NumberTheory.Padics.Distribution.Topology`) and the topology
of the Gauss norms at all radii below `1` on series
(`TauCeti.RingTheory.PowerSeries.OpenDisc.Topology`).

Both topologies are given by countable families of norms, and the Amice transform matches the
two families up to a shift of index. With `r_h = p ^ (-1 / ((p - 1) pʰ))` and `S_h` the Gauss norm
at `r_h`,

`S_h(Aμ) ≤ ‖μ‖_h ≤ p S_{h+1}(Aμ)`

(`gaussNorm_amiceRadius_le_stageSeminorm` and `stageSeminorm_le_mul_gaussNorm_amiceRadius_succ`).
Since the radii `r_h` increase to `1`, the Gauss norms at the `r_h` already define the topology on
the series side, so the first inequality gives the continuity of the Amice transform and the second
that of its inverse.

## Main results

* `TauCeti.LocallyAnalyticDistribution.continuous_amiceTransformEquiv`,
  `TauCeti.LocallyAnalyticDistribution.continuous_amiceTransformEquiv_symm`: the Amice transform
  and its inverse are continuous.
* `TauCeti.LocallyAnalyticDistribution.amiceTransformContinuousAlgEquiv`: the Amice transform as
  an isomorphism of topological `K`-algebras onto `PowerSeries.OnOpenDisc.subring K 1`.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4 and §II.2.
* P. Schneider and J. Teitelbaum, *p-adic Fourier theory*, Documenta Math. 6 (2001), 447–481.
-/

public section

open Filter Topology

namespace TauCeti

namespace LocallyAnalyticDistribution

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

local instance (r : Set.Ioo (0 : ℝ) 1) : Fact (0 < (r : ℝ)) := ⟨r.property.1⟩

variable (p) in
/-- The radius `r_h` as a point of `(0, 1)`. -/
private noncomputable def amiceRadiusIoo (h : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨amiceRadius p h, amiceRadius_pos (p := p) h, amiceRadius_lt_one (p := p) h⟩

/-- **The Amice transform is continuous** from distributions with the projective-limit topology to
series on the open unit disc with the topology of the Gauss norms. -/
@[fun_prop]
theorem continuous_amiceTransformEquiv :
    Continuous (amiceTransformEquiv (p := p) (K := K)) := by
  refine continuous_of_continuousAt_zero amiceTransformEquiv ?_
  rw [ContinuousAt, map_zero, PowerSeries.OnOpenDisc.tendsto_iff_of_tendsto
    (ρ := amiceRadiusIoo p) (l := atTop) (tendsto_amiceRadius (p := p))]
  intro h
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  -- On the series side, the Gauss norm at `r_h` is bounded by the stage seminorm of level `h`.
  refine squeeze_zero (g := stageSeminorm h) (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_) ?_
  · rw [PowerSeries.norm_eq_gaussNorm, PowerSeries.OnOpenDisc.coe_restrict,
      coe_amiceTransformEquiv]
    exact gaussNorm_amiceRadius_le_stageSeminorm (p := p) μ h
  have hs := (continuous_stageSeminorm (p := p) (K := K) h).tendsto 0
  rwa [map_zero] at hs

/-- **The inverse Amice transform is continuous** from series on the open unit disc with the
topology of the Gauss norms to distributions with the projective-limit topology. -/
@[fun_prop]
theorem continuous_amiceTransformEquiv_symm :
    Continuous (amiceTransformEquiv (p := p) (K := K)).symm := by
  refine continuous_of_continuousAt_zero amiceTransformEquiv.symm ?_
  rw [ContinuousAt, map_zero, tendsto_iff_stageSeminorm]
  intro h
  simp only [sub_zero]
  -- The stage seminorm of level `h` is bounded by `p` times the Gauss norm at `r_{h+1}`.
  refine squeeze_zero
    (g := fun F ↦ p * ‖PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p (h + 1)) F‖)
    (fun _ ↦ apply_nonneg _ _) (fun F ↦ ?_) ?_
  · have hle := stageSeminorm_le_mul_gaussNorm_amiceRadius_succ
      ((amiceTransformEquiv (p := p)).symm F) h
    rw [← coe_amiceTransformEquiv, LinearEquiv.apply_symm_apply] at hle
    rwa [PowerSeries.norm_eq_gaussNorm, PowerSeries.OnOpenDisc.coe_restrict]
  have hr := (PowerSeries.OnOpenDisc.uniformContinuous_restrict (R := K)
    (amiceRadiusIoo p (h + 1))).continuous.norm.tendsto 0
  simpa using hr.const_mul (p : ℝ)

/-- **The Amice transform is an isomorphism of Fréchet algebras.** When `K` is a nontrivially normed
field which is a complete ultrametric normed `ℚ_p`-algebra, with contractive `ℤ_p`-action, the Amice
transform is an isomorphism of topological `K`-algebras from the locally analytic distributions on
`ℤ_p` under convolution, with the projective-limit topology of the stage seminorms, onto the power
series converging on the open unit disc, with the topology of the Gauss norms at all radii below
`1`. -/
noncomputable def amiceTransformContinuousAlgEquiv :
    LocallyAnalyticDistribution p K ≃A[K] _root_.PowerSeries.OnOpenDisc.subring K 1 where
  toAlgEquiv := amiceTransformAlgEquiv
  -- The fields are stated with the raw structure projections `toFun` and `invFun`. The `AlgEquiv`
  -- coercion and its `symm` are these projections by the definition of the `EquivLike` instance,
  -- so `change` restates the goals through the coercion (instead of a chain of `Equiv` and
  -- `AlgEquiv` coercion rewrites), where `amiceTransformAlgEquiv_toLinearEquiv` applies.
  continuous_toFun := by
    change Continuous amiceTransformAlgEquiv
    rw [← AlgEquiv.coe_toLinearEquiv, amiceTransformAlgEquiv_toLinearEquiv]
    exact continuous_amiceTransformEquiv
  continuous_invFun := by
    change Continuous amiceTransformAlgEquiv.symm
    rw [← AlgEquiv.coe_toLinearEquiv, AlgEquiv.toLinearEquiv_symm,
      amiceTransformAlgEquiv_toLinearEquiv]
    exact continuous_amiceTransformEquiv_symm

/-- The underlying power series of `amiceTransformContinuousAlgEquiv μ` is `amiceTransform μ`. -/
@[simp]
theorem coe_amiceTransformContinuousAlgEquiv (μ : LocallyAnalyticDistribution p K) :
    (amiceTransformContinuousAlgEquiv μ : _root_.PowerSeries K) = amiceTransform μ :=
  coe_amiceTransformAlgEquiv μ

/-- Forgetting the topology recovers `amiceTransformAlgEquiv`. -/
@[simp]
theorem amiceTransformContinuousAlgEquiv_toAlgEquiv :
    (amiceTransformContinuousAlgEquiv (p := p) (K := K)).toAlgEquiv = amiceTransformAlgEquiv :=
  (rfl)

/-- Forgetting the multiplication recovers `amiceTransformEquiv`. -/
@[simp]
theorem amiceTransformContinuousAlgEquiv_toContinuousLinearEquiv_toLinearEquiv :
    (amiceTransformContinuousAlgEquiv (p := p) (K := K)).toContinuousLinearEquiv.toLinearEquiv =
      amiceTransformEquiv :=
  amiceTransformAlgEquiv_toLinearEquiv

/-- The inverse of `amiceTransformContinuousAlgEquiv` is `ofOnOpenDisc`. -/
@[simp]
theorem amiceTransformContinuousAlgEquiv_symm_apply
    (F : _root_.PowerSeries.OnOpenDisc.subring K 1) :
    amiceTransformContinuousAlgEquiv.symm F =
      ofOnOpenDisc p (_root_.PowerSeries.OnOpenDisc.mem_subring.mp F.property) :=
  amiceTransformAlgEquiv_symm_apply F

end LocallyAnalyticDistribution

end TauCeti
