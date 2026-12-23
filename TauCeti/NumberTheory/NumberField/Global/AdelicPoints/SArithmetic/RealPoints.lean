/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Arithmetic subgroups in the real points

Let `G = Spec H` be an affine group of finite type over `ℚ`. An arithmetic subgroup `Γ` of `G(ℚ)`
is discrete in `G(ℝ)`: the integral points of a model over `ℤ` are the real points all of whose
coordinates are integers. The identity component `G(ℝ)⁰` has finite index in `G(ℝ)`, so
`Γ ∩ G(ℝ)⁰` has finite index in `Γ` and is again arithmetic. The second statement holds for
`S`-arithmetic subgroups over any field with a real embedding.

## Main declarations

* `TauCeti.AdelicPoints.IsSArithmetic.inf_comap_connectedComponentOfOne`: the elements of an
  `S`-arithmetic subgroup lying in the identity component of the real points form an
  `S`-arithmetic subgroup.
* `TauCeti.AdelicPoints.IsSArithmetic.discreteTopology_map_rationalToReal`: arithmetic subgroups are
  discrete in the real points.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
-/

public section

open IsDedekindDomain TensorProduct
open TauCeti.IntegralModel (SIntegerModel)

namespace TauCeti.AdelicPoints

open PointTopology

universe u

/-- **Restriction to the identity component of the real points.** Let `Γ ⊆ G(K)` be
`S`-arithmetic, and embed `K` in `ℝ`. The elements of `Γ` lying in `G(ℝ)⁰` form an `S`-arithmetic
subgroup, since `G(ℝ)⁰` has finite index in `G(ℝ)`. -/
theorem IsSArithmetic.inf_comap_connectedComponentOfOne {R : Type*} [CommRing R]
    [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] {H : Type u}
    [CommRing H] [HopfAlgebra K H] [Algebra K ℝ] {S : Set (HeightOneSpectrum R)}
    {Γ : Subgroup (WithConv (H →ₐ[K] K))} (hΓ : IsSArithmetic S Γ) :
    IsSArithmetic S (Γ ⊓ (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[K] ℝ))).comap
      (rationalToReal K H)) := by
  have := hΓ.finiteType
  have : (Γ ⊓ (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[K] ℝ))).comap
      (rationalToReal K H)).IsFiniteRelIndex Γ :=
    (inferInstance : Γ.IsFiniteRelIndex Γ).inf Subgroup.isFiniteRelIndex_of_finiteIndex
  exact hΓ.of_le inf_le_left

variable {H : Type} [CommRing H] [HopfAlgebra ℚ H]

/-- The global integral points of a model over `ℤ` form a discrete subgroup of the real points. -/
private theorem discreteTopology_map_globalPoints
    (M : SIntegerModel ℤ ℚ H (∅ : Set (HeightOneSpectrum ℤ))) :
    DiscreteTopology ((M.globalPoints ∅ subset_rfl).map
      (rationalToReal ℚ H)) := by
  have := M.finitePresentation
  let A := (∅ : Set (HeightOneSpectrum ℤ)).integer ℚ
  let B := Set.integerSubalgebra ℚ (subset_rfl : (∅ : Set (HeightOneSpectrum ℤ)) ⊆ ∅)
  -- Restricting real points to the coordinate ring of `M` is a homeomorphism.
  let c := (M.genericFiberEquiv.mapDomainContinuousMulEquiv (R := ℝ)).toHomeomorph.trans
    (baseChangeConvHomeomorph A ℚ M.coord ℝ)
  have hc (y : WithConv (H →ₐ[ℚ] ℝ)) (a : M.coord) :
      (c y).ofConv a = y.ofConv (M.genericFiberEquiv (1 ⊗ₜ a)) := by
    refine (baseChangeConvHomeomorph_apply _ a).trans ((congrArg
      (fun z : WithConv (ℚ ⊗[A] M.coord →ₐ[ℚ] ℝ) ↦ z.ofConv (1 ⊗ₜ a))
      (M.genericFiberEquiv.mapDomainContinuousMulEquiv_apply y)).trans ?_)
    rw [BialgHom.mapDomain_apply]
    -- Both sides are `y` applied to `M.genericFiberEquiv (1 ⊗ₜ a)`: this is `AlgHom.comp_apply`.
    -- The two sides reach the algebra structure of `ℚ ⊗[A] M.coord` through different instances,
    -- equal only after unfolding, so `rw [AlgHom.comp_apply]` fails and `rfl` is needed.
    rfl
  -- The integral points restrict to points with values in `ℤ`, and those form a discrete set.
  let ψ : B →ₐ[A] ℝ := (IsScalarTower.toAlgHom A ℚ ℝ).comp B.val
  have hψ : Function.Injective ψ :=
    (algebraMap ℚ ℝ).injective.comp Subtype.val_injective
  have hψr : Set.range ψ ⊆ Set.range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨m, hm⟩ := (Set.mem_integer_empty_iff ℚ).1 ((Set.mem_integerSubalgebra ℚ _).1 b.property)
    exact ⟨m, by simp [ψ, ← hm]⟩
  have hd : IsDiscrete (Set.range ψ) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range.mono hψr
  have h := (AlgHom.isDiscrete_range_mapValue (H := M.coord) hψ hd).preimage
    c.continuous.continuousOn c.injective
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  refine h.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ := (M.globalPointsMulEquiv subset_rfl).surjective ⟨g, hg⟩
  refine ⟨x, WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)⟩
  have h₁ := M.globalPointsMulEquiv_apply_one_tmul subset_rfl x a
  rw [hx] at h₁
  rw [hc, rationalToReal_def, AlgHom.mapValue_apply, AlgHom.mapValue_apply]
  exact congrArg (algebraMap ℚ ℝ) h₁.symm

/-- **Arithmetic subgroups are discrete in the real points.** If `Γ` is an arithmetic subgroup of
the rational points of an affine group over `ℚ`, then its image in the real points is discrete. -/
theorem IsSArithmetic.discreteTopology_map_rationalToReal {Γ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))}
    (hΓ : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Γ) :
    DiscreteTopology (Γ.map (rationalToReal ℚ H)) := by
  obtain ⟨S₀, h, M, hM⟩ := isSArithmetic_def.1 hΓ
  obtain rfl := Set.subset_empty_iff.1 h
  exact (hM.map _).discreteTopology_iff.2 (discreteTopology_map_globalPoints M)

end TauCeti.AdelicPoints
