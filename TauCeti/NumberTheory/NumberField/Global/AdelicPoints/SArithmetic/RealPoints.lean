/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
public import TauCeti.Topology.Algebra.Group.IdentityComponent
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

* `TauCeti.AdelicPoints.rationalToReal`: the inclusion `G(K) → G(ℝ)`.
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

section RationalToReal

variable (K H : Type*) [Field K] [Algebra K ℝ] [CommRing H] [HopfAlgebra K H]

/-- The inclusion `G(K) → G(ℝ)` of the rational points of an affine group `G = Spec H` over a
field `K` embedded in `ℝ`. -/
noncomputable abbrev rationalToReal : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] ℝ) :=
  AlgHom.mapValue (Algebra.ofId K ℝ)

end RationalToReal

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
      (rationalToReal K H)).IsFiniteRelIndex Γ := by
    refine ⟨?_⟩
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex).relIndex_ne_zero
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
  -- Restricting a real point to the coordinate ring of `M` is continuous and injective.
  let e : ℚ ⊗[A] M.coord ≃ₐ[ℚ] H := M.genericFiberEquiv
  let i : M.coord →ₐ[A] H := (e.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight
  let c (x : WithConv (H →ₐ[ℚ] ℝ)) : M.coord →ₐ[A] ℝ := (x.ofConv.restrictScalars A).comp i
  have hc : Continuous c :=
    continuous_iff.2 fun a ↦ continuous_eval_ofConv (i a)
  have hci : Function.Injective c := fun x y hxy ↦ by
    have h : x.ofConv.comp e.toAlgHom = y.ofConv.comp e.toAlgHom :=
      Algebra.TensorProduct.ext (Subsingleton.elim _ _) hxy
    exact WithConv.ofConv_injective ((AlgHom.cancel_right e.surjective).1 h)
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
  have h := ((isDiscrete_range_map_codomain (A := M.coord) ψ hψ hd).preimage
    hc.continuousOn hci)
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  refine h.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ := (M.globalPointsMulEquiv subset_rfl).surjective ⟨g, hg⟩
  refine ⟨x.ofConv, AlgHom.ext fun a ↦ ?_⟩
  have h₁ := M.globalPointsMulEquiv_apply_one_tmul subset_rfl x a
  rw [hx] at h₁
  rw [AlgHom.mapValue_apply]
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
