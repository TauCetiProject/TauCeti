/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne
public import TauCeti.RepresentationTheory.Automorphic.Kernel
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# The rational sum for the norm-one adelic convolution kernel

Let `G = Spec H` be an affine group of finite type over a number field `K`. The product formula
places its rational diagonal in `G(𝔸_K)¹`. For a compactly supported function on this group,
the sum indexed by `G(K)` converges to the automorphic kernel on `G(K) ∖ G(𝔸_K)¹`. Each rational
point is counted once, by injectivity of the diagonal. Integrating the kernel on this quotient
recovers right convolution on the norm-one adelic group.
-/

public section

open MeasureTheory MulAction NumberField

namespace TauCeti.AdelicPoints

variable (K H : Type*) [Field K] [NumberField K]

/-- The rational diagonal as a subgroup of the norm-one adelic points. The product formula
puts every rational point in this subgroup. -/
noncomputable abbrev rationalSubgroupOfNormOne [Semiring H] [HopfAlgebra K H] :
    Subgroup (normOne K H) :=
  (diagonal (𝓞 K) K H).range.subgroupOf (normOne K H)

section Sum

variable [CommSemiring H] [HopfAlgebra K H] [Algebra.FiniteType K H]

/-- Summing the translates of a compactly supported test function over rational points gives the
kernel on the norm-one adelic quotient. -/
theorem hasSum_automorphicKernel {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    {f : normOne K H → E} (hf : HasCompactSupport f) (x y : normOne K H) :
    HasSum (fun γ : WithConv (H →ₐ[K] K) ↦
      f (x⁻¹ * ⟨diagonal (𝓞 K) K H γ, diagonal_mem_normOne γ⟩ * y))
      ((rationalSubgroupOfNormOne K H).automorphicKernel f ⟦x⟧ ⟦y⟧) := by
  let Γ := rationalSubgroupOfNormOne K H
  let e := (MonoidHom.ofInjective (diagonal_injective (R := 𝓞 K) (K := K) (H := H))).trans
    (Subgroup.subgroupOfEquivOfLe (range_diagonal_le_normOne K H)).symm
  have hfin := (Γ.locallyFinite_support_automorphicKernel hf).point_finite (x, y)
  rw [Subgroup.automorphicKernel_mk]
  exact e.toEquiv.hasSum_iff.mpr (summable_of_hasFiniteSupport hfin).hasSum

end Sum

section Integral

variable [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  [MeasurableSpace (normOne K H)] [BorelSpace (normOne K H)]

/-- Right convolution on norm-one adelic points integrates the rational kernel against the
quotient measure normalized by Haar measure upstairs and counting measure on rational points. -/
theorem integral_mul_eq_integral_automorphicKernel
    {μ : Measure (normOne K H)} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (ν : Measure (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H)))
    [QuotientMeasureEqMeasurePreimage μ ν]
    {f : normOne K H → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {u : orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H) → ℂ} (hu : Continuous u)
    (x : normOne K H) :
    (∫ g, f g * u ⟦x * g⟧ ∂μ) =
      ∫ y, (rationalSubgroupOfNormOne K H).automorphicKernel f ⟦x⟧ y * u y ∂ν := by
  let Γ := rationalSubgroupOfNormOne K H
  have : LocallyCompactSpace (normOne K H) :=
    (isClosed_normOne K H).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (normOne K H) :=
    (isClosed_normOne K H).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have := Γ.hasFundamentalDomain_mul_left μ
  exact Γ.integral_mul_eq_integral_automorphicKernel ν hf hc hu x

end Integral

end TauCeti.AdelicPoints
