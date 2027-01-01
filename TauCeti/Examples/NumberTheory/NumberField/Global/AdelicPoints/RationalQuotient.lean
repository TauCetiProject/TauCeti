/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RationalQuotient.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RationalQuotient.Center
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# Fundamental domains for the rational points: examples

* For the trivial group, the whole group of adelic points, a single point, is a fundamental domain.
* For the additive group `𝔾ₐ`, the set `F × ∏_v 𝒪_v` of adeles, where `F` is a fundamental
  parallelotope of `𝒪_K` in `K_∞`, is a fundamental domain for `𝔾ₐ(K) = K` on `𝔾ₐ(𝔸_K) = 𝔸_K`.
* For `G` connected reductive, a left Haar measure on `G(𝔸_K)` is right invariant. So the image in
  `G(K)\G(𝔸_K)` of its restriction to a fundamental domain is right invariant, and is the same for
  every fundamental domain.
* For `G` of finite type, `Z(𝔸_K)G(K)\G(𝔸_K)` has a nonzero invariant measure, where `Z` is the
  centre of `G`.
-/

public section

open MeasureTheory Measure MulAction NumberField TauCeti.GlobalNumberFields TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K]

/-- For the trivial group `Spec K`, all of `G(𝔸_K)` is a fundamental domain for `G(K)`. -/
example [MeasurableSpace (AdelicPoints (𝓞 K) K K)] (μ : Measure (AdelicPoints (𝓞 K) K K)) :
    IsFundamentalDomain (diagonal (𝓞 K) K K).range Set.univ μ :=
  have : Subsingleton (AdelicPoints (𝓞 K) K K) := WithConv.ofConv_injective.subsingleton
  .univ_of_subsingleton μ

open SymmetricAlgebra in
/-- **A fundamental domain for the additive group.** The points of `𝔾ₐ(𝔸_K)` with coordinate in the
fundamental domain `F × ∏_v 𝒪_v` of `K` in `𝔸_K` are a fundamental domain for `𝔾ₐ(K)`. -/
theorem isFundamentalDomain_additiveGroup
    [MeasurableSpace (AdelicPoints (𝓞 K) K (SymmetricAlgebra K K))]
    [BorelSpace (AdelicPoints (𝓞 K) K (SymmetricAlgebra K K))]
    (μ : Measure (AdelicPoints (𝓞 K) K (SymmetricAlgebra K K))) :
    IsFundamentalDomain (diagonal (𝓞 K) K (SymmetricAlgebra K K)).range
      {x | x.ofConv (ι K K 1) ∈ adeleFundamentalDomain K} μ := by
  refine .of_existsUnique_div
    (fun k : K ↦ diagonal (𝓞 K) K _ (AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd k))) (fun g ↦ ?_)
    ?_ fun x ↦ ?_
  · refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨(AdditiveGroup.gaPointsMulEquiv γ).toAdd, ?_⟩, fun ⟨_, hk⟩ ↦ ⟨_, hk⟩⟩
    rwa [ofAdd_toAdd, MulEquiv.symm_apply_apply]
  · refine ((measurableSet_adeleFundamentalDomain K).preimage
      (f := fun x : AdelicPoints (𝓞 K) K (SymmetricAlgebra K K) ↦ x.ofConv (ι K K 1))
      (Continuous.measurable ?_)).nullMeasurableSet
    fun_prop
  · convert existsUnique_sub_algebraMap_mem_adeleFundamentalDomain K (x.ofConv (ι K K 1)) with k
    rw [Set.mem_ofPred_eq, ← AdditiveGroup.toAdd_gaPointsMulEquiv, map_div, toAdd_div]
    simp

section Reductive

variable {H : Type u} [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]
  (μ : Measure (AdelicPoints (𝓞 K) K H))

/-- For `G` connected reductive, the image in `G(K)\G(𝔸_K)` of a left Haar measure restricted to a
fundamental domain is right invariant. -/
example [μ.IsHaarMeasure] (hH : reductiveCommHopfAlgProperty K (.of K H))
    {D : Set (AdelicPoints (𝓞 K) K H)}
    (hD : IsFundamentalDomain (diagonal (𝓞 K) K H).range D μ) :
    SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ
      (orbitRel.Quotient (diagonal (𝓞 K) K H).range (AdelicPoints (𝓞 K) K H))
      ((μ.restrict D).map (Quotient.mk _)) := by
  have := (modularCharacter_eq_one_iff_isMulRightInvariant μ).1
    (modularCharacter_adelicPoints_eq_one hH)
  rw [← hD.projection_respects_measure (count.quotientMeasure μ)]
  infer_instance

/-- For `G` of finite type and a right Haar measure on `G(𝔸_K)`, the images in `G(K)\G(𝔸_K)` of the
restrictions to two fundamental domains are equal. -/
example [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {D D' : Set (AdelicPoints (𝓞 K) K H)}
    (hD : IsFundamentalDomain (diagonal (𝓞 K) K H).range D μ)
    (hD' : IsFundamentalDomain (diagonal (𝓞 K) K H).range D' μ) :
    (μ.restrict D).map (Quotient.mk (orbitRel (diagonal (𝓞 K) K H).range _)) =
      (μ.restrict D').map (Quotient.mk _) := by
  rw [← hD.projection_respects_measure (count.quotientMeasure μ),
    ← hD'.projection_respects_measure (count.quotientMeasure μ)]

end Reductive

/-- The quotient `Z(𝔸_K)G(K)\G(𝔸_K)` by the adelic points of the centre and the rational points has
a nonzero right invariant measure that is finite on compact sets. -/
example (H : _root_.CommHopfAlgCat.{u} K) [Algebra.FiniteType K H]
    [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)] :
    ∃ ρ : Measure (orbitRel.Quotient
        ↥(centerPoints (𝓞 K) K H ⊔ (diagonal (𝓞 K) K H).range) (AdelicPoints (𝓞 K) K H)),
      ρ ≠ 0 ∧ IsFiniteMeasureOnCompacts ρ ∧
        SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ _ ρ :=
  have hZ := isCentral_centerDefiningIdeal H
  have := isClosed_quotientPointsMulRange hZ.isNormal
  have := locallyCompactSpace_quotientPointsMulRange hZ.isNormal
  Subgroup.exists_smulInvariantMeasure _ (modularCharacter_coe_quotientPointsMulRange hZ)

end TauCeti.AdelicPoints
