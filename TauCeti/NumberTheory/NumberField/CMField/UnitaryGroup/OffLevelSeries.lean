/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Data.Set.Image
import TauCeti.RepresentationTheory.HeckeAlgebra.TranslateSeries
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Hecke realization of off-level series on unitary groups

Cutting at a conjugation-stable set of residue places splits the residue level into a supported
part and an off-level part that commute. The off-level part is the same as for the integral
level, so finite relative index follows from compactness and openness of the integral level.
A convergent series of off-level translate coefficients on the residue-level spaces is then
realized by one Hecke element when the scaled joint spherical action has finite-dimensional range.

This is the realization used in `New.Data.exists_hecke_eq_rallisOperator` in
`New/Spanning/Multiplicities/EqualMultiplicities` of [grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`), using the existing adelic `cut` homomorphism.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix NumberField
  NumberField.IsCMField Representation
open scoped InnerProductSpace Pointwise

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-coefficient sums of translates away from the chosen places and their conjugates come
from one off-level Hecke element if the normalized joint action has finite-dimensional range
(as it does for finitely many finite-dimensional level spaces). Pairing with a level-fixed
vector need only be invariant under the off-level part of the level. The weights may have a
separate normalization on each space. -/
theorem exists_heckeAlgebraAwayFromLevel_inner_eq_of_hasSum_residueLevel_translates
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    {𝕜 : Type*} [RCLike 𝕜] {J I : Type*} {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
    (ρ : ∀ j, Representation 𝕜 (finiteAdelicUnitaryGroup E ι) (V j))
    (hρ : ∀ j (k : ↥(residueLevel E ι w H ⊓ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ))
      (y : invariants ((ρ j).comp (residueLevel E ι w H).subtype)) (z : V j),
      ⟪(y : V j), ρ j (k : finiteAdelicUnitaryGroup E ι) z⟫_𝕜 = ⟪(y : V j), z⟫_𝕜)
    (g : I → supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (a : I → 𝕜) (c : J → 𝕜)
    [FiniteDimensional 𝕜 (LinearMap.pi fun j ↦ c j • ((residueLevel E ι w H).sphericalAction
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (ρ j)).toLinearMap).range]
    {B : ∀ j, invariants ((ρ j).comp (residueLevel E ι w H).subtype) →
      invariants ((ρ j).comp (residueLevel E ι w H).subtype) → 𝕜}
    (hB : ∀ j (x y : invariants ((ρ j).comp (residueLevel E ι w H).subtype)),
      HasSum (fun i ↦ c j * a i * ⟪(y : V j), ρ j (g i) x⟫_𝕜) (B j x y)) :
    ∃ T : (residueLevel E ι w H).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
        ∀ j x y, c j * ⟪y, T.val j x⟫_𝕜 = B j x y := by
  let K := residueLevel E ι w H
  let S : Set (HeightOneSpectrum (𝓞 E)) := ⋃ i, {w i, (w i).conjPlace}
  let K₀ := integralAdelicUnitaryGroup E ι
  let D := supportedOn E ι Sᶜ
  have hconj : Function.Involutive (conjPlace (E := E)) := conjPlace_conjPlace
  have hset : S = Set.range w ∪ conjPlace ⁻¹' Set.range w := by
    simp only [S, ← Set.singleton_union, Set.iUnion_union_distrib, Set.iUnion_singleton_eq_range]
    rw [Set.range_comp' conjPlace w, hconj.image_eq_preimage_symm]
  have hSw : Set.range w ⊆ S := hset ▸ Set.subset_union_left
  have hS : conjPlace ⁻¹' S = S := by
    rw [hset, hconj.preimage_union_preimage]
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  have hsplit : K ≤ (K ⊓ D) ⊔ (K ⊓ Subgroup.centralizer (D : Set _)) := by
    intro k hk
    have he : cut E ι Sᶜ hSc k * cut E ι S hS k = k := by
      simpa only [compl_compl] using cut_mul_cut_compl hSc k
    have hk₁ : cut E ι Sᶜ hSc k ∈ K := cut_compl_mem_residueLevel hSc hSw
      (residueLevel_le_integralAdelicUnitaryGroup E ι w H hk)
    have hk₂ : cut E ι S hS k ∈ K := by
      rw [eq_inv_mul_iff_mul_eq.mpr he]
      exact K.mul_mem (K.inv_mem hk₁) hk
    rw [← he]
    refine Subgroup.mul_mem_sup (Subgroup.mem_inf.mpr ⟨hk₁, cut_mem_supportedOn hSc k⟩) ?_
    exact Subgroup.mem_inf.mpr ⟨hk₂, Subgroup.mem_centralizer_iff.mpr fun d hd ↦
      (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right (cut_mem_supportedOn hS k)
        hd).symm⟩
  have hlevel : K.subgroupOf D = K₀.subgroupOf D := by
    ext d
    constructor
    · intro hd
      exact residueLevel_le_integralAdelicUnitaryGroup E ι w H hd
    · intro hd
      exact inf_supportedOn_compl_le_residueLevel
        ⟨hd, supportedOn_mono (Set.compl_subset_compl.mpr hSw) d.property⟩
  have hidx i : (ConjAct.toConjAct (g i) • K.subgroupOf D).relIndex (K.subgroupOf D) ≠ 0 := by
    rw [hlevel]
    have hc : ConjAct.toConjAct (g i) • K₀.subgroupOf D =
        (ConjAct.toConjAct (g i : finiteAdelicUnitaryGroup E ι) • K₀).subgroupOf D := by
      ext d
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_subgroupOf]
      rfl
    rw [hc]
    apply Subgroup.relIndex_comap_ne_zero D.subtype
    apply Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact _
      (isCompact_integralAdelicUnitaryGroup E ι)
    rw [Subgroup.coe_pointwise_smul]
    exact (isOpen_integralAdelicUnitaryGroup E ι).smul _
  obtain ⟨b, hb⟩ := K.exists_mul_inner_sphericalAction_eq_of_hasSum_translate ρ hsplit hρ
    g hidx a c (fun j x y ↦ by simpa only [mul_comm (c j)] using hB j x y)
  exact ⟨⟨fun j ↦ K.sphericalAction D (ρ j) b,
    Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨b, fun _ ↦ rfl⟩⟩, hb⟩

end TauCeti.finiteAdelicUnitaryGroup
