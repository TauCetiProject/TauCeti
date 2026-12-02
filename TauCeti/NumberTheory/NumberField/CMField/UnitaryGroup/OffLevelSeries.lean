/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.RepresentationTheory.HeckeAlgebra.TranslateSeries
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Hecke realization of off-level series on unitary groups

On the finite adelic unitary group, cutting away a conjugation-stable set of level places
retains the level condition and removes a factor commuting with every off-level translate.
Consequently a convergent series of matrix coefficients of such translates is represented
on a finite family of residue-level spaces by one off-level Hecke operator. The operator
can then be restricted to the images of residue group-algebra idempotents.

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
from one off-level Hecke operator on a finite family of finite-dimensional residue-level spaces.
We require only that pairing with a fixed vector be invariant under the level action; unitary
representations satisfy this. The weights may have a separate normalization on each space. -/
theorem exists_hecke_operator_of_hasSum_residueLevel_translates
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (hw : (Set.range w).Finite)
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    {𝕜 : Type*} [RCLike 𝕜] {J I : Type*} [Finite J] {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
    (ρ : ∀ j, Representation 𝕜 (finiteAdelicUnitaryGroup E ι) (V j))
    [∀ j, FiniteDimensional 𝕜 (invariants ((ρ j).comp (residueLevel E ι w H).subtype))]
    (hρ : ∀ j (y : invariants ((ρ j).comp (residueLevel E ι w H).subtype))
      (k : residueLevel E ι w H) (z : V j), ⟪(y : V j), ρ j k z⟫_𝕜 = ⟪(y : V j), z⟫_𝕜)
    (g : I → supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (a : I → 𝕜) (c : J → 𝕜)
    {B : ∀ j, invariants ((ρ j).comp (residueLevel E ι w H).subtype) →
      invariants ((ρ j).comp (residueLevel E ι w H).subtype) → 𝕜}
    (hB : ∀ j (x y : invariants ((ρ j).comp (residueLevel E ι w H).subtype)),
      HasSum (fun i ↦ c j * a i * ⟪(y : V j), ρ j (g i) x⟫_𝕜) (B j x y)) :
    ∃ T : (residueLevel E ι w H).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
        ∀ j x y, c j * ⟪y, T.val j x⟫_𝕜 = B j x y := by
  let K := residueLevel E ι w H
  let S : Set (HeightOneSpectrum (𝓞 E)) := ⋃ i, {w i, (w i).conjPlace}
  have hS : conjPlace ⁻¹' S = S := by
    ext p
    simp only [S, Set.mem_preimage, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact exists_congr fun i ↦ by
      have hinj := Function.Involutive.injective (f := conjPlace (E := E)) conjPlace_conjPlace
      rw [hinj.eq_iff]
      constructor <;> rintro (h | h)
      · exact Or.inr (by simpa only [conjPlace_conjPlace] using congrArg conjPlace h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (by rw [h, conjPlace_conjPlace])
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  let D := supportedOn E ι Sᶜ
  let π := (cut E ι Sᶜ hSc).codRestrict D (cut_mem_supportedOn hSc)
  have hk (k : K) : (π k : finiteAdelicUnitaryGroup E ι) ∈ K := by
    refine inf_supportedOn_compl_le_residueLevel ⟨?_, ?_⟩
    · exact cut_mem_integralAdelicUnitaryGroup hSc
        ((residueLevel_le_integralAdelicUnitaryGroup E ι w H) k.property)
    · exact supportedOn_mono (Set.compl_subset_compl.mpr (by
        rintro _ ⟨i, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, by simp⟩)) (π k).property
  have hc (k : K) :
      (π k : finiteAdelicUnitaryGroup E ι)⁻¹ * k ∈ Subgroup.centralizer (D : Set _) := by
    have he : (π k : finiteAdelicUnitaryGroup E ι) * cut E ι S hS k = k := by
      simpa only [compl_compl, π, MonoidHom.codRestrict_apply] using
        cut_mul_cut_compl hSc (k : finiteAdelicUnitaryGroup E ι)
    rw [← eq_inv_mul_iff_mul_eq.mpr he, Subgroup.mem_centralizer_iff]
    intro d hd
    refine ext_proj fun p ↦ ?_
    rw [map_mul, map_mul]
    by_cases hp : p ∈ S
    · rw [mem_supportedOn_iff.mp hd p (Set.notMem_compl_iff.mpr hp), one_mul, mul_one]
    · rw [proj_cut_of_notMem hS _ hp, one_mul, mul_one]
  have hK : IsUnitaryLevel K := isUnitaryLevel_residueLevel hw
  refine K.exists_hecke_operator_of_hasSum_translates D π hk hc ρ hρ g ?_ ?_ a c hB
  · intro i
    exact Subtype.ext ((cut_eq_self_iff hSc).mpr (g i).property)
  · intro i
    apply Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact _ hK.isCompact
    rw [Subgroup.coe_pointwise_smul]
    exact hK.isOpen.smul _

end TauCeti.finiteAdelicUnitaryGroup
