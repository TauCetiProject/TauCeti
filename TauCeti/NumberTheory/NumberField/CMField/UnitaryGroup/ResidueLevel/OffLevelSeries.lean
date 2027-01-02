/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel
import TauCeti.RepresentationTheory.HeckeAlgebra.TranslateSeries

/-!
# Hecke realization of off-level series on unitary groups

Cutting at a conjugation-stable set of residue places splits the residue level into a supported
part and an off-level part that commute. The off-level part is the same as for the integral
level, so finite relative index follows from compactness and openness of the integral level.
Hence, whenever pairing with a level-fixed vector is invariant under the off-level part of the
level, each off-level translate has the matrix coefficients of a Hecke element
(`TauCeti.finiteAdelicUnitaryGroup.exists_heckeAlgebraAwayFromLevel_inner_eq_inner_translate`).
Under the same pairing-invariance hypothesis, a convergent series of off-level translate
coefficients on the residue-level spaces is then realized by one Hecke element when the scaled
joint spherical action has finite-dimensional range.

These are the realizations used in `New.Data.exists_heckeAlgebra_inner_eq_inner_translate` and
`New.Data.exists_hecke_eq_rallisOperator` in
`New/Spanning/Multiplicities/EqualMultiplicities` of [grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`), using the existing adelic `cut` homomorphism.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix NumberField
  NumberField.IsCMField Representation
open scoped InnerProductSpace

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Hecke realization of one off-level translate.** For `g` supported away from the chosen places
and their conjugates, one off-level Hecke element has the matrix coefficients of the translate by
`g` between level-fixed vectors, in every member of the family where pairing with a level-fixed
vector is invariant under the off-level part of the level. -/
theorem exists_heckeAlgebraAwayFromLevel_inner_eq_inner_translate
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    {𝕜 : Type*} [RCLike 𝕜] {J : Type*} {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
    (ρ : ∀ j, Representation 𝕜 (finiteAdelicUnitaryGroup E ι) (V j))
    (g : supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) :
    ∃ T : (residueLevel E ι w H).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
        ∀ j, (∀ (k : ↥(residueLevel E ι w H ⊓ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ))
          (y : invariants ((ρ j).comp (residueLevel E ι w H).subtype)) (z : V j),
          ⟪(y : V j), ρ j (k : finiteAdelicUnitaryGroup E ι) z⟫_𝕜 = ⟪(y : V j), z⟫_𝕜) →
        ∀ x y, ⟪y, T.val j x⟫_𝕜 = ⟪(y : V j), ρ j g x⟫_𝕜 := by
  have hS : conjPlace ⁻¹' (⋃ i, {w i, (w i).conjPlace}) = ⋃ i, {w i, (w i).conjPlace} := by
    simp only [Set.preimage_iUnion, preimage_conjPlace_pair]
  have hwS : Set.range w ⊆ ⋃ i, {w i, (w i).conjPlace} :=
    Set.range_subset_iff.2 fun i ↦ Set.mem_iUnion.2 ⟨i, Set.mem_insert _ _⟩
  obtain ⟨b, hb⟩ :=
    (residueLevel E ι w H).exists_inner_sphericalAction_eq_inner_translate (𝕜 := 𝕜)
      (residueLevel_le_inf_sup_inf_centralizer_supportedOn_compl hS hwS) g
      (relIndex_conj_residueLevel_subgroupOf_supportedOn_compl_ne_zero hwS g)
  exact ⟨⟨fun j ↦ (residueLevel E ι w H).sphericalAction _ (ρ j) b,
    Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨b, fun _ ↦ rfl⟩⟩,
    fun j hρ x y ↦ by simpa only [Submodule.coe_inner] using hb (ρ j) hρ x y⟩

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
  let D := supportedOn E ι Sᶜ
  have hSw : Set.range w ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_insert _ _⟩
  have hS : conjPlace ⁻¹' S = S := by
    simp only [S, Set.preimage_iUnion, preimage_conjPlace_pair]
  obtain ⟨b, hb⟩ := K.exists_mul_inner_sphericalAction_eq_of_hasSum_translate ρ
    (residueLevel_le_inf_sup_inf_centralizer_supportedOn_compl hS hSw) hρ g
    (fun i ↦ relIndex_conj_residueLevel_subgroupOf_supportedOn_compl_ne_zero hSw (g i))
    a c (fun j x y ↦ by simpa only [mul_comm (c j)] using hB j x y)
  exact ⟨⟨fun j ↦ K.sphericalAction D (ρ j) b,
    Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨b, fun _ ↦ rfl⟩⟩, hb⟩

end TauCeti.finiteAdelicUnitaryGroup
