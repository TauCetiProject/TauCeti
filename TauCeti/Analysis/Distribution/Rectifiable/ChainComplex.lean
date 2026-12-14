/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Supported and relative integral-current chains

In an open subset of a Euclidean space, compactly supported integral currents with
distributional support in a set form an integral chain complex. The relative complex
is the quotient by the chains supported in the smaller set. The boundary is
precomposition by the exterior derivative, in the convention of Federer and Fleming,
*Normal and integral currents*.
-/

public noncomputable section

open CategoryTheory Limits Set TopologicalSpace TestFunction ContinuousLinearMap
open scoped Distributions

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (Ω : Opens V)

variable (A K : Set V)

/-- Compactly supported integral currents whose distributional support lies in `K`. -/
def compactlySupportedIntegralCurrentsSupported (k : ℕ) :
    AddSubgroup (𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) where
  carrier := {T | T ∈ compactlySupportedIntegralCurrents Ω k ∧ dsupport T ⊆ K}
  zero_mem' := by
    refine ⟨(compactlySupportedIntegralCurrents Ω k).zero_mem, ?_⟩
    rw [FunLike.coe_zero, dsupport_zero]
    exact empty_subset K
  add_mem' := fun {T S} hT hS ↦ by
    refine ⟨(compactlySupportedIntegralCurrents Ω k).add_mem hT.1 hS.1, ?_⟩
    rw [FunLike.coe_add]
    exact (dsupport_add_subset T S).trans (union_subset hT.2 hS.2)
  neg_mem' := fun {T} hT ↦ by
    refine ⟨(compactlySupportedIntegralCurrents Ω k).neg_mem hT.1, ?_⟩
    simpa only [FunLike.coe_neg, dsupport_neg] using hT.2

/-- Membership in supported chains records integrality, compact support and the support bound. -/
@[simp]
theorem mem_compactlySupportedIntegralCurrentsSupported {k : ℕ}
    (T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    T ∈ compactlySupportedIntegralCurrentsSupported Ω K k ↔
      T ∈ compactlySupportedIntegralCurrents Ω k ∧ dsupport T ⊆ K := by
  unfold compactlySupportedIntegralCurrentsSupported
  rfl

/-- Enlarging the support set enlarges the subgroup of supported integral currents. -/
theorem compactlySupportedIntegralCurrentsSupported_mono {k : ℕ} (hAK : A ⊆ K) :
    compactlySupportedIntegralCurrentsSupported Ω A k ≤
      compactlySupportedIntegralCurrentsSupported Ω K k := by
  intro T hT
  have ht := (mem_compactlySupportedIntegralCurrentsSupported Ω A T).1 hT
  exact (mem_compactlySupportedIntegralCurrentsSupported Ω K T).2 ⟨ht.1, ht.2.trans hAK⟩

/-- Boundary of a supported integral current, with integer-linear coefficients. -/
def compactlySupportedIntegralCurrentsSupportedBoundary (k : ℕ) :
    compactlySupportedIntegralCurrentsSupported Ω K (k + 1) →ₗ[ℤ]
      compactlySupportedIntegralCurrentsSupported Ω K k :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun T ↦ ⟨T.val ∘L extDerivCLM, by
        rw [mem_compactlySupportedIntegralCurrentsSupported]
        have hT := (mem_compactlySupportedIntegralCurrentsSupported Ω K T.val).mp T.property
        refine ⟨mem_compactlySupportedIntegralCurrents.mpr
          (mem_compactlySupportedIntegralCurrents.mp hT.1).comp_extDerivCLM, ?_⟩
        rw [coe_comp]
        exact (dsupport_comp_extDerivCLM_subset T.val).trans hT.2⟩
      map_zero' := Subtype.ext (zero_comp _)
      map_add' := fun _ _ ↦ Subtype.ext (add_comp _ _ _) }

/-- The underlying current of a supported boundary is the exterior-derivative composite. -/
@[simp]
theorem compactlySupportedIntegralCurrentsSupportedBoundary_apply_coe (k : ℕ)
    (T : compactlySupportedIntegralCurrentsSupported Ω K (k + 1)) :
    (compactlySupportedIntegralCurrentsSupportedBoundary Ω K k T).val = T.val ∘L extDerivCLM := by
  unfold compactlySupportedIntegralCurrentsSupportedBoundary
  rfl

/-- The chain complex of compactly supported integral currents supported in `K`. -/
@[expose]
def compactlySupportedIntegralCurrentChainComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (fun k ↦ ModuleCat.of ℤ (compactlySupportedIntegralCurrentsSupported Ω K k))
    (fun k ↦ ModuleCat.ofHom (compactlySupportedIntegralCurrentsSupportedBoundary Ω K k))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      ext T : 1
      apply Subtype.ext
      simp [ContinuousLinearMap.comp_assoc, extDerivCLM_comp_extDerivCLM])

/-- The objects of the supported complex are the supported integral-current subgroups. -/
theorem compactlySupportedIntegralCurrentChainComplex_X (k : ℕ) :
    (compactlySupportedIntegralCurrentChainComplex Ω K).X k =
      ModuleCat.of ℤ (compactlySupportedIntegralCurrentsSupported Ω K k) :=
  rfl

/-- The differential acts by the current boundary. -/
theorem compactlySupportedIntegralCurrentChainComplex_d (k : ℕ) :
    (compactlySupportedIntegralCurrentChainComplex Ω K).d (k + 1) k =
      ModuleCat.ofHom (compactlySupportedIntegralCurrentsSupportedBoundary Ω K k) := by
  simp [compactlySupportedIntegralCurrentChainComplex]

/-- In consecutive degrees, evaluating the differential gives the supported boundary. -/
theorem compactlySupportedIntegralCurrentChainComplex_d_apply (k : ℕ)
    (T : compactlySupportedIntegralCurrentsSupported Ω K (k + 1)) :
    ((compactlySupportedIntegralCurrentChainComplex Ω K).d (k + 1) k).hom T =
      compactlySupportedIntegralCurrentsSupportedBoundary Ω K k T := by
  rw [compactlySupportedIntegralCurrentChainComplex_d]
  exact LinearMap.congr_fun (ModuleCat.hom_ofHom _) T

/-- On underlying currents, the differential precomposes with the exterior derivative. -/
@[simp]
theorem compactlySupportedIntegralCurrentChainComplex_d_apply_coe (k : ℕ)
    (T : (compactlySupportedIntegralCurrentChainComplex Ω K).X (k + 1)) :
    (((compactlySupportedIntegralCurrentChainComplex Ω K).d (k + 1) k).hom T).val =
      T.val ∘L extDerivCLM :=
  (congrArg Subtype.val (compactlySupportedIntegralCurrentChainComplex_d_apply Ω K k T)).trans
    (compactlySupportedIntegralCurrentsSupportedBoundary_apply_coe Ω K k T)

/-- Degreewise integer-linear inclusion of currents supported in a smaller set. -/
def compactlySupportedIntegralCurrentsSupportedInclusion (hAK : A ⊆ K) (k : ℕ) :
    compactlySupportedIntegralCurrentsSupported Ω A k →ₗ[ℤ]
      compactlySupportedIntegralCurrentsSupported Ω K k :=
  (AddSubgroup.inclusion
    (compactlySupportedIntegralCurrentsSupported_mono Ω A K hAK)).toIntLinearMap

/-- The degreewise supported inclusion leaves the underlying current unchanged. -/
@[simp]
theorem compactlySupportedIntegralCurrentsSupportedInclusion_apply_coe (hAK : A ⊆ K) (k : ℕ)
    (T : compactlySupportedIntegralCurrentsSupported Ω A k) :
    (compactlySupportedIntegralCurrentsSupportedInclusion Ω A K hAK k T).val = T.val := by
  simp [compactlySupportedIntegralCurrentsSupportedInclusion]

/-- The degreewise supported inclusion is injective. -/
theorem compactlySupportedIntegralCurrentsSupportedInclusion_injective (hAK : A ⊆ K) (k : ℕ) :
    Function.Injective (compactlySupportedIntegralCurrentsSupportedInclusion Ω A K hAK k) := by
  unfold compactlySupportedIntegralCurrentsSupportedInclusion
  exact AddSubgroup.inclusion_injective
    (compactlySupportedIntegralCurrentsSupported_mono Ω A K hAK)

/-- Inclusion of integral currents supported in a smaller set. -/
def compactlySupportedIntegralCurrentChainInclusion (hAK : A ⊆ K) :
    compactlySupportedIntegralCurrentChainComplex Ω A ⟶
      compactlySupportedIntegralCurrentChainComplex Ω K :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (compactlySupportedIntegralCurrentsSupportedInclusion Ω A K hAK k))
    (fun k ↦ by
      rw [compactlySupportedIntegralCurrentChainComplex_d,
        compactlySupportedIntegralCurrentChainComplex_d]
      -- The objects of `ChainComplex.of` are only definitionally `ModuleCat.of`, so
      -- `ModuleCat.ofHom_comp` cannot rewrite the square; restate it as one `ofHom` per side.
      change ModuleCat.ofHom (compactlySupportedIntegralCurrentsSupportedBoundary Ω K k ∘ₗ
          compactlySupportedIntegralCurrentsSupportedInclusion Ω A K hAK (k + 1)) =
        ModuleCat.ofHom (compactlySupportedIntegralCurrentsSupportedInclusion Ω A K hAK k ∘ₗ
          compactlySupportedIntegralCurrentsSupportedBoundary Ω A k)
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun T ↦ Subtype.ext ?_)
      simp)

/-- A supported inclusion leaves the underlying current unchanged in each degree. -/
@[simp]
theorem compactlySupportedIntegralCurrentChainInclusion_f_apply_coe (hAK : A ⊆ K) (k : ℕ)
    (T : (compactlySupportedIntegralCurrentChainComplex Ω A).X k) :
    (((compactlySupportedIntegralCurrentChainInclusion Ω A K hAK).f k).hom T).val = T.val := by
  simp only [compactlySupportedIntegralCurrentChainInclusion]
  -- The objects of `ChainComplex.of` are only definitionally `ModuleCat.of`, so
  -- `ModuleCat.hom_ofHom` cannot rewrite here; the degreewise lemma closes it up to that unfolding.
  exact compactlySupportedIntegralCurrentsSupportedInclusion_apply_coe Ω A K hAK k T

/-- Inclusion into the same support is the identity of the supported complex. -/
@[simp]
theorem compactlySupportedIntegralCurrentChainInclusion_refl :
    compactlySupportedIntegralCurrentChainInclusion Ω K K subset_rfl =
      𝟙 (compactlySupportedIntegralCurrentChainComplex Ω K) := by
  ext k T : 3
  apply Subtype.ext
  simp

/-- Successive inclusions of supports compose as the inclusion of the composite subset. -/
@[reassoc (attr := simp)]
theorem compactlySupportedIntegralCurrentChainInclusion_comp {L : Set V} (hAK : A ⊆ K)
    (hKL : K ⊆ L) :
    compactlySupportedIntegralCurrentChainInclusion Ω A K hAK ≫
        compactlySupportedIntegralCurrentChainInclusion Ω K L hKL =
      compactlySupportedIntegralCurrentChainInclusion Ω A L (hAK.trans hKL) := by
  ext k T : 3
  apply Subtype.ext
  simp

/-- The inclusion of supported current chains is degreewise injective. -/
instance mono_compactlySupportedIntegralCurrentChainInclusion (hAK : A ⊆ K) :
    Mono (compactlySupportedIntegralCurrentChainInclusion Ω A K hAK) := by
  apply HomologicalComplex.mono_of_mono_f
  intro k
  apply (ModuleCat.mono_iff_injective _).2
  exact compactlySupportedIntegralCurrentsSupportedInclusion_injective Ω A K hAK k

/-- The quotient of currents supported in `K` by currents supported in `A`. -/
abbrev relativeCompactlySupportedIntegralCurrentChainComplex (hAK : A ⊆ K) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (compactlySupportedIntegralCurrentChainInclusion Ω A K hAK)

/-- An inclusion of pairs induces a map of relative integral-current complexes. -/
abbrev relativeCompactlySupportedIntegralCurrentChainMap {A' K' : Set V} (hAK : A ⊆ K)
    (hA'K' : A' ⊆ K') (hA : A ⊆ A') (hK : K ⊆ K') :
    relativeCompactlySupportedIntegralCurrentChainComplex Ω A K hAK ⟶
      relativeCompactlySupportedIntegralCurrentChainComplex Ω A' K' hA'K' :=
  cokernel.map (compactlySupportedIntegralCurrentChainInclusion Ω A K hAK)
    (compactlySupportedIntegralCurrentChainInclusion Ω A' K' hA'K')
    (compactlySupportedIntegralCurrentChainInclusion Ω A A' hA)
    (compactlySupportedIntegralCurrentChainInclusion Ω K K' hK)
    (by simp only [compactlySupportedIntegralCurrentChainInclusion_comp])

/-- The map of a pair to itself is the identity on its relative current complex. -/
@[simp]
theorem relativeCompactlySupportedIntegralCurrentChainMap_refl (hAK : A ⊆ K) :
    relativeCompactlySupportedIntegralCurrentChainMap Ω A K hAK hAK subset_rfl subset_rfl =
      𝟙 (relativeCompactlySupportedIntegralCurrentChainComplex Ω A K hAK) := by
  rw [← cancel_epi (cokernel.π (compactlySupportedIntegralCurrentChainInclusion Ω A K hAK))]
  simp [relativeCompactlySupportedIntegralCurrentChainMap]

/-- Successive inclusions of pairs compose as the induced map of the composite inclusions. -/
@[reassoc (attr := simp)]
theorem relativeCompactlySupportedIntegralCurrentChainMap_comp {A' K' A'' K'' : Set V}
    (hAK : A ⊆ K) (hA'K' : A' ⊆ K') (hA''K'' : A'' ⊆ K'') (hA : A ⊆ A') (hK : K ⊆ K')
    (hA' : A' ⊆ A'') (hK' : K' ⊆ K'') :
    relativeCompactlySupportedIntegralCurrentChainMap Ω A K hAK hA'K' hA hK ≫
        relativeCompactlySupportedIntegralCurrentChainMap Ω A' K' hA'K' hA''K'' hA' hK' =
      relativeCompactlySupportedIntegralCurrentChainMap Ω A K hAK hA''K'' (hA.trans hA')
        (hK.trans hK') := by
  rw [← cancel_epi (cokernel.π (compactlySupportedIntegralCurrentChainInclusion Ω A K hAK))]
  simp only [relativeCompactlySupportedIntegralCurrentChainMap, Category.assoc,
    cokernel.π_desc_assoc, cokernel.π_desc,
    compactlySupportedIntegralCurrentChainInclusion_comp_assoc]

end Distribution
