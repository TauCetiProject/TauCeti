/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral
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
def integralCurrentsSupported (k : ℕ) :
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
theorem mem_integralCurrentsSupported {k : ℕ}
    (T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    T ∈ integralCurrentsSupported Ω K k ↔
      T ∈ compactlySupportedIntegralCurrents Ω k ∧ dsupport T ⊆ K := by
  unfold integralCurrentsSupported
  rfl

/-- Enlarging the support set enlarges the subgroup of supported integral currents. -/
theorem integralCurrentsSupported_mono {k : ℕ} (hAK : A ⊆ K) :
    integralCurrentsSupported Ω A k ≤ integralCurrentsSupported Ω K k := by
  intro T hT
  have ht := (mem_integralCurrentsSupported Ω A T).1 hT
  exact (mem_integralCurrentsSupported Ω K T).2 ⟨ht.1, ht.2.trans hAK⟩

/-- Boundary of a supported integral current, with integer-linear coefficients. -/
def integralCurrentsSupportedBoundary (k : ℕ) :
    integralCurrentsSupported Ω K (k + 1) →ₗ[ℤ] integralCurrentsSupported Ω K k :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun T ↦ ⟨T.val ∘L extDerivCLM, by
        rw [mem_integralCurrentsSupported]
        have hT := (mem_integralCurrentsSupported Ω K T.val).mp T.property
        refine ⟨mem_compactlySupportedIntegralCurrents.mpr
          (mem_compactlySupportedIntegralCurrents.mp hT.1).comp_extDerivCLM, ?_⟩
        rw [coe_comp]
        exact (dsupport_comp_extDerivCLM_subset T.val).trans hT.2⟩
      map_zero' := Subtype.ext (zero_comp _)
      map_add' := fun _ _ ↦ Subtype.ext (add_comp _ _ _) }

/-- The underlying current of a supported boundary is the exterior-derivative composite. -/
@[simp]
theorem integralCurrentsSupportedBoundary_apply_coe (k : ℕ)
    (T : integralCurrentsSupported Ω K (k + 1)) :
    (integralCurrentsSupportedBoundary Ω K k T).val = T.val ∘L extDerivCLM := by
  unfold integralCurrentsSupportedBoundary
  rfl

/-- The chain complex of compactly supported integral currents supported in `K`. -/
@[expose]
def integralCurrentChainComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (fun k ↦ ModuleCat.of ℤ (integralCurrentsSupported Ω K k))
    (fun k ↦ ModuleCat.ofHom (integralCurrentsSupportedBoundary Ω K k))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      ext T : 1
      apply Subtype.ext
      simp [ContinuousLinearMap.comp_assoc, extDerivCLM_comp_extDerivCLM])

/-- The objects of the supported complex are the supported integral-current subgroups. -/
theorem integralCurrentChainComplex_X (k : ℕ) :
    (integralCurrentChainComplex Ω K).X k = ModuleCat.of ℤ (integralCurrentsSupported Ω K k) :=
  rfl

/-- The differential acts by the current boundary. -/
theorem integralCurrentChainComplex_d (k : ℕ) :
    (integralCurrentChainComplex Ω K).d (k + 1) k =
      ModuleCat.ofHom (integralCurrentsSupportedBoundary Ω K k) := by
  simp [integralCurrentChainComplex]

/-- In consecutive degrees, evaluating the differential gives the supported boundary. -/
theorem integralCurrentChainComplex_d_apply (k : ℕ)
    (T : integralCurrentsSupported Ω K (k + 1)) :
    ((integralCurrentChainComplex Ω K).d (k + 1) k).hom T =
      integralCurrentsSupportedBoundary Ω K k T := by
  rw [integralCurrentChainComplex_d]
  exact LinearMap.congr_fun (ModuleCat.hom_ofHom _) T

/-- On underlying currents, the differential precomposes with the exterior derivative. -/
@[simp]
theorem integralCurrentChainComplex_d_apply_coe (k : ℕ)
    (T : (integralCurrentChainComplex Ω K).X (k + 1)) :
    (((integralCurrentChainComplex Ω K).d (k + 1) k).hom T).val = T.val ∘L extDerivCLM :=
  (congrArg Subtype.val (integralCurrentChainComplex_d_apply Ω K k T)).trans
    (integralCurrentsSupportedBoundary_apply_coe Ω K k T)

/-- Degreewise integer-linear inclusion of currents supported in a smaller set. -/
def integralCurrentsSupportedInclusion (hAK : A ⊆ K) (k : ℕ) :
    integralCurrentsSupported Ω A k →ₗ[ℤ] integralCurrentsSupported Ω K k :=
  (AddSubgroup.inclusion (integralCurrentsSupported_mono Ω A K hAK)).toIntLinearMap

/-- The degreewise supported inclusion leaves the underlying current unchanged. -/
@[simp]
theorem integralCurrentsSupportedInclusion_apply_coe (hAK : A ⊆ K) (k : ℕ)
    (T : integralCurrentsSupported Ω A k) :
    (integralCurrentsSupportedInclusion Ω A K hAK k T).val = T.val := by
  simp [integralCurrentsSupportedInclusion]

/-- The degreewise supported inclusion is injective. -/
theorem integralCurrentsSupportedInclusion_injective (hAK : A ⊆ K) (k : ℕ) :
    Function.Injective (integralCurrentsSupportedInclusion Ω A K hAK k) := by
  unfold integralCurrentsSupportedInclusion
  exact AddSubgroup.inclusion_injective (integralCurrentsSupported_mono Ω A K hAK)

/-- Inclusion of integral currents supported in a smaller set. -/
def integralCurrentChainInclusion (hAK : A ⊆ K) :
    integralCurrentChainComplex Ω A ⟶ integralCurrentChainComplex Ω K :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (integralCurrentsSupportedInclusion Ω A K hAK k))
    (fun k ↦ by
      rw [integralCurrentChainComplex_d, integralCurrentChainComplex_d]
      -- The objects of `ChainComplex.of` are only definitionally `ModuleCat.of`, so
      -- `ModuleCat.ofHom_comp` cannot rewrite the square; restate it as one `ofHom` per side.
      change ModuleCat.ofHom (integralCurrentsSupportedBoundary Ω K k ∘ₗ
          integralCurrentsSupportedInclusion Ω A K hAK (k + 1)) =
        ModuleCat.ofHom (integralCurrentsSupportedInclusion Ω A K hAK k ∘ₗ
          integralCurrentsSupportedBoundary Ω A k)
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun T ↦ Subtype.ext ?_)
      simp)

/-- A supported inclusion leaves the underlying current unchanged in each degree. -/
@[simp]
theorem integralCurrentChainInclusion_f_apply_coe (hAK : A ⊆ K) (k : ℕ)
    (T : (integralCurrentChainComplex Ω A).X k) :
    (((integralCurrentChainInclusion Ω A K hAK).f k).hom T).val = T.val := by
  simp only [integralCurrentChainInclusion]
  -- The objects of `ChainComplex.of` are only definitionally `ModuleCat.of`, so
  -- `ModuleCat.hom_ofHom` cannot rewrite here; the degreewise lemma closes it up to that unfolding.
  exact integralCurrentsSupportedInclusion_apply_coe Ω A K hAK k T

/-- Inclusion into the same support is the identity of the supported complex. -/
@[simp]
theorem integralCurrentChainInclusion_refl :
    integralCurrentChainInclusion Ω K K subset_rfl = 𝟙 (integralCurrentChainComplex Ω K) := by
  ext k T : 3
  apply Subtype.ext
  simp

/-- Successive inclusions of supports compose as the inclusion of the composite subset. -/
@[reassoc (attr := simp)]
theorem integralCurrentChainInclusion_comp {L : Set V} (hAK : A ⊆ K) (hKL : K ⊆ L) :
    integralCurrentChainInclusion Ω A K hAK ≫ integralCurrentChainInclusion Ω K L hKL =
      integralCurrentChainInclusion Ω A L (hAK.trans hKL) := by
  ext k T : 3
  apply Subtype.ext
  simp

/-- The inclusion of supported current chains is degreewise injective. -/
instance mono_integralCurrentChainInclusion (hAK : A ⊆ K) :
    Mono (integralCurrentChainInclusion Ω A K hAK) := by
  apply HomologicalComplex.mono_of_mono_f
  intro k
  apply (ModuleCat.mono_iff_injective _).2
  exact integralCurrentsSupportedInclusion_injective Ω A K hAK k

/-- The quotient of currents supported in `K` by currents supported in `A`. -/
abbrev relativeIntegralCurrentChainComplex (hAK : A ⊆ K) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (integralCurrentChainInclusion Ω A K hAK)

/-- An inclusion of pairs induces a map of relative integral-current complexes. -/
abbrev relativeIntegralCurrentChainMap {A' K' : Set V} (hAK : A ⊆ K) (hA'K' : A' ⊆ K')
    (hA : A ⊆ A') (hK : K ⊆ K') :
    relativeIntegralCurrentChainComplex Ω A K hAK ⟶
      relativeIntegralCurrentChainComplex Ω A' K' hA'K' :=
  cokernel.map (integralCurrentChainInclusion Ω A K hAK)
    (integralCurrentChainInclusion Ω A' K' hA'K')
    (integralCurrentChainInclusion Ω A A' hA) (integralCurrentChainInclusion Ω K K' hK) (by
      simp only [integralCurrentChainInclusion_comp])

/-- The map of a pair to itself is the identity on its relative current complex. -/
@[simp]
theorem relativeIntegralCurrentChainMap_refl (hAK : A ⊆ K) :
    relativeIntegralCurrentChainMap Ω A K hAK hAK subset_rfl subset_rfl =
      𝟙 (relativeIntegralCurrentChainComplex Ω A K hAK) := by
  rw [← cancel_epi (cokernel.π (integralCurrentChainInclusion Ω A K hAK))]
  simp [relativeIntegralCurrentChainMap]

/-- Successive inclusions of pairs compose as the induced map of the composite inclusions. -/
@[reassoc (attr := simp)]
theorem relativeIntegralCurrentChainMap_comp {A' K' A'' K'' : Set V} (hAK : A ⊆ K)
    (hA'K' : A' ⊆ K') (hA''K'' : A'' ⊆ K'') (hA : A ⊆ A') (hK : K ⊆ K')
    (hA' : A' ⊆ A'') (hK' : K' ⊆ K'') :
    relativeIntegralCurrentChainMap Ω A K hAK hA'K' hA hK ≫
        relativeIntegralCurrentChainMap Ω A' K' hA'K' hA''K'' hA' hK' =
      relativeIntegralCurrentChainMap Ω A K hAK hA''K'' (hA.trans hA') (hK.trans hK') := by
  rw [← cancel_epi (cokernel.π (integralCurrentChainInclusion Ω A K hAK))]
  simp only [relativeIntegralCurrentChainMap, Category.assoc, cokernel.π_desc_assoc,
    cokernel.π_desc, integralCurrentChainInclusion_comp_assoc]

end Distribution
