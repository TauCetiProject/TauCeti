/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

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
theorem mem_integralCurrentsSupported {k : ℕ}
    (T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    T ∈ integralCurrentsSupported Ω K k ↔
      T ∈ compactlySupportedIntegralCurrents Ω k ∧ dsupport T ⊆ K := by
  unfold integralCurrentsSupported
  rfl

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
      change (T.val ∘L extDerivCLM) ∘L extDerivCLM = 0
      rw [ContinuousLinearMap.comp_assoc, extDerivCLM_comp_extDerivCLM,
        ContinuousLinearMap.comp_zero])

/-- The differential acts by the current boundary. -/
theorem integralCurrentChainComplex_d (k : ℕ) :
    (integralCurrentChainComplex Ω K).d (k + 1) k =
      ModuleCat.ofHom (integralCurrentsSupportedBoundary Ω K k) := by
  unfold integralCurrentChainComplex
  exact ChainComplex.of_d (fun j ↦ ModuleCat.of ℤ (integralCurrentsSupported Ω K j))
    (fun j ↦ ModuleCat.ofHom (integralCurrentsSupportedBoundary Ω K j)) k

/-- Inclusion of integral currents supported in a smaller set. -/
@[expose]
def integralCurrentChainInclusion (hAK : A ⊆ K) :
    integralCurrentChainComplex Ω A ⟶ integralCurrentChainComplex Ω K :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (Submodule.inclusion
      (show (integralCurrentsSupported Ω A k).toIntSubmodule ≤
          (integralCurrentsSupported Ω K k).toIntSubmodule from fun T hT ↦ by
        have ht := (mem_integralCurrentsSupported Ω A T).mp hT
        exact (mem_integralCurrentsSupported Ω K T).mpr ⟨ht.1, ht.2.trans hAK⟩)))
    (fun k ↦ by
      rw [integralCurrentChainComplex_d, integralCurrentChainComplex_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- Successive inclusions of supports compose as the inclusion of the composite subset. -/
@[reassoc]
theorem integralCurrentChainInclusion_comp {L : Set V} (hAK : A ⊆ K) (hKL : K ⊆ L) :
    integralCurrentChainInclusion Ω A K hAK ≫ integralCurrentChainInclusion Ω K L hKL =
      integralCurrentChainInclusion Ω A L (hAK.trans hKL) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The inclusion of supported current chains is degreewise injective. -/
instance mono_integralCurrentChainInclusion (hAK : A ⊆ K) :
    Mono (integralCurrentChainInclusion Ω A K hAK) := by
  apply HomologicalComplex.mono_of_mono_f
  intro k
  apply (ModuleCat.mono_iff_injective _).2
  intro T S h
  exact Subtype.ext (congrArg (fun t : integralCurrentsSupported Ω K k ↦ t.val) h)

/-- The quotient of currents supported in `K` by currents supported in `A`. -/
abbrev relativeIntegralCurrentChainComplex (hAK : A ⊆ K) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (integralCurrentChainInclusion Ω A K hAK)

/-- An inclusion of pairs induces a map of relative integral-current complexes. -/
def relativeIntegralCurrentChainInclusion {A' K' : Set V} (hAK : A ⊆ K) (hA'K' : A' ⊆ K')
    (hA : A ⊆ A') (hK : K ⊆ K') :
    relativeIntegralCurrentChainComplex Ω A K hAK ⟶
      relativeIntegralCurrentChainComplex Ω A' K' hA'K' :=
  cokernel.desc _ (integralCurrentChainInclusion Ω K K' hK ≫
    cokernel.π (integralCurrentChainInclusion Ω A' K' hA'K')) (by
    rw [← Category.assoc, integralCurrentChainInclusion_comp]
    rw [← integralCurrentChainInclusion_comp Ω A A' hA hA'K']
    simp only [Category.assoc, cokernel.condition, Limits.comp_zero])

/-- Quotient projection commutes with inclusion of pairs. -/
@[reassoc (attr := simp)]
theorem cokernel_π_relativeIntegralCurrentChainInclusion {A' K' : Set V}
    (hAK : A ⊆ K) (hA'K' : A' ⊆ K') (hA : A ⊆ A') (hK : K ⊆ K') :
    cokernel.π (integralCurrentChainInclusion Ω A K hAK) ≫
        relativeIntegralCurrentChainInclusion Ω A K hAK hA'K' hA hK =
      integralCurrentChainInclusion Ω K K' hK ≫
        cokernel.π (integralCurrentChainInclusion Ω A' K' hA'K') := by
  unfold relativeIntegralCurrentChainInclusion
  exact cokernel.π_desc _ _ _

/-- Supported chains on a subset, supported ambient chains and relative chains form a short
exact sequence. -/
theorem shortExact_integralCurrentChainComplex (hAK : A ⊆ K) :
    (ShortComplex.cokernelSequence (integralCurrentChainInclusion Ω A K hAK)).ShortExact :=
  TauCeti.cokernelSequence_shortExact _

end Distribution
