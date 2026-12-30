/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CoordinateChange
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Restrict
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Weakly parametric pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ` and `R` an open set of reciprocal spectral parameters
`r = 1 / λ`. This file defines the families `(P(r))`, `r ∈ R`, of operators on the complex-valued
smooth functions on `M` which are pseudodifferential in the weakly parametric calculus of Grubb and
Seeley, with frequency order `m` and anisotropy `d`
(`TauCeti.weakParameterPseudodifferentialOperators`). As for the classical pseudodifferential
operators (`TauCeti.classicalPseudodifferentialOperators`), the definition reads the operators in
the charts of the maximal smooth atlas, so it does not depend on any choice of charts, cutoffs or
partitions of unity. It asks that

* the family is uniformly properly supported (`TauCeti.IsUniformlyProperlySupported`): the compact
  sets which control the supports can be chosen independently of `r`;
* for every chart `e` of the maximal atlas and all cutoffs `φ`, `ψ` with compact supports in its
  target, there is one weakly parameter-dependent symbol `a(x, ξ, r)` of frequency order `m` and
  anisotropy `d` (`TauCeti.WeakParameterSymbol`) such that, for every `r ∈ R`, the chart compression
  `u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` is the quantization of `a(·, ·, r)`.

So in every chart the family is holomorphic in `r`, its symbol estimates are uniform in `r ∈ R`, and
each parameter derivative costs at most `d` frequency orders. In the application to the resolvent of
an elliptic operator `P` of order `d`, the approximate inverses of `1 - r P` are such families of
frequency order `0`.

**Uniform pseudolocality.** The maximal atlas contains charts whose source is a union of two distant
coordinate balls, so the definition also controls `P(r)` between distant points. For smooth
functions `f` and `g` with disjoint supports, the family `u ↦ f · P(r) (g u)` has every frequency
order, with the same anisotropy
(`TauCeti.mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators`). In a chart, the
real and imaginary parts of `f` and `g` turn its compressions into compressions of `P(r)` by cutoffs
with disjoint supports, and between such cutoffs every term of the expansion of a quantization
vanishes (`TauCeti.WeakParameterSymbol.exists_coefficient_eq_coordinateChange_of_disjoint`).

## Main definitions

* `TauCeti.IsUniformlyProperlySupported`: uniform proper support of a family of operators.
* `TauCeti.weakParameterPseudodifferentialOperators`: the weakly parametric pseudodifferential
  operators on `M`, a submodule of the families of operators indexed by `R`.

## Main results

* `TauCeti.weakParameterPseudodifferentialOperators_mono`: larger frequency orders and anisotropies
  give larger classes.
* `TauCeti.restrict_mem_weakParameterPseudodifferentialOperators`: restriction to a smaller open set
  of parameters.
* `TauCeti.const_mem_weakParameterPseudodifferentialOperators`: a classical pseudodifferential
  operator of order `m` is a constant family of frequency order `m`, for every anisotropy.
* `TauCeti.mulLeft_comp_mem_weakParameterPseudodifferentialOperators` and
  `TauCeti.comp_mulLeft_mem_weakParameterPseudodifferentialOperators`: multiplying by a smooth
  function on either side.
* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem`: the class is
  local.
* `TauCeti.conj_mem_weakParameterPseudodifferentialOperators_iff`: invariance under
  diffeomorphisms.
* `TauCeti.mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators`: uniform
  pseudolocality.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-! ### Uniformly properly supported families -/

section ProperSupport

variable {ι : Type*}

/-- A family `(Pᵢ)` of operators on the complex-valued smooth functions on `M` is **uniformly
properly supported** when for every compact set `K` there is a compact set `K'`, the same for all
`i`, such that `Pᵢ f` is supported in `K'` whenever `f` is supported in `K`, and `Pᵢ f` vanishes on
`K` whenever `f` vanishes on a neighbourhood of `K'`. For one operator this is
`TauCeti.IsProperlySupported`. -/
def IsUniformlyProperlySupported
    (P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ i, ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      tsupport f ⊆ K → tsupport (P i f) ⊆ K') ∧
      ∀ i f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P i f x = 0

variable {P Q : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

theorem isUniformlyProperlySupported_iff :
    IsUniformlyProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ i, ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        tsupport f ⊆ K → tsupport (P i f) ⊆ K') ∧
        ∀ i f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P i f x = 0 :=
  Iff.rfl

/-- Every member of a uniformly properly supported family is properly supported. -/
theorem IsUniformlyProperlySupported.isProperlySupported (hP : IsUniformlyProperlySupported P)
    (i : ι) : IsProperlySupported (P i) :=
  isProperlySupported_iff.2 fun K hK ↦
    let ⟨K', hK', h₁, h₂⟩ := hP K hK
    ⟨K', hK', h₁ i, h₂ i⟩

/-- A constant family is uniformly properly supported when its value is properly supported. -/
theorem IsProperlySupported.isUniformlyProperlySupported_const
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hP : IsProperlySupported P) :
    IsUniformlyProperlySupported fun _ : ι ↦ P := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := isProperlySupported_iff.1 hP K hK
  ⟨K', hK', fun _ ↦ h₁, fun _ ↦ h₂⟩

/-- Reindexing a uniformly properly supported family keeps it uniformly properly supported. -/
theorem IsUniformlyProperlySupported.comp_index {κ : Type*} (hP : IsUniformlyProperlySupported P)
    (g : κ → ι) : IsUniformlyProperlySupported fun k ↦ P (g k) := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', fun k ↦ h₁ (g k), fun k ↦ h₂ (g k)⟩

/-- On a compact manifold every family of operators is uniformly properly supported. -/
theorem isUniformlyProperlySupported_of_compactSpace [CompactSpace M]
    (P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported P := fun _ _ ↦
  ⟨univ, isCompact_univ, fun _ _ _ ↦ subset_univ _, fun i f hf x _ ↦ by
    have hf0 : f = 0 := ContMDiffMap.ext fun y ↦ by simpa using hf.self_of_nhdsSet y (mem_univ y)
    simp [hf0]⟩

theorem IsUniformlyProperlySupported.add (hP : IsUniformlyProperlySupported P)
    (hQ : IsUniformlyProperlySupported Q) : IsUniformlyProperlySupported (P + Q) := by
  intro K hK
  obtain ⟨K₁, hK₁, hP₁, hP₂⟩ := hP K hK
  obtain ⟨K₂, hK₂, hQ₁, hQ₂⟩ := hQ K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun i f hf ↦ ?_, fun i f hf x hx ↦ ?_⟩
  · rw [Pi.add_apply, LinearMap.add_apply, ContMDiffMap.coe_add]
    exact (tsupport_add _ _).trans (union_subset_union (hP₁ i f hf) (hQ₁ i f hf))
  · rw [Pi.add_apply, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
      hP₂ i f (hf.filter_mono (nhdsSet_mono subset_union_left)) x hx,
      hQ₂ i f (hf.filter_mono (nhdsSet_mono subset_union_right)) x hx, add_zero]

/-- Multiplying a uniformly properly supported family on the left by a smooth function keeps it
uniformly properly supported. -/
theorem IsUniformlyProperlySupported.mulLeft_comp (hP : IsUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported fun i ↦ LinearMap.mulLeft ℂ g ∘ₗ P i := by
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun i f hf ↦ ?_, fun i f hf x hx ↦ by simp [hP₂ i f hf x hx]⟩
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
  exact tsupport_mul_subset_right.trans (hP₁ i f hf)

theorem IsUniformlyProperlySupported.smul (hP : IsUniformlyProperlySupported P) (c : ℂ) :
    IsUniformlyProperlySupported (c • P) := by
  have h : c • P = fun i ↦ LinearMap.mulLeft ℂ
      (c • (1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)) ∘ₗ P i := by
    funext i
    ext f x
    simp
  exact h ▸ hP.mulLeft_comp _

/-- Multiplying a uniformly properly supported family on the right by a smooth function keeps it
uniformly properly supported. -/
theorem IsUniformlyProperlySupported.comp_mulLeft (hP : IsUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported fun i ↦ P i ∘ₗ LinearMap.mulLeft ℂ g := by
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun i f hf ↦ hP₁ i _ ?_, fun i f hf ↦ hP₂ i _ (hf.mono fun y hy ↦ by simp [hy])⟩
  rw [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
  exact tsupport_mul_subset_right.trans hf

/-- **A uniformly properly supported family localized on the left sees a compactly supported part of
its input.** If `f` is a compactly supported smooth function, there is one compactly supported
smooth function `θ` with `f Pᵢ θ = f Pᵢ` for every `i`. -/
theorem IsUniformlyProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq
    [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsUniformlyProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      ∀ i, LinearMap.mulLeft ℂ f ∘ₗ P i ∘ₗ LinearMap.mulLeft ℂ θ =
        LinearMap.mulLeft ℂ f ∘ₗ P i := by
  obtain ⟨K', hK', -, hP₂⟩ := hP _ hf.isCompact
  obtain ⟨θ, hθc, hθ⟩ := hK'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  refine ⟨θ, hθc, fun i ↦ ?_⟩
  ext u x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ tsupport f
  · -- `θ u - u` vanishes near `K'`.
    have h := hP₂ i (θ * u - u) (hθ.mono fun y hy ↦ by simp [hy]) x hx
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at h
    rw [h]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- **Uniform proper support under a diffeomorphism.** Transporting a uniformly properly supported
family on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation `f ↦ (Pᵢ (f ∘ Φ⁻¹)) ∘ Φ`
with the pullback, gives a uniformly properly supported family. -/
theorem IsUniformlyProperlySupported.conj (hP : IsUniformlyProperlySupported P) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    IsUniformlyProperlySupported fun i ↦
      Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P i) := by
  have hconj (i : ι) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P i) f) =
        P i (Φ.symm.compRightComplexAlgEquiv f) ∘ Φ.toHomeomorph := by
    ext x
    simp
  have hsymm (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(Φ.symm.compRightComplexAlgEquiv f) = f ∘ Φ.symm.toHomeomorph := by
    rw [Diffeomorph.coe_compRightComplexAlgEquiv_apply, Diffeomorph.coe_toHomeomorph]
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP (Φ '' K) (hK.image Φ.continuous)
  refine ⟨Φ.symm '' K', hK'.image Φ.symm.continuous, fun i f hf ↦ ?_, fun i f hf x hx ↦ ?_⟩
  · have hf' : tsupport (Φ.symm.compRightComplexAlgEquiv f) ⊆ Φ '' K := by
      rw [hsymm, tsupport_comp_eq_preimage]
      exact fun z hz ↦ ⟨Φ.symm z, hf hz, Φ.apply_symm_apply z⟩
    rw [hconj, tsupport_comp_eq_preimage]
    exact fun x hx ↦ ⟨Φ x, hP₁ i _ hf' hx, Φ.symm_apply_apply x⟩
  · have hf' : ∀ᶠ y in 𝓝ˢ K', Φ.symm.compRightComplexAlgEquiv f y = 0 :=
      ((Φ.symm.continuous.tendsto_nhdsSet (mapsTo_image _ _)).eventually hf).mono fun y hy ↦ by
        rwa [Diffeomorph.compRightComplexAlgEquiv_apply]
    rw [hconj, Function.comp_apply, Diffeomorph.coe_toHomeomorph]
    exact hP₂ i _ hf' (Φ x) (mem_image_of_mem Φ hx)

end ProperSupport

variable [T2Space M]

/-! ### Weakly parametric pseudodifferential operators -/

/-- The **weakly parametric pseudodifferential operators of frequency order `m` and anisotropy
`d`** on a manifold `M` modelled on `ℝⁿ`, for an open set `R` of reciprocal spectral parameters: the
families `(P(r))`, `r ∈ R`, of complex-linear operators on the complex-valued smooth functions on
`M` such that

* the family is uniformly properly supported (`TauCeti.IsUniformlyProperlySupported`);
* for every chart `e` of the maximal smooth atlas and all cutoffs `φ`, `ψ` with compact supports in
  the chart target, there is a weakly parameter-dependent symbol `a` of frequency order `m` and
  anisotropy `d` such that for every `r ∈ R` the chart compression
  `u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` agrees on Schwartz functions with the quantization of
  `a(·, ·, r)`. -/
def weakParameterPseudodifferentialOperators (R : Opens ℂ) (d m : ℝ) :
    Submodule ℂ (R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {P | IsUniformlyProperlySupported P ∧
    ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : WeakParameterSymbol n R ℂ ℂ d m,
        ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
            e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x}
  zero_mem' := ⟨isProperlySupported_zero.isUniformlyProperlySupported_const, fun _ _ _ _ ↦
    ⟨0, fun r u x ↦ by simp [Symbol.coefficient_zero]⟩⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    let ⟨b, hb⟩ := hQ.2 e he φ ψ
    ⟨a + b, fun r u x ↦ by
      rw [WeakParameterSymbol.toSymbol_add, Symbol.coefficient_add,
        Symbol.quantizeSchwartzValue_coefficient_add, ha, hb, Pi.add_apply, map_add,
        LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]⟩⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    ⟨c • a, fun r u x ↦ by
      rw [WeakParameterSymbol.toSymbol_smul, Symbol.coefficient_smul,
        quantizeSchwartzValue_smul_left, ha, Pi.smul_apply, map_smul, LinearMap.smul_apply,
        ContMDiffMap.complex_smul_apply, smul_eq_mul]⟩⟩

variable {R : Opens ℂ} {d d' m m' : ℝ}
  {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

theorem mem_weakParameterPseudodifferentialOperators_iff :
    P ∈ weakParameterPseudodifferentialOperators R d m ↔ IsUniformlyProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : WeakParameterSymbol n R ℂ ℂ d m,
          ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
              e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  Iff.rfl

/-- **Inclusion of orders.** A weakly parametric pseudodifferential operator of frequency order `m`
and anisotropy `d` has every frequency order `m' ≥ m` and every anisotropy `d' ≥ d`. -/
theorem weakParameterPseudodifferentialOperators_mono (hd : d ≤ d') (hm : m ≤ m') :
    weakParameterPseudodifferentialOperators (n := n) (M := M) R d m ≤
      weakParameterPseudodifferentialOperators R d' m' :=
  fun _ hP ↦ mem_weakParameterPseudodifferentialOperators_iff.2 ⟨hP.1, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    ⟨WeakParameterSymbol.inclusion hm hd a, fun r u x ↦ by
      rw [WeakParameterSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion, ha]⟩⟩

/-- **Restricting the parameters.** The restriction of a weakly parametric pseudodifferential
operator to a smaller open set of parameters is one, of the same orders. -/
theorem restrict_mem_weakParameterPseudodifferentialOperators {R' : Opens ℂ} (h : R' ≤ R)
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) :
    (fun r : R' ↦ P ⟨r, h r.property⟩) ∈ weakParameterPseudodifferentialOperators R' d m :=
  mem_weakParameterPseudodifferentialOperators_iff.2 ⟨hP.1.comp_index _, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    ⟨a.restrict h, fun r u x ↦ by rw [WeakParameterSymbol.toSymbol_restrict, ← ha]⟩⟩

/-- **Classical operators as constant families.** A classical pseudodifferential operator of order
`m`, viewed as a family that does not depend on the parameter, is a weakly parametric
pseudodifferential operator of frequency order `m`, for every anisotropy. -/
theorem const_mem_weakParameterPseudodifferentialOperators
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ weakParameterPseudodifferentialOperators R d m := by
  rw [mem_classicalPseudodifferentialOperators_iff] at hP
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨hP.1.isUniformlyProperlySupported_const, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 e he φ ψ
  exact ⟨WeakParameterSymbol.ofSymbol a.toSymbol, fun r u x ↦ by
    rw [WeakParameterSymbol.toSymbol_ofSymbol, ha]⟩

/-- **The class is local.** A uniformly properly supported family `P` is a weakly parametric
pseudodifferential operator as soon as for every compact set `K` there is a smooth function `g`
equal to `1` on `K` such that `u ↦ g · P(r) u` is one. -/
theorem mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem
    (hP : IsUniformlyProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧
        (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈ weakParameterPseudodifferentialOperators R d m) :
    P ∈ weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨g, hg1, hgP⟩ := h _ (e.isCompact_symm_image_tsupport φ)
  obtain ⟨a, ha⟩ := (mem_weakParameterPseudodifferentialOperators_iff.1 hgP).2 e he φ ψ
  refine ⟨a, fun r u x ↦ ?_⟩
  rw [ha, OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ tsupport φ
  · rw [hg1 (mem_image_of_mem _ hx), Pi.one_apply, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

/-! ### Invariance under diffeomorphisms -/

section Diffeomorph

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]

/-- **Invariance under diffeomorphisms.** Transporting a weakly parametric pseudodifferential
operator on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` with the pullback, gives one on `N`, of the same orders. -/
theorem conj_mem_weakParameterPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
      weakParameterPseudodifferentialOperators R d m := by
  rw [mem_weakParameterPseudodifferentialOperators_iff] at hP ⊢
  refine ⟨hP.1.conj Φ, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 _ (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he) φ ψ
  exact ⟨a, fun r u x ↦ (ha r u x).trans (DFunLike.congr_fun
    (LinearMap.congr_fun (e.complexChartCompression_conj he Φ φ ψ (P r)) _) x).symm⟩

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, a family `P` of
operators on `M` is a weakly parametric pseudodifferential operator if and only if its transport
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` to `N` is one. -/
theorem conj_mem_weakParameterPseudodifferentialOperators_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
        weakParameterPseudodifferentialOperators R d m ↔
      P ∈ weakParameterPseudodifferentialOperators R d m := by
  refine ⟨fun h ↦ ?_, conj_mem_weakParameterPseudodifferentialOperators Φ⟩
  have h' := conj_mem_weakParameterPseudodifferentialOperators Φ.symm h
  simpa only [← Diffeomorph.compRightComplexAlgEquiv_symm, AlgEquiv.toLinearEquiv_symm,
    LinearEquiv.conj_symm_conj] using h'

end Diffeomorph

/-! ### Multiplication by smooth functions -/

omit [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M] in
/-- The quantization of `a + c b`, for weakly parameter-dependent symbols `a` and `b`. -/
private theorem quantizeSchwartzValue_toSymbol_add_smul (a b : WeakParameterSymbol n R ℂ ℂ d m)
    (c : ℂ) (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((a + c • b).toSymbol r.property).coefficient u x =
      quantizeSchwartzValue (a.toSymbol r.property).coefficient u x +
        c * quantizeSchwartzValue (b.toSymbol r.property).coefficient u x := by
  rw [WeakParameterSymbol.toSymbol_add, WeakParameterSymbol.toSymbol_smul, Symbol.coefficient_add,
    Symbol.quantizeSchwartzValue_coefficient_add, Symbol.coefficient_smul,
    quantizeSchwartzValue_smul_left, smul_eq_mul]

/-- **Multiplication on the left.** If `P` is a weakly parametric pseudodifferential operator, then
so is `u ↦ g · P(r) u` for every complex-valued smooth function `g`, with the same orders. -/
theorem mulLeft_comp_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈ weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨hP.1.mulLeft_comp g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := hP.2 e he (chartPartCutoff he g Complex.reCLM φ) ψ
  obtain ⟨a₂, ha₂⟩ := hP.2 e he (chartPartCutoff he g Complex.imCLM φ) ψ
  refine ⟨a₁ + Complex.I • a₂, fun r u x ↦ ?_⟩
  rw [quantizeSchwartzValue_toSymbol_add_smul, ha₁, ha₂, complexChartCompression_mulLeft_comp]

/-- **Multiplication on the right.** If `P` is a weakly parametric pseudodifferential operator, then
so is `u ↦ P(r) (g u)` for every complex-valued smooth function `g`, with the same orders. -/
theorem comp_mulLeft_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈ weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨hP.1.comp_mulLeft g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := hP.2 e he φ (chartPartCutoff he g Complex.reCLM ψ)
  obtain ⟨a₂, ha₂⟩ := hP.2 e he φ (chartPartCutoff he g Complex.imCLM ψ)
  refine ⟨a₁ + Complex.I • a₂, fun r u x ↦ ?_⟩
  rw [quantizeSchwartzValue_toSymbol_add_smul, ha₁, ha₂, complexChartCompression_comp_mulLeft]

/-! ### Uniform pseudolocality -/

omit [T2Space M] in
/-- The cutoff `φ · L (g ∘ e⁻¹)` is supported in the support of `φ`, over the support of `g`. -/
private theorem tsupport_chartPartCutoff_subset {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    tsupport (chartPartCutoff he g L φ) ⊆ tsupport φ ∩ e.symm ⁻¹' tsupport g := by
  refine closure_minimal (fun y hy ↦ ?_) ((e.continuousOn_symm.mono
    φ.tsupport_subset).preimage_isClosed_of_isClosed (isClosed_tsupport _) (isClosed_tsupport g))
  rw [Function.mem_support, chartPartCutoff_apply] at hy
  refine ⟨subset_tsupport _ (right_ne_zero_of_mul hy), subset_tsupport _ fun h ↦ hy ?_⟩
  rw [h, map_zero, zero_mul]

/-- In a chart, the compression of a weakly parametric pseudodifferential operator by two cutoffs
with disjoint supports is the quantization of weakly parameter-dependent symbols of every frequency
order: it is `φ Op(a(r)) ψ` for the symbol `a` of the compression by larger cutoffs. -/
private theorem exists_quantizeSchwartzValue_eq_complexChartCompression_of_disjoint
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : Disjoint (tsupport φ) (tsupport ψ)) (m' : ℝ) :
    ∃ b : WeakParameterSymbol n R ℂ ℂ d m',
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient u x =
          e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨χ, hχ⟩ := TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) φ ψ
  have hχ1 (y : CoordinateSpace n) (hy : y ∈ tsupport φ ∪ tsupport ψ) : χ y = 1 :=
    hχ.self_of_nhdsSet y hy
  obtain ⟨a, ha⟩ := hP.2 e he χ χ
  -- The change of coordinates by the identity of the chart target is `φ Op(a(r)) ψ`.
  set κ := OpenPartialHomeomorph.ofSet e.target e.open_target
  have hκ : ContDiffOn ℝ ∞ κ κ.source := contDiffOn_id
  have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := contDiffOn_id
  obtain ⟨b, hb⟩ := WeakParameterSymbol.exists_coefficient_eq_coordinateChange_of_disjoint hκ hκ'
    φ ψ hφψ a m'
  refine ⟨b, fun r u x ↦ ?_⟩
  obtain ⟨v, hv, hv0⟩ := exists_schwartzMap_apply_eq_smul hκ' ψ.contDiff ψ.hasCompactSupport
    ψ.tsupport_subset u
  have hvu (y : CoordinateSpace n) (hy : y ∈ e.target) : v y = ψ y • u y := hv y hy
  have hbr : (b.toSymbol r.property).coefficient =
      ((WeakParameterSymbol.coordinateChange hκ hκ' φ ψ a).eval r).coefficient :=
    funext fun p ↦ by
      rw [WeakParameterSymbol.coefficient_toSymbol, WeakParameterSymbol.coefficient_eval, hb]
  rw [hbr, WeakParameterSymbol.quantizeSchwartzValue_coordinateChange hκ hκ' φ ψ a r hv hv0,
    WeakParameterSymbol.eval_eq_toSymbol a r.property]
  have hpull : e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff v (v.smooth ⊤)) =
      e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) := by
    ext p
    by_cases hp : p ∈ e.source
    · rw [e.complexCutoffPullback_apply_of_mem he _ _ hp,
        e.complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff,
        ContMDiffMap.coe_ofContDiff, hvu _ (e.map_source hp)]
      by_cases hψ : ψ (e p) = 0
      · simp [hψ]
      · rw [hχ1 _ (Or.inr (subset_tsupport _ hψ)), one_smul]
    · rw [e.complexCutoffPullback_apply_of_notMem he _ _ hp,
        e.complexCutoffPullback_apply_of_notMem he _ _ hp]
  rw [OpenPartialHomeomorph.ofSet_apply, id, ha, e.complexChartCompression_apply,
    e.complexChartCompression_apply, hpull]
  -- `φ χ = φ`. The cutoff `φ` lives on `κ.source`, which is `e.target` only up to unfolding, so
  -- the identity is given as a term.
  have hφχ (z : ℂ) : φ x • χ x • z = φ x • z := by
    rw [smul_smul, mul_comm, mul_eq_right_of_ne_zero_imp_eq_one fun hφ ↦
      hχ1 x (Or.inl (subset_tsupport _ hφ))]
  exact hφχ _

/-- **Uniform pseudolocality.** If `P` is a weakly parametric pseudodifferential operator and `f`,
`g` are smooth functions with disjoint supports, then the family `u ↦ f · P(r) (g u)` is a weakly
parametric pseudodifferential operator of every frequency order `m'`, with the same anisotropy. -/
theorem mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) (m' : ℝ) :
    (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weakParameterPseudodifferentialOperators R d m' := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨(hP.1.comp_mulLeft g).mulLeft_comp f, fun e he φ ψ ↦ ?_⟩
  have hdisj (L L' : ℂ →L[ℝ] ℝ) : Disjoint (tsupport (chartPartCutoff he f L φ))
      (tsupport (chartPartCutoff he g L' ψ)) :=
    disjoint_left.2 fun y hy hy' ↦ disjoint_left.1 hfg
      (tsupport_chartPartCutoff_subset he f L φ hy).2
      (tsupport_chartPartCutoff_subset he g L' ψ hy').2
  choose b hb using fun L L' ↦
    exists_quantizeSchwartzValue_eq_complexChartCompression_of_disjoint hP he (hdisj L L') m'
  refine ⟨(b Complex.reCLM Complex.reCLM + Complex.I • b Complex.reCLM Complex.imCLM) +
    Complex.I • (b Complex.imCLM Complex.reCLM + Complex.I • b Complex.imCLM Complex.imCLM),
    fun r u x ↦ ?_⟩
  simp only [quantizeSchwartzValue_toSymbol_add_smul, hb, complexChartCompression_mulLeft_comp,
    complexChartCompression_comp_mulLeft]

end TauCeti
