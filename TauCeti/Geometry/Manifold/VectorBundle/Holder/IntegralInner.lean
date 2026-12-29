/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Complement

/-!
# The `L²` pairing on the Hölder spaces of sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, `V → M` a real vector bundle with finite-dimensional model fibre and a continuous fibre metric,
`A` a finite bundle atlas of `V` (so `M` is compact), and `ν` a positive continuous density measure
on `M` (`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume. An element `w` of the
Hölder space `C^{k,α}(V)` (`TauCeti.HolderSection A k α`) is a section of `V`, and pairs with every
continuous section `σ` through

`⟨σ, w⟩ = ∫ ⟪σ x, w x⟫ dν`,

a continuous linear functional of `w` (`TauCeti.HolderSection.integralInnerL`), linear in `σ`. It
is the pairing of `W^{k,∞}(V)` (`TauCeti.SobolevSection.integralInnerL`) read on Hölder sections.

Let `K` be a finite-dimensional space of `Cⁿ` sections of `V`, with `k + 1 ≤ n`, for instance the
smooth kernel of an elliptic operator. Its image in `C^{k,α}(V)` and the elements of `C^{k,α}(V)`
that are `L²`-orthogonal to it are **topological complements**
(`TauCeti.HolderSection.isTopCompl_map_ofContMDiffSection`), so the `L²`-orthogonal projection onto
`K` extends to a continuous projection of `C^{k,α}(V)` (`Submodule.projectionL` of this complement).

## Main definitions

* `TauCeti.HolderSection.integralInnerL`: the `L²` pairing `w ↦ ∫ ⟪σ x, w x⟫ dν` of `C^{k,α}(V)`
  with a `Cⁿ` section `σ`, linear in `σ`.

## Main results

* `TauCeti.HolderSection.integralInnerL_apply`: the value of the pairing.
* `TauCeti.HolderSection.integralInnerL_ofContMDiffSection_self_eq_zero_iff`: the pairing of a `Cⁿ`
  section with itself vanishes only at `0`.
* `TauCeti.HolderSection.isTopCompl_map_ofContMDiffSection`: a finite-dimensional space of `Cⁿ`
  sections and its `L²`-orthogonal complement are topological complements in `C^{k,α}(V)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of a finite-dimensional space of smooth sections on a compact
  manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

universe u

namespace TauCeti.HolderSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0} {ν : Measure M} {n : ℕ∞ω}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)

variable (A k α) in
/-- **The `L²` pairing of Hölder sections with a `Cⁿ` section.** For a `Cⁿ` section `σ`, the
continuous linear functional `w ↦ ∫ ⟪σ x, w x⟫ dν` on `C^{k,α}(V)`
(`TauCeti.HolderSection.integralInnerL_apply`), linear in `σ`. -/
def integralInnerL : Cₛ^n⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] HolderSection A k α →L[ℝ] ℝ :=
  ((toSobolevSectionL volume).precomp ℝ).toLinearMap ∘ₗ
    SobolevSection.integralInnerL A volume ∞ k hν

/-- **The value of the `L²` pairing** of `w ∈ C^{k,α}(V)` with `σ` is `∫ ⟪σ x, w x⟫ dν`. -/
@[simp]
theorem integralInnerL_apply (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) (w : HolderSection A k α) :
    integralInnerL A k α hν σ w = ∫ x, ⟪σ x, toSection w x⟫ ∂ν :=
  SobolevSection.integralInnerL_apply hν σ (chartValueL_toSobolevSectionL_ae volume w)

variable [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]

/-- **Definiteness of the `L²` pairing.** The pairing of a `Cⁿ` section `σ`, as an element of
`C^{k,α}(V)`, with itself is `∫ ‖σ x‖² dν`, which vanishes only for `σ = 0`. -/
theorem integralInnerL_ofContMDiffSection_self_eq_zero_iff (hkn : k + 1 ≤ n) (hα : α ≤ 1)
    {σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯} :
    integralInnerL A k α hν σ (ofContMDiffSection A hkn hα σ) = 0 ↔ σ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := A.compactSpace
  have := hν.isOpenPosMeasure
  have := hν.isLocallyFiniteMeasure
  rw [integralInnerL_apply, toSection_ofContMDiffSection] at h
  exact ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero σ.isClosed_tsupport.isCompact h

/-- **A finite-dimensional space of sections and its `L²`-orthogonal complement.** Let `K` be a
finite-dimensional space of `Cⁿ` sections of `V`, with `k + 1 ≤ n` and `α ≤ 1`. In `C^{k,α}(V)`, the
image of `K` and the elements `w` with `∫ ⟪σ x, w x⟫ dν = 0` for every `σ ∈ K` are topological
complements. -/
theorem isTopCompl_map_ofContMDiffSection (hkn : k + 1 ≤ n) (hα : α ≤ 1)
    (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯) [FiniteDimensional ℝ K] :
    (K.map (ofContMDiffSection A hkn hα)).IsTopCompl
      (⨅ σ : K, (integralInnerL A k α hν (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)).ker) :=
  isTopCompl_map_iInf_ker (B := integralInnerL A k α hν) fun _ _ h ↦
    (integralInnerL_ofContMDiffSection_self_eq_zero_iff hν hkn hα).1 h

end TauCeti.HolderSection
