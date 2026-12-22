/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Compatibility
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The `L²`-orthogonal complement of a finite-dimensional space of sections in `W^{k,p}(V)`

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, `V → M` a real vector bundle with finite-dimensional model fibre and a continuous fibre metric,
`A` a finite bundle atlas of `V` (so `M` is compact), and `ν` a positive continuous density measure
on `M` (`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume. Every element `w` of the
Sobolev space `W^{k,p}(V)` (`TauCeti.SobolevSection A μ p k`), for `1 ≤ p ≤ ∞`, is represented by a
section `s` of `V`, and pairs with every continuous section `σ` through the `L²` pairing

`⟨σ, w⟩ = ∫ ⟪σ x, s x⟫ dν`,

a continuous linear functional of `w` (`TauCeti.SobolevSection.integralInnerL`, the functional
`TauCeti.SobolevSection.integralL` of the covector field `⟪σ, ·⟫`), linear in `σ`.

Let `K` be a finite-dimensional space of `Cⁿ` sections of `V`, with `k ≤ n`, for instance the
smooth kernel of an elliptic operator. This file shows that its image in `W^{k,p}(V)` and the
elements of `W^{k,p}(V)` that are `L²`-orthogonal to it,

`K^⊥ = {w ∈ W^{k,p}(V) | ⟨σ, w⟩ = 0 for every σ ∈ K}`,

are **topological complements**
(`TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`). Indeed
`⟨σ, σ⟩ = ∫ ‖σ x‖² dν` vanishes only for `σ = 0`, since `ν` charges every nonempty open set
(`TauCeti.SobolevSection.integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff`), so for a basis
`σⱼ` of `K` the functionals `⟨σⱼ, ·⟩` restrict to an isomorphism from the image of `K` onto `ℝᵈ`
(`TauCeti.isTopCompl_map_iInf_ker`).

So the `L²`-orthogonal projection onto `K`, defined on the `Cⁿ` sections, extends to a continuous
projection of `W^{k,p}(V)` onto the image of `K` along `K^⊥` (`Submodule.projectionL` of this
complement), for every exponent `1 ≤ p ≤ ∞` and every order `k ≤ n`. On a `Cⁿ` section `u` it is
the `L²`-orthogonal projection: it sends `u` to the `w ∈ K` with `∫ ⟪σ x, u x - w x⟫ dν = 0` for
every `σ ∈ K` (`TauCeti.SobolevSection.projectionL_ofContMDiffSection_ofLE_eq_iff`), and such a `w`
exists (`TauCeti.SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq`).

## Main definitions

* `TauCeti.SobolevSection.integralInnerL`: the `L²` pairing `w ↦ ∫ ⟪σ x, s x⟫ dν` of `W^{k,p}(V)`
  with a `Cⁿ` section `σ`, linear in `σ`.

## Main results

* `TauCeti.SobolevSection.integralInnerL_apply`: the pairing read on any representative of `w`.
* `TauCeti.SobolevSection.integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff`: the pairing of
  a `Cⁿ` section with itself vanishes only at `0`.
* `TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`: a finite-dimensional space
  of `Cⁿ` sections and its `L²`-orthogonal complement are topological complements in `W^{k,p}(V)`.
* `TauCeti.SobolevSection.projectionL_ofContMDiffSection_ofLE_eq_iff`,
  `TauCeti.SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq`: on `Cⁿ` sections the
  projection onto `K` along `K^⊥` is the `L²`-orthogonal projection onto `K`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of a finite-dimensional space of smooth sections on a compact
  manifold).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (the `L²` pairing of Sobolev sections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {ν : Measure M} {n : ℕ∞ω}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)

/-! ### The `L²` pairing with a continuous section -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The covector field `⟪σ, ·⟫` of a `Cⁿ` section `σ` is continuous in the preferred
trivializations, so it can be integrated against Sobolev sections. -/
private theorem continuousOn_innerSL_comp_symmL (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) (x₀ : M) :
    ContinuousOn (fun x ↦ innerSL ℝ (σ x) ∘L (trivializationAt F V x₀).symmL ℝ x)
      (trivializationAt F V x₀).baseSet :=
  (trivializationAt F V x₀).continuousOn_innerSL_comp_symmL subset_rfl
    σ.contMDiff.continuous.continuousOn

/-- The functional `TauCeti.SobolevSection.integralL` of the covector field `⟪σ, ·⟫`, read on a
section `s` representing `w`, is `∫ ⟪σ x, s x⟫ dν`. -/
private theorem integralL_innerSL_apply (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) {w : SobolevSection A μ p k}
    {s : ∀ x, V x} (hs : w.Represents s) :
    integralL A μ p k hν (continuousOn_innerSL_comp_symmL σ) w = ∫ x, ⟪σ x, s x⟫ ∂ν :=
  integralL_apply hν _ hs

variable (A μ p k) in
/-- **The `L²` pairing of Sobolev sections with a `Cⁿ` section.** For a `Cⁿ` section `σ`, the
continuous linear functional `w ↦ ∫ ⟪σ x, s x⟫ dν` on `W^{k,p}(V)`, where `s` is any section
representing `w` (`TauCeti.SobolevSection.integralInnerL_apply`). It is the functional
`TauCeti.SobolevSection.integralL` of the covector field `⟪σ, ·⟫`, and it is linear in `σ`. -/
def integralInnerL : Cₛ^n⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] SobolevSection A μ p k →L[ℝ] ℝ where
  toFun σ := integralL A μ p k hν (continuousOn_innerSL_comp_symmL σ)
  map_add' σ τ := by
    ext w
    have hw := w.represents_representative
    rw [add_apply, integralL_innerSL_apply hν _ hw, integralL_innerSL_apply hν _ hw,
      integralL_innerSL_apply hν _ hw]
    simpa [inner_add_left] using
      integral_add (integrable_apply hν (continuousOn_innerSL_comp_symmL σ) hw)
        (integrable_apply hν (continuousOn_innerSL_comp_symmL τ) hw)
  map_smul' c σ := by
    ext w
    have hw := w.represents_representative
    rw [smul_apply, integralL_innerSL_apply hν _ hw, integralL_innerSL_apply hν _ hw]
    simp [real_inner_smul_left, integral_const_mul]

/-- **The value of the `L²` pairing.** For every section `s` representing `w ∈ W^{k,p}(V)`, the
pairing of `w` with `σ` is `∫ ⟪σ x, s x⟫ dν`. -/
theorem integralInnerL_apply (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) {w : SobolevSection A μ p k}
    {s : ∀ x, V x} (hs : w.Represents s) :
    integralInnerL A μ p k hν σ w = ∫ x, ⟪σ x, s x⟫ ∂ν :=
  integralL_innerSL_apply hν σ hs

/-- On `Cᵏ` sections `τ`, the `L²` pairing with `σ` is `∫ ⟪σ x, τ x⟫ dν`. -/
@[simp]
theorem integralInnerL_ofContMDiffSection [IsManifold 𝓘(ℝ, E) k M]
    [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) (τ : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    integralInnerL A μ p k hν σ (ofContMDiffSection A μ p k τ) = ∫ x, ⟪σ x, τ x⟫ ∂ν :=
  integralInnerL_apply hν σ (chartValueL_ofContMDiffSection_ae A μ p k τ)

/-- **Definiteness of the `L²` pairing.** For `k ≤ n`, the pairing of a `Cⁿ` section `σ`, as an
element of `W^{k,p}(V)`, with itself is `∫ ‖σ x‖² dν`, which vanishes only for `σ = 0`. -/
theorem integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff [IsManifold 𝓘(ℝ, E) k M]
    [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (hkn : (k : ℕ∞ω) ≤ n) {σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯} :
    integralInnerL A μ p k hν σ (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn σ)) = 0 ↔
      σ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := A.compactSpace
  have := hν.isOpenPosMeasure
  have := hν.isLocallyFiniteMeasure
  rw [integralInnerL_ofContMDiffSection, ContMDiffSection.coe_ofLE] at h
  exact ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero σ.isClosed_tsupport.isCompact h

/-! ### The orthogonal complement of a finite-dimensional space of sections -/

variable [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] (hkn : (k : ℕ∞ω) ≤ n)

/-- **A finite-dimensional space of sections and its `L²`-orthogonal complement.** Let `K` be a
finite-dimensional space of `Cⁿ` sections of `V`, with `k ≤ n`. In `W^{k,p}(V)`, `1 ≤ p ≤ ∞`, the
image of `K` and the elements `w` with `∫ ⟪σ x, s x⟫ dν = 0` for every `σ ∈ K`, where `s` represents
`w`, are topological complements. -/
theorem isTopCompl_map_ofContMDiffSection_comp_ofLE (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] :
    (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).IsTopCompl
      (⨅ σ : K, (integralInnerL A μ p k hν (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)).ker) :=
  isTopCompl_map_iInf_ker (B := integralInnerL A μ p k hν) fun _ _ h ↦
    (integralInnerL_ofContMDiffSection_ofLE_self_eq_zero_iff hν hkn).1 h

/-- **The projection onto a finite-dimensional space of sections is the `L²`-orthogonal
projection.** Let `K` be a finite-dimensional space of `Cⁿ` sections of `V`, with `k ≤ n`. For
`Cⁿ` sections `u` and `w` with `w ∈ K`, the projection of `u ∈ W^{k,p}(V)` onto `K` along its
`L²`-orthogonal complement is `w` exactly when `∫ ⟪σ x, u x - w x⟫ dν = 0` for every `σ ∈ K`. -/
theorem projectionL_ofContMDiffSection_ofLE_eq_iff (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] {u w : Cₛ^n⟮𝓘(ℝ, E); F, V⟯} (hw : w ∈ K) :
    (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).projectionL _
        (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K)
        (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u)) =
        ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn w) ↔
      ∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0 := by
  set h := isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K (A := A) (μ := μ) (p := p)
  set D := (ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn)
  have hD (v : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
      ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn v) = D v :=
    (LinearMap.comp_apply _ _ v).symm
  rw [hD, hD]
  have hDw : D w ∈ K.map D := Submodule.mem_map_of_mem hw
  -- The orthogonality of `u - w` to `K` is membership of `D u - D w` in the complement.
  have horth : D u - D w ∈ ⨅ σ : K, (integralInnerL A μ p k hν (σ : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)).ker ↔
      ∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← map_sub, D,
      LinearMap.comp_apply, integralInnerL_ofContMDiffSection, ContMDiffSection.coe_ofLE,
      ContMDiffSection.coe_sub, Pi.sub_apply, Subtype.forall]
  rw [← horth]
  constructor
  · intro hu
    rw [← hu]
    exact Submodule.sub_projection_mem h.isCompl _
  · intro hu
    -- `D u = D w + (D u - D w)` with `D w ∈ D K` and `D u - D w` in the complement.
    rw [← sub_add_cancel (D u) (D w), map_add, Submodule.projectionL_apply_eq_zero_iff h |>.2 hu,
      Submodule.projectionL_apply_left h ⟨D w, hDw⟩, zero_add]

/-- **Existence of the `L²`-orthogonal projection.** Let `K` be a finite-dimensional space of `Cⁿ`
sections of `V`, with `k ≤ n`. For every `Cⁿ` section `u`, the projection of `u ∈ W^{k,p}(V)` onto
`K` along its `L²`-orthogonal complement is a `w ∈ K` with `∫ ⟪σ x, u x - w x⟫ dν = 0` for every
`σ ∈ K`. -/
theorem exists_projectionL_ofContMDiffSection_ofLE_eq (K : Submodule ℝ Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    [FiniteDimensional ℝ K] (u : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
    ∃ w ∈ K, (∀ σ ∈ K, ∫ x, ⟪σ x, u x - w x⟫ ∂ν = 0) ∧
      (K.map ((ofContMDiffSection A μ p k).comp (ContMDiffSection.ofLE hkn))).projectionL _
        (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K)
        (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u)) =
        ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn w) := by
  obtain ⟨w, hw, hwu⟩ := Submodule.projectionL_apply_mem
    (isTopCompl_map_ofContMDiffSection_comp_ofLE hν hkn K (A := A) (μ := μ) (p := p))
    (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hkn u))
  exact ⟨w, hw, (projectionL_ofContMDiffSection_ofLE_eq_iff hν hkn K hw).1 hwu.symm, hwu.symm⟩

end TauCeti.SobolevSection
