/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Sobolev.Completion

/-!
# Diffeomorphisms acting on the Sobolev spaces of a compact manifold

Let `Φ : M → N` be a smooth diffeomorphism of manifolds modelled on `ℝⁿ`, and fix chart
partitions on `M` and on `N`: finitely many cutoffs `ψᵢ` in charts `eᵢ` of `M`, and `φⱼ` in charts
`fⱼ` of `N`, whose readings on the manifolds add up to `1`. They define the Sobolev spaces
`H^s(M)` and `H^s(N)` (`TauCeti.chartSobolevSpace`), the closures of the chart readings of smooth
functions. This file shows that precomposition `u ↦ u ∘ Φ` extends to an isomorphism

`Φ^* : H^s(N) ≃L H^s(M)`

for every real `s` (`Diffeomorph.chartSobolevCompEquiv`), and that the extensions of operators to
the Sobolev spaces are transported by these isomorphisms.

The chart `Φ ≫ fⱼ` of `M` has the same target as `fⱼ`, and the reading of `u ∘ Φ` in it through
`φⱼ` is the reading `φⱼ · (u ∘ fⱼ⁻¹)` of `u` in `fⱼ`
(`Diffeomorph.cutoffPushforwardSchwartz_transOpenPartialHomeomorph`). So the chart readings of
`u ∘ Φ` in the charts `Φ ≫ fⱼ` are those of `u` in the charts `fⱼ`
(`Diffeomorph.chartReading_compRightComplexAlgEquiv`), and the readings of the cutoffs `φⱼ` on `M`
through the charts `Φ ≫ fⱼ` again add up to `1`. Chart readings in any family of charts are
bounded by those in a chart partition (`TauCeti.exists_norm_chartReading_le`), so

`‖u ∘ Φ‖_{H^s(M)} ≤ C ‖u‖_{H^s(N)}`

for smooth `u` (`Diffeomorph.exists_norm_chartReading_compRightComplexAlgEquiv_le`), and likewise
for `Φ⁻¹`. Precomposition with `Φ` therefore extends by continuity to `H^s(N) → H^s(M)`, with
inverse the extension of precomposition with `Φ⁻¹`. These isomorphisms are functorial
(`Diffeomorph.chartSobolevCompEquiv_refl`, `Diffeomorph.chartSobolevCompEquiv_trans`) and commute
with the inclusions `H^s ⊆ H^r` (`Diffeomorph.chartSobolevInclusion_comp_chartSobolevCompEquiv`).

An operator `P` on the smooth functions on `M` is carried to `N` by the pushforward
`Φ_* P : u ↦ P (u ∘ Φ) ∘ Φ⁻¹` (`Diffeomorph.pushforwardOperator`). When `P` extends to
`H^s(M) → H^t(M)`, so does `Φ_* P` to `H^s(N) → H^t(N)`, and its extension is the conjugate

`Φ_* P = (Φ^*)⁻¹ ∘ P ∘ Φ^*` on `H^s(N)`

(`Diffeomorph.chartSobolevExtension_pushforwardOperator`). In particular, when a diffeomorphism
`Φ` of `M` leaves `P` invariant, `Φ_* P = P`, the extension of `P` commutes with the action of `Φ`
on the Sobolev spaces (`Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`). This is how
an operator invariant under a group of diffeomorphisms, such as a Haar average, becomes an
equivariant operator between Sobolev spaces.

## Main definitions

* `Diffeomorph.chartSobolevCompEquiv`: the isomorphism `H^s(N) ≃L H^s(M)` extending precomposition
  with a diffeomorphism `Φ : M → N`.

## Main results

* `Diffeomorph.chartSobolevCompEquiv_toChartSobolevSpace`: on smooth functions it is `u ↦ u ∘ Φ`.
* `Diffeomorph.chartSobolevCompEquiv_symm`, `Diffeomorph.chartSobolevCompEquiv_refl`,
  `Diffeomorph.chartSobolevCompEquiv_trans`: functoriality.
* `Diffeomorph.chartSobolevInclusion_comp_chartSobolevCompEquiv`: compatibility with the inclusions
  between the Sobolev spaces.
* `Diffeomorph.chartSobolevExtension_pushforwardOperator`: the extension of the pushforward of an
  operator is the conjugate of its extension.
* `Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`: the extension of an invariant
  operator commutes with the action on the Sobolev spaces.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and their invariance under diffeomorphisms).
-/

public section

noncomputable section

open Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace Diffeomorph

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N)

/-! ### Chart readings of `u ∘ Φ` -/

/-- **Chart readings along a diffeomorphism.** For a chart `f` of `N` and a cutoff `φ` in its
target, the reading of `u ∘ Φ` through `φ` in the chart `Φ ≫ f` of `M`, which has the same target,
is the reading `φ · (u ∘ f⁻¹)` of `u` in `f`. -/
@[simp]
theorem cutoffPushforwardSchwartz_transOpenPartialHomeomorph
    {f : OpenPartialHomeomorph N (CoordinateSpace n)}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
    (φ : 𝓓(⟨f.target, f.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    (Φ.toHomeomorph.transOpenPartialHomeomorph f).cutoffPushforwardSchwartz
        (Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hf) φ
        (Φ.compRightComplexAlgEquiv u) =
      f.cutoffPushforwardSchwartz hf φ u := by
  ext y
  refine (cutoffPushforwardSchwartz_apply _ _ _ y).trans
    (Eq.trans ?_ (cutoffPushforwardSchwartz_apply hf φ u y).symm)
  rw [compRightComplexAlgEquiv_apply, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    Function.comp_apply, coe_toHomeomorph_symm, apply_symm_apply]
  -- The two cutoffs are `φ`, read in the target of `f` or in that of `Φ ≫ f`, which is the
  -- target of `f` by definition.
  rfl

/-- The reading on `M` of a cutoff `φ` through the chart `Φ ≫ f` is the reading on `N` of `φ`
through the chart `f`, composed with `Φ`. -/
@[simp]
theorem cutoffPullback_transOpenPartialHomeomorph [T2Space M] [T2Space N]
    {f : OpenPartialHomeomorph N (CoordinateSpace n)}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
    (φ : 𝓓(⟨f.target, f.open_target⟩, ℝ)) (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (x : M) :
    (Φ.toHomeomorph.transOpenPartialHomeomorph f).cutoffPullback
        (Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hf) φ g x =
      f.cutoffPullback hf φ g (Φ x) := by
  by_cases hx : Φ x ∈ f.source
  · rw [cutoffPullback_apply_of_mem hf _ _ hx]
    exact cutoffPullback_apply_of_mem _ _ _ (by simpa using hx)
  · rw [cutoffPullback_apply_of_notMem hf _ _ hx]
    exact cutoffPullback_apply_of_notMem _ _ _ (by simpa using hx)

variable {κ : Type*} {f : κ → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)}

/-- **The chart readings of `u ∘ Φ`** in the charts `Φ ≫ fⱼ`, through the cutoffs `φⱼ`, are the
chart readings of `u` in the charts `fⱼ`. -/
@[simp]
theorem chartReading_compRightComplexAlgEquiv (s : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartReading (fun j ↦ Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (hf j)) φ s
        (Φ.compRightComplexAlgEquiv u) =
      chartReading hf φ s u := by
  ext1 j
  exact (chartReading_apply _ _ s _ j).trans ((congrArg _
    (cutoffPushforwardSchwartz_transOpenPartialHomeomorph Φ (hf j) (φ j) u)).trans
      (chartReading_apply hf φ s u j).symm)

variable [T2Space M] [T2Space N] [Fintype κ] {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **Precomposition with a diffeomorphism is bounded in the Sobolev norms.** If the readings of the
cutoffs `φⱼ` on `N` through the charts `fⱼ` add up to `1`, then for every family of cutoffs `ψᵢ` in
charts `eᵢ` of `M` there is a constant `C` such that every smooth `u` on `N` satisfies

`‖(ψᵢ · ((u ∘ Φ) ∘ eᵢ⁻¹))ᵢ‖_{⨁ H^s} ≤ C ‖(φⱼ · (u ∘ fⱼ⁻¹))ⱼ‖_{⨁ H^s}`. -/
theorem exists_norm_chartReading_compRightComplexAlgEquiv_le
    (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1) (s : ℝ) :
    ∃ C, ∀ u, ‖chartReading he ψ s (Φ.compRightComplexAlgEquiv u)‖ ≤
      C * ‖chartReading hf φ s u‖ := by
  -- The cutoffs `φⱼ` in the charts `Φ ≫ fⱼ` form a chart partition of `M`.
  obtain ⟨C, hC⟩ := exists_norm_chartReading_le
    (fun j ↦ Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (hf j)) φ he ψ
    (fun x ↦ (Finset.sum_congr rfl fun j _ ↦
      cutoffPullback_transOpenPartialHomeomorph Φ (hf j) (φ j) 1 x).trans (hφ (Φ x))) s
  exact ⟨C, fun u ↦ (hC _).trans_eq (by rw [chartReading_compRightComplexAlgEquiv])⟩

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)

/-! ### The action on the Sobolev spaces -/

/-- **A diffeomorphism acts on the Sobolev spaces.** For a diffeomorphism `Φ : M → N` and chart
partitions of `M` and `N`, precomposition `u ↦ u ∘ Φ` of smooth functions extends by continuity to
an isomorphism `H^s(N) ≃L H^s(M)` of the Sobolev spaces, for every real order `s`. Its inverse is
the extension of precomposition with `Φ⁻¹` (`Diffeomorph.chartSobolevCompEquiv_symm`). -/
def chartSobolevCompEquiv (s : ℝ) : chartSobolevSpace hf φ s ≃L[ℂ] chartSobolevSpace he ψ s :=
  (Φ.compRightComplexAlgEquiv.toLinearEquiv).extend (toChartSobolevSpace hf φ s)
    (toChartSobolevSpace he ψ s) (chartReading hf φ s).denseRange_toRangeClosure
    (by
      simpa using Φ.exists_norm_chartReading_compRightComplexAlgEquiv_le (he := he) (ψ := ψ) hφ s)
    (chartReading he ψ s).denseRange_toRangeClosure
    (by
      simpa using Φ.symm.exists_norm_chartReading_compRightComplexAlgEquiv_le (he := hf)
        (ψ := φ) hψ s)

/-- On smooth functions the action of `Φ` on the Sobolev spaces is precomposition with `Φ`. -/
@[simp]
theorem chartSobolevCompEquiv_toChartSobolevSpace {s : ℝ}
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    Φ.chartSobolevCompEquiv hψ hφ s (toChartSobolevSpace hf φ s u) =
      toChartSobolevSpace he ψ s (Φ.compRightComplexAlgEquiv u) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ u

/-- The inverse of the action of `Φ` on the Sobolev spaces is the action of `Φ⁻¹`. -/
@[simp]
theorem chartSobolevCompEquiv_symm {s : ℝ} :
    (Φ.chartSobolevCompEquiv hψ hφ s).symm = Φ.symm.chartSobolevCompEquiv hφ hψ s := by
  refine ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    chartSobolevCompEquiv_toChartSobolevSpace, ContinuousLinearEquiv.symm_apply_eq,
    chartSobolevCompEquiv_toChartSobolevSpace]
  congr 1
  ext x
  simp

/-- The identity of `M` acts between the Sobolev spaces of two chart partitions of `M` as the
isomorphism `TauCeti.chartSobolevSpaceCongr` between them, and so as the identity when the two
partitions agree. -/
@[simp]
theorem chartSobolevCompEquiv_refl {ι₂ : Type*} [Fintype ι₂]
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1) {s : ℝ} :
    (Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞).chartSobolevCompEquiv hψ hψ₂ s =
      chartSobolevSpaceCongr he₂ ψ₂ he ψ hψ₂ hψ s :=
  ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ by simp)

/-- **The action on the Sobolev spaces is functorial.** For diffeomorphisms `Φ : M → N` and
`Ψ : N → P`, acting by `Ψ` and then by `Φ` is acting by `Ψ ∘ Φ`. -/
theorem chartSobolevCompEquiv_trans {P : Type*} [TopologicalSpace P]
    [ChartedSpace (CoordinateSpace n) P] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ P] [T2Space P]
    (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ P) {ν : Type*} [Fintype ν]
    {c : ν → OpenPartialHomeomorph P (CoordinateSpace n)}
    {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ P}
    {χ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
    (hχ : ∀ z, ∑ k, (c k).cutoffPullback (hc k) (χ k) 1 z = 1) {s : ℝ} :
    (Ψ.chartSobolevCompEquiv hφ hχ s).trans (Φ.chartSobolevCompEquiv hψ hφ s) =
      (Φ.trans Ψ).chartSobolevCompEquiv hψ hχ s :=
  ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ by simp [compRightComplexAlgEquiv_trans])

/-- **The action commutes with the inclusions** `H^s ⊆ H^r` for `r ≤ s`. -/
theorem chartSobolevInclusion_comp_chartSobolevCompEquiv {r s : ℝ} (h : r ≤ s) :
    chartSobolevInclusion he ψ h ∘L (Φ.chartSobolevCompEquiv hψ hφ s : _ →L[ℂ] _) =
      (Φ.chartSobolevCompEquiv hψ hφ r : _ →L[ℂ] _) ∘L chartSobolevInclusion hf φ h :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-! ### Transporting operators -/

variable {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ' : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  (hψ' : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ' i) 1 x = 1)
  {f' : κ' → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf' : ∀ j, f' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ' : ∀ j, 𝓓(⟨(f' j).target, (f' j).open_target⟩, ℝ)}
  (hφ' : ∀ y, ∑ j, (f' j).cutoffPullback (hf' j) (φ' j) 1 y = 1)
  {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s t : ℝ}

/-- **The extension of a pushforward is the conjugate of the extension.** Let `P` be an operator on
the smooth functions on `M` satisfying an a priori estimate `‖P u‖_{H^t(M)} ≤ C ‖u‖_{H^s(M)}`, so
that it extends to `H^s(M) → H^t(M)`. Then its pushforward `Φ_* P : u ↦ P (u ∘ Φ) ∘ Φ⁻¹` extends to
`H^s(N) → H^t(N)` as the conjugate of the extension of `P` by the action of `Φ` on the Sobolev
spaces. -/
theorem chartSobolevExtension_pushforwardOperator
    (hP : ∃ C, ∀ u, ‖chartReading he' ψ' t (P u)‖ ≤ C * ‖chartReading he ψ s u‖) :
    chartSobolevExtension hf φ hf' φ' (Φ.pushforwardOperator P) s t =
      ((Φ.chartSobolevCompEquiv hψ' hφ' t).symm : _ →L[ℂ] _) ∘L
        chartSobolevExtension he ψ he' ψ' P s t ∘L (Φ.chartSobolevCompEquiv hψ hφ s : _ →L[ℂ] _) :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartSobolevCompEquiv_toChartSobolevSpace, chartSobolevCompEquiv_symm]
    rw [chartSobolevExtension, LinearMap.rangeClosureExtension_toRangeClosure hP,
      chartSobolevCompEquiv_toChartSobolevSpace]
    congr 1
    ext y
    simp

/-- **Invariant operators commute with the action on the Sobolev spaces.** If a diffeomorphism `Φ`
of `M` leaves an operator `P` invariant, `Φ_* P = P`, and `P` satisfies an a priori estimate
`‖P u‖_{H^t(M)} ≤ C ‖u‖_{H^s(M)}`, then the extension `H^s(M) → H^t(M)` of `P` commutes with the
action of `Φ` on the Sobolev spaces. -/
theorem chartSobolevExtension_comp_chartSobolevCompEquiv
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
    (hP : ∃ C, ∀ u, ‖chartReading he' ψ' t (P u)‖ ≤ C * ‖chartReading he ψ s u‖)
    (hΦP : Φ.pushforwardOperator P = P) :
    chartSobolevExtension he ψ he' ψ' P s t ∘L (Φ.chartSobolevCompEquiv hψ hψ s : _ →L[ℂ] _) =
      (Φ.chartSobolevCompEquiv hψ' hψ' t : _ →L[ℂ] _) ∘L chartSobolevExtension he ψ he' ψ' P s t :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    have hu := (pushforwardOperator_eq_self_iff Φ).1 hΦP u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartSobolevCompEquiv_toChartSobolevSpace]
    rw [chartSobolevExtension, LinearMap.rangeClosureExtension_toRangeClosure hP,
      LinearMap.rangeClosureExtension_toRangeClosure hP, chartSobolevCompEquiv_toChartSobolevSpace,
      hu]

end Diffeomorph
