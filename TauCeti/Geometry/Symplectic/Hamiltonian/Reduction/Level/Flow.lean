/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.LevelTransport
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Identifying the levels of a moment map over a segment of regular values

Let a compact Lie group `G` act smoothly on a manifold `M` with a `G`-invariant moment map
`μ : M → 𝔤*` for the fundamental vector fields of a two-form `σ`, `ι_{ξ_M} σ = d μ_ξ`, as for a
Hamiltonian torus action. Let `c₀, c₁ ∈ 𝔤*` be joined by a segment of regular values: `dμ_x` is
surjective at every point `x` with `μ x` on the segment. Suppose that `μ` is proper, read in a basis
of `𝔤`, as it is on a compact manifold. This file identifies the levels `μ⁻¹(c₀)` and `μ⁻¹(c₁)`
equivariantly.

* **Moving the levels.** There is a smooth `G`-equivariant flow `ψ` on `M` which moves the levels
  over the segment along it at unit speed: if `μ x = c₀ + s (c₁ - c₀)` with `s, t ∈ [0, 1]`, then
  `μ (ψ_(t - s) x) = c₀ + t (c₁ - c₀)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`). It is the flow
  of `TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul` for the components of `μ` in a
  basis of `𝔤`, whose regular points are those where `dμ` is surjective
  (`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_components_iff`).
* **Identifying the levels.** Let the levels `μ⁻¹(c₀)` and `μ⁻¹(c₁)` be presented as the images of
  `G`-equivariant smooth embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`. Then the time-one map of `ψ`
  induces a `G`-equivariant diffeomorphism `e : P₀ ≃ P₁`, with `i₁ ∘ e = ψ_1 ∘ i₀`, and
  `Φ (p, t) = ψ_t (i₀ p)` is a smooth `G`-equivariant homotopy `P₀ × [0, 1] → M` from `i₀` to
  `i₁ ∘ e` along which `μ` moves linearly from `c₀` to `c₁`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`). For a
  coadjoint-equivariant `μ`, the regular levels themselves, with their regular-level atlases,
  inclusions and the restricted action of `G`, are such presentations
  (`exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). On them `G` acts smoothly
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_levelMulAction`), properly when it
  acts properly on `M` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelMulAction`),
  and freely when it acts freely on `M` over the segment
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelMulAction`). In that case their
  orbit spaces are reduced spaces, and the Duistermaat–Heckman variation of their reduced forms is
  `TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`.

Neither closedness nor nondegeneracy of `σ`, nor compactness of `M`, is used, only properness of
`μ`. By properness, every space presenting a level of `μ` is compact
(`TauCeti.compactSpace_of_isProperMap`).

## Main results

* `TauCeti.compactSpace_of_isProperMap`: a space mapped by an inducing map onto a level of a map
  that is proper when read in a basis is compact.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`: an equivariant
  flow moving the levels of `μ` over a segment of regular values along it.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`: two levels over
  such a segment, presented as equivariant embedded submanifolds, are equivariantly diffeomorphic
  through a level homotopy.
* `exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the same for the regular levels themselves.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7).
-/

public section

open Set Function

open scoped ContDiff Manifold

namespace TauCeti

/-- **A space presenting a level of a proper map is compact.** Let `μ : M → V*` be proper when read
in a basis `b` of `V`. A space mapped by an inducing map `i₀` onto a level `μ⁻¹(c₀)` is compact. -/
theorem compactSpace_of_isProperMap {R V M X ι : Type*} [CommSemiring R] [TopologicalSpace R]
    [AddCommMonoid V] [Module R V] [TopologicalSpace M] [TopologicalSpace X]
    {μ : M → Module.Dual R V} {b : Module.Basis ι R V} (hμp : IsProperMap fun x i ↦ μ x (b i))
    {c₀ : Module.Dual R V} {i₀ : X → M} (hi₀ : Topology.IsInducing i₀)
    (hi₀μ : range i₀ = μ ⁻¹' {c₀}) : CompactSpace X := by
  -- The level `μ⁻¹(c₀)` is a fibre of the coordinates of `μ`.
  have hlevel : μ ⁻¹' {c₀} = (fun x i ↦ μ x (b i)) ⁻¹' {fun i ↦ c₀ (b i)} := by
    ext x
    simpa only [mem_preimage, mem_singleton_iff] using
      ⟨fun hx ↦ hx ▸ rfl, fun hx ↦ b.ext fun i ↦ congrFun hx i⟩
  rw [← isCompact_univ_iff, hi₀.isCompact_iff, image_univ, hi₀μ, hlevel]
  exact hμp.isCompact_preimage isCompact_singleton

namespace SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

namespace IsMomentMap

/-! ### Moving the levels along a segment of regular values -/

variable [T2Space M] [BoundarylessManifold J M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G]

/-- **Moving the levels of a moment map along a segment of regular values.** Let a compact Lie group
`G` act smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`,
and let `dμ_x` be surjective wherever `μ x` lies on the segment from `c₀` to `c₁`. Then there is a
smooth `G`-equivariant flow `ψ` on `M` moving the levels over the segment along it at unit speed:
`μ (ψ_(t - s) x) = c₀ + t (c₁ - c₀)` whenever `μ x = c₀ + s (c₁ - c₀)` and `s, t ∈ [0, 1]`. -/
theorem exists_equivariant_flow_apply_eq_add_smul
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x)) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → μ x = c₀ + s • (c₁ - c₀) →
        μ (ψ (t - s) x) = c₀ + t • (c₁ - c₀)) ∧
      ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := Fintype.ofFinite ι
  -- Read `μ` in the basis `b`, through the coordinates `L c = (c (b i))ᵢ` of the dual basis.
  let L := b.dualBasis.equivFun.toLinearMap
  have hL : Injective L := b.dualBasis.equivFun.injective
  let κ : M → ι → ℝ := fun x i ↦ μ x (b i)
  have hκL (y : M) : κ y = L (μ y) := funext fun i ↦ (b.dualBasis_equivFun (μ y) i).symm
  have hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ := h.contMDiff_components b
  -- As `κ` is proper, its regular values form an open set, which contains the segment.
  have hU : IsOpen {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} :=
    isOpen_setOf_isRegularValue_of_isClosedMap hκ (by simp) hμp.isClosedMap
  have hseg : segment ℝ (L c₀) (L c₁) ⊆ {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} := by
    rw [← LinearMap.coe_toAffineMap, ← image_segment]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, isRegularValue_iff]
    intro x hxz
    have hμx : μ x = z := hL ((hκL x).symm.trans hxz)
    exact (h.isRegularPoint_components_iff b).2 (hreg x (hμx ▸ hz))
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul I G hκ
    hμp (fun g x ↦ funext fun i ↦ by simp only [κ, hμG]) hU
    (fun x hx ↦ isRegularValue_iff.1 hx x rfl) hseg
  refine ⟨ψ, hψ, fun x s t hs ht hx ↦ hL ?_, hψG⟩
  have hLx : κ x = L c₀ + s • (L c₁ - L c₀) := by
    rw [hκL, hx, map_add, map_smul, map_sub]
  rw [← hκL, hψμ x hs ht hLx, map_add, map_smul, map_sub]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [MulAction G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [MulAction G P₁]

/-- **Levels over a segment of regular values are equivariantly diffeomorphic.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`, let the levels
`μ⁻¹(c₀)` and `μ⁻¹(c₁)` be the images of `G`-equivariant smooth embeddings `i₀ : P₀ → M` and
`i₁ : P₁ → M`. Then there are a `G`-equivariant diffeomorphism `e : P₀ ≃ P₁` and a smooth
`G`-equivariant homotopy `Φ : P₀ × [0, 1] → M` from `i₀` to `i₁ ∘ e` along which `μ` moves linearly
from `c₀` to `c₁`. -/
theorem exists_equivariant_diffeomorph_and_homotopy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    (hi₁μ : range i₁ = μ ⁻¹' {c₁}) :
    ∃ (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (Φ : P₀ × Icc (0 : ℝ) 1 → M),
      (∀ (g : G) p, e (g • p) = g • e p) ∧ ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
      (∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) ∧ (∀ p, Φ (p, 0) = i₀ p) ∧
      ∀ p, Φ (p, 1) = i₁ (e p) := by
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := h.exists_equivariant_flow_apply_eq_add_smul hμG b hμp hreg
  have hψt (t : ℝ) : ContMDiff J J ∞ (ψ t) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hμ₀ (p : P₀) : μ (i₀ p) = c₀ := by
    rw [← mem_singleton_iff, ← mem_preimage, ← hi₀μ]
    exact mem_range_self p
  have hμ₁ (p : P₁) : μ (i₁ p) = c₁ := by
    rw [← mem_singleton_iff, ← mem_preimage, ← hi₁μ]
    exact mem_range_self p
  -- The time-one map carries the level `μ⁻¹(c₀)` into `μ⁻¹(c₁)`, and its inverse carries it back.
  have hmem₁ (p : P₀) : ψ 1 (i₀ p) ∈ range i₁ := by
    rw [hi₁μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₀ p) (s := 0) (t := 1) (by simp) (by simp) (by simp [hμ₀])
  have hmem₀ (p : P₁) : ψ (-1) (i₁ p) ∈ range i₀ := by
    rw [hi₀μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₁ p) (s := 1) (t := 0) (by simp) (by simp) (by simp [hμ₁])
  -- So the time-one diffeomorphism carries `i₀` onto the image of `i₁`.
  let Ψ := ψ.toDiffeomorph hψt 1
  have hrange : range (Ψ ∘ i₀) = range i₁ := by
    refine Subset.antisymm (range_subset_iff.2 fun p ↦ by simpa [Ψ] using hmem₁ p) ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hmem₀ p
    refine ⟨q, ?_⟩
    simp only [Ψ, comp_apply, Flow.coe_toDiffeomorph, hq, ← Flow.map_add, add_neg_cancel,
      Flow.map_zero_apply]
  obtain ⟨e, he⟩ :=
    (isSmoothEmbedding_diffeomorph_comp hi₀ Ψ).exists_diffeomorph_of_range_eq hi₁ hrange
  have hf (p : P₀) : i₁ (e p) = ψ 1 (i₀ p) := by simpa [Ψ] using he p
  refine ⟨e, fun p ↦ ψ p.2 (i₀ p.1), fun g p ↦ hi₁.isEmbedding.injective ?_, ?_, fun p t ↦ ?_,
    fun g p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hf, hi₀G, hψG, hi₁G, hf]
  · exact hψ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
      (hi₀.contMDiff.comp contMDiff_fst))
  · simpa using hψμ (i₀ p) (s := 0) (t := t) (by simp) t.property (by simp [hμ₀])
  · simp only [hi₀G, hψG]
  · simp only [Icc.coe_zero, Flow.map_zero_apply]
  · simp only [Icc.coe_one, hf]

end IsMomentMap

/-! ### The regular levels of an equivariant moment map -/

namespace IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x) {n : ℕ}

/-- **Two regular levels over a segment of regular values are equivariantly diffeomorphic.** For
a compact Lie group `G` with a `G`-invariant equivariant moment map `μ`, proper when read in a basis
`b` of `𝔤`, and `dμ` surjective over the segment from `c₀` to `c₁`, the regular levels `μ⁻¹(c₀)`
and `μ⁻¹(c₁)`, with their regular-level atlases and the actions of `G`, are `G`-equivariantly
diffeomorphic through a smooth `G`-equivariant homotopy `Φ` in `M` from the inclusion of `μ⁻¹(c₀)`
to that of `μ⁻¹(c₁)` composed with the diffeomorphism, along which `μ` moves linearly from `c₀` to
`c₁`. -/
theorem exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy [J.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [CompactSpace G] [T2Space G] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    (hn : Module.finrank ℝ F - Module.finrank ℝ (GroupLieAlgebra I G) = n) :
    letI := h.levelSubMulActionChartedSpace c₀
      (fun x hx ↦ hreg x (hx ▸ left_mem_segment ℝ c₀ c₁)) hn
    letI := h.levelSubMulActionChartedSpace c₁
      (fun x hx ↦ hreg x (hx ▸ right_mem_segment ℝ c₀ c₁)) hn
    letI := h.levelMulAction c₀ hμG
    letI := h.levelMulAction c₁ hμG
    ∃ (e : h.levelSubMulAction c₀ ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ h.levelSubMulAction c₁)
      (Φ : h.levelSubMulAction c₀ × Icc (0 : ℝ) 1 → M),
      (∀ (g : G) z, e (g • z) = g • e z) ∧ ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡∂ 1)) J ∞ Φ ∧
      (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧ (∀ z, Φ (z, 0) = z) ∧
      ∀ z, Φ (z, 1) = e z := by
  have hreg₀ (x : M) (hx : μ x = c₀) := hreg x (hx ▸ left_mem_segment ℝ c₀ c₁)
  have hreg₁ (x : M) (hx : μ x = c₁) := hreg x (hx ▸ right_mem_segment ℝ c₀ c₁)
  let := h.levelSubMulActionChartedSpace c₀ hreg₀ hn
  let := h.levelSubMulActionChartedSpace c₁ hreg₁ hn
  let := h.levelMulAction c₀ hμG
  let := h.levelMulAction c₁ hμG
  have hrange (c : Module.Dual ℝ (GroupLieAlgebra I G)) :
      range (Subtype.val : h.levelSubMulAction c → M) = μ ⁻¹' {c} := by
    rw [Subtype.range_coe]
    exact h.coe_levelSubMulAction
  exact h.toIsMomentMap.exists_equivariant_diffeomorph_and_homotopy hμG b hμp hreg
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg₀ hn)
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn) (h.coe_smul_levelMulAction hμG)
    (h.coe_smul_levelMulAction hμG)
    (hrange c₀) (hrange c₁)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
