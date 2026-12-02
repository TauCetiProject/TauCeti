/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.LevelTransport
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass

import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Identifying the reduced spaces over a segment of regular values

Let a compact Lie group `G` act smoothly on a manifold `M` with a closed `G`-invariant two-form
`σ` and a `G`-invariant moment map `μ : M → 𝔤*` for the fundamental vector fields,
`ι_{ξ_M} σ = d μ_ξ`, as for a Hamiltonian torus action. Let `c₀, c₁ ∈ 𝔤*` be joined by a segment
of regular values: `dμ_x` is surjective at every point `x` with `μ x` on the segment. Suppose that
`μ` is proper, read in a basis of `𝔤`, as it is on a compact manifold. This file identifies the
reduced spaces at `c₀` and `c₁`, and compares their reduced forms in de Rham cohomology.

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
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). On them `G` acts smoothly and properly, and
  freely when it acts freely on `M` over the segment
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_levelMulAction`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelMulAction`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelMulAction`), so their orbit
  spaces are the reduced spaces.
* **Comparing the reduced forms.** When `G` acts freely and properly on `P₀` and `P₁`, the
  equivariant diffeomorphism `e` descends to a diffeomorphism `Θ : P₀ ⧸ G ≃ P₁ ⧸ G` of reduced
  spaces (`ProperSMul.orbitRelQuotientDiffeomorph`). Let `ω₀` and `ω₁` be the reduced forms,
  characterized by `π₀^* ω₀ = i₀^* σ` and `π₁^* ω₁ = i₁^* σ` for the orbit projections, and let `F`
  be the two-form on `P₀ ⧸ G` with `π₀^* F = ⟨c₁ - c₀, F_A⟩`, the pairing with the curvature of a
  connection form `A` of the principal bundle `P₀ → P₀ ⧸ G`. Then the
  **Duistermaat–Heckman variation** holds on the actual reduced spaces:

  `Θ^* [ω₁] = [ω₀] + [F]`

  (`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`). It is
  `TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm` for the
  homotopy `Φ`, whose end slices pull `σ` back to the forms `π₀^* ω₀` and `π₀^* Θ^* ω₁`, since
  `Θ ∘ π₀ = π₁ ∘ e`.

The sign is that of the convention `ι_{ξ_M} σ = d μ_ξ` and of the connection `A_P(ξ_P) = -ξ`, as in
`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass`. Neither nondegeneracy of
`σ` nor compactness of `M` is used, only properness of `μ`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`: an equivariant
  flow moving the levels of `μ` over a segment of regular values along it.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`: two levels over
  such a segment, presented as equivariant embedded submanifolds, are equivariantly diffeomorphic
  through a level homotopy.
* `exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the same for the regular levels themselves.
* `TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`: the
  Duistermaat–Heckman variation of the reduced classes along the induced diffeomorphism of reduced
  spaces.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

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

section Transport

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
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := Fintype.ofFinite ι
  -- Read `μ` in the basis `b`, through the injective linear map `L c = (c (b i))ᵢ`.
  let L : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] ι → ℝ :=
    { toFun := fun c i ↦ c (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : Injective L := fun c c' hc ↦ b.ext fun i ↦ congrFun hc i
  let κ : M → ι → ℝ := fun x i ↦ μ x (b i)
  have hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ := h.contMDiff_components b
  -- As `κ` is proper, its regular values form an open set, which contains the segment.
  have hU : IsOpen {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} :=
    isOpen_setOf_isRegularValue_of_isClosedMap hκ (by simp) hμp.isClosedMap
  have hseg : segment ℝ (L c₀) (L c₁) ⊆ {y | IsRegularValue J 𝓘(ℝ, ι → ℝ) κ y} := by
    rw [← LinearMap.coe_toAffineMap, ← image_segment]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, isRegularValue_iff]
    intro x hxz
    have hμx : μ x = z := hL hxz
    exact (h.isRegularPoint_components_iff b).2 (hreg x (hμx ▸ hz))
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul I G hκ
    hμp (fun g x ↦ funext fun i ↦ by simp only [κ, hμG]) hU
    (fun x hx ↦ isRegularValue_iff.1 hx x rfl) hseg
  refine ⟨ψ, hψ, fun x s t hs ht hx ↦ hL ?_, hψG⟩
  have hLx : κ x = L c₀ + s • (L c₁ - L c₀) := by
    rw [show κ x = L (μ x) from rfl, hx, map_add, map_smul, map_sub]
  rw [show L (μ (ψ (t - s) x)) = κ (ψ (t - s) x) from rfl, hψμ x hs ht hLx, map_add, map_smul,
    map_sub]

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
    have hp : i₀ p ∈ μ ⁻¹' {c₀} := hi₀μ ▸ mem_range_self p
    exact hp
  have hμ₁ (p : P₁) : μ (i₁ p) = c₁ := by
    have hp : i₁ p ∈ μ ⁻¹' {c₁} := hi₁μ ▸ mem_range_self p
    exact hp
  -- The time-one map carries the level `μ⁻¹(c₀)` into `μ⁻¹(c₁)`, and its inverse carries it back.
  have hmem₁ (p : P₀) : ψ 1 (i₀ p) ∈ range i₁ := by
    rw [hi₁μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₀ p) (s := 0) (t := 1) (by simp) (by simp) (by simp [hμ₀])
  have hmem₀ (p : P₁) : ψ (-1) (i₁ p) ∈ range i₀ := by
    rw [hi₀μ, mem_preimage, mem_singleton_iff]
    simpa using hψμ (i₁ p) (s := 1) (t := 0) (by simp) (by simp) (by simp [hμ₁])
  let f : P₀ → P₁ := fun p ↦ (Equiv.ofInjective i₁ hi₁.isEmbedding.injective).symm ⟨_, hmem₁ p⟩
  let f' : P₁ → P₀ := fun p ↦ (Equiv.ofInjective i₀ hi₀.isEmbedding.injective).symm ⟨_, hmem₀ p⟩
  have hf : i₁ ∘ f = ψ 1 ∘ i₀ := funext fun p ↦ Equiv.apply_ofInjective_symm _ _
  have hf' : i₀ ∘ f' = ψ (-1) ∘ i₁ := funext fun p ↦ Equiv.apply_ofInjective_symm _ _
  let e : P₀ ≃ₘ⟮I', I'⟯ P₁ :=
    { toFun := f
      invFun := f'
      left_inv := fun p ↦ hi₀.isEmbedding.injective <| by
        rw [← comp_apply (f := i₀), hf', comp_apply, ← comp_apply (f := i₁), hf, comp_apply,
          ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
      right_inv := fun p ↦ hi₁.isEmbedding.injective <| by
        rw [← comp_apply (f := i₁), hf, comp_apply, ← comp_apply (f := i₀), hf', comp_apply,
          ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
      contMDiff_toFun := hi₁.contMDiff_iff_comp.2 (hf ▸ (hψt 1).comp hi₀.contMDiff)
      contMDiff_invFun := hi₀.contMDiff_iff_comp.2 (hf' ▸ (hψt (-1)).comp hi₁.contMDiff) }
  have he (p : P₀) : i₁ (e p) = ψ 1 (i₀ p) := congrFun hf p
  refine ⟨e, fun p ↦ ψ p.2 (i₀ p.1), fun g p ↦ hi₁.isEmbedding.injective ?_, ?_, fun p t ↦ ?_,
    fun g p t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [he, hi₀G, hψG, hi₁G, he]
  · exact hψ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
      (hi₀.contMDiff.comp contMDiff_fst))
  · simpa using hψμ (i₀ p) (s := 0) (t := t) (by simp) t.property (by simp [hμ₀])
  · simp only [hi₀G, hψG]
  · simp only [Icc.coe_zero, Flow.map_zero_apply]
  · simp only [Icc.coe_one, he]

end Transport

/-! ### The Duistermaat–Heckman variation on the reduced spaces -/

section ReducedSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀] [IsCancelSMul G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]
  {A : letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelFiberBundle I G I' P₀
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P₀))
      E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- **The Duistermaat–Heckman variation on the reduced spaces.** Let `G` act freely and properly on
`P₀` and `P₁`, let `i₀ : P₀ → M` and `i₁ : P₁ → M` be smooth, and let `e : P₀ ≃ P₁` be a
`G`-equivariant diffeomorphism such that `i₀` and `i₁ ∘ e` are joined by a smooth `G`-equivariant
homotopy `Φ : P₀ × [0, 1] → M` along which `μ` moves linearly from `c₀` to `c₁`, as given by
`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy` for two levels
over a segment of regular values. Let `Θ : P₀ ⧸ G ≃ P₁ ⧸ G` be the induced diffeomorphism of orbit
spaces, let `ω₀` and `ω₁` be the closed two-forms with `π₀^* ω₀ = i₀^* σ` and `π₁^* ω₁ = i₁^* σ`,
the reduced forms, and let `F` be the closed two-form on `P₀ ⧸ G` with
`π₀^* F = ⟨c₁ - c₀, F_A⟩` for a connection form `A` of `P₀ → P₀ ⧸ G`, where `c₁ - c₀` is fixed by
the coadjoint action. Then `Θ^* [ω₁] = [ω₀] + [F]`. -/
theorem equivOfDiffeomorph_mk_eq_add_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : ContMDiff I' J ∞ i₀) (hi₁ : ContMDiff I' J ∞ i₁)
    (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    {Φ : P₀ × Icc (0 : ℝ) 1 → M} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = i₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P₀
      letI := orbitRelFiberBundle I G I' P₀
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelQuotientChartedSpace I G I' P₁
    ∀ {ω₀ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₁) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) ω₀ =
        SmoothForm.mpullback i₀ hi₀ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₁))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)) ω₁ =
        SmoothForm.mpullback i₁ hi₁ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.equivOfDiffeomorph
          (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he) 2
          (deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩) =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ := orbitRelQuotientChartedSpace I G I' P₁
  intro ω₀ F ω₁ hω₀ hω₁ hFc h₀ h₁ hF
  set Θ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  have hπ₀ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)
  have hπ₁ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)
  -- `Θ ∘ π₀ = π₁ ∘ e`, so `π₀^* Θ^* ω₁ = e^* i₁^* σ`, the pullback of `σ` along the end slice
  -- `Φ (·, 1)`.
  have hΘ : Θ ∘ Quotient.mk _ = Quotient.mk _ ∘ e :=
    funext fun p ↦ orbitRelQuotientDiffeomorph_mk I I le_rfl (MulEquiv.refl G) e he p
  have hΦ₀' : (fun p ↦ Φ (p, 0)) = i₀ := funext hΦ₀
  have hΦ₁' : (fun p ↦ Φ (p, 1)) = i₁ ∘ e := funext hΦ₁
  -- Pulling `σ` back along equal maps gives equal forms, whatever the smoothness proofs.
  have hpull (f g : P₀ → M) (hf : ContMDiff I' J ∞ f) (hg : ContMDiff I' J ∞ g) (hfg : f = g) :
      SmoothForm.mpullback f hf σ = SmoothForm.mpullback g hg σ := by
    subst hfg
    rfl
  rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk]
  refine deRhamCohomology_mk_eq_add_of_isConnectionForm h hσ hσinv hΦ hΦμ hΦG hA hβ hc hω₀
    (closedForms.mpullback Θ Θ.contMDiff 2 ⟨ω₁, hω₁⟩).property hFc ?_ ?_ hF
  · rw [h₀]
    exact hpull _ _ _ _ hΦ₀'.symm
  · rw [closedForms.coe_mpullback, SmoothForm.mpullback_mpullback_of_comp_eq hπ₀ Θ.contMDiff
      e.contMDiff hπ₁ hΘ, h₁, SmoothForm.mpullback_mpullback]
    exact hpull _ _ _ _ hΦ₁'.symm

end ReducedSpace

end IsMomentMap

/-! ### The regular levels of an equivariant moment map -/

namespace IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x)
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}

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
