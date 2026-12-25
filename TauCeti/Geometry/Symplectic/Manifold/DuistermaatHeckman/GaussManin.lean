/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Homotopy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Flow

/-!
# The cohomology transport between reduced spaces does not depend on the level homotopy

Let a compact Lie group `G` act smoothly on a manifold `M` with a `G`-invariant moment map
`μ : M → 𝔤*` for the fundamental vector fields of a two-form `σ`, `ι_{ξ_M} σ = d μ_ξ`, proper when
read in a basis of `𝔤`, and let `c₀, c₁ ∈ 𝔤*` be joined by a segment of regular values. Let `G` act
freely and properly on manifolds `P₀` and `P₁`, where `P₁` presents the level `μ⁻¹(c₁)` through a
`G`-equivariant smooth embedding `i₁ : P₁ → M`.

The Duistermaat–Heckman comparison of the reduced spaces `P₀ ⧸ G` and `P₁ ⧸ G`
(`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`) runs through
a *level transport*: a `G`-equivariant diffeomorphism `e : P₀ ≃ P₁` together with a smooth
`G`-equivariant homotopy `Φ : P₀ × [0, 1] → M` from a map `P₀ → M` to `i₁ ∘ e`, along which `μ`
moves linearly from `c₀` to `c₁`, `μ (Φ (p, t)) = c₀ + t (c₁ - c₀)`. Such a transport exists
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`) but is a
choice. This file proves that the induced identification in cohomology is not:
two level transports `(e, Φ)` and `(e', Φ')` whose homotopies start at the same map induce the same
isomorphism

`Θ_e^* = Θ_{e'}^* : H^k(P₁ ⧸ G) ≃ H^k(P₀ ⧸ G)`

in every degree `k`, where `Θ_e : P₀ ⧸ G ≃ P₁ ⧸ G` is the diffeomorphism of reduced spaces induced
by `e` (`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq`).
So the real cohomology transport between the reduced spaces over a segment of regular values, the
Gauss–Manin transport of the Duistermaat–Heckman theorem, is well defined, and the variation
`Θ^* [ω₁] = [ω₀] + [F]` holds for it whichever level transport computes it.

The proof pushes every level homotopy into the level `μ⁻¹(c₁)`. Let `ψ` be a smooth `G`-equivariant
flow moving the levels over the segment along it at unit speed
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`). Since
`Φ (p, t)` lies over `c₀ + t (c₁ - c₀)`, the point `ψ_(1 - t) (Φ (p, t))` lies over `c₁`, so it is
`i₁ (L (p, t))` for a unique `L (p, t) ∈ P₁`. The map `L : P₀ × [0, 1] → P₁` is smooth, because
`i₁` is a smooth embedding, and `G`-equivariant, and it joins the map `p ↦ i₁⁻¹ (ψ_1 (Φ (p, 0)))`,
which depends only on the starting map of `Φ`, to `e`. A diffeomorphism of orbit spaces induced by
an equivariant diffeomorphism acts on de Rham cohomology as the map induced by any equivariant map
equivariantly homotopic to it
(`ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy`),
so `Θ_e^*` and `Θ_{e'}^*` both equal the map induced by this common starting map.

Neither closedness nor nondegeneracy of `σ`, nor compactness of `M`, is used, and the presentation
of the level `μ⁻¹(c₀)` plays no role beyond the common starting map of the two homotopies.

The pushing step uses neither freeness nor properness of the actions on `P₀` and `P₁`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_homotopies_of_level_homotopies`), so it also
applies to locally free levels, whose reduced spaces are orbifolds.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_homotopies_of_level_homotopies`: the ends
  of two level homotopies with the same starting map are equivariantly homotopic inside the end
  level to one and the same map.
* `TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq`: two
  level transports with the same starting map induce the same isomorphism between the de Rham
  cohomology groups of the reduced spaces.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [MulAction G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [MulAction G P₁]

/-- Pushing a level homotopy `Ψ` into the level over `c₁` by a flow `ψ` that moves the levels over
the segment at unit speed, `(p, t) ↦ ψ_(1 - t) (Ψ (p, t))`, and lifting the result through the
embedding `i₁` gives a smooth equivariant homotopy in `P₁` from the lift of `ψ_1 ∘ Ψ (·, 0)` to
the end map `f`. -/
private theorem exists_lift_flow_comp_homotopy {ψ : Flow ℝ M}
    (hψ : ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hψμ : ∀ x {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → μ x = c₀ + s • (c₁ - c₀) →
      μ (ψ (t - s) x) = c₀ + t • (c₁ - c₀))
    (hψG : ∀ (g : G) t x, ψ t (g • x) = g • ψ t x) {i₁ : P₁ → M}
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p)
    (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁) {f : P₀ → P₁} {Ψ : P₀ × Icc (0 : ℝ) 1 → M}
    (hΨ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Ψ)
    (hΨμ : ∀ p t, μ (Ψ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΨG : ∀ (g : G) p t, Ψ (g • p, t) = g • Ψ (p, t)) (hΨ₁ : ∀ p, Ψ (p, 1) = i₁ (f p)) :
    ∃ L : P₀ × Icc (0 : ℝ) 1 → P₁, ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ L ∧
      (∀ (g : G) p t, L (g • p, t) = g • L (p, t)) ∧
      (∀ p, i₁ (L (p, 0)) = ψ 1 (Ψ (p, 0))) ∧ ∀ p, L (p, 1) = f p := by
  have hmem (q : P₀ × Icc (0 : ℝ) 1) : ψ (1 - q.2) (Ψ q) ∈ range i₁ := by
    refine hi₁μ ?_
    rw [mem_preimage, mem_singleton_iff]
    simpa using hψμ (Ψ q) q.2.property (t := 1) (by simp) (hΨμ q.1 q.2)
  choose L hL using hmem
  have hL' : i₁ ∘ L = fun q ↦ ψ (1 - q.2) (Ψ q) := funext hL
  refine ⟨L, ?_, fun g p t ↦ hi₁.isEmbedding.injective ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hi₁.contMDiff_iff_comp, hL']
    exact hψ.comp ((contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).prodMk hΨ)
  · rw [hL, hi₁G, hL, hΨG, hψG]
  · simp [hL]
  · refine hi₁.isEmbedding.injective ?_
    simp [hL, hΨ₁]

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  [FiniteDimensional ℝ F] [IsManifold J ∞ M] [T2Space M] [BoundarylessManifold J M]
  [SigmaCompactSpace M] [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M}

/-- **Two level homotopies can be pushed into the end level.** Let a compact Lie group `G` act
smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`, and
let `dμ_x` be surjective wherever `μ x` lies on the segment from `c₀` to `c₁`. Let `i₁ : P₁ → M` be
a `G`-equivariant smooth embedding whose image contains the level `μ⁻¹(c₁)`. The action of `G` on
`P₀` and `P₁` need not be free or proper.

Let `Φ, Φ' : P₀ × [0, 1] → M` be smooth `G`-equivariant homotopies along which `μ` moves linearly
from `c₀` to `c₁`, starting at the same map and ending at `i₁ ∘ f` and `i₁ ∘ f'`. Then `f` and `f'`
are the ends of smooth `G`-equivariant homotopies `L, L' : P₀ × [0, 1] → P₁` starting at the same
map `P₀ → P₁`. -/
theorem exists_equivariant_homotopies_of_level_homotopies
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₁ : P₁ → M} (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁)
    {f f' : P₀ → P₁} {Φ Φ' : P₀ × Icc (0 : ℝ) 1 → M}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ) (hΦ' : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ')
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦ'μ : ∀ p t, μ (Φ' (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hΦ'G : ∀ (g : G) p t, Φ' (g • p, t) = g • Φ' (p, t)) (hΦ₀ : ∀ p, Φ' (p, 0) = Φ (p, 0))
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (f p)) (hΦ'₁ : ∀ p, Φ' (p, 1) = i₁ (f' p)) :
    ∃ L L' : P₀ × Icc (0 : ℝ) 1 → P₁,
      (ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ L ∧ ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ L') ∧
      ((∀ (g : G) p t, L (g • p, t) = g • L (p, t)) ∧
        ∀ (g : G) p t, L' (g • p, t) = g • L' (p, t)) ∧
      (∀ p, L' (p, 0) = L (p, 0)) ∧ (∀ p, L (p, 1) = f p) ∧ ∀ p, L' (p, 1) = f' p := by
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := h.exists_equivariant_flow_apply_eq_add_smul hμG b hμp hreg
  obtain ⟨L, hL, hLG, hL₀, hL₁⟩ :=
    exists_lift_flow_comp_homotopy hψ hψμ hψG hi₁ hi₁G hi₁μ hΦ hΦμ hΦG hΦ₁
  obtain ⟨L', hL', hL'G, hL'₀, hL'₁⟩ :=
    exists_lift_flow_comp_homotopy hψ hψμ hψG hi₁ hi₁G hi₁μ hΦ' hΦ'μ hΦ'G hΦ'₁
  -- `L (·, 0)` and `L' (·, 0)` agree because `i₁` is injective and `Φ`, `Φ'` start at the same map.
  exact ⟨L, L', ⟨hL, hL'⟩, ⟨hLG, hL'G⟩,
    fun p ↦ hi₁.isEmbedding.injective (by rw [hL'₀, hΦ₀, hL₀]), hL₁, hL'₁⟩

variable [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ P₀] [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀] [IsCancelSMul G P₀]
  [IsManifold I' ∞ P₁] [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]

/-- **The Gauss–Manin transport between reduced spaces is well defined.** Let a compact Lie group
`G` act smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`,
and let `dμ_x` be surjective wherever `μ x` lies on the segment from `c₀` to `c₁`. Let `G` act
freely and properly on `P₀` and `P₁`, and let `i₁ : P₁ → M` be a `G`-equivariant smooth embedding
whose image contains the level `μ⁻¹(c₁)`.

Let `e, e' : P₀ ≃ P₁` be `G`-equivariant diffeomorphisms, and let `Φ, Φ' : P₀ × [0, 1] → M` be
smooth `G`-equivariant homotopies along which `μ` moves linearly from `c₀` to `c₁`, starting at the
same map, `Φ (p, 0) = Φ' (p, 0)`, and ending at `Φ (p, 1) = i₁ (e p)` and
`Φ' (p, 1) = i₁ (e' p)`, as given by
`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`. Then the
diffeomorphisms `P₀ ⧸ G ≃ P₁ ⧸ G` of reduced spaces induced by `e` and `e'` induce the same
isomorphism on de Rham cohomology in every degree. -/
theorem equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₁ : P₁ → M} (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁)
    (e e' : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (he' : ∀ (g : G) p, e' (g • p) = g • e' p) {Φ Φ' : P₀ × Icc (0 : ℝ) 1 → M}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ) (hΦ' : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ')
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦ'μ : ∀ p t, μ (Φ' (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hΦ'G : ∀ (g : G) p t, Φ' (g • p, t) = g • Φ' (p, t)) (hΦ₀ : ∀ p, Φ' (p, 0) = Φ (p, 0))
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p)) (hΦ'₁ : ∀ p, Φ' (p, 1) = i₁ (e' p)) (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelQuotientChartedSpace I G I' P₁
    deRhamCohomology.equivOfDiffeomorph
        (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he) k =
      deRhamCohomology.equivOfDiffeomorph
        (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e' he') k := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ := orbitRelQuotientChartedSpace I G I' P₁
  obtain ⟨L, L', ⟨hL, hL'⟩, ⟨hLG, hL'G⟩, hL'L, hL₁, hL'₁⟩ :=
    h.exists_equivariant_homotopies_of_level_homotopies hμG b hμp hreg hi₁ hi₁G hi₁μ hΦ hΦ' hΦμ
      hΦ'μ hΦG hΦ'G hΦ₀ hΦ₁ hΦ'₁
  -- Both homotopies start at `f₀ := L (·, 0)`.
  let f₀ : P₀ →ₑ[MulEquiv.refl G] P₁ := ⟨fun p ↦ L (p, 0), fun g p ↦ hLG g p 0⟩
  have hf₀ : ContMDiff I' I' ∞ f₀ := hL.comp (contMDiff_id.prodMk contMDiff_const)
  refine LinearEquiv.toLinearMap_injective ?_
  rw [deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (I := I) (I₂ := I) _ e he hf₀ hL hLG (fun _ ↦ rfl) hL₁ k,
    deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (I := I) (I₂ := I) _ e' he' hf₀ hL' hL'G hL'L hL'₁ k]

end IsMomentMap

end SmoothTwoForm

end TauCeti
