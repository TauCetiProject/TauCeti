/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density

import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Slices of a moment level read in the reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a two-form `σ`, with
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `c` be a regular value of `μ` such that the
coadjoint stabilizer `G_c` acts freely on the level `Z = μ⁻¹(c)`. The reduced space `Z / G_c` is
then a smooth manifold
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitRelQuotientChartedSpace`), and a two-form `τ`
on it with `π^* τ = i^* σ`, for the orbit projection `π` and the inclusion `i` of the level, is
its reduced form
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`).

The Duistermaat–Heckman measure of the saturation of a section `s` of the moment map is computed
in `TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density` through maps `q_c` that read
the slices `b ↦ s (a, b)` of the section in manifolds `X_c` of dimension `2 r`, pulling a form
`τ_c` on `X_c` back to the form that the slice pulls `σ` back to. This file shows that the reduced
space itself, with its reduced form and `q = π ∘ s (a, ·)`, is such a reading, and identifies the
fibre volume of the section over a level with a reduced volume.

* **Slices in the reduced space.** For a map `t` into the level, smooth at `x` as a map into `M`,
  the composite `π ∘ t` pulls `τ` back to the pullback of `σ` along `i ∘ t` at `x`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_comp_eq`).
* **The fibre volume is the reduced volume of the slice.** Let `s : F' × ℝ^{2r} → M` be smooth at
  the points `(a, b)`, `b ∈ V`, of an open set `V`, with `μ (s (a, b)) = c`, and suppose that no
  element of `G` carries one point `s (a, b)` to another. Then the integral over `V` of the
  absolute fibre volume density `|J(a, b)|` of `s`
  (`TauCeti.SmoothTwoForm.fiberVolumeDensity`) is the Liouville volume `|τ^r / r!|` of the image
  of the slice in `Z / G_c`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`).
* **The whole reduced space.** If moreover every point of the level is a `G`-translate of a point
  `s (a, b)`, `b ∈ V`, then this integral is the total reduced volume `|τ^r / r!|(Z / G_c)`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`).

Two points of the level have the same image in `Z / G_c` exactly when they lie in one `G`-orbit
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_levelSubMulAction`),
so the readings `π ∘ s_i (a, ·)` of several sections are compatible with their orbits. For a
Hamiltonian torus action,
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq` writes the
Duistermaat–Heckman measure of the saturation of a section as `(2π)ⁿ` times the image of
`|J(a, b)| da db`; the results here identify the integral of `|J(a, ·)|` over each level with a
volume of the actual reduced space.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:

* `mpullback_quotientMk_comp_eq`: a map into the level, read in the reduced space, pulls the
  reduced form back to the pullback of `σ`.
* `lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`: the fibre volume of a
  section over the level is the reduced Liouville volume of its slice.
* `lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`: for a slice meeting every orbit of the
  level, it is the total reduced Liouville volume.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and its proof).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-- **Maps into the level, read in the reduced space.** Let `τ` be a two-form on the reduced
space `μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced symplectic form. For a map `t` from
a manifold `X` into the level `μ⁻¹(c)`, smooth at `x` as a map into `M`, the map `π ∘ t` into the
reduced space pulls `τ` back to the pullback of `σ` along `i ∘ t` at `x`. -/
theorem mpullback_quotientMk_comp_eq
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (τ : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
    (hτ : letI := h.levelSubMulActionChartedSpace c hreg hn
      letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_levelSubMulAction hreg hn
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff τ =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ)
    {t : X → h.levelSubMulAction c} {x : X}
    (ht : ContMDiffAt IX 𝓘(ℝ, E') ∞ (Subtype.val ∘ t) x) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    TauCeti.mpullback IX 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (Quotient.mk _ ∘ t) τ.val x =
      TauCeti.mpullback IX 𝓘(ℝ, E') (Subtype.val ∘ t) σ.val x := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hπ := (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
  -- `t` is smooth into the level, since the level is embedded.
  have htZ : MDifferentiableAt IX 𝓘(ℝ, Fin n → ℝ) t x :=
    (hemb.contMDiffAt_iff_comp.2 ht).mdifferentiableAt (by simp)
  have hτ' := congrArg Subtype.val hτ
  simp only [SmoothForm.coe_mpullback] at hτ'
  rw [mpullback_comp_at htZ ((hπ _).mdifferentiableAt (by simp)), hτ',
    ← mpullback_comp_at htZ ((hemb.contMDiff _).mdifferentiableAt (by simp))]

variable [SecondCountableTopology M] {r : ℕ}
  [Fact (finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) = 2 * r)]
  [MeasurableSpace (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))]
  [BorelSpace (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {s : F' × (Fin (2 * r) → ℝ) → M} {a : F'} {V : Set (Fin (2 * r) → ℝ)}

/-- **The fibre volume of a section over a level is the reduced volume of its slice.** Let `τ`
be a two-form on the reduced space `μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced
symplectic form, and let `s : F' × ℝ^{2r} → M` be smooth at the points `(a, b)` with `b` in an
open set `V`, with values `s (a, b)` in the level `μ⁻¹(c)`, no two of which lie in one `G`-orbit.
Then the integral over `V` of the absolute value of the fibre volume density of `s` is the
Liouville volume `|τ^r / r!|` of the image in the reduced space of the slice `s (a, V)`. -/
theorem lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk
    (τ : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
    (hτ : letI := h.levelSubMulActionChartedSpace c hreg hn
      letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_levelSubMulAction hreg hn
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff τ =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ)
    (hV : IsOpen V)
    (hs : ∀ b ∈ V, ContMDiffAt 𝓘(ℝ, F' × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s (a, b))
    (hμs : ∀ b ∈ V, μ (s (a, b)) = c)
    (hinj : ∀ b ∈ V, ∀ b' ∈ V, ∀ g : G, g • s (a, b) = s (a, b') → b = b') :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∫⁻ b in V, ENNReal.ofReal |σ.fiberVolumeDensity r s (a, b)| =
      τ.liouvilleMeasure r
        (Quotient.mk _ '' (Subtype.val ⁻¹' ((fun b ↦ s (a, b)) '' V))) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := h.properSMul_levelSubMulAction (c := c)
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hπ := (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
  rcases V.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  classical
  -- The slice as a map into the level, extended off `V` by a point of the level.
  let z₀ : h.levelSubMulAction c := ⟨s (a, b₀), h.mem_levelSubMulAction.2 (hμs b₀ hb₀)⟩
  let t : (Fin (2 * r) → ℝ) → h.levelSubMulAction c := fun b ↦
    if hb : μ (s (a, b)) = c then ⟨s (a, b), h.mem_levelSubMulAction.2 hb⟩ else z₀
  have hts (b : Fin (2 * r) → ℝ) (hb : b ∈ V) : (t b : M) = s (a, b) := by
    simp [t, hμs b hb]
  -- Near each point of `V`, the slice and `t` agree as maps into `M`.
  have heq (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      Subtype.val ∘ t =ᶠ[𝓝 b] fun b' ↦ s (a, b') :=
    Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ hts b' hb'
  have hslice (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b' ↦ s (a, b')) b :=
    (hs b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have ht (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (Subtype.val ∘ t) b :=
    (hslice b hb).congr_of_eventuallyEq (heq b hb)
  let π := Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))
  have himage : (π ∘ t) '' V = π '' (Subtype.val ⁻¹' ((fun b ↦ s (a, b)) '' V)) := by
    refine Subset.antisymm (image_subset_iff.2 fun b hb ↦ ⟨t b, ⟨b, hb, (hts b hb).symm⟩, rfl⟩) ?_
    rintro _ ⟨z, ⟨b, hb, hbz⟩, rfl⟩
    exact ⟨b, hb, congrArg _ (Subtype.ext ((hts b hb).trans hbz))⟩
  rw [← himage]
  refine SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV
    (fun b hb ↦ (hs b hb).mdifferentiableAt (by simp))
    (fun b hb ↦ ((hπ _).comp b (hemb.contMDiffAt_iff_comp.2 (ht b hb))).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt) ?_ fun b hb ↦ ?_
  · -- Two points of the slice with the same class lie in one `G`-orbit.
    intro b hb b' hb' hbb'
    obtain ⟨g, hg⟩ := (h.quotientMk_eq_quotientMk_iff_levelSubMulAction (t b) (t b')).1 hbb'
    rw [hts b hb, hts b' hb'] at hg
    exact (hinj b' hb' b hb g hg).symm
  · rw [← (heq b hb).mpullback_eq]
    exact (h.mpullback_quotientMk_comp_eq hreg hn d τ hτ (ht b hb)).symm

/-- **The fibre volume of a section over a level is the reduced volume.** If, in
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`,
every point of the level `μ⁻¹(c)` is a `G`-translate of a point `s (a, b)` with `b ∈ V`, then the
integral over `V` of the absolute fibre volume density of `s` is the total Liouville volume
`|τ^r / r!|` of the reduced space `μ⁻¹(c) / G_c`. -/
theorem lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ
    (τ : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
    (hτ : letI := h.levelSubMulActionChartedSpace c hreg hn
      letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_levelSubMulAction hreg hn
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff τ =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ)
    (hV : IsOpen V)
    (hs : ∀ b ∈ V, ContMDiffAt 𝓘(ℝ, F' × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s (a, b))
    (hμs : ∀ b ∈ V, μ (s (a, b)) = c)
    (hinj : ∀ b ∈ V, ∀ b' ∈ V, ∀ g : G, g • s (a, b) = s (a, b') → b = b')
    (hsurj : ∀ x, μ x = c → ∃ g : G, ∃ b ∈ V, g • s (a, b) = x) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∫⁻ b in V, ENNReal.ofReal |σ.fiberVolumeDensity r s (a, b)| = τ.liouvilleMeasure r univ := by
  rw [h.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk hreg hn d τ hτ hV hs
    hμs hinj]
  congr 1
  refine eq_univ_of_forall fun y ↦ Quotient.inductionOn y fun z ↦ ?_
  obtain ⟨g, b, hb, hgb⟩ := hsurj z (h.mem_levelSubMulAction.1 z.property)
  -- The class of `z` is that of the point `s (a, b)` of the level.
  refine ⟨⟨s (a, b), h.mem_levelSubMulAction.2 (hμs b hb)⟩, ⟨b, hb, rfl⟩, ?_⟩
  exact (h.quotientMk_eq_quotientMk_iff_levelSubMulAction _ _).2 ⟨g⁻¹, by simp [← hgb]⟩

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
