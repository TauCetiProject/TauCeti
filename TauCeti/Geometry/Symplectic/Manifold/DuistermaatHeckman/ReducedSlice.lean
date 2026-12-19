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
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_comp_eq`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`). Hence, for
  `s : F' × ℝ^{2r} → M` smooth at the points `(a, b)`, `b ∈ V`, of an open set `V`, with
  `μ (s (a, b)) = c`, the classes of the points `s (a, b)` form a map `q : ℝ^{2r} → Z / G_c`,
  differentiable on `V`, which pulls `τ` back to the form that the slice pulls `σ` back to
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mdifferentiableOn_mpullback_eq_quotientMk`).
* **The fibre volume is the reduced volume of the slice.** Suppose moreover that no element of
  `G` carries one point `s (a, b)` to another. Then for every measurable `S ⊆ V` the integral over
  `S` of the absolute fibre volume density `|J(a, b)|` of `s`
  (`TauCeti.SmoothTwoForm.fiberVolumeDensity`) is the Liouville volume `|τ^r / r!|` of the image
  of `s (a, S)` in `Z / G_c`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`).
* **The whole reduced space.** For countably many such maps `s_i` and measurable sets
  `S_i ⊆ V_i` such that every point of the level lies on the orbit of a point `s_i (a, b)`,
  `b ∈ S_i`, for exactly one `i`, the integrals of `|J_i(a, ·)|` over the `S_i` add up to the
  total reduced volume `|τ^r / r!|(Z / G_c)`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.tsum_lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`).
  For one slice meeting every orbit of the level this is
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`.

Two points of the level have the same image in `Z / G_c` exactly when they lie in one `G`-orbit
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_levelSubMulAction`),
so the readings `π ∘ s_i (a, ·)` of several sections are compatible with their orbits. For a
Hamiltonian torus action,
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq` writes the
Duistermaat–Heckman measure of the saturation of a section as `(2π)ⁿ` times the image of
`|J(a, b)| da db`; the results here identify the integral of `|J(a, ·)|` over each level with a
volume of the actual reduced space. The countable sum is the form needed over a set of free
values, which a single section does not cover: there the moment map has countably many families
of sections through free orbits
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`),
and removing from each saturation those of its predecessors leaves Borel sets of parameters of the
kind above.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:

* `exists_mdifferentiableOn_mpullback_eq_quotientMk`: a slice of the level, read in the reduced
  space.
* `lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_quotientMk`: the fibre volume of a
  section over a measurable set of parameters of the level is the reduced Liouville volume of its
  slice.
* `tsum_lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`: for countably many slices meeting
  every orbit of the level exactly once, the fibre volumes add up to the total reduced Liouville
  volume.
* `lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ`: the case of one slice meeting every
  orbit of the level.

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

variable {r : ℕ} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {s : F' × (Fin (2 * r) → ℝ) → M} {a : F'} {V : Set (Fin (2 * r) → ℝ)}

/-- **A slice of the level read in the reduced space.** Let `τ` be a two-form on the reduced space
`μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced symplectic form, and let
`s : F' × ℝ^{2r} → M` be smooth at the points `(a, b)` with `b` in an open set `V`, with values
`s (a, b)` in the level `μ⁻¹(c)`. Then there is a map `q : ℝ^{2r} → μ⁻¹(c) / G_c`, differentiable
on `V`, sending each `b ∈ V` to the class of `s (a, b)` and pulling `τ` back to the form that the
slice `b ↦ s (a, b)` pulls `σ` back to. -/
theorem exists_mdifferentiableOn_mpullback_eq_quotientMk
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
    (hμs : ∀ b ∈ V, μ (s (a, b)) = c) [Nonempty (h.levelSubMulAction c)] :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ∃ q : (Fin (2 * r) → ℝ) →
        MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c),
      MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          q V ∧
        (∀ b ∈ V, ∀ z : h.levelSubMulAction c, (z : M) = s (a, b) → q b = Quotient.mk _ z) ∧
        ∀ b ∈ V, TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (a, b)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ)
            𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) q τ.val b := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hπ := (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
  classical
  -- The slice as a map into the level, extended by an arbitrary point of the level where it
  -- leaves the level.
  let t : (Fin (2 * r) → ℝ) → h.levelSubMulAction c := fun b ↦
    if hb : μ (s (a, b)) = c then ⟨s (a, b), h.mem_levelSubMulAction.2 hb⟩
    else Classical.ofNonempty
  have hts (b : Fin (2 * r) → ℝ) (hb : b ∈ V) : (t b : M) = s (a, b) := by
    simp [t, hμs b hb]
  -- Near each point of `V`, the slice and `t` agree as maps into `M`.
  have heq (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      Subtype.val ∘ t =ᶠ[𝓝 b] fun b' ↦ s (a, b') :=
    Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ hts b' hb'
  have ht (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (Subtype.val ∘ t) b :=
    ((hs b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)
      |>.congr_of_eventuallyEq (heq b hb)
  refine ⟨Quotient.mk _ ∘ t, fun b hb ↦ ((hπ _).comp b (hemb.contMDiffAt_iff_comp.2 (ht b hb))
    |>.mdifferentiableAt (by simp) |>.mdifferentiableWithinAt),
    fun b hb z hz ↦ congrArg _ (Subtype.ext ((hts b hb).trans hz.symm)), fun b hb ↦ ?_⟩
  rw [← (heq b hb).mpullback_eq]
  exact (h.mpullback_quotientMk_comp_eq hreg hn d τ hτ (ht b hb)).symm

variable [SecondCountableTopology M]
  [Fact (finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) = 2 * r)]
  [MeasurableSpace (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))]
  [BorelSpace (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))]

/-- **The fibre volume of a section over a level is the reduced volume of its slice.** Let `τ`
be a two-form on the reduced space `μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced
symplectic form, and let `s : F' × ℝ^{2r} → M` be smooth at the points `(a, b)` with `b` in an
open set `V`, with values `s (a, b)` in the level `μ⁻¹(c)`, no two of which lie in one `G`-orbit.
Then for every measurable `S ⊆ V` the integral over `S` of the absolute value of the fibre volume
density of `s` is the Liouville volume `|τ^r / r!|` of the image in the reduced space of the slice
`s (a, S)`. -/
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
    (hinj : ∀ b ∈ V, ∀ b' ∈ V, ∀ g : G, g • s (a, b) = s (a, b') → b = b')
    {S : Set (Fin (2 * r) → ℝ)} (hS : MeasurableSet S) (hSV : S ⊆ V) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∫⁻ b in S, ENNReal.ofReal |σ.fiberVolumeDensity r s (a, b)| =
      τ.liouvilleMeasure r
        (Quotient.mk _ '' (Subtype.val ⁻¹' ((fun b ↦ s (a, b)) '' S))) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := h.properSMul_levelSubMulAction (c := c)
  rcases V.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp [subset_empty_iff.1 hSV]
  have : Nonempty (h.levelSubMulAction c) := ⟨⟨_, h.mem_levelSubMulAction.2 (hμs b₀ hb₀)⟩⟩
  obtain ⟨q, hq, hqs, hqτ⟩ := h.exists_mdifferentiableOn_mpullback_eq_quotientMk hreg hn d τ hτ hV
    hs hμs
  have himage : q '' S = Quotient.mk _ '' (Subtype.val ⁻¹' ((fun b ↦ s (a, b)) '' S)) := by
    refine Subset.antisymm (image_subset_iff.2 fun b hb ↦ ⟨⟨s (a, b),
      h.mem_levelSubMulAction.2 (hμs b (hSV hb))⟩, ⟨b, hb, rfl⟩, (hqs b (hSV hb) _ rfl).symm⟩) ?_
    rintro _ ⟨z, ⟨b, hb, hbz⟩, rfl⟩
    exact ⟨b, hb, hqs b (hSV hb) z hbz.symm⟩
  rw [← himage]
  refine SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV
    (fun b hb ↦ (hs b hb).mdifferentiableAt (by simp)) hq (fun b hb b' hb' hbb' ↦ ?_) hqτ hS hSV
  -- Two points of the slice with the same class lie in one `G`-orbit.
  rw [hqs b hb ⟨s (a, b), h.mem_levelSubMulAction.2 (hμs b hb)⟩ rfl,
    hqs b' hb' ⟨s (a, b'), h.mem_levelSubMulAction.2 (hμs b' hb')⟩ rfl] at hbb'
  obtain ⟨g, hg⟩ := (h.quotientMk_eq_quotientMk_iff_levelSubMulAction _ _).1 hbb'
  exact (hinj b' hb' b hb g hg).symm

/-- **The reduced volume as a countable sum of slice volumes.** Let `τ` be a two-form on the
reduced space `μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced symplectic form, and let
`s_i : F' × ℝ^{2r} → M`, for `i` in a countable type, be smooth at the points `(a, b)` with `b` in
open sets `V_i`, with values in the level `μ⁻¹(c)`, no two of which lie in one `G`-orbit. Let
measurable sets `S_i ⊆ V_i` be such that every point of the level lies on the orbit of a point
`s_i (a, b)`, `b ∈ S_i`, for exactly one `i`. Then the integrals over the `S_i` of the absolute
fibre volume densities of the `s_i` add up to the total Liouville volume `|τ^r / r!|` of the
reduced space. -/
theorem tsum_lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ {ι : Type*} [Countable ι]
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
    {s : ι → F' × (Fin (2 * r) → ℝ) → M} {V S : ι → Set (Fin (2 * r) → ℝ)}
    (hV : ∀ i, IsOpen (V i))
    (hs : ∀ i, ∀ b ∈ V i, ContMDiffAt 𝓘(ℝ, F' × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (a, b))
    (hμs : ∀ i, ∀ b ∈ V i, μ (s i (a, b)) = c)
    (hinj : ∀ i, ∀ b ∈ V i, ∀ b' ∈ V i, ∀ g : G, g • s i (a, b) = s i (a, b') → b = b')
    (hS : ∀ i, MeasurableSet (S i)) (hSV : ∀ i, S i ⊆ V i)
    (hdisj : ∀ i j, ∀ b ∈ S i, ∀ b' ∈ S j, ∀ g : G, g • s i (a, b) = s j (a, b') → i = j)
    (hcover : ∀ x, μ x = c → ∃ i, ∃ b ∈ S i, ∃ g : G, g • s i (a, b) = x) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∑' i, ∫⁻ b in S i, ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (a, b)| =
      τ.liouvilleMeasure r univ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := h.properSMul_levelSubMulAction (c := c)
  rcases isEmpty_or_nonempty (h.levelSubMulAction c) with hZ | hZ
  · -- On an empty level every `S_i` is empty, and so is the reduced space.
    have hSe (i : ι) : S i = ∅ := eq_empty_of_forall_notMem fun b hb ↦
      hZ.false ⟨s i (a, b), h.mem_levelSubMulAction.2 (hμs i b (hSV i hb))⟩
    have : IsEmpty (MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)) :=
      ⟨fun y ↦ Quotient.inductionOn y hZ.false⟩
    simp [hSe, univ_eq_empty_iff.2 this]
  -- Read each slice in the reduced space.
  choose q hq hqs hqτ using fun i ↦
    h.exists_mdifferentiableOn_mpullback_eq_quotientMk hreg hn d τ hτ (hV i) (hs i) (hμs i)
  -- Two slice points have the same class exactly when they lie in one `G`-orbit.
  have hqeq (i j : ι) {b b' : Fin (2 * r) → ℝ} (hb : b ∈ V i) (hb' : b' ∈ V j) :
      q i b = q j b' ↔ ∃ g : G, g • s j (a, b') = s i (a, b) := by
    rw [hqs i b hb ⟨s i (a, b), h.mem_levelSubMulAction.2 (hμs i b hb)⟩ rfl,
      hqs j b' hb' ⟨s j (a, b'), h.mem_levelSubMulAction.2 (hμs j b' hb')⟩ rfl]
    exact h.quotientMk_eq_quotientMk_iff_levelSubMulAction _ _
  have hqinj (i : ι) : InjOn (q i) (V i) := fun b hb b' hb' hbb' ↦ by
    obtain ⟨g, hg⟩ := (hqeq i i hb hb').1 hbb'
    exact (hinj i b' hb' b hb g hg).symm
  have hqS (i : ι) : MeasurableSet (q i '' S i) :=
    (hS i).image_of_continuousOn_injOn ((hq i).continuousOn.mono (hSV i)) ((hqinj i).mono (hSV i))
  rw [tsum_congr fun i ↦ SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image
    (hV i) (fun b hb ↦ (hs i b hb).mdifferentiableAt (by simp)) (hq i) (hqinj i) (hqτ i) (hS i)
    (hSV i), ← measure_iUnion (fun i j hij ↦ disjoint_left.2 ?_) hqS]
  · -- Every class of the level is that of a slice point.
    refine congrArg _ (eq_univ_of_forall fun y ↦ Quotient.inductionOn y fun z ↦ ?_)
    obtain ⟨i, b, hb, g, hgb⟩ := hcover z (h.mem_levelSubMulAction.1 z.property)
    refine mem_iUnion.2 ⟨i, b, hb, (hqs i b (hSV i hb)
      ⟨s i (a, b), h.mem_levelSubMulAction.2 (hμs i b (hSV i hb))⟩ rfl).trans ?_⟩
    exact (h.quotientMk_eq_quotientMk_iff_levelSubMulAction _ _).2 ⟨g⁻¹, by simp [← hgb]⟩
  · -- Slice points of different families lie in different orbits.
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    obtain ⟨g, hg⟩ := (hqeq j i (hSV j hb') (hSV i hb)).1 hbb'
    exact hij (hdisj i j b hb b' hb' g hg)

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
  simpa using h.tsum_lintegral_fiberVolumeDensity_eq_liouvilleMeasure_univ hreg hn d τ hτ
    (ι := Unit) (s := fun _ ↦ s) (V := fun _ ↦ V) (S := fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hs)
    (fun _ ↦ hμs) (fun _ ↦ hinj) (fun _ ↦ hV.measurableSet) (fun _ ↦ subset_rfl)
    (fun _ _ _ _ _ _ _ _ ↦ rfl) fun x hx ↦
      let ⟨g, b, hb, hgb⟩ := hsurj x hx
      ⟨(), b, hb, g, hgb⟩

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
