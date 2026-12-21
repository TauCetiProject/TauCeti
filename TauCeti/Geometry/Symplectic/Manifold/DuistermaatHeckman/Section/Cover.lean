/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Duistermaat–Heckman density over a countable family of sections

Let a connected commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly on a
manifold `M` of dimension `2 (r + n)`, preserving a two-form `σ`, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Over the saturation of one section
`s : 𝔤* × ℝ^{2r} → M` of the moment map, whose slices `b ↦ s (c, b)` are read in manifolds `X_c`
with two-forms `τ_c` by maps `q_c`, the Duistermaat–Heckman measure has density `(2π)ⁿ` times the
volume `|τ_c^r / r!|` of the slice image
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`). A
single section rarely meets every orbit over a set of values: the reduced spaces need several
charts. This file glues countably many sections.

Let `s_i`, for `i` in a countable index type `ι`, be sections over open sets `U_i`, each with free
orbits and meeting every orbit at most once, and let `q_{i,c}`, given whenever the slice domain
`V_{i,c} = {b | (c, b) ∈ U_i}` is nonempty (so `X_c` may be empty at levels no section reaches),
read the slices of `s_i` in the same `X_c`, compatibly with the orbits: two slice points of the
level `c` have the same image in `X_c` exactly when they lie on the same orbit. This is the
situation of the reduced spaces `X_c = μ⁻¹(c) / G` with `q_{i,c} = π ∘ s_i (c, ·)` for the orbit
projection `π`. Then the Duistermaat–Heckman measure of the union of the saturations has density
`(2π)ⁿ` times the volume of the union of the slice images `⋃ᵢ q_{i,c}(V_{i,c})`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity`).
When the slice images cover every `X_c`, the Duistermaat–Heckman measure of the union of the
saturations has density `(2π)ⁿ` times the total volume of `X_c`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity_univ`).
This is the reduced-volume form of the density on the union of the saturations. For a proper
action and a nondegenerate `σ`, countably many sections whose saturations are exactly the free
points over an open set of values exist
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`).
Read in the reduced spaces `X_c = μ⁻¹(c) / G`, the statement becomes the theorem of Duistermaat
and Heckman that over values with free action the density of the Duistermaat–Heckman measure is
`(2π)ⁿ` times the reduced volume; that reading, a family of manifold structures on the reduced
spaces indexed by the values, is not set up here.

The saturations may overlap. They are measurable (`IsOpen.measurableSet_setOf_smul`: `G` is
σ-compact, as the image of its Lie algebra under the exponential) and `G`-invariant. For an
injection `e : ι → ℕ`, the sets `D_i = Sat_i ∖ ⋃_{e j < e i} Sat_j` (the disjointed sequence of the
saturations reindexed along `e`) are disjoint invariant measurable sets with the same union. The
part of `Sat_i` in `D_i` has density `(2π)ⁿ` times the volume of the image of the parameters `b`
with `s_i (c, b) ∈ D_i`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`
and `TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`). By the orbit
compatibility of the `q_{i,c}`, these images are disjoint for different `i` and together cover the
union of the slice images, so the densities add up.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity`:
  the Duistermaat–Heckman measure of the union of the saturations of countably many sections has
  density `(2π)ⁿ` times the volume of the union of the slice images.
* When the slice images cover each fibre:
  `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity_univ`:
  when the slice images cover every `X_c`, the Duistermaat–Heckman measure of the union of the
  saturations has density `(2π)ⁿ` times the total volume of `X_c`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and its proof).
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {n r : ℕ} {R : Fin n → E} {ι : Type*} [Countable ι]
  {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [I.Boundaryless] [T2Space G] in
/-- **The slice volumes over one level add up.** Let disjoint invariant measurable pieces `D i`,
the `i`-th contained in the saturation of `s_i`, cover the slice points of the level `c`. Then the
integrals of the fibre volume densities of the `s_i` over the parameters `b` with `s_i (c, b) ∈ D i`
add up to the volume of the union of the slice images in `X_c`. -/
private theorem tsum_lintegral_fiberVolumeDensity_eq [MeasurableSpace M] [BorelSpace M]
    [Fact (finrank ℝ E'' = 2 * r)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i, (LinearMap.toContinuousLinearMap (μ (s i p)) : StrongDual ℝ E) = p.1)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {c : StrongDual ℝ E}
    {τ : SmoothTwoForm J X} {q : ι → (Fin (2 * r) → ℝ) → X}
    (hq : ∀ i, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i) {b | (c, b) ∈ U i})
    (hqinj : ∀ i, InjOn (q i) {b | (c, b) ∈ U i})
    (hτ : ∀ i, ∀ b, (c, b) ∈ U i →
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s i (c, b)) σ.val b =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i) τ.val b)
    (horbit : ∀ i j b b', (c, b) ∈ U i → (c, b') ∈ U j →
      (q i b = q j b' ↔ ∃ g : G, g • s i (c, b) = s j (c, b')))
    {D : ι → Set M} (hD : ∀ i, MeasurableSet (D i)) (hDdisj : Pairwise (Disjoint on D))
    (hDG : ∀ i (g : G) x, g • x ∈ D i ↔ x ∈ D i)
    (hcov : ∀ i b, (c, b) ∈ U i → ∃ j, s i (c, b) ∈ D j)
    (hDsub : ∀ j, ∀ x ∈ D j, ∃ g : G, ∃ p ∈ U j, g • s j p = x) :
    ∑' i, ∫⁻ b in {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i},
        ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (c, b)| =
      τ.liouvilleMeasure r (⋃ i, q i '' {b | (c, b) ∈ U i}) := by
  have hVc (i : ι) : IsOpen {b | (c, b) ∈ U i} := (hU i).preimage (by fun_prop)
  have hE (i : ι) : MeasurableSet {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i} :=
    (hs i).continuousOn.measurableSet_setOf_mem_and_comp_mem (hU i).measurableSet (hD i)
      measurable_prodMk_left
  rw [tsum_congr fun i ↦ SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image
    (τ := τ) (hVc i) (hq i) (hqinj i) (hE i) (fun _ hb ↦ hb.1)
    (fun b hb ↦ ((hs i).contMDiffAt ((hU i).mem_nhds hb.1)).mdifferentiableAt (by simp))
    fun b hb ↦ hτ i b hb.1]
  have hsub (i : ι) : {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i} ⊆ {b | (c, b) ∈ U i} := fun _ hb ↦ hb.1
  -- Two slice points with the same image lie on one orbit, hence in the same piece.
  have hdisj : Pairwise (Disjoint on fun i ↦ q i '' {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i}) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    obtain ⟨k, hk⟩ := (horbit i j b b' hb.1 hb'.1).1 hbb'.symm
    exact Set.disjoint_left.1 (hDdisj hij) (hk ▸ (hDG i k _).2 hb.2) hb'.2
  rw [← measure_iUnion hdisj fun i ↦ (hE i).image_of_continuousOn_injOn
    ((hq i).continuousOn.mono (hsub i)) ((hqinj i).mono (hsub i))]
  refine congrArg _ (Subset.antisymm (iUnion_mono fun i ↦ image_mono (hsub i)) ?_)
  simp only [iUnion_subset_iff, image_subset_iff]
  intro i b hb
  -- A slice point lies in some piece `D j`, and the section `s j` reaches its orbit at the same
  -- level, since the moment map is invariant.
  obtain ⟨j, hj⟩ := hcov i b hb
  obtain ⟨k, ⟨c', b'⟩, hp', hkp⟩ := hDsub j _ hj
  have hc := congrArg (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) hkp
  simp only [h.apply_smul_eq, hμs j _ hp', hμs i _ hb] at hc
  subst hc
  exact mem_iUnion.2 ⟨j, b', ⟨hp', (hDG j k _).1 (by rwa [hkp])⟩,
    ((horbit i j b b' hb hp').2 ⟨k⁻¹, by rw [← hkp, inv_smul_smul]⟩).symm⟩

omit [I.Boundaryless] [T2Space G] in
/-- **The slice volumes over one level add up, for readings on nonempty slice domains.** The same
as `tsum_lintegral_fiberVolumeDensity_eq`, with the reading `q_i` given only when the slice domain
`{b | (c, b) ∈ U_i}` is nonempty, so that `X_c` may be empty when no section reaches the level
`c`. -/
private theorem tsum_lintegral_fiberVolumeDensity_eq_of_exists [MeasurableSpace M] [BorelSpace M]
    [Fact (finrank ℝ E'' = 2 * r)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i, (LinearMap.toContinuousLinearMap (μ (s i p)) : StrongDual ℝ E) = p.1)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {c : StrongDual ℝ E}
    {τ : SmoothTwoForm J X} {q : ∀ i, (∃ b, (c, b) ∈ U i) → (Fin (2 * r) → ℝ) → X}
    (hq : ∀ i hc, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i hc) {b | (c, b) ∈ U i})
    (hqinj : ∀ i hc, InjOn (q i hc) {b | (c, b) ∈ U i})
    (hτ : ∀ i b (hb : (c, b) ∈ U i),
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s i (c, b)) σ.val b =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i ⟨b, hb⟩) τ.val b)
    (horbit : ∀ i j b b' (hb : (c, b) ∈ U i) (hb' : (c, b') ∈ U j),
      (q i ⟨b, hb⟩ b = q j ⟨b', hb'⟩ b' ↔ ∃ g : G, g • s i (c, b) = s j (c, b')))
    {D : ι → Set M} (hD : ∀ i, MeasurableSet (D i)) (hDdisj : Pairwise (Disjoint on D))
    (hDG : ∀ i (g : G) x, g • x ∈ D i ↔ x ∈ D i)
    (hcov : ∀ i b, (c, b) ∈ U i → ∃ j, s i (c, b) ∈ D j)
    (hDsub : ∀ j, ∀ x ∈ D j, ∃ g : G, ∃ p ∈ U j, g • s j p = x) :
    ∑' i, ∫⁻ b in {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i},
        ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (c, b)| =
      τ.liouvilleMeasure r (⋃ i, ⋃ hc, q i hc '' {b | (c, b) ∈ U i}) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · -- Without points of `X`, no section reaches the level `c`.
    have hE (i : ι) : {b | (c, b) ∈ U i ∧ s i (c, b) ∈ D i} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ hX.elim (q i ⟨b, hb.1⟩ b)
    simp [hE, Set.eq_empty_of_isEmpty]
  classical
  -- Extend the readings by a constant to the indices with empty slice domain.
  set q' : ι → (Fin (2 * r) → ℝ) → X := fun i ↦
    if hc : ∃ b, (c, b) ∈ U i then q i hc else fun _ ↦ x₀
  have hq' (i : ι) (hc : ∃ b, (c, b) ∈ U i) : q' i = q i hc := by simp [q', hc]
  have hunion : ⋃ i, ⋃ hc, q i hc '' {b | (c, b) ∈ U i} = ⋃ i, q' i '' {b | (c, b) ∈ U i} := by
    refine iUnion_congr fun i ↦ Subset.antisymm (iUnion_subset fun hc ↦ (hq' i hc).symm ▸
      subset_rfl) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact mem_iUnion.2 ⟨⟨b, hb⟩, b, hb, by rw [hq' i ⟨b, hb⟩]⟩
  rw [hunion]
  exact tsum_lintegral_fiberVolumeDensity_eq h hU hs hμs
    (fun i b hb ↦ hq' i ⟨b, hb⟩ ▸ hq i ⟨b, hb⟩ b hb)
    (fun i b hb b' hb' ↦ by rw [hq' i ⟨b, hb⟩]; exact hqinj i _ hb hb')
    (fun i b hb ↦ by rw [hq' i ⟨b, hb⟩]; exact hτ i b hb)
    (fun i j b b' hb hb' ↦ by rw [hq' i ⟨b, hb⟩, hq' j ⟨b', hb'⟩]; exact horbit i j b b' hb hb')
    hD hDdisj hDG hcov hDsub

/-- **Disjoint pieces of the saturations of countably many sections.** If every element of `G` is
an exponential, the saturations `{g • s_i p | p ∈ U_i}` of maps continuous on open sets, indexed
by a countable type, contain disjoint measurable `G`-invariant sets `D_i` with the same union. For
an injection `e` of the indices into `ℕ`, `D_i` is the `e i`-th term of the disjointed sequence of
the saturations reindexed along `e`. -/
private theorem exists_pairwise_disjoint_subset_setOf_smul [ContinuousSMul G M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    (hU : ∀ i, IsOpen (U i)) (hs : ∀ i, ContinuousOn (s i) (U i))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g) :
    ∃ D : ι → Set M, (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧
      (∀ i (g : G) x, g • x ∈ D i ↔ x ∈ D i) ∧
      (∀ i, D i ⊆ {x | ∃ g : G, ∃ p ∈ U i, g • s i p = x}) ∧
      {x | ∃ i, ∃ g : G, ∃ p ∈ U i, g • s i p = x} = ⋃ i, D i := by
  -- Every element of `G` is an exponential, so `G` is a continuous image of `E`: σ-compact.
  have : SigmaCompactSpace G := isSigmaCompact_univ_iff.1 <| by
    rw [← Surjective.range_eq (f := mulInvariantExp (I := I) (G := G)) hexp, ← image_univ]
    exact isSigmaCompact_univ.image (contMDiff_mulInvariantExp (I := I) (G := G)).continuous
  set Sat : ι → Set M := fun i ↦ {x | ∃ g : G, ∃ p ∈ U i, g • s i p = x}
  have hSatG (i : ι) (g : G) (x : M) : g • x ∈ Sat i ↔ x ∈ Sat i :=
    ⟨fun ⟨g', p, hp, hx⟩ ↦ ⟨g⁻¹ * g', p, hp, by rw [mul_smul, hx, inv_smul_smul]⟩,
      fun ⟨g', p, hp, hx⟩ ↦ ⟨g * g', p, hp, by rw [mul_smul, hx]⟩⟩
  -- Reindex the saturations along an injection `e` into `ℕ`, with empty terms off its range.
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set S : ℕ → Set M := fun n ↦ ⋃ i, ⋃ (_ : e i = n), Sat i
  have hDsub (i : ι) : disjointed S (e i) ⊆ Sat i :=
    (disjointed_subset S (e i)).trans (iUnion₂_subset fun j hj ↦ he hj ▸ subset_rfl)
  refine ⟨fun i ↦ disjointed S (e i), fun i ↦ MeasurableSet.disjointed (fun n ↦
    .iUnion fun j ↦ .iUnion fun _ ↦ (hU j).measurableSet_setOf_smul (hs j)) (e i),
    (disjoint_disjointed S).comp_of_injective he, fun i g x ↦ ?_, hDsub, ?_⟩
  · simp only [S, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff, mem_iUnion,
      hSatG]
  refine Subset.antisymm ?_ (iUnion_subset fun i x hx ↦ ⟨i, hDsub i hx⟩)
  rintro x ⟨i, hx⟩
  have hx' : x ∈ ⋃ n, disjointed S n :=
    iUnion_disjointed (f := S) ▸ mem_iUnion.2 ⟨e i, mem_iUnion₂.2 ⟨i, rfl, hx⟩⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
  obtain ⟨j, rfl, -⟩ := mem_iUnion₂.1 (disjointed_subset S n hn)
  exact mem_iUnion.2 ⟨j, hn⟩

/-- **The Duistermaat–Heckman measure over countably many sections.** Let `s_i : 𝔤* × ℝ^{2r} → M`,
for `i` in a countable index type `ι`, be smooth sections of the moment map over open sets `U_i`,
as in `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`.
For each level `c` let maps `q_{i,c} : ℝ^{2r} → X_c` into a manifold of dimension `2 r` with a
two-form `τ_c`, given whenever the slice domain `V_{i,c} = {b | (c, b) ∈ U_i}` is nonempty (so
`X_c` may be empty at levels no section reaches) and differentiable on it, read the slices of `s_i`
(they pull `σ` and `τ_c` back to the same form), compatibly with the orbits: `q_{i,c} b` and
`q_{j,c} b'` agree exactly when `s_i (c, b)` and `s_j (c, b')` lie on the same orbit, as for the
reduced spaces `μ⁻¹(c) / G`. Then the pushforward along the moment map of the Liouville measure of
the union of the saturations `{g • s_i p | p ∈ U_i}` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue
measure with density `(2π)ⁿ |τ_c^r / r!|(⋃ᵢ q_{i,c}(V_{i,c}))` at `c = ∑ⱼ aⱼ Bⱼ`. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i, (LinearMap.toContinuousLinearMap (μ (s i p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ i, ∀ p ∈ U i, MulAction.stabilizer G (s i p) = ⊥)
    (hinj : ∀ i, ∀ p ∈ U i, ∀ p' ∈ U i, ∀ g : G, g • s i p = s i p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)]
    {τ : ∀ c, SmoothTwoForm J (X c)}
    {q : ∀ i c, (∃ b, (c, b) ∈ U i) → (Fin (2 * r) → ℝ) → X c}
    (hq : ∀ i c hc, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i c hc) {b | (c, b) ∈ U i})
    (hτ : ∀ i p (hp : p ∈ U i),
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s i (p.1, b)) σ.val p.2 =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i p.1 ⟨p.2, hp⟩) (τ p.1).val p.2)
    (horbit : ∀ i j c b b' (hb : (c, b) ∈ U i) (hb' : (c, b') ∈ U j),
      (q i c ⟨b, hb⟩ b = q j c ⟨b', hb'⟩ b' ↔ ∃ g : G, g • s i (c, b) = s j (c, b'))) :
    ((σ.liouvilleMeasure N).restrict {x | ∃ i, ∃ g : G, ∃ p ∈ U i, g • s i p = x}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          (τ (∑ j, a j • B j)).liouvilleMeasure r
            (⋃ i, ⋃ hc, q i (∑ j, a j • B j) hc '' {b | (∑ j, a j • B j, b) ∈ U i})).map
          fun a ↦ ∑ j, a j • B j := by
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  have hL : Continuous L := by fun_prop
  set μ' : M → StrongDual ℝ E := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)
  have hμ' : Measurable μ' := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := 𝓘(ℝ, E')) (n := ∞)).continuous⟩
  -- Disjoint invariant measurable pieces `D i` of the saturations with the same union.
  obtain ⟨D, hD, hDdisj, hDG, hDsub, hunion⟩ :=
    exists_pairwise_disjoint_subset_setOf_smul hU (fun i ↦ (hs i).continuousOn) hexp
  -- Each `q_{i,c}` is injective on its slice domain, since `s_i` meets every orbit at most once.
  have hqinj (i : ι) (c : StrongDual ℝ E) (hc) : InjOn (q i c hc) {b | (c, b) ∈ U i} :=
    fun b hb b' hb' hbb' ↦ ((horbit i i c b b' hb hb').1 hbb').elim fun g hg ↦
      congrArg Prod.snd (hinj i _ hb _ hb' g hg)
  -- At each level the densities of the pieces add up to the volume of the union of slice images.
  have hpoint (a : Fin n → ℝ) : ∑' i, ∫⁻ b in {b | (L a, b) ∈ U i ∧ s i (L a, b) ∈ D i},
      ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (L a, b)| =
        (τ (L a)).liouvilleMeasure r (⋃ i, ⋃ hc, q i (L a) hc '' {b | (L a, b) ∈ U i}) :=
    tsum_lintegral_fiberVolumeDensity_eq_of_exists (τ := τ (L a)) h hU hs hμs
      (fun i ↦ hq i (L a)) (fun i ↦ hqinj i (L a)) (fun i b hb ↦ hτ i (L a, b) hb)
      (fun i j ↦ horbit i j (L a)) hD hDdisj hDG
      (fun i b hb ↦ mem_iUnion.1 (hunion ▸ ⟨i, 1, _, hb, one_smul _ _⟩ : s i (L a, b) ∈ ⋃ j, D j))
      fun j _ hx ↦ hDsub j hx
  ext T hT
  have hLT : MeasurableSet (L ⁻¹' T) := hL.measurable hT
  -- Both sides are images under `L` of scaled weighted Lebesgue measures; evaluate them on `T`.
  have heval (g : (Fin n → ℝ) → ENNReal) :
      (ENNReal.ofReal (2 * Real.pi) ^ n • (volume.withDensity g).map L) T =
        ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in L ⁻¹' T, g a := by
    rw [smul_apply, Measure.map_apply hL.measurable hT, withDensity_apply _ hLT, smul_eq_mul]
  have hterm (i : ι) : (σ.liouvilleMeasure N).restrict (D i) (μ' ⁻¹' T) =
      ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in L ⁻¹' T, ∫⁻ b in
        {b | (L a, b) ∈ U i ∧ s i (L a, b) ∈ D i},
          ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (L a, b)| := by
    have hi := h.map_liouvilleMeasure_restrict_inter_eq_withDensity B (hU i) (hs i)
      (hμs i) (hfree i) (hinj i) hexp hRB hper hlat hN (hD i) fun g x hx ↦ (hDG i g x).2 hx
    rw [inter_eq_right.2 (hDsub i)] at hi
    rw [← Measure.map_apply hμ' hT, hi, heval]
  -- The disjoint pieces add up, and so do their densities.
  rw [Measure.map_apply hμ' hT, hunion,
    Measure.restrict_iUnion_apply hDdisj hD (hμ' hT), tsum_congr hterm,
    ENNReal.tsum_mul_left, ← lintegral_tsum fun i ↦
      (SmoothTwoForm.aemeasurable_setLIntegral_fiberVolumeDensity σ B (hU i)
        ((hs i).of_le (by simp)) (hD i)).restrict, heval]
  exact congrArg _ (setLIntegral_congr_fun hLT fun a _ ↦ hpoint a)

/-- **The Duistermaat–Heckman density over a cover of the slice spaces is `(2π)ⁿ` times their
volume.** In the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity`,
suppose that the slice images cover every `X_c`, as when the sections chart the reduced spaces
`μ⁻¹(c) / G` (empty at the levels no section reaches). Then the pushforward along the moment map
of the Liouville measure of the union of the saturations is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of
Lebesgue measure with density `(2π)ⁿ` times the total volume `|τ_c^r / r!|(X_c)` at
`c = ∑ⱼ aⱼ Bⱼ`. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_iUnion_eq_withDensity_univ
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i, (LinearMap.toContinuousLinearMap (μ (s i p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ i, ∀ p ∈ U i, MulAction.stabilizer G (s i p) = ⊥)
    (hinj : ∀ i, ∀ p ∈ U i, ∀ p' ∈ U i, ∀ g : G, g • s i p = s i p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)]
    {τ : ∀ c, SmoothTwoForm J (X c)}
    {q : ∀ i c, (∃ b, (c, b) ∈ U i) → (Fin (2 * r) → ℝ) → X c}
    (hq : ∀ i c hc, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i c hc) {b | (c, b) ∈ U i})
    (hτ : ∀ i p (hp : p ∈ U i),
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s i (p.1, b)) σ.val p.2 =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q i p.1 ⟨p.2, hp⟩) (τ p.1).val p.2)
    (horbit : ∀ i j c b b' (hb : (c, b) ∈ U i) (hb' : (c, b') ∈ U j),
      (q i c ⟨b, hb⟩ b = q j c ⟨b', hb'⟩ b' ↔ ∃ g : G, g • s i (c, b) = s j (c, b')))
    (hcover : ∀ c (y : X c), ∃ i b, ∃ hb : (c, b) ∈ U i, q i c ⟨b, hb⟩ b = y) :
    ((σ.liouvilleMeasure N).restrict {x | ∃ i, ∃ g : G, ∃ p ∈ U i, g • s i p = x}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          (τ (∑ j, a j • B j)).liouvilleMeasure r univ).map fun a ↦ ∑ j, a j • B j := by
  rw [h.map_liouvilleMeasure_restrict_iUnion_eq_withDensity B hU hs hμs hfree hinj hexp hRB hper
    hlat hN hq hτ horbit]
  congr 3
  funext a
  refine congrArg _ (eq_univ_of_forall fun y ↦ ?_)
  obtain ⟨i, b, hb, rfl⟩ := hcover _ y
  exact mem_iUnion₂.2 ⟨i, ⟨b, hb⟩, b, hb, rfl⟩

end TauCeti
