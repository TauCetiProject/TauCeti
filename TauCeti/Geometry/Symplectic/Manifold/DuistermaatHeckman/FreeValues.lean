/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section.Family
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# The Duistermaat–Heckman density over free values

Let a connected commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly and
properly on a second-countable manifold `M` of dimension `2 (r + n)` with Hamiltonian torus data
`(σ, μ)` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), `σ` nondegenerate, and let `C ⊆ 𝔤*` be an
open set of values over which the action is free. This file proves the theorem of Duistermaat and
Heckman that over `C` the Duistermaat–Heckman measure `μ_* |σ^(r + n) / (r + n)!|` has density
`(2π)ⁿ vol(μ⁻¹(c) / G)` with respect to Lebesgue measure normalized by the weight lattice
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_withDensity`):
there is a density `v` on `𝔤*`, vanishing off `C`, with

`μ_* (|σ^(r + n) / (r + n)!| restricted to μ⁻¹(C)) = (2π)ⁿ v(c) dc`,

and `v(c)` is the total Liouville volume `|τ^r / r!|(X)` of every *model* `(X, τ, π)` of the
reduced space at `c ∈ C`: a manifold `X` of dimension `2 r` with a two-form `τ` and a map
`π : M → X` that is onto from the level `μ⁻¹(c)`, identifies two points of the level exactly when
they lie in one orbit, is open on the level, and pulls `τ` back to `σ` along every smooth map into
the level. The reduced space `μ⁻¹(c) / G` with its reduced form and the orbit projection is the
model case.

**The proof.** Countably many smooth families of sections `s_y` of `μ` over open sets
`U_y ⊆ C × ℝ^{2r}`, landing in free orbits and meeting each orbit at most once, have open
saturations `O_y` sweeping out `μ⁻¹(C)`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`).
Ordering them and removing from each saturation the earlier ones gives pairwise disjoint invariant
Borel pieces `D_y ⊆ O_y` covering `μ⁻¹(C)`. On each piece, angle coordinates compute the
Duistermaat–Heckman measure of `D_y` as `(2π)ⁿ` times the integral, over the slice of the level
`c` lying in `D_y`, of the absolute fibre volume density of `s_y`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`).
In a model of the reduced space at `c`, the images of the pieces are the disjointified images of
the saturations, open sets by assumption, so they are Borel, pairwise disjoint and cover `X`, and
on each of them the slice integral is their Liouville volume
(`TauCeti.SmoothTwoForm.map_withDensity_fiberVolumeDensity_eq_liouvilleMeasure_restrict_image`).
Summing over the pieces gives `v(c) = |τ^r / r!|(X)`.

Together with the polynomial dependence of the reduced volumes on `c`
(`exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), this is the polynomiality of the Duistermaat–Heckman density
over chambers of free regular values.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_withDensity`:
  over an open set of free values, the Duistermaat–Heckman measure has density `(2π)ⁿ` times the
  volume of the reduced space.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 30.3 and its proof.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {n r : ℕ} {R : Fin n → E} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **A slice integral is a volume in a model of the reduced space.** Let `s` be a family of
sections of `μ` over an open set `U`, meeting each orbit at most once, and let `π : M → X` pull a
two-form `τ` back to `σ` along smooth maps into the level `μ⁻¹(c)` and identify two points of the
level only if they lie in one orbit. Let `Q ⊆ X` be a measurable set of classes of slice points
such that a slice point `s (c, b)` lies in `D` exactly when its class lies in `Q`. Then the
integral of the absolute fibre volume density of `s` over the parameters `b` with `s (c, b) ∈ D`
is the Liouville volume `|τ^r / r!|(Q)`. -/
private theorem lintegral_setOf_mem_eq_liouvilleMeasure [Fact (finrank ℝ E'' = 2 * r)]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {τ : SmoothTwoForm J X} {π : M → X}
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {c : StrongDual ℝ E} {D : Set M} {Q : Set X}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hπ : ∀ x y, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = c → π x = π y →
        ∃ g : G, g • x = y)
    (hπτ : ∀ (t : (Fin (2 * r) → ℝ) → M) (b : Fin (2 * r) → ℝ),
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ t b →
      (∀ᶠ b' in 𝓝 b, (LinearMap.toContinuousLinearMap (μ (t b')) : StrongDual ℝ E) = c) →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') t σ.val b)
    (hQ : MeasurableSet Q) (hQD : ∀ b, (c, b) ∈ U → (π (s (c, b)) ∈ Q ↔ s (c, b) ∈ D))
    (hQs : ∀ z ∈ Q, ∃ b, (c, b) ∈ U ∧ π (s (c, b)) = z) :
    ∫⁻ b in {b | (c, b) ∈ U ∧ s (c, b) ∈ D}, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
      τ.liouvilleMeasure r Q := by
  set V := {b : Fin (2 * r) → ℝ | (c, b) ∈ U}
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hsV (b : Fin (2 * r) → ℝ) (hb : b ∈ V) : ContMDiffAt 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ))
      𝓘(ℝ, E') ∞ s (c, b) := hs.contMDiffAt (hU.mem_nhds hb)
  -- Along the slice through each of its points, `π` reads `σ` as `τ`.
  have hread (b : Fin (2 * r) → ℝ) (hb : b ∈ V) := hπτ (fun b ↦ s (c, b)) b
    ((hsV b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)
    (Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ hμs _ hb')
  have hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ fun b ↦ s (c, b)) V :=
    fun b hb ↦ (hread b hb).1.mdifferentiableWithinAt
  have hqinj : InjOn (π ∘ fun b ↦ s (c, b)) V := fun b hb b' hb' hbb' ↦ by
    obtain ⟨g, hg⟩ := hπ _ _ (hμs _ hb) (hμs _ hb') hbb'
    exact congrArg Prod.snd (hinj _ hb _ hb' g hg)
  have hmap := SmoothTwoForm.map_withDensity_fiberVolumeDensity_eq_liouvilleMeasure_restrict_image
    hV (fun b hb ↦ (hsV b hb).mdifferentiableAt (by simp)) hq hqinj fun b hb ↦ (hread b hb).2.symm
  have hΦ : AEMeasurable (π ∘ fun b ↦ s (c, b)) ((volume.restrict V).withDensity fun b ↦
      ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)|) :=
    (hq.continuousOn.aemeasurable hV.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have key := congrArg (fun ν : Measure X ↦ ν Q) hmap
  rw [Measure.map_apply_of_aemeasurable hΦ hQ, withDensity_apply' _ _,
    Measure.restrict_restrict' hV.measurableSet, Measure.restrict_apply hQ,
    (inter_eq_left (s := Q)).2 fun z hz ↦ ?_] at key
  · convert key using 3
    ext b
    exact ⟨fun hb ↦ ⟨(hQD b hb.1).2 hb.2, hb.1⟩, fun hb ↦ ⟨hb.2, (hQD b hb.2).1 hb.1⟩⟩
  · obtain ⟨b, hb, rfl⟩ := hQs z hz
    exact ⟨b, hb, rfl⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [T2Space G] [TopologicalSpace M] in
/-- A saturation `{g • s p | p ∈ U}` is `G`-invariant. -/
private theorem smul_mem_setOf_exists_smul_iff {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    (g : G) (x : M) :
    g • x ∈ {z | ∃ g : G, ∃ p ∈ U, g • s p = z} ↔ x ∈ {z | ∃ g : G, ∃ p ∈ U, g • s p = z} := by
  refine ⟨?_, fun ⟨g', p, hp, hx⟩ ↦ ⟨g * g', p, hp, by rw [mul_smul, hx]⟩⟩
  rintro ⟨g', p, hp, hx⟩
  exact ⟨g⁻¹ * g', p, hp, by rw [mul_smul, hx, inv_smul_smul]⟩

/-- Reindexing a family of sets along an injection `e` into `ℕ`: the union of the members with
index `e y` is the member at `y`. -/
private theorem iUnion_eq_eq {ι α : Type*} {e : ι → ℕ} (he : Injective e) (S : ι → Set α)
    (y : ι) : ⋃ (y' : ι) (_ : e y' = e y), S y' = S y := by
  ext z
  simp only [mem_iUnion]
  exact ⟨fun ⟨y', hy', hz⟩ ↦ he hy' ▸ hz, fun hz ↦ ⟨y, rfl, hz⟩⟩

/-- Disjointing a family of sets reindexed along an injection `e` into `ℕ` keeps its union. -/
private theorem iUnion_disjointed_iUnion_eq {ι α : Type*} {e : ι → ℕ} (he : Injective e)
    (S : ι → Set α) :
    ⋃ y, disjointed (fun k ↦ ⋃ (y' : ι) (_ : e y' = k), S y') (e y) = ⋃ y, S y := by
  refine subset_antisymm (iUnion_mono fun y ↦ iUnion_eq_eq he S y ▸ disjointed_subset _ _)
    fun x hx ↦ ?_
  have hxO : x ∈ ⋃ k, ⋃ (y' : ι) (_ : e y' = k), S y' := by
    obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e y, by rwa [iUnion_eq_eq he]⟩
  rw [← iUnion_disjointed] at hxO
  obtain ⟨k, hk⟩ := mem_iUnion.1 hxO
  obtain ⟨y, rfl, -⟩ : ∃ y : ι, ∃ _ : e y = k, x ∈ S y := by
    simpa only [mem_iUnion] using disjointed_subset _ k hk
  exact mem_iUnion.2 ⟨y, hk⟩

/-- **The Duistermaat–Heckman measure of a disjoint union of invariant pieces of saturations.**
For countably many families of sections `s y` of `μ` and pairwise disjoint measurable invariant
sets `D y` inside their saturations, the Duistermaat–Heckman measure of `⋃ y, D y` has density
`(2π)ⁿ` times the sum over `y` of the slice integrals of the fibre volume density of `s y` over
`D y`. -/
private theorem map_liouvilleMeasure_restrict_iUnion_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {ι : Type*} [Countable ι]
    {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ y, IsOpen (U y))
    (hs : ∀ y, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s y) (U y))
    (hμs : ∀ y, ∀ p ∈ U y,
      (LinearMap.toContinuousLinearMap (μ (s y p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ y, ∀ p ∈ U y, MulAction.stabilizer G (s y p) = ⊥)
    (hinj : ∀ y, ∀ p ∈ U y, ∀ p' ∈ U y, ∀ g : G, g • s y p = s y p' → p = p')
    {D : ι → Set M} (hD : ∀ y, MeasurableSet (D y))
    (hDG : ∀ y (g : G) (x : M), g • x ∈ D y ↔ x ∈ D y)
    (hDs : ∀ y, D y ⊆ {x | ∃ g : G, ∃ p ∈ U y, g • s y p = x})
    (hdisj : Pairwise (Disjoint on D)) :
    ((σ.liouvilleMeasure N).restrict (⋃ y, D y)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦ ∑' y,
          ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U y ∧ s y (∑ j, a j • B j, b) ∈ D y},
            ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (∑ j, a j • B j, b)|).map
          fun a ↦ ∑ j, a j • B j := by
  have hμm : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hL : Continuous fun a : Fin n → ℝ ↦ ∑ j, a j • B j := by fun_prop
  ext A hA
  rw [Measure.map_apply hμm hA, Measure.restrict_apply (hμm hA), smul_apply, smul_eq_mul,
    Measure.map_apply hL.measurable hA, withDensity_apply _ (hL.measurable hA), inter_iUnion,
    measure_iUnion (fun y y' hyy' ↦ (hdisj hyy').mono inter_subset_right inter_subset_right)
      fun y ↦ (hμm hA).inter (hD y), lintegral_tsum fun y ↦ ?_, ← ENNReal.tsum_mul_left]
  · -- Each piece is computed in the angle coordinates of its family of sections.
    refine tsum_congr fun y ↦ ?_
    have key := congrArg (fun ν : Measure (StrongDual ℝ E) ↦ ν A)
      (h.map_liouvilleMeasure_restrict_inter_eq_withDensity B (hU y) (hs y) (hμs y) (hfree y)
        (hinj y) hexp hRB hper hlat hN (hD y) (hDG y))
    rwa [inter_eq_right.2 (hDs y), Measure.map_apply hμm hA, Measure.restrict_apply (hμm hA),
      smul_apply, smul_eq_mul, Measure.map_apply hL.measurable hA,
      withDensity_apply _ (hL.measurable hA)] at key
  · exact (aemeasurable_lintegral_fiberVolumeDensity B (hU y) (hs y) (hD y)).restrict

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **The slice integrals over the disjointed saturations add up to the reduced volume.** Order
countably many families of sections `s y` of `μ`, with open saturations `O_y` covering the level
`μ⁻¹(c)`, by an injection `e` into `ℕ`, and let `D_y` be `O_y` minus the earlier saturations. In a
model `(X, τ, π)` of the reduced space at `c`, the slice integrals of the fibre volume densities of
the `s y` over the `D_y` add up to the total Liouville volume `|τ^r / r!|(X)`. -/
private theorem tsum_lintegral_eq_liouvilleMeasure_univ [Fact (finrank ℝ E'' = 2 * r)]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {τ : SmoothTwoForm J X} {π : M → X}
    {c : StrongDual ℝ E} (hμG : ∀ (g : G) (x : M), μ (g • x) = μ x) {ι : Type*}
    {e : ι → ℕ} (he : Injective e) {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ y, IsOpen (U y))
    (hs : ∀ y, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s y) (U y))
    (hμs : ∀ y, ∀ p ∈ U y,
      (LinearMap.toContinuousLinearMap (μ (s y p)) : StrongDual ℝ E) = p.1)
    (hinj : ∀ y, ∀ p ∈ U y, ∀ p' ∈ U y, ∀ g : G, g • s y p = s y p' → p = p')
    (hsat : ∀ y, IsOpen {x | ∃ g : G, ∃ p ∈ U y, g • s y p = x})
    (hcov : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
      ∃ y, x ∈ {x | ∃ g : G, ∃ p ∈ U y, g • s y p = x})
    (hπ : ∀ x y, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = c →
        (π x = π y ↔ ∃ g : G, g • x = y))
    (hπs : ∀ z, ∃ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c ∧ π x = z)
    (hπo : ∀ O : Set M, IsOpen O →
      IsOpen (π '' (O ∩ {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c})))
    (hπτ : ∀ (t : (Fin (2 * r) → ℝ) → M) (b : Fin (2 * r) → ℝ),
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ t b →
      (∀ᶠ b' in 𝓝 b, (LinearMap.toContinuousLinearMap (μ (t b')) : StrongDual ℝ E) = c) →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') t σ.val b) :
    ∑' y, ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈
        disjointed (fun k ↦ ⋃ (y' : ι) (_ : e y' = k), {x | ∃ g : G, ∃ p ∈ U y', g • s y' p = x})
          (e y)}, ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)| =
      τ.liouvilleMeasure r univ := by
  set O' : ℕ → Set M := fun k ↦ ⋃ (y : ι) (_ : e y = k), {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}
  set A' : ℕ → Set X := fun k ↦ π '' (O' k ∩
    {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c})
  have hO'e (y : ι) : O' (e y) = {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} :=
    iUnion_eq_eq he (fun y ↦ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}) y
  -- A point of the level lies in a disjointed saturation exactly when its class lies in the
  -- corresponding disjointed image.
  have hmemQ (x : M) (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c)
      (k : ℕ) : x ∈ disjointed O' k ↔ π x ∈ disjointed A' k := by
    have hmem (j : ℕ) : x ∈ O' j ↔ π x ∈ A' j := by
      refine ⟨fun hj ↦ ⟨x, ⟨hj, hx⟩, rfl⟩, ?_⟩
      rintro ⟨x', ⟨hx'O, hx'c⟩, hx'π⟩
      obtain ⟨g, hg⟩ := (hπ x' x hx'c hx).1 hx'π
      rw [← hg]
      simp only [O', mem_iUnion] at hx'O ⊢
      obtain ⟨i, hi, hx⟩ := hx'O
      exact ⟨i, hi, (smul_mem_setOf_exists_smul_iff g x').2 hx⟩
    simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff, hmem]
  have hQm (k : ℕ) : MeasurableSet (disjointed A' k) :=
    MeasurableSet.disjointed (fun j ↦ (hπo _ (isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦
      hsat y)).measurableSet) k
  -- Each slice integral is the volume of the corresponding disjointed image.
  have hterm (y : ι) : ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈ disjointed O' (e y)},
      ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)| =
        τ.liouvilleMeasure r (disjointed A' (e y)) := by
    refine lintegral_setOf_mem_eq_liouvilleMeasure (hU y) (hs y) (hμs y) (hinj y)
      (fun x x' hx hx' ↦ (hπ x x' hx hx').1) hπτ (hQm _)
      (fun b hb ↦ (hmemQ _ (hμs y _ hb) _).symm) fun z hz ↦ ?_
    obtain ⟨x, ⟨hxO, hxc⟩, rfl⟩ := disjointed_subset A' (e y) hz
    rw [hO'e] at hxO
    obtain ⟨g, p, hp, rfl⟩ := hxO
    have hpc : p.1 = c := by rw [← hxc, hμG, hμs y p hp]
    refine ⟨p.2, by rwa [← hpc], ((hπ _ _ (hμs y _ (by rwa [← hpc])) hxc).2 ⟨g, ?_⟩)⟩
    rw [← hpc]
  simp_rw [hterm]
  rw [he.tsum_eq (f := fun k ↦ τ.liouvilleMeasure r (disjointed A' k)) fun k hk ↦ ?_,
    ← measure_iUnion (disjoint_disjointed A') hQm, iUnion_disjointed]
  · refine congrArg _ (eq_univ_of_forall fun z ↦ ?_)
    obtain ⟨x, hxc, rfl⟩ := hπs z
    obtain ⟨y, hy⟩ := hcov x hxc
    exact mem_iUnion.2 ⟨e y, x, ⟨by rwa [hO'e], hxc⟩, rfl⟩
  · -- Indices outside the range of `e` carry no saturation.
    by_contra hke
    refine hk (measure_mono_null (disjointed_subset A' k) ?_)
    rw [measure_eq_zero_iff_ae_notMem]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    obtain ⟨x, ⟨hx, -⟩, -⟩ := hz
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 hx
    exact hke ⟨y, hy⟩

/-- **The Duistermaat–Heckman density over free values is the reduced volume.** Let a commutative
Lie group `G` in which every element is an exponential, such as a torus, with `n = dim G`, act
smoothly and properly on a second-countable Hausdorff manifold `M` of dimension `2 N`,
`N = r + n`, with Hamiltonian torus data `(σ, μ)` and `σ` nondegenerate. Let the `Rᵢ` be a basis of
the period lattice `{ξ | exp (2π ξ) = 1}`, `B` the dual basis of `𝔤*`, and let `C ⊆ 𝔤*` be an
open set of values over which the action is free. Then there is a function `v` on `𝔤*`, vanishing
off `C`, such that

* the pushforward along `μ` of the Liouville measure `|σ^N / N!|` of `μ⁻¹(C)` is the image under
  `a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `(2π)ⁿ v(∑ⱼ aⱼ Bⱼ)`;
* for `c ∈ C`, `v(c)` is the total Liouville volume `|τ^r / r!|(X)` of every model `(X, τ, π)` of
  the reduced space `μ⁻¹(c) / G`: a manifold `X` of dimension `2 r` with a two-form `τ` and a map
  `π : M → X` that identifies two points of the level `μ⁻¹(c)` exactly when they lie in one orbit,
  maps the level onto `X`, maps the part of the level in every open set to an open set, and along
  every smooth map `t` into the level is differentiable and pulls `τ` back to `σ`. -/
theorem exists_map_liouvilleMeasure_restrict_eq_withDensity [ProperSMul G M]
    [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfreeC : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥) :
    ∃ v : StrongDual ℝ E → ENNReal,
      ((σ.liouvilleMeasure N).restrict
          {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C}).map
          (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (volume.withDensity fun a : Fin n → ℝ ↦ v (∑ j, a j • B j)).map
            (fun a ↦ ∑ j, a j • B j) ∧
      (∀ c ∉ C, v c = 0) ∧
      ∀ c ∈ C, ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X]
        [T2Space X] [MeasurableSpace X] [BorelSpace X] [LindelofSpace X]
        (τ : SmoothTwoForm J X) (π : M → X),
        (∀ x y, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
          (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = c →
            (π x = π y ↔ ∃ g : G, g • x = y)) →
        (∀ z, ∃ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c ∧ π x = z) →
        (∀ O : Set M, IsOpen O →
          IsOpen (π '' (O ∩ {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c}))) →
        (∀ (t : (Fin (2 * r) → ℝ) → M) (b : Fin (2 * r) → ℝ),
          ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ t b →
          (∀ᶠ b' in 𝓝 b, (LinearMap.toContinuousLinearMap (μ (t b')) : StrongDual ℝ E) = c) →
          MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
            TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b =
              TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') t σ.val b) →
        v c = τ.liouvilleMeasure r univ := by
  have hdim : finrank ℝ E' = 2 * (r + finrank ℝ E) := by
    rw [(Fact.out : finrank ℝ E' = 2 * N), ← hN, ← Subspace.dual_finrank_eq,
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq,
      finrank_eq_card_basis B, Fintype.card_fin]
  -- Countably many families of sections sweep out `μ⁻¹(C)`; order them by an injection into `ℕ`.
  obtain ⟨T, hT, U, s, hfam, hcover⟩ :=
    h.exists_countable_contMDiffOn_section_prod_iUnion_eq (r := r) hσ hdim hC
  have : Countable T := hT.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat T
  -- The saturations, indexed by `ℕ`, and the invariant pieces obtained by disjointing them.
  set O' : ℕ → Set M := fun k ↦ ⋃ (y : T) (_ : e y = k), {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}
  have hDO (y : T) : disjointed O' (e y) ⊆ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} :=
    iUnion_eq_eq he (fun y : T ↦ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}) y ▸
      disjointed_subset O' (e y)
  have hsat (x : M) (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C) :
      ∃ y : T, x ∈ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ▸ ⟨hfreeC x hx, hx⟩ :
      x ∈ ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z})
    exact ⟨⟨y, hy⟩, hxy⟩
  have hDU : ⋃ y, disjointed O' (e y) =
      {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} := by
    refine (iUnion_disjointed_iUnion_eq he _).trans (subset_antisymm (iUnion_subset fun y x hx ↦ ?_)
      fun x hx ↦ mem_iUnion.2 (hsat x hx))
    have hx' : x ∈ ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} := mem_biUnion y.property hx
    rw [hcover] at hx'
    exact hx'.2
  refine ⟨fun c ↦ ∑' y : T, ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈ disjointed O' (e y)},
    ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)|, ?_, fun c hc ↦ ?_,
    fun c hc X _ _ _ _ _ _ _ τ π hπ hπs hπo hπτ ↦ ?_⟩
  · rw [← hDU]
    exact map_liouvilleMeasure_restrict_iUnion_eq_withDensity h B hexp hRB hper hlat hN
      (U := fun y : T ↦ U y) (s := fun y : T ↦ s y) (D := fun y ↦ disjointed O' (e y))
      (fun y ↦ (hfam y y.property).1) (fun y ↦ (hfam y y.property).2.2.1)
      (fun y ↦ (hfam y y.property).2.2.2.1) (fun y ↦ (hfam y y.property).2.2.2.2.1)
      (fun y ↦ (hfam y y.property).2.2.2.2.2.1)
      (fun y ↦ MeasurableSet.disjointed (fun k ↦ (isOpen_iUnion fun y : T ↦ isOpen_iUnion fun _ ↦
        (hfam y y.property).2.2.2.2.2.2).measurableSet) _)
      (fun y g x ↦ by simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
        mem_compl_iff, O', mem_iUnion, smul_mem_setOf_exists_smul_iff])
      hDO fun y y' hyy' ↦ disjoint_disjointed O' (he.ne hyy')
  · -- Off `C` the families of sections have empty slices.
    refine tsum_eq_zero_iff.2 fun y ↦ ?_
    have hempty : {b | (c, b) ∈ U y ∧ s y (c, b) ∈ disjointed O' (e y)} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ hc ((hfam y y.property).2.1 hb.1).1
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  · exact tsum_lintegral_eq_liouvilleMeasure_univ h.apply_smul_eq he
      (U := fun y : T ↦ U y) (s := fun y : T ↦ s y) (fun y ↦ (hfam y y.property).1)
      (fun y ↦ (hfam y y.property).2.2.1) (fun y ↦ (hfam y y.property).2.2.2.1)
      (fun y ↦ (hfam y y.property).2.2.2.2.2.1) (fun y ↦ (hfam y y.property).2.2.2.2.2.2)
      (fun x hx ↦ hsat x (hx ▸ hc)) hπ hπs hπo hπτ

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
