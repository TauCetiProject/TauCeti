/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section.Family
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Logic.Encodable.Lattice

/-!
# The Duistermaat–Heckman density over free values

Let a connected commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly and
properly on a second-countable manifold `M` of dimension `2 (r + n)` with Hamiltonian torus data
`(σ, μ)` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), `σ` nondegenerate, and let `C ⊆ 𝔤*` be an
open set of values over which the action is free. This file proves the form of the theorem of
Duistermaat and Heckman that over `C` the Duistermaat–Heckman measure `μ_* |σ^(r + n) / (r + n)!|`
has density `(2π)ⁿ` times the volume of any model of the reduced space, with respect to Lebesgue
measure normalized by the weight lattice
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_withDensity`):
there is a density `v` on `𝔤*`, vanishing off `C` and at values not attained by `μ`, with

`μ_* (|σ^(r + n) / (r + n)!| restricted to μ⁻¹(C)) = (2π)ⁿ v(c) dc`,

and `v(c)` is the total Liouville volume `|τ^r / r!|(X)` of every *model* `(X, τ, π)` of the
reduced space at `c ∈ C`: a manifold `X` (of dimension `2 r` in the main theorem) with a two-form
`τ` and a map `π : M → X` that is onto from the level `μ⁻¹(c)`, identifies two points of the level
exactly when they lie in one orbit, is open on the level, and pulls `τ` back to `σ` along every
smooth map into the level (`TauCeti.SmoothTwoForm.IsReducedSpaceModel`). The reduced space
`μ⁻¹(c) / G` with its reduced form and the orbit projection is the intended model, and the density
is then `(2π)ⁿ vol(μ⁻¹(c) / G)`; verifying that the reduced space satisfies the model hypotheses is
not done in this file. If no model exists at some `c ∈ C`, the model clause does not constrain
`v(c)`. This happens in particular at a value `c` with empty level when `M` is nonempty, since a
model needs a map `π` on all of `M` whose image of the level is `X`; there the theorem gives
`v(c) = 0` directly, the volume of the empty reduced space.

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
(`TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_inter`).
Summing over the pieces gives `v(c) = |τ^r / r!|(X)`.

Once the reduced spaces are shown to be models, combining this with the polynomial dependence of
the reduced volumes on `c` (`exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`,
in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`) gives the polynomiality of the
Duistermaat–Heckman density over chambers of free regular values.

## Main definitions

* `TauCeti.SmoothTwoForm.IsReducedSpaceModel`: a model `(X, τ, π)` of the reduced space at `c`.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_map_liouvilleMeasure_restrict_eq_withDensity`:
  over an open set of free values, the Duistermaat–Heckman measure has density `(2π)ⁿ` times the
  volume of every model of the reduced space.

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

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A **model of the reduced space** of `(σ, μ)` at the value `c`: a manifold
`X` with a two-form `τ` and a map `π : M → X` that identifies two points of the level `μ⁻¹(c)`
exactly when they lie in one orbit, maps the level onto `X`, maps the part of the level in every
open set to an open set, and along every smooth map `t` into the level is differentiable and pulls
`τ` back to `σ`. Here `r` only fixes the parameter space `ℝ^{2r}` of the test maps `t`; the
dimension `2 r` of `X` is assumed separately where the predicate is used. The reduced space
`μ⁻¹(c) / G` with its reduced form and the orbit projection is the intended model. -/
structure SmoothTwoForm.IsReducedSpaceModel (σ : SmoothTwoForm 𝓘(ℝ, E') M)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (r : ℕ) (c : StrongDual ℝ E) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] (τ : SmoothTwoForm J X)
    (π : M → X) : Prop where
  /-- `π` identifies two points of the level exactly when they lie in one orbit. -/
  map_eq_map_iff : ∀ x y, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = c →
      (π x = π y ↔ ∃ g : G, g • x = y)
  /-- `π` maps the level onto `X`. -/
  exists_map_eq : ∀ z, ∃ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c ∧ π x = z
  /-- `π` maps the part of the level in every open set to an open set. -/
  isOpen_image_inter : ∀ O : Set M, IsOpen O →
    IsOpen (π '' (O ∩ {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c}))
  /-- Along every smooth map `t` into the level, `π ∘ t` is differentiable and pulls `τ` back to
  the pullback of `σ` along `t`. -/
  mdifferentiableAt_and_mpullback_eq : ∀ (t : (Fin (2 * r) → ℝ) → M) (b : Fin (2 * r) → ℝ),
    ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ t b →
    (∀ᶠ b' in 𝓝 b, (LinearMap.toContinuousLinearMap (μ (t b')) : StrongDual ℝ E) = c) →
    MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') t σ.val b

namespace SmoothTwoForm.HamiltonianTorusData

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **A slice integral is a volume in a model of the reduced space.** Let `s` be a family of
sections of `μ` over an open set `U`, meeting each orbit at most once, and let `(X, τ, π)` be a
model of the reduced space at `c`. Let `Q ⊆ X` be a measurable set of classes of slice points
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
    (hπ : σ.IsReducedSpaceModel μ r c τ π) (hQ : MeasurableSet Q)
    (hQD : ∀ b, (c, b) ∈ U → (π (s (c, b)) ∈ Q ↔ s (c, b) ∈ D))
    (hQs : ∀ z ∈ Q, ∃ b, (c, b) ∈ U ∧ π (s (c, b)) = z) :
    ∫⁻ b in {b | (c, b) ∈ U ∧ s (c, b) ∈ D}, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
      τ.liouvilleMeasure r Q := by
  set V := {b : Fin (2 * r) → ℝ | (c, b) ∈ U}
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hsV (b : Fin (2 * r) → ℝ) (hb : b ∈ V) : ContMDiffAt 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ))
      𝓘(ℝ, E') ∞ s (c, b) := hs.contMDiffAt (hU.mem_nhds hb)
  -- Along the slice through each of its points, `π` reads `σ` as `τ`.
  have hread (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :=
    hπ.mdifferentiableAt_and_mpullback_eq (fun b ↦ s (c, b)) b
    ((hsV b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)
    (Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ hμs _ hb')
  have hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ fun b ↦ s (c, b)) V :=
    fun b hb ↦ (hread b hb).1.mdifferentiableWithinAt
  have hqinj : InjOn (π ∘ fun b ↦ s (c, b)) V := fun b hb b' hb' hbb' ↦ by
    obtain ⟨g, hg⟩ := (hπ.map_eq_map_iff _ _ (hμs _ hb) (hμs _ hb')).1 hbb'
    exact congrArg Prod.snd (hinj _ hb _ hb' g hg)
  have key := SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image_inter hV
    (fun b hb ↦ (hsV b hb).mdifferentiableAt (by simp)) hq hqinj (fun b hb ↦ (hread b hb).2.symm)
    hQ
  rw [(inter_eq_right (s := (π ∘ fun b ↦ s (c, b)) '' V)).2 fun z hz ↦ ?_] at key
  · convert key using 3
    ext b
    exact ⟨fun hb ↦ ⟨hb.1, (hQD b hb.1).2 hb.2⟩, fun hb ↦ ⟨hb.1, (hQD b hb.1).1 hb.2⟩⟩
  · obtain ⟨b, hb, rfl⟩ := hQs z hz
    exact ⟨b, hb, rfl⟩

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
  -- Both sides are evaluated on a measurable set `A` of values in the same way.
  have hLHS (D' : Set M) {A : Set (StrongDual ℝ E)} (hA : MeasurableSet A) :
      ((σ.liouvilleMeasure N).restrict D').map
          (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) A =
        σ.liouvilleMeasure N
          ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' A ∩ D') := by
    rw [Measure.map_apply hμm hA, Measure.restrict_apply (hμm hA)]
  have hRHS (w : (Fin n → ℝ) → ENNReal) {A : Set (StrongDual ℝ E)} (hA : MeasurableSet A) :
      (ENNReal.ofReal (2 * Real.pi) ^ n • (volume.withDensity w).map fun a ↦ ∑ j, a j • B j) A =
        ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in (fun a ↦ ∑ j, a j • B j) ⁻¹' A, w a := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply hL.measurable hA,
      withDensity_apply _ (hL.measurable hA)]
  ext A hA
  rw [hLHS _ hA, hRHS _ hA, inter_iUnion,
    measure_iUnion (fun y y' hyy' ↦ (hdisj hyy').mono inter_subset_right inter_subset_right)
      fun y ↦ (hμm hA).inter (hD y), lintegral_tsum fun y ↦ ?_, ← ENNReal.tsum_mul_left]
  · -- Each piece is computed in the angle coordinates of its family of sections.
    refine tsum_congr fun y ↦ ?_
    have key := h.map_liouvilleMeasure_restrict_inter_eq_withDensity B (hU y) (hs y) (hμs y)
      (hfree y) (hinj y) hexp hRB hper hlat hN (hD y) (hDG y)
    rw [inter_eq_right.2 (hDs y)] at key
    rw [← hLHS _ hA, ← hRHS _ hA, key]
  · exact (aemeasurable_lintegral_fiberVolumeDensity B (hU y) ((hs y).of_le (by simp))
      (hD y)).restrict

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **The slice integrals over the disjointed saturations add up to the reduced volume.** Order
countably many families of sections `s y` of `μ`, with open saturations `O_y` covering the level
`μ⁻¹(c)`, by an encoding into `ℕ`, and let `D_y` be `O_y` minus the earlier saturations. In a
model `(X, τ, π)` of the reduced space at `c`, the slice integrals of the fibre volume densities of
the `s y` over the `D_y` add up to the total Liouville volume `|τ^r / r!|(X)`. -/
private theorem tsum_lintegral_eq_liouvilleMeasure_univ [Fact (finrank ℝ E'' = 2 * r)]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {τ : SmoothTwoForm J X} {π : M → X}
    {c : StrongDual ℝ E} (hμG : ∀ (g : G) (x : M), μ (g • x) = μ x) {ι : Type*} [Encodable ι]
    {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ y, IsOpen (U y))
    (hs : ∀ y, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s y) (U y))
    (hμs : ∀ y, ∀ p ∈ U y,
      (LinearMap.toContinuousLinearMap (μ (s y p)) : StrongDual ℝ E) = p.1)
    (hinj : ∀ y, ∀ p ∈ U y, ∀ p' ∈ U y, ∀ g : G, g • s y p = s y p' → p = p')
    (hsat : ∀ y, IsOpen {x | ∃ g : G, ∃ p ∈ U y, g • s y p = x})
    (hcov : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
      ∃ y, x ∈ {x | ∃ g : G, ∃ p ∈ U y, g • s y p = x})
    (hπ : σ.IsReducedSpaceModel μ r c τ π) :
    ∑' y, ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈
        disjointed (fun k ↦ ⋃ y' ∈ Encodable.decode₂ ι k, {x | ∃ g : G, ∃ p ∈ U y', g • s y' p = x})
          (Encodable.encode y)}, ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)| =
      τ.liouvilleMeasure r univ := by
  set S : ι → Set M := fun y ↦ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}
  set L := {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c}
  set O' : ℕ → Set M := fun k ↦ ⋃ y ∈ Encodable.decode₂ ι k, S y
  set A' : ℕ → Set X := fun k ↦ ⋃ y ∈ Encodable.decode₂ ι k, π '' (S y ∩ L)
  -- A point of the level lies in a disjointed saturation exactly when its class lies in the
  -- corresponding disjointed image.
  have hmemQ (x : M) (hx : x ∈ L) (k : ℕ) : x ∈ disjointed O' k ↔ π x ∈ disjointed A' k := by
    have hmem (j : ℕ) : x ∈ O' j ↔ π x ∈ A' j := by
      simp only [O', A', mem_iUnion]
      refine exists₂_congr fun y _ ↦ ⟨fun hxy ↦ ⟨x, ⟨hxy, hx⟩, rfl⟩, ?_⟩
      rintro ⟨x', ⟨hx'S, hx'c⟩, hx'π⟩
      obtain ⟨g, rfl⟩ := (hπ.map_eq_map_iff x' x hx'c hx).1 hx'π
      exact (smul_mem_setOf_exists_smul_iff g x').2 hx'S
    simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff, hmem]
  have hQm (k : ℕ) : MeasurableSet (disjointed A' k) :=
    MeasurableSet.disjointed (fun j ↦ MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun _ ↦
      (hπ.isOpen_image_inter _ (hsat y)).measurableSet) k
  -- Each slice integral is the volume of the corresponding disjointed image.
  have hterm (y : ι) : ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈ disjointed O' (Encodable.encode y)},
      ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)| =
        τ.liouvilleMeasure r (disjointed A' (Encodable.encode y)) := by
    refine lintegral_setOf_mem_eq_liouvilleMeasure (hU y) (hs y) (hμs y) (hinj y) hπ (hQm _)
      (fun b hb ↦ (hmemQ _ (hμs y _ hb) _).symm) fun z hz ↦ ?_
    obtain ⟨_, ⟨⟨g, ⟨c', b⟩, hp, rfl⟩, hxc⟩, rfl⟩ :=
      (Encodable.iUnion_decode₂_encode (fun y ↦ π '' (S y ∩ L)) y).subset
        (disjointed_subset A' _ hz)
    obtain rfl : c' = c := by rw [← hxc]; simp only [hμG, hμs y _ hp]
    exact ⟨b, hp, (hπ.map_eq_map_iff _ _ (hμs y _ hp) hxc).2 ⟨g, rfl⟩⟩
  simp_rw [hterm]
  rw [← measure_iUnion (f := fun y : ι ↦ disjointed A' (Encodable.encode y))
    (fun y y' hyy' ↦ disjoint_disjointed A' (Encodable.encode_injective.ne hyy')) fun y ↦ hQm _,
    Encodable.iUnion_disjointed_iUnion_decode₂]
  refine congrArg _ (eq_univ_of_forall fun z ↦ ?_)
  obtain ⟨x, hxc, rfl⟩ := hπ.exists_map_eq z
  obtain ⟨y, hy⟩ := hcov x hxc
  exact mem_iUnion.2 ⟨y, x, ⟨hy, hxc⟩, rfl⟩

/-- **The Duistermaat–Heckman density over free values is the reduced volume.** Let a commutative
Lie group `G` in which every element is an exponential, such as a torus, with `n = dim G`, act
smoothly and properly on a second-countable Hausdorff manifold `M` of dimension `2 N`,
`N = r + n`, with Hamiltonian torus data `(σ, μ)` and `σ` nondegenerate. Let the `Rᵢ` be a basis of
the period lattice `{ξ | exp (2π ξ) = 1}`, `B` the dual basis of `𝔤*`, and let `C ⊆ 𝔤*` be an
open set of values over which the action is free. Then there is a function `v` on `𝔤*`, vanishing
off `C` and at the values not attained by `μ`, such that

* the pushforward along `μ` of the Liouville measure `|σ^N / N!|` of `μ⁻¹(C)` is the image under
  `a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `(2π)ⁿ v(∑ⱼ aⱼ Bⱼ)`;
* for `c ∈ C`, `v(c)` is the total Liouville volume `|τ^r / r!|(X)` of every model `(X, τ, π)` of
  the reduced space `μ⁻¹(c) / G` (`TauCeti.SmoothTwoForm.IsReducedSpaceModel`). -/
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
      (∀ c, (∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ≠ c) → v c = 0) ∧
      ∀ c ∈ C, ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X]
        [T2Space X] [MeasurableSpace X] [BorelSpace X] [LindelofSpace X]
        (τ : SmoothTwoForm J X) (π : M → X), σ.IsReducedSpaceModel μ r c τ π →
        v c = τ.liouvilleMeasure r univ := by
  have hdim : finrank ℝ E' = 2 * (r + finrank ℝ E) := by
    rw [(Fact.out : finrank ℝ E' = 2 * N), ← hN, ← Subspace.dual_finrank_eq,
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq,
      finrank_eq_card_basis B, Fintype.card_fin]
  -- Countably many families of sections sweep out `μ⁻¹(C)`; order them by an encoding into `ℕ`.
  obtain ⟨T, hT, U, s, hfam, hcover⟩ :=
    h.exists_countable_contMDiffOn_section_prod_iUnion_eq (r := r) hσ hdim hC
  choose hUo hUC hs hμs hfree hinj hO using fun y : T ↦ hfam y y.property
  have : Countable T := hT.to_subtype
  let _ : Encodable T := Encodable.ofCountable T
  -- The saturations, indexed by `ℕ`, and the invariant pieces obtained by disjointing them.
  set S : T → Set M := fun y ↦ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}
  set O' : ℕ → Set M := fun k ↦ ⋃ y ∈ Encodable.decode₂ T k, S y
  have hDO (y : T) : disjointed O' (Encodable.encode y) ⊆ S y :=
    (disjointed_subset O' _).trans (Encodable.iUnion_decode₂_encode S y).subset
  have hsat (x : M) (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C) :
      ∃ y : T, x ∈ S y := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ▸ ⟨hfreeC x hx, hx⟩ :
      x ∈ ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z})
    exact ⟨⟨y, hy⟩, hxy⟩
  have hDU : ⋃ y : T, disjointed O' (Encodable.encode y) =
      {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} := by
    refine (Encodable.iUnion_disjointed_iUnion_decode₂ S).trans
      (subset_antisymm (iUnion_subset fun y x hx ↦ ?_) fun x hx ↦ mem_iUnion.2 (hsat x hx))
    have hx' : x ∈ ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} := mem_biUnion y.property hx
    rw [hcover] at hx'
    exact hx'.2
  set v : StrongDual ℝ E → ENNReal := fun c ↦ ∑' y : T, ∫⁻ b in {b | (c, b) ∈ U y ∧ s y (c, b) ∈
    disjointed O' (Encodable.encode y)}, ENNReal.ofReal |σ.fiberVolumeDensity r (s y) (c, b)|
  -- At a value through which no family of sections passes, the slices are empty.
  have hv0 (c : StrongDual ℝ E) (hc : ∀ (y : T) b, (c, b) ∉ U y) : v c = 0 :=
    tsum_eq_zero_iff.2 fun y ↦ setLIntegral_measure_zero _ _ <|
      measure_mono_null (fun b hb ↦ (hc y b hb.1).elim) measure_empty
  refine ⟨v, ?_, fun c hc ↦ hv0 c fun y b hb ↦ hc (hUC y hb).1,
    fun c hc ↦ hv0 c fun y b hb ↦ hc _ (hμs y _ hb), fun c hc X _ _ _ _ _ _ _ τ π hπ ↦ ?_⟩
  · rw [← hDU]
    exact map_liouvilleMeasure_restrict_iUnion_eq_withDensity h B hexp hRB hper hlat hN
      (U := fun y : T ↦ U y) (s := fun y : T ↦ s y)
      (D := fun y ↦ disjointed O' (Encodable.encode y)) hUo hs hμs hfree hinj
      (fun y ↦ MeasurableSet.disjointed (fun k ↦ MeasurableSet.iUnion fun y ↦
        MeasurableSet.iUnion fun _ ↦ (hO y).measurableSet) _)
      (fun y g x ↦ by simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
        mem_compl_iff, O', S, mem_iUnion, smul_mem_setOf_exists_smul_iff])
      hDO fun y y' hyy' ↦ disjoint_disjointed O' (Encodable.encode_injective.ne hyy')
  · exact tsum_lintegral_eq_liouvilleMeasure_univ h.apply_smul_eq
      (U := fun y : T ↦ U y) (s := fun y : T ↦ s y) hUo hs hμs hinj hO
      (fun x hx ↦ hsat x (hx ▸ hc)) hπ

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
