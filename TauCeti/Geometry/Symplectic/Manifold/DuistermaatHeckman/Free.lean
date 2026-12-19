/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section.Family
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The Duistermaat–Heckman density over free values

Let a connected commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly and
properly on a second-countable symplectic manifold `(M, σ)` of dimension `2 (r + n)`, with moment
map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and let `C ⊆ 𝔤*` be an open set of
values over which `G` acts freely: every point `x` with `μ x ∈ C` has trivial stabilizer. Then
every value `c ∈ C` is regular, and the reduced space `M_c = μ⁻¹(c) / G` is a symplectic manifold
of dimension `2 r`. This file proves that over `C` the Duistermaat–Heckman measure has density
`(2π)ⁿ vol(M_c)`:

`μ_* (|σ^(r+n)| / (r+n)!)|_{μ⁻¹(C)} = (2π)ⁿ vol(M_c) dc`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_preimage_eq_withDensity`),
where `dc` is the Haar measure of a basis `B` of `𝔤*` dual to a `ℤ`-basis `R` of the period
lattice `{ξ | exp (2π ξ) = 1}`, the measure for which the weight lattice has covolume one, and
`vol(M_c)` is the Liouville volume `|τ_c^r / r!|(M_c)` of the reduced form `τ_c`. This is the free
part of the Duistermaat–Heckman theorem (Cannas da Silva, Theorem 30.3 and §30.2; Guillemin,
Chapter 2): on a free chamber of regular values the density of the Duistermaat–Heckman measure is
`(2π)ⁿ` times the reduced volume.

The reduced spaces enter through the properties that characterize them, as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`. For
each `c ∈ C`, a manifold `X_c` of dimension `2 r` with a two-form `τ_c` and a map
`π_c : μ⁻¹(c) → X_c` from the level are given, such that `π_c` is onto, identifies exactly the
points of one `G`-orbit, and reads `σ` as `τ_c`: for a map `t` into the level, smooth as a map into
`M` at `b`, the composite `π_c ∘ t` is differentiable at `b` and pulls `τ_c` back to the pullback
of `σ` along `t`. The model is the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G` with its
orbit projection and its reduced form: the projection identifies exactly the points of one orbit
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_levelSubMulAction`)
and reads `σ` as the reduced form along smooth maps into the level
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_comp_eq`). The statement here
does not specialize the readings to these reduced spaces, whose manifold structures are built
value by value.

**Proof.** Countably many families of sections `s_i` of the moment map over open sets `U_i`,
landing in free orbits and meeting every orbit at most once, have open saturations
`S_i = {g • s_i p | p ∈ U_i}` covering `μ⁻¹(C)`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`).
Enumerating them, the invariant pieces `D_i = S_i ∖ ⋃_{j < i} S_j` are disjoint and still cover
`μ⁻¹(C)`. On each piece the Liouville measure is computed in the angle coordinates of `s_i`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_inter_eq_lintegral`): over a set `A`
of values it is `(2π)ⁿ` times the integral over `c ∈ A` of the fibre volume of `s_i` over the slice
parameters `b` with `s_i (c, b) ∈ D_i`. This fibre volume is the reduced volume of the image of
these parameters in `X_c`
(`TauCeti.SmoothTwoForm.setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image`). For a fixed
`c ∈ C` these images are disjoint, since the `D_i` are, and cover `X_c`, since the `D_i` cover the
level; so their reduced volumes add up to `vol(M_c)`.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_preimage_eq_withDensity`:
  over an open set of values on which the action is free, the Duistermaat–Heckman measure is
  `(2π)ⁿ` times the reduced volume times the lattice-normalized Haar measure.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {n r : ℕ} {R : Fin n → E} {σ : SmoothTwoForm 𝓘(ℝ, E') M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The slice parameters `b` of a family of sections `s` over `U` at the value `c` whose section
value lies in `Y` form a measurable set. -/
private theorem measurableSet_setOf_mem_and_mem [MeasurableSpace M] [BorelSpace M]
    {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {K : F → _}
    (hK : Continuous K) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) {Y : Set M}
    (hY : MeasurableSet Y) : MeasurableSet {q | K q ∈ U ∧ s (K q) ∈ Y} := by
  convert (hs.continuousOn.comp hK.continuousOn fun _ hq ↦ hq).measurableSet_preimage_inter
    (hU.preimage hK).measurableSet hY using 1
  exact Set.ext fun q ↦ and_comm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The absolute fibre volume density of a family of sections, restricted to the coordinates
`(a, b)` whose section value lies in a measurable set `Y`, is a.e.-measurable. -/
private theorem aemeasurable_indicator_fiberVolumeDensity [MeasurableSpace M] [BorelSpace M]
    (B : Basis (Fin n) ℝ (StrongDual ℝ E)) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) {Y : Set M}
    (hY : MeasurableSet Y) :
    AEMeasurable ({q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ Y}.indicator fun q ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|) := by
  have hK : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2) := by
    fun_prop
  set S := {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
    (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ Y}
  have hS : MeasurableSet S := measurableSet_setOf_mem_and_mem hK hU hs hY
  exact (aemeasurable_indicator_iff hS).2 <|
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
      ((((σ.continuousOn_fiberVolumeDensity hU (hs.of_le (by simp))).comp
        (s := {q | (∑ j, q.1 j • B j, q.2) ∈ U}) hK.continuousOn fun _ hq ↦ hq).mono
        fun q (hq : q ∈ S) ↦ hq.1).aemeasurable hS)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Integrating the restricted fibre volume density over the slice parameters `b` at the action
coordinates `a` gives the fibre volume over the parameters with section value in `Y`. -/
private theorem lintegral_indicator_fiberVolumeDensity [MeasurableSpace M] [BorelSpace M]
    (B : Basis (Fin n) ℝ (StrongDual ℝ E)) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) {Y : Set M}
    (hY : MeasurableSet Y) (a : Fin n → ℝ) :
    ∫⁻ b, {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ Y}.indicator (fun q ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|) (a, b) =
      ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ Y},
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)| := by
  rw [← lintegral_indicator (s := {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ Y})
    (measurable_prodMk_left (measurableSet_setOf_mem_and_mem
      (K := fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2)) (by fun_prop) hU
      hs hY))]
  exact lintegral_congr fun b ↦ (indicator_comp_right (Prod.mk a) (x := b)).symm

/-- **The Liouville measure of an invariant piece of a saturation over a set of values.** For a
family of sections `s` as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_inter_eq_lintegral`, an invariant
measurable set `Y` and a measurable set `A` of values, the Liouville measure of the points of the
saturation of `s` in `Y` over `A` is `(2π)ⁿ` times the integral over the action coordinates `a`
with `∑ⱼ aⱼ Bⱼ ∈ A` of the fibre volume of `s` over the slice parameters with section value in
`Y`. -/
private theorem liouvilleMeasure_inter_inter_preimage_eq [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E)) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {Y : Set M} (hY : MeasurableSet Y)
    (hYG : ∀ (g : G) (x : M), x ∈ Y → g • x ∈ Y) {A : Set (StrongDual ℝ E)}
    (hA : MeasurableSet A) :
    σ.liouvilleMeasure N ({x | ∃ g : G, ∃ p ∈ U, g • s p = x} ∩
        (Y ∩ (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' A)) =
      ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in (fun a : Fin n → ℝ ↦ ∑ j, a j • B j) ⁻¹' A,
        ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ Y},
          ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)| := by
  have hK : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2) := by
    fun_prop
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  rw [h.liouvilleMeasure_inter_eq_lintegral B hU hs hμs hfree hinj hexp hRB hper hlat hN
    (hY.inter (hμ hA)) fun g x hx ↦ ⟨hYG g x hx.1, by simpa [h.apply_smul_eq] using hx.2⟩]
  congr 1
  set S := {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
    (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ Y}
  have hS : MeasurableSet S := measurableSet_setOf_mem_and_mem hK hU hs hY
  -- On `U`, the section lies over `A` exactly when its value coordinate does.
  have hset : {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | (∑ j, q.1 j • B j, q.2) ∈ U ∧
      s (∑ j, q.1 j • B j, q.2) ∈ Y ∩ (fun x ↦
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' A} =
      S ∩ (((fun a : Fin n → ℝ ↦ ∑ j, a j • B j) ⁻¹' A) ×ˢ univ) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true, S]
    exact ⟨fun hq ↦ ⟨⟨hq.1, hq.2.1⟩, by simpa [hμs _ hq.1] using hq.2.2⟩,
      fun hq ↦ ⟨hq.1.1, hq.1.2, by simpa [hμs _ hq.1.1] using hq.2⟩⟩
  rw [hset, ← setLIntegral_indicator hS, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ ((aemeasurable_indicator_fiberVolumeDensity B hU hs
      hY).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  exact lintegral_congr (lintegral_indicator_fiberVolumeDensity B hU hs hY)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E'] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **The fibre volume of a section is the reduced volume of its slice image.** Let `π` read a
subset `Z ⊆ M`, such as a level `μ⁻¹(c)`, in a manifold `X` with a two-form `τ`, identifying
exactly the points of one orbit and pulling `τ` back to `σ` along maps into `Z`. Let `s` be a
family of sections over `U` meeting every orbit at most once, and let `t` be a map into `Z`
agreeing with the slice `b ↦ s (c, b)` on its domain. Then for a measurable `Y ⊆ M`, the image
under `π ∘ t` of the slice parameters with section value in `Y` is measurable, and its Liouville
volume `|τ^r / r!|` is the fibre volume of `s` over these parameters. -/
private theorem setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image_comp
    [MeasurableSpace M] [BorelSpace M] [Fact (finrank ℝ E'' = 2 * r)] {c : StrongDual ℝ E}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {τ : SmoothTwoForm J X} {Z : Set M}
    {π : Z → X} (hπ : ∀ x y, π x = π y ↔ ∃ g : G, g • (x : M) = y)
    (hτ : ∀ (t : (Fin (2 * r) → ℝ) → Z) (b),
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ (t b : M)) b →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ (t b : M)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b)
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    {t : (Fin (2 * r) → ℝ) → Z} (ht : ∀ b, (c, b) ∈ U → (t b : M) = s (c, b)) {Y : Set M}
    (hY : MeasurableSet Y) :
    MeasurableSet ((π ∘ t) '' {b | (c, b) ∈ U ∧ s (c, b) ∈ Y}) ∧
      ∫⁻ b in {b | (c, b) ∈ U ∧ s (c, b) ∈ Y}, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
        τ.liouvilleMeasure r ((π ∘ t) '' {b | (c, b) ∈ U ∧ s (c, b) ∈ Y}) := by
  set V := {b : Fin (2 * r) → ℝ | (c, b) ∈ U}
  have hk : Continuous fun b : Fin (2 * r) → ℝ ↦ (c, b) := by fun_prop
  have hV : IsOpen V := hU.preimage hk
  have hW : MeasurableSet {b | (c, b) ∈ U ∧ s (c, b) ∈ Y} :=
    measurableSet_setOf_mem_and_mem hk hU hs hY
  have hWV : {b | (c, b) ∈ U ∧ s (c, b) ∈ Y} ⊆ V := fun _ hb ↦ hb.1
  -- Near each slice parameter, `t` is the smooth slice of `s`.
  have heq (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      (fun b' ↦ (t b' : M)) =ᶠ[𝓝 b] fun b' ↦ s (c, b') :=
    Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ ht b' hb'
  have hsb (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s (c, b) :=
    hs.contMDiffAt (hU.mem_nhds hb)
  have hslice (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b' ↦ s (c, b')) b :=
    (hsb b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hread (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :=
    hτ t b ((hslice b hb).congr_of_eventuallyEq (heq b hb))
  have hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) V := fun b hb ↦
    (hread b hb).1.mdifferentiableWithinAt
  -- Two slice parameters with the same reading lie in one orbit, hence are equal.
  have hqinj : InjOn (π ∘ t) V := by
    intro b hb b' hb' hbb'
    obtain ⟨g, hg⟩ := (hπ (t b) (t b')).1 hbb'
    rw [ht b hb, ht b' hb'] at hg
    exact congrArg Prod.snd (hinj _ hb _ hb' g hg)
  refine ⟨hW.image_of_continuousOn_injOn (hq.continuousOn.mono hWV) (hqinj.mono hWV),
    SmoothTwoForm.setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV hW hWV
      (fun b hb ↦ (hsb b hb).mdifferentiableAt (by simp)) hq hqinj fun b hb ↦ ?_⟩
  rw [← (heq b hb).mpullback_eq]
  exact (hread b hb).2

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **The fibre volumes of disjoint pieces of sections add up to the reduced volume.** Let
`m : M → 𝔤*`, such as a moment map, and let countably many families of sections `s i` of `m` over
`U i ⊆ C × ℝ^{2r}`, meeting every orbit at most once, carry measurable sets `Y i ⊆ M` such that
no two points `s i p ∈ Y i` and `s j p' ∈ Y j` with `i ≠ j` lie in one orbit, and every point
over `C` lies in the orbit of a point `s i p ∈ Y i`. Let readings `π_c` of the levels `m⁻¹(c)`,
`c ∈ C`, in manifolds `X_c` with two-forms `τ_c` be onto, identify exactly the points of one orbit
and pull `τ_c` back to `σ`. Then for every value `c`, the fibre volumes of the `s i` over the
slice parameters with section value in `Y i` add up to the reduced volume `|τ_c^r / r!|(X_c)` if
`c ∈ C`, and to `0` otherwise. -/
private theorem tsum_setLIntegral_fiberVolumeDensity_eq_indicator [MeasurableSpace M]
    [BorelSpace M] [Fact (finrank ℝ E'' = 2 * r)] {m : M → StrongDual ℝ E}
    {C : Set (StrongDual ℝ E)}
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {τ : ∀ c, SmoothTwoForm J (X c)}
    {π : ∀ c, {x : M // m x = c} → X c}
    (hπ : ∀ c ∈ C, ∀ x y, π c x = π c y ↔ ∃ g : G, g • (x : M) = y)
    (hπs : ∀ c ∈ C, Surjective (π c))
    (hτ : ∀ c ∈ C, ∀ (t : (Fin (2 * r) → ℝ) →
        {x : M // m x = c}) (b),
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ (t b : M)) b →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π c ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ (t b : M)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π c ∘ t) (τ c).val b)
    {ι : Type*} [Countable ι] {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {Y : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hUC : ∀ i, U i ⊆ C ×ˢ univ)
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i, m (s i p) = p.1)
    (hinj : ∀ i, ∀ p ∈ U i, ∀ p' ∈ U i, ∀ g : G, g • s i p = s i p' → p = p')
    (hY : ∀ i, MeasurableSet (Y i))
    (hsep : Pairwise fun i j ↦ ∀ p ∈ U i, ∀ p' ∈ U j, s i p ∈ Y i → s j p' ∈ Y j →
      ∀ g : G, g • s i p ≠ s j p')
    (hcov : ∀ x, m x ∈ C → ∃ i, ∃ b,
      (m x, b) ∈ U i ∧
      s i (m x, b) ∈ Y i ∧
      ∃ g : G, g • s i (m x, b) = x)
    (c : StrongDual ℝ E) :
    ∑' i, ∫⁻ b in {b | (c, b) ∈ U i ∧ s i (c, b) ∈ Y i},
        ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (c, b)| =
      C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) c := by
  classical
  by_cases hc : c ∈ C
  swap
  · -- Off `C` there are no slice parameters.
    have hW (i : ι) : {b | (c, b) ∈ U i ∧ s i (c, b) ∈ Y i} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ hc (hUC i hb.1).1
    simp [hW, hc]
  rw [indicator_of_mem hc]
  rcases isEmpty_or_nonempty
    {x : M // m x = c} with hZ | ⟨⟨x₀, hx₀⟩⟩
  · -- An empty level has no slice parameters and an empty reduced space.
    have hW (i : ι) : {b | (c, b) ∈ U i ∧ s i (c, b) ∈ Y i} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ hZ.elim ⟨s i (c, b), hμs i _ hb.1⟩
    have : IsEmpty (X c) := ⟨fun z ↦ hZ.elim (hπs c hc z).choose⟩
    simp [hW, univ_eq_empty_iff.2 this]
  -- The slices of the sections, as maps into the level.
  let t (i : ι) (b : Fin (2 * r) → ℝ) :
      {x : M // m x = c} :=
    if hb : (c, b) ∈ U i then ⟨s i (c, b), hμs i _ hb⟩ else ⟨x₀, hx₀⟩
  have ht (i : ι) (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U i) : (t i b : M) = s i (c, b) := by
    simp [t, hb]
  have key (i : ι) := setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image_comp
    (Z := {x | m x = c}) (hπ c hc)
    (hτ c hc) (hU i) (hs i) (hinj i) (ht i) (hY i)
  rw [tsum_congr fun i ↦ (key i).2, ← measure_iUnion ?_ fun i ↦ (key i).1]
  · -- Every point of the reduced space is read from some slice.
    refine congrArg _ (eq_univ_of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := hπs c hc z
    obtain ⟨i, b, hb, hbY, g, hg⟩ := hcov x (by rw [x.property]; exact hc)
    rw [x.property] at hb hbY hg
    exact mem_iUnion.2 ⟨i, b, ⟨hb, hbY⟩, (hπ c hc _ _).2 ⟨g, by rw [ht i b hb, hg]⟩⟩
  · -- Slices of different sections are read at different points.
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    obtain ⟨g, hg⟩ := (hπ c hc (t j b') (t i b)).1 hbb'
    rw [ht j b' hb'.1, ht i b hb.1] at hg
    exact hsep hij.symm _ hb'.1 _ hb.1 hb'.2 hb.2 g hg

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **Disjoint invariant pieces of countably many invariant sets.** For countably many
measurable `G`-invariant sets `S i`, there are measurable `G`-invariant sets `Y i` such that no
two points of `S i ∩ Y i` and `S j ∩ Y j` with `i ≠ j` lie in one orbit and every point of some
`S i` lies in some `S i ∩ Y i`: enumerate the sets and let `Y i` be the complement of the earlier
ones. -/
private theorem exists_measurableSet_smul_mem_pieces [MeasurableSpace M] {ι : Type*}
    [Countable ι] {S : ι → Set M} (hS : ∀ i, MeasurableSet (S i))
    (hSG : ∀ i (g : G) z, z ∈ S i → g • z ∈ S i) :
    ∃ Y : ι → Set M, (∀ i, MeasurableSet (Y i)) ∧ (∀ i (g : G) z, z ∈ Y i → g • z ∈ Y i) ∧
      (∀ i j, i ≠ j → ∀ z ∈ S i, z ∈ Y i → ∀ w ∈ S j, w ∈ Y j → ∀ g : G, g • z ≠ w) ∧
      ∀ i, ∀ z ∈ S i, ∃ j, z ∈ S j ∧ z ∈ Y j := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i ↦ {z | ∀ j, e j < e i → z ∉ S j}, fun i ↦ ?_,
    fun i g z hz j hj hgz ↦ hz j hj (by simpa using hSG j g⁻¹ _ hgz), ?_, ?_⟩
  · convert (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ : e j < e i ↦
      hS j).compl using 1
    ext z
    simp
  · rintro i j hij z hz hzY w hw hwY g rfl
    rcases lt_or_gt_of_ne (he.ne hij) with hlt | hlt
    · exact hwY i hlt (hSG i g z hz)
    · exact hzY j hlt (by simpa using hSG j g⁻¹ _ hw)
  · -- The set of least index containing `z`.
    intro i z hz
    have hex : ∃ k, ∃ j, e j = k ∧ z ∈ S j := ⟨_, i, rfl, hz⟩
    obtain ⟨j, hj, hzj⟩ := Nat.find_spec hex
    exact ⟨j, hzj, fun j' hj' hzj' ↦ Nat.find_min hex (hj ▸ hj') ⟨j', rfl, hzj'⟩⟩

/-- **The Duistermaat–Heckman measure assembled from disjoint pieces of saturations.** Let
countably many families of sections `s i` as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_inter_eq_lintegral` carry
measurable invariant sets `Y i` such that the pieces `S i ∩ Y i` of their saturations `S i` are
disjoint, measurable and have union `μ⁻¹(C)`. If the fibre volumes of the `s i` over the slice
parameters with section value in `Y i` add up to `v c` for `c ∈ C` and to `0` otherwise, then the
Duistermaat–Heckman measure of `μ⁻¹(C)` is `(2π)ⁿ v` times the Haar measure of `B` on `C`. -/
private theorem map_liouvilleMeasure_restrict_preimage_eq_of_tsum [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {C : Set (StrongDual ℝ E)}
    (hC : MeasurableSet C) {ι : Type*} [Countable ι]
    {U : ι → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ι → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {Y : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s i) (U i))
    (hμs : ∀ i, ∀ p ∈ U i,
      (LinearMap.toContinuousLinearMap (μ (s i p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ i, ∀ p ∈ U i, MulAction.stabilizer G (s i p) = ⊥)
    (hinj : ∀ i, ∀ p ∈ U i, ∀ p' ∈ U i, ∀ g : G, g • s i p = s i p' → p = p')
    (hY : ∀ i, MeasurableSet (Y i)) (hYG : ∀ i (g : G) z, z ∈ Y i → g • z ∈ Y i)
    (hSm : ∀ i, MeasurableSet {z | ∃ g : G, ∃ p ∈ U i, g • s i p = z})
    (hdisj : Pairwise (Disjoint on fun i ↦ {z | ∃ g : G, ∃ p ∈ U i, g • s i p = z} ∩ Y i))
    (hunion : ⋃ i, {z | ∃ g : G, ∃ p ∈ U i, g • s i p = z} ∩ Y i =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C)
    {v : StrongDual ℝ E → ENNReal}
    (hv : ∀ c, ∑' i, ∫⁻ b in {b | (c, b) ∈ U i ∧ s i (c, b) ∈ Y i},
      ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (c, b)| = C.indicator v c) :
    ((σ.liouvilleMeasure N).restrict
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n • (B.addHaar.restrict C).withDensity v := by
  set m : M → StrongDual ℝ E := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)
  have hm : Measurable m := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  -- The coordinates in `B` carry Lebesgue measure to the Haar measure of `B`.
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  have hLB : L = B.equivFunL.symm := funext fun a ↦ (B.equivFun_symm_apply a).symm
  have hL : MeasurableEmbedding L := hLB ▸ B.equivFunL.symm.toHomeomorph.measurableEmbedding
  have hLvol : volume.map L = B.addHaar := B.map_volume_sum_smul
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), smul_apply,
    withDensity_apply _ hA, Measure.restrict_restrict hA, smul_eq_mul, inter_comm, ← hunion,
    iUnion_inter]
  calc σ.liouvilleMeasure N
        (⋃ i, {z | ∃ g : G, ∃ p ∈ U i, g • s i p = z} ∩ Y i ∩ m ⁻¹' A)
      = ∑' i, σ.liouvilleMeasure N
          ({z | ∃ g : G, ∃ p ∈ U i, g • s i p = z} ∩ (Y i ∩ m ⁻¹' A)) := by
        simp_rw [← inter_assoc]
        exact measure_iUnion (fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left)
          fun i ↦ ((hSm i).inter (hY i)).inter (hm hA)
    _ = ∑' i, ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in L ⁻¹' A,
          ∫⁻ b in {b | (L a, b) ∈ U i ∧ s i (L a, b) ∈ Y i},
            ENNReal.ofReal |σ.fiberVolumeDensity r (s i) (L a, b)| :=
        tsum_congr fun i ↦ liouvilleMeasure_inter_inter_preimage_eq h B (hU i) (hs i) (hμs i)
          (hfree i) (hinj i) hexp hRB hper hlat hN (hY i) (hYG i) hA
    _ = ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ a in L ⁻¹' A, C.indicator v (L a) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun i ↦
          ((aemeasurable_indicator_fiberVolumeDensity B (hU i) (hs i)
            (hY i)).lintegral_prod_right'.congr (Filter.Eventually.of_forall
              (lintegral_indicator_fiberVolumeDensity B (hU i) (hs i) (hY i)))).restrict]
        exact congrArg _ (lintegral_congr fun a ↦ hv (L a))
    _ = ENNReal.ofReal (2 * Real.pi) ^ n * ∫⁻ c in A ∩ C, v c ∂B.addHaar := by
        rw [inter_comm, ← setLIntegral_indicator hC, ← hLvol, hL.restrict_map, hL.lintegral_map]

/-- **The Duistermaat–Heckman density over free values is `(2π)ⁿ` times the reduced volume.** Let
a connected commutative Lie group `G` with `n = dim G` act properly on a second-countable
symplectic manifold `(M, σ)` of dimension `2 N`, `N = r + n`, with Hamiltonian torus data
`(σ, μ)`, and let `R` be a `ℤ`-basis of the period lattice `{ξ | exp (2π ξ) = 1}` with dual basis
`B` of `𝔤*`. Let `C ⊆ 𝔤*` be open, with trivial stabilizers at all points over `C`. For `c ∈ C`, let
`π_c` read the level `μ⁻¹(c)` in a manifold `X_c` of dimension `2 r` with a two-form `τ_c`: `π_c`
is onto, identifies exactly the points of one `G`-orbit, and for every map `t` into the level,
smooth as a map into `M` at `b`, the composite `π_c ∘ t` is differentiable at `b` and pulls `τ_c`
back to the pullback of `σ` along `t`, as for the reduced space `μ⁻¹(c) / G` with its reduced
form. Then the pushforward along the moment map of the Liouville measure of `μ⁻¹(C)` is

`μ_* (|σ^N| / N!)|_{μ⁻¹(C)} = (2π)ⁿ |τ_c^r / r!|(X_c) dc`

on `C`, where `dc` is the Haar measure of `B`. -/
theorem map_liouvilleMeasure_restrict_preimage_eq_withDensity [ProperSMul G M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {N : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {τ : ∀ c, SmoothTwoForm J (X c)}
    {π : ∀ c, {x : M // (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c} → X c}
    (hπ : ∀ c ∈ C, ∀ x y, π c x = π c y ↔ ∃ g : G, g • (x : M) = y)
    (hπs : ∀ c ∈ C, Surjective (π c))
    (hτ : ∀ c ∈ C, ∀ (t : (Fin (2 * r) → ℝ) →
        {x : M // (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c}) (b),
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ (t b : M)) b →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π c ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ (t b : M)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π c ∘ t) (τ c).val b) :
    ((σ.liouvilleMeasure N).restrict
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (B.addHaar.restrict C).withDensity fun c ↦ (τ c).liouvilleMeasure r univ := by
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  set m : M → StrongDual ℝ E := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)
  have hmG (g : G) (x : M) : m (g • x) = m x := by simp [m, h.apply_smul_eq]
  have hdim : finrank ℝ E' = 2 * (r + finrank ℝ E) := by
    rw [Fact.out (p := finrank ℝ E' = 2 * N), ← hN, ← ContinuousLinearMap.dual_finrank_eq,
      finrank_eq_card_basis B, Fintype.card_fin]
  -- Countably many families of sections whose saturations `S i` cover `μ⁻¹(C)`, and disjoint
  -- invariant pieces `S i ∩ Y i` of these saturations.
  obtain ⟨T, hT, U, s, hUs, hcover⟩ := h.exists_countable_contMDiffOn_section_prod_iUnion_eq hσ
    hdim hC
  have : Countable T := hT.to_subtype
  set S : T → Set M := fun i ↦ {z | ∃ g : G, ∃ p ∈ U i, g • s i p = z}
  have hSG (i : T) (g : G) (z : M) (hz : z ∈ S i) : g • z ∈ S i := by
    obtain ⟨g', p, hp, rfl⟩ := hz
    exact ⟨g * g', p, hp, mul_smul _ _ _⟩
  have hSC (i : T) (z : M) (hz : z ∈ S i) : m z ∈ C := by
    obtain ⟨g, p, hp, rfl⟩ := hz
    rw [hmG, show m (s i p) = p.1 from (hUs i i.property).2.2.2.1 p hp]
    exact ((hUs i i.property).2.1 hp).1
  obtain ⟨Y, hYm, hYG, hsep, hcov⟩ := exists_measurableSet_smul_mem_pieces (S := S)
    (fun i ↦ (hUs i i.property).2.2.2.2.2.2.measurableSet) hSG
  have hcov' (x : M) (hx : m x ∈ C) : ∃ i : T, x ∈ S i ∧ x ∈ Y i := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover.symm ▸ ⟨hfree x hx, hx⟩ :
      x ∈ ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z})
    exact hcov ⟨y, hy⟩ x hxy
  refine map_liouvilleMeasure_restrict_preimage_eq_of_tsum h B hexp hRB hper hlat hN
    hC.measurableSet (U := fun i : T ↦ U i) (s := fun i ↦ s i) (fun i ↦ (hUs i i.property).1)
    (fun i ↦ (hUs i i.property).2.2.1) (fun i ↦ (hUs i i.property).2.2.2.1)
    (fun i ↦ (hUs i i.property).2.2.2.2.1) (fun i ↦ (hUs i i.property).2.2.2.2.2.1) hYm hYG
    (fun i ↦ (hUs i i.property).2.2.2.2.2.2.measurableSet)
    (fun i j hij ↦ disjoint_left.2 fun z hz hz' ↦ hsep i j hij z hz.1 hz.2 z hz'.1 hz'.2 1
      (one_smul _ _))
    (Set.ext fun x ↦ ⟨fun hx ↦ let ⟨i, hxi⟩ := mem_iUnion.1 hx; hSC i x hxi.1,
      fun hx ↦ mem_iUnion.2 (hcov' x hx)⟩) ?_
  -- The fibre volumes of the pieces add up to the reduced volume.
  refine tsum_setLIntegral_fiberVolumeDensity_eq_indicator (m := m) (ι := T)
    (U := fun i ↦ U i) (s := fun i ↦ s i) hπ hπs hτ
    (fun i ↦ (hUs i i.property).1) (fun i ↦ (hUs i i.property).2.1)
    (fun i ↦ (hUs i i.property).2.2.1) (fun i ↦ (hUs i i.property).2.2.2.1)
    (fun i ↦ (hUs i i.property).2.2.2.2.2.1) hYm
    (fun i j hij p hp p' hp' hpY hp'Y g ↦
      hsep i j hij _ ⟨1, p, hp, one_smul _ _⟩ hpY _ ⟨1, p', hp', one_smul _ _⟩ hp'Y g)
    fun x hx ↦ ?_
  obtain ⟨i, ⟨g, p, hp, rfl⟩, hxY⟩ := hcov' x hx
  have hp1 : p.1 = m (g • s i p) := by
    rw [hmG]
    exact ((hUs i i.property).2.2.2.1 p hp).symm
  refine ⟨i, p.2, by rwa [← hp1], ?_, g, by rw [← hp1]⟩
  simpa [← hp1] using hYG i g⁻¹ _ hxY

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
