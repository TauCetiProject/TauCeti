/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
public import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Null
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section.Family
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Duistermaat–Heckman density over free values and for effective actions

Let a commutative Lie group `G` of dimension `n`, every element of which is an exponential, such as
a torus, act smoothly on a Lindelöf (equivalently, second-countable) manifold `M` of dimension
`2N = 2 (r + n)`, preserving a nondegenerate two-form `σ`, with momentum map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `B` be a basis of `𝔤*` dual to generators `R`
of the period lattice of the exponential map, and let `C ⊆ 𝔤*` be an open set of values over which
the action is free. For `c ∈ C` the reduced space `X_c = μ⁻¹(c) / G` has dimension `2r` and carries
the reduced form `τ_c`. This file proves the theorem of Duistermaat and Heckman over `C`: the
Duistermaat–Heckman measure `μ_* |σᴺ / N!|` restricted to `C` is the lattice-normalised Lebesgue
measure, the image of Lebesgue measure under `a ↦ ∑ⱼ aⱼ Bⱼ`, with density

`c ↦ (2π)ⁿ vol(X_c, τ_c)`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`).
The reduced spaces enter only through their defining properties: for each `c ∈ C`, a smooth
embedding `i_c : P_c → M` onto the level `μ⁻¹(c)` and a differentiable surjection
`π_c : P_c → X_c` whose fibres are the orbits, with `π_c^* τ_c = i_c^* σ`.

For a compact connected `G` and the basis `B` dual to a basis of the period lattice, the
lattice-normalised measure is the Lebesgue measure for which the weight lattice has covolume one
(`TauCeti.Toric.IsIntegralLattice.dualMeasure`), and the theorem reads
`DH_μ = (2π)ⁿ vol(X_c, τ_c) dualMeasure` over `C`
(`duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

Without freeness over `C`, the same density computes the pushforward of the Liouville measure of
the free locus only. Over an arbitrary open set `C` of values, the pushforward along `μ` of the
Liouville measure of the *free locus*, the points with trivial stabilizer and momentum in `C`, has
the density `c ↦ (2π)ⁿ vol(X_c, τ_c)` for the free part `X_c` of the reduced space, the quotient of
the points of `μ⁻¹(c)` with trivial stabilizer
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_setOf_stabilizer_eq_bot_eq_withDensity`).
This is the Duistermaat–Heckman measure over `C` only when the points with nontrivial stabilizer
and momentum in `C` carry no Liouville measure: when the action is free over `C`, the free locus
over `C` is all of `μ⁻¹(C)`, which gives the theorem over free values, and for effective actions
on connected `M` these points form a null set (below). In general they need not: if the action
has a nontrivial kernel, the free locus is empty.

The proof glues the local formula of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`
over a cover of the free locus by saturations of sections.

* **Sections through free points.** Countably many sections of the momentum map over open sets of
  `𝔤* × ℝ^{2r}`, each meeting every orbit at most once, have open saturations covering the free
  locus over `C` (`exists_countable_contMDiffOn_section_prod_iUnion_eq`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`).
* **Gluing.** The disjointed parts of these saturations are measurable and invariant. On each part
  the local formula computes the Duistermaat–Heckman measure, with density `(2π)ⁿ` times the
  reduced volume of the slices of the part. Over a level `c`, the slices of the parts, read in
  `X_c`, are disjoint and cover `X_c`, so these reduced volumes add up to `vol(X_c, τ_c)`.

**Effective actions.** If the action is effective and `M` is connected, the points with nontrivial
stabilizer form a null set (`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot`), so they carry no
Liouville measure, and the Duistermaat–Heckman measure restricted to any open set `C` of values is
`(2π)ⁿ` times the volume of the free part of the reduced space
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity_of_faithfulSMul`).
This covers values over which the action is only locally free, where the reduced space is an
orbifold, as well as critical values; in both cases the density is read through the part of the
reduced space where the action is free.

For `r = 0` the reduced spaces are points, and the theorem recovers the density `2π` of the
height function on the sphere over the open interval of heights
(`TauCeti.duistermaatHeckmanMeasure_sphereAreaForm_height`) and of the reversed circle action on
`ℂ` over the positive values, for which `μ⁻¹[0, R]` has area `2πR`
(`Module.Basis.duistermaatHeckmanMeasure_weightMomentMap_neg`).

When `μ` is proper and the levels are connected, the Liouville volumes of the reduced spaces
`P ⧸ G` of presentations `P` of the levels are given by one polynomial over a star-shaped set of
regular values (`exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). Reading the density here through these reduced spaces, so
that it is a polynomial on such sets, and showing that the critical values form a null set are not
part of this file.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`:
  over an open set of values with free action, the Duistermaat–Heckman measure is
  lattice-normalised Lebesgue measure with density `(2π)ⁿ` times the reduced volume.
* `duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: the same for a torus, with the Lebesgue measure for
  which the weight lattice has covolume one.
* `map_liouvilleMeasure_restrict_setOf_stabilizer_eq_bot_eq_withDensity`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over any open set of values, the pushforward of the
  Liouville measure of the free locus has density `(2π)ⁿ` times the volume of the free part of the
  reduced space.
* `duistermaatHeckmanMeasure_restrict_eq_withDensity_of_faithfulSMul` and
  `duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul`, in the
  namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`: for an effective action on a connected
  manifold, the Duistermaat–Heckman measure over any open set of values has density `(2π)ⁿ` times
  the volume of the free part of the reduced space.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 3.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set Topology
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
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP}
  {n r : ℕ} {R : Fin n → E}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### Gluing the local formula over the levels -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [T2Space G]
  [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- **A slice of a section read in a reduced space.** Let `i : P → M` be a smooth embedding and
`π : P → X` a differentiable map whose fibres lie in orbits, with `π^* τ = i^* σ`. For a map `s`
over an open set `U`, meeting every orbit at most once, whose slice `b ↦ s (c, b)` takes values in
the image of `i`, the slice read in `X`, `q = π ∘ i⁻¹ ∘ s (c, ·)`, is differentiable and injective
on `{b | (c, b) ∈ U}`, and there it pulls `τ` back to the form the slice pulls `σ` back to. -/
private theorem reducedSlice_spec {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [Nonempty P]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] {i : P → M}
    {π : P → X} {τ : SmoothTwoForm J X} (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    (hπ : MDifferentiable IP J π) (hfib : ∀ p p', π p = π p' → ∃ g : G, g • i p = i p')
    (hτ : TauCeti.mpullback IP J π τ.val = TauCeti.mpullback IP 𝓘(ℝ, E') i σ.val)
    {c : StrongDual ℝ E} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hmem : ∀ b : Fin (2 * r) → ℝ, (c, b) ∈ U → s (c, b) ∈ range i)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') :
    MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ invFun i ∘ fun b ↦ s (c, b))
        {b | (c, b) ∈ U} ∧
      InjOn (π ∘ invFun i ∘ fun b ↦ s (c, b)) {b | (c, b) ∈ U} ∧
      ∀ b ∈ {b | (c, b) ∈ U},
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ invFun i ∘ fun b ↦ s (c, b)) τ.val b := by
  have hV : IsOpen {b | (c, b) ∈ U} := hU.preimage (by fun_prop)
  have hsV : ContMDiffOn 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ s (c, b)) {b | (c, b) ∈ U} :=
    hs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ hb ↦ hb
  have heq (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U) :
      ∀ᶠ b' in 𝓝 b, (fun b ↦ s (c, b)) b' ∈ range i :=
    Filter.eventually_of_mem (hV.mem_nhds hb) hmem
  have hlift (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U) :=
    hi.contMDiffAt_invFun_comp (hsV.contMDiffAt (hV.mem_nhds hb)) (heq b hb)
  refine ⟨fun b hb ↦ (MDifferentiableAt.comp b (hπ _)
    ((hlift b hb).mdifferentiableAt (by simp))).mdifferentiableWithinAt,
    fun b hb b' hb' hbb' ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hfib _ _ hbb'
    simp only [comp_apply] at hg
    rw [invFun_eq (hmem b hb), invFun_eq (hmem b' hb')] at hg
    exact congrArg Prod.snd (hinj _ hb _ hb' g hg)
  · have hℓ := (hlift b hb).mdifferentiableAt (by simp)
    have hiℓ : MDifferentiableAt IP 𝓘(ℝ, E') i ((invFun i ∘ fun b ↦ s (c, b)) b) :=
      (hi.isImmersion.isImmersionAt _).contMDiffAt.mdifferentiableAt (by simp)
    have hiℓf : i ∘ (invFun i ∘ fun b ↦ s (c, b)) =ᶠ[𝓝 b] fun b ↦ s (c, b) :=
      (heq b hb).mono fun _ hb' ↦ invFun_eq hb'
    rw [hiℓf.symm.mpullback_eq, mpullback_comp_at hℓ hiℓ, ← hτ, ← mpullback_comp_at hℓ (hπ _)]

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [T2Space G] [FiniteDimensional ℝ E'] in
/-- **The slices of disjoint invariant pieces of saturations tile a reduced space.** Let
`i : P → M` be a smooth embedding onto the part `m⁻¹(c) ∩ F` of the level of an invariant map `m`
in a set `F`, and `π : P → X` a differentiable map onto a manifold `X` whose fibres are the orbits,
with `π^* τ = i^* σ`. Let `s k` be sections of `m` over open sets `U k` with values in `F`, meeting
every orbit at most once, and `T k` disjoint measurable invariant sets in their saturations,
covering `m⁻¹(c) ∩ F`. Then the integrals of the absolute fibre volume densities over the slices
`{b | (c, b) ∈ U k, s k (c, b) ∈ T k}` add up to the Liouville volume of `X`. -/
private theorem tsum_setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_univ
    [Fact (finrank ℝ E'' = 2 * r)] {m : M → StrongDual ℝ E}
    (hm : ∀ (g : G) (x : M), m (g • x) = m x) {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {i : P → M} {π : P → X}
    {τ : SmoothTwoForm J X} (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    (hπ : MDifferentiable IP J π) (hπsurj : Surjective π)
    (hfib : ∀ p p', π p = π p' ↔ ∃ g : G, g • i p = i p')
    (hτ : TauCeti.mpullback IP J π τ.val = TauCeti.mpullback IP 𝓘(ℝ, E') i σ.val)
    {c : StrongDual ℝ E} {F : Set M} (hrange : range i = m ⁻¹' {c} ∩ F)
    {U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {T : ℕ → Set M} (hU : ∀ k, IsOpen (U k))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k))
    (hμs : ∀ k, ∀ p ∈ U k, m (s k p) = p.1) (hsF : ∀ k, ∀ p ∈ U k, s k p ∈ F)
    (hinj : ∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p')
    [MeasurableSpace M] [BorelSpace M] (hT : ∀ k, MeasurableSet (T k))
    (hTG : ∀ k, ∀ g : G, ∀ x ∈ T k, g • x ∈ T k) (hTd : Pairwise (Disjoint on T))
    (hTsat : ∀ k, T k ⊆ {x | ∃ g : G, ∃ p ∈ U k, g • s k p = x})
    (hcover : m ⁻¹' {c} ∩ F ⊆ ⋃ k, T k) :
    ∑' k, ∫⁻ b in {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k},
        ENNReal.ofReal |σ.fiberVolumeDensity r (s k) (c, b)| = τ.liouvilleMeasure r univ := by
  have hmem (k : ℕ) (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U k) : s k (c, b) ∈ range i :=
    hrange ▸ ⟨(hμs k _ hb : m (s k (c, b)) = c), hsF k _ hb⟩
  rcases isEmpty_or_nonempty P with hP | hP
  · -- Over an empty level the slices and the reduced space are empty.
    have : IsEmpty X := ⟨fun y ↦ isEmptyElim (hπsurj y).choose⟩
    have hW (k : ℕ) : {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ isEmptyElim (hmem k b hb.1).choose
    simp [hW, univ_eq_empty_iff.2 ‹IsEmpty X›]
  have hq (k : ℕ) := reducedSlice_spec (r := r) (σ := σ) hi hπ (fun p p' ↦ (hfib p p').1) hτ
    (hU k) (hs k) (hmem k) (hinj k)
  have hc : Continuous fun b : Fin (2 * r) → ℝ ↦ (c, b) := by fun_prop
  have hV (k : ℕ) : IsOpen {b | (c, b) ∈ U k} := (hU k).preimage hc
  have hW (k : ℕ) : MeasurableSet {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k} :=
    (σ.measurableSet_and_aemeasurable_fiberVolumeDensity (hU k) ((hs k).of_le (by simp)) (hT k)
      hc volume).1
  have hiℓ (k : ℕ) (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U k) :
      i (invFun i (s k (c, b))) = s k (c, b) := invFun_eq (hmem k b hb)
  -- Each slice integral is the reduced volume of the image of the slice in `X`.
  rw [tsum_congr fun k ↦ SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image
    (hV k) (hq k).1 (hq k).2.1 (hW k) (fun _ hb ↦ hb.1)
    (fun b hb ↦ ((hs k).contMDiffAt ((hU k).mem_nhds hb.1)).mdifferentiableAt (by simp))
    (fun b hb ↦ (hq k).2.2 b hb.1), ← measure_iUnion]
  · congr 1
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨p, rfl⟩ := hπsurj y
    have hpc : i p ∈ m ⁻¹' {c} ∩ F := hrange ▸ mem_range_self p
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hpc)
    obtain ⟨g, ⟨c', b⟩, hp', hgp'⟩ := hTsat k hk
    obtain rfl : c' = c := by
      have h1 := hμs k _ hp'
      rw [← hm g, hgp'] at h1
      exact h1.symm.trans hpc.1
    refine mem_iUnion.2 ⟨k, b, ⟨hp', by simpa [← hgp'] using hTG k g⁻¹ _ hk⟩, (hfib _ _).2 ⟨g, ?_⟩⟩
    rw [comp_apply, hiℓ k b hp', hgp']
  · intro k l hkl
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    obtain ⟨g, hg⟩ := (hfib _ _).1 hbb'
    simp only [comp_apply] at hg
    rw [hiℓ l b' hb'.1, hiℓ k b hb.1] at hg
    exact Set.disjoint_left.1 (hTd hkl) hb.2 (hg ▸ hTG l g _ hb'.2)
  · exact fun k ↦ (hW k).image_of_continuousOn_injOn ((hq k).1.continuousOn.mono fun _ hb ↦ hb.1)
      ((hq k).2.1.mono fun _ hb ↦ hb.1)

omit [T2Space G] in
/-- **Countably many sections cover the free locus.** Under a proper action, a sequence of
sections of the momentum map over open sets of parameters with first coordinates in an open set
`C`, with values in free orbits and each meeting every orbit at most once, has open saturations
covering the points with trivial stabilizer and momentum in `C`: an enumeration of the countable
family of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`.
-/
private theorem exists_seq_section [SecondCountableTopology M] [ProperSMul G M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hdim : finrank ℝ E' = 2 * (r + finrank ℝ E)) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hne : {x | MulAction.stabilizer G x = ⊥ ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C}.Nonempty) :
    ∃ (U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)))
      (s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M),
      (∀ k, IsOpen (U k)) ∧ (∀ k, ∀ p ∈ U k, p.1 ∈ C) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k)) ∧
      (∀ k, ∀ p ∈ U k, (LinearMap.toContinuousLinearMap (μ (s k p)) : StrongDual ℝ E) = p.1) ∧
      (∀ k, ∀ p ∈ U k, MulAction.stabilizer G (s k p) = ⊥) ∧
      (∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p') ∧
      (∀ k, IsOpen {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) ∧
      ⋃ k, {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y} =
        {x | MulAction.stabilizer G x = ⊥ ∧
          (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} := by
  obtain ⟨T, hTc, U, s, hU, hcov⟩ :=
    h.exists_countable_contMDiffOn_section_prod_iUnion_eq (r := r) hσ hdim hC
  obtain ⟨f, rfl⟩ := hTc.exists_eq_range (by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov.symm ▸ hy)
    exact ⟨x, hx⟩)
  have hk (k : ℕ) := hU (f k) (mem_range_self k)
  exact ⟨fun k ↦ U (f k), fun k ↦ s (f k), fun k ↦ (hk k).1, fun k _ hp ↦ ((hk k).2.1 hp).1,
    fun k ↦ (hk k).2.2.1, fun k ↦ (hk k).2.2.2.1, fun k ↦ (hk k).2.2.2.2.1,
    fun k ↦ (hk k).2.2.2.2.2.1, fun k ↦ (hk k).2.2.2.2.2.2, by rw [← hcov, biUnion_range]⟩

/-- **Gluing the local formula over disjoint pieces of saturations.** Let `T k` be disjoint
measurable invariant sets, each in the saturation of a section `s k` as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`.
The pushforward along the momentum map of the Liouville measure of their union is the image under
`a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `(2π)ⁿ` times the sum over `k` of the integrals of
`|J|` over the slices `{b | (c, b) ∈ U k, s k (c, b) ∈ T k}` of the level `c = ∑ⱼ aⱼ Bⱼ`. -/
private theorem map_liouvilleMeasure_restrict_iUnion_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ k, IsOpen (U k))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k))
    (hμs : ∀ k, ∀ p ∈ U k, (LinearMap.toContinuousLinearMap (μ (s k p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ k, ∀ p ∈ U k, MulAction.stabilizer G (s k p) = ⊥)
    (hinj : ∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {T : ℕ → Set M}
    (hT : ∀ k, MeasurableSet (T k)) (hTG : ∀ k, ∀ g : G, ∀ x ∈ T k, g • x ∈ T k)
    (hTd : Pairwise (Disjoint on T))
    (hTsat : ∀ k, T k ⊆ {x | ∃ g : G, ∃ p ∈ U k, g • s k p = x}) :
    ((σ.liouvilleMeasure N).restrict (⋃ k, T k)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦ ∑' k,
          ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U k ∧ s k (∑ j, a j • B j, b) ∈ T k},
            ENNReal.ofReal |σ.fiberVolumeDensity r (s k) (∑ j, a j • B j, b)|).map
          fun a ↦ ∑ j, a j • B j := by
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hL : Measurable fun a : Fin n → ℝ ↦ ∑ j, a j • B j :=
    (by fun_prop : Continuous fun a : Fin n → ℝ ↦ ∑ j, a j • B j).measurable
  have hk (k : ℕ) := h.map_liouvilleMeasure_restrict_inter_eq_withDensity B (hU k) (hs k)
    (hμs k) (hfree k) (hinj k) hexp hRB hper hlat hN (hT k) (hTG k)
  rw [Measure.restrict_iUnion hTd hT, Measure.map_sum hμ.aemeasurable]
  ext1 A hA
  rw [Measure.sum_apply _ hA, smul_apply, Measure.map_apply hL hA,
    withDensity_apply _ (hL hA), smul_eq_mul, lintegral_tsum fun k ↦
      (SmoothTwoForm.aemeasurable_setLIntegral_fiberVolumeDensity σ B (hU k)
        ((hs k).of_le (by simp)) (hT k)).restrict, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk' := hk k
  rw [inter_eq_right.2 (hTsat k)] at hk'
  rw [hk', smul_apply, Measure.map_apply hL hA, withDensity_apply _ (hL hA), smul_eq_mul]

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
/-- If no point of `F` has momentum in `C`, then every reduced space over `C` presented by the
part of its level in `F` is empty: the indicator of `C` weighted by the reduced volumes vanishes. -/
private theorem indicator_liouvilleMeasure_univ_eq_zero [Fact (finrank ℝ E'' = 2 * r)]
    {m : M → StrongDual ℝ E} {C : Set (StrongDual ℝ E)} {F : Set M}
    {P : StrongDual ℝ E → Type*} {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)]
    [∀ c, ChartedSpace H'' (X c)] [∀ c, IsManifold J ∞ (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hrange : ∀ c ∈ C, range (i c) = m ⁻¹' {c} ∩ F) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hne : {x | x ∈ F ∧ m x ∈ C} = ∅) (c : StrongDual ℝ E) :
    C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) c = 0 := by
  refine indicator_apply_eq_zero.2 fun hc ↦ ?_
  have : IsEmpty (X c) := ⟨fun y ↦ by
    obtain ⟨p, -⟩ := hπsurj c hc y
    obtain ⟨hm, hF⟩ : i c p ∈ m ⁻¹' {c} ∩ F := hrange c hc ▸ mem_range_self (f := i c) p
    exact eq_empty_iff_forall_notMem.1 hne (i c p) ⟨hF, (mem_singleton_iff.1 hm).symm ▸ hc⟩⟩
  rw [univ_eq_empty_iff.2 this, measure_empty]

/-- **The Duistermaat–Heckman measure of the free locus.** Let `μ` be the momentum map of
Hamiltonian torus data for a nondegenerate two-form `σ` on a Lindelöf manifold `M` of dimension
`2N`, `B` a basis of `𝔤*` dual to generators `R` of the period lattice, and `C` an open set of
values. For each `c ∈ C` let `i c : P c → M` be a smooth embedding onto the free part of the level,
the points `x` with `μ(x) = c` and trivial stabilizer, and `π c : P c → X c` a differentiable
surjection onto a manifold of dimension `2r = 2N - 2n` whose fibres are the orbits, with
`(π c)^* (τ c) = (i c)^* σ`: `X c` is the free part of the reduced space with its reduced form
`τ c`. Then the pushforward along `μ` of the Liouville measure of the points with trivial
stabilizer and momentum in `C` is the lattice-normalised Lebesgue measure, the image of Lebesgue
measure under `a ↦ ∑ⱼ aⱼ Bⱼ`, with density `c ↦ (2π)ⁿ vol(X c, τ c)` on `C`. -/
theorem map_liouvilleMeasure_restrict_setOf_stabilizer_eq_bot_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} ∩
        {x | MulAction.stabilizer G x = ⊥})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    ((σ.liouvilleMeasure N).restrict {x | MulAction.stabilizer G x = ⊥ ∧
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)).map
          fun a ↦ ∑ j, a j • B j := by
  rcases eq_empty_or_nonempty {x | MulAction.stabilizer G x = ⊥ ∧
    (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} with hne | hne
  · have h0 : (fun a : Fin n → ℝ ↦
        C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)) = 0 :=
      funext fun a ↦ indicator_liouvilleMeasure_univ_eq_zero (J := J) hrange hπsurj hne _
    rw [hne, Measure.restrict_empty, Measure.map_zero, h0, withDensity_zero, Measure.map_zero,
      smul_zero]
  have : CompactSpace G :=
    compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one B hexp hRB hper
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hdim : finrank ℝ E' = 2 * (r + finrank ℝ E) := by
    rw [Fact.out (p := finrank ℝ E' = 2 * N), ← hN, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := E) (F' := ℝ)).finrank_eq.symm.trans Subspace.dual_finrank_eq,
      Module.finrank_eq_card_basis B, Fintype.card_fin]
  have := ChartedSpace.secondCountable_of_lindelof E' M
  obtain ⟨U, s, hU, hUC, hs, hμs, hfree, hinj, hopen, hcov⟩ := exists_seq_section h hσ hdim hC hne
  -- Disjoint invariant pieces of the saturations of the sections tile the free locus over `C`.
  have hsat (k : ℕ) (g : G) (x : M) (hx : x ∈ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) :
      g • x ∈ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y} :=
    hx.elim fun g' ⟨p, hp, hx⟩ ↦ ⟨g * g', p, hp, by rw [mul_smul, hx]⟩
  have hTG (k : ℕ) (g : G) (x : M) (hx : x ∈ disjointed
      (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k) :
      g • x ∈ disjointed (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k := by
    rw [disjointed_eq_inter_compl] at hx ⊢
    simp only [mem_inter_iff, mem_iInter₂, mem_compl_iff] at hx ⊢
    exact ⟨hsat k g x hx.1, fun l hl hgx ↦ hx.2 l hl (by simpa using hsat l g⁻¹ _ hgx)⟩
  have hTU : ⋃ k, disjointed (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k =
      {x | MulAction.stabilizer G x = ⊥ ∧
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} :=
    iUnion_disjointed.trans hcov
  have hTm := MeasurableSet.disjointed fun k ↦ (hopen k).measurableSet
  rw [← hTU, map_liouvilleMeasure_restrict_iUnion_eq_withDensity h B hU hs hμs hfree hinj hexp
    hRB hper hlat hN hTm hTG (disjoint_disjointed _) (disjointed_subset _)]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun a ↦ ?_)))
  by_cases ha : ∑ j, a j • B j ∈ C
  · rw [indicator_of_mem ha]
    exact tsum_setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_univ
      (m := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
      (fun g x ↦ by simp only [h.apply_smul_eq]) (hi _ ha) (hπ _ ha) (hπsurj _ ha) (hfib _ ha)
      (hτ _ ha) (hrange _ ha) hU hs hμs hfree hinj hTm hTG (disjoint_disjointed _)
      (disjointed_subset _) fun x ⟨hx, hxF⟩ ↦ hTU.symm ▸ ⟨hxF, by
        simp only [mem_preimage, mem_singleton_iff] at hx
        rwa [hx]⟩
  · rw [indicator_of_notMem ha]
    exact tsum_eq_zero_iff.2 fun k ↦ setLIntegral_measure_zero _ _
      (measure_mono_null (fun b hb ↦ (ha (hUC k _ hb.1)).elim) measure_empty)

/-- **The Duistermaat–Heckman measure over free regular values.** Let `μ` be the momentum map of
Hamiltonian torus data for a nondegenerate two-form `σ` on a Lindelöf manifold `M` of dimension
`2N`, `B` a basis of `𝔤*` dual to generators `R` of the period lattice, and `C` an open set of
values over which the action is free. For each `c ∈ C` let `i c : P c → M` be a smooth embedding
onto the level `μ⁻¹(c)`, and `π c : P c → X c` a differentiable surjection onto a manifold of
dimension `2r = 2N - 2n` whose fibres are the orbits, with `(π c)^* (τ c) = (i c)^* σ`: `X c` is
the reduced space with its reduced form `τ c`. Then the Duistermaat–Heckman measure restricted to
`C` is the lattice-normalised Lebesgue measure, the image of Lebesgue measure under
`a ↦ ∑ⱼ aⱼ Bⱼ`, with density `c ↦ (2π)ⁿ vol(X c, τ c)`. -/
theorem duistermaatHeckmanMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)).map
          fun a ↦ ∑ j, a j • B j := by
  -- Over `C` every point is free, so the free locus over `C` is all of `μ⁻¹(C)`.
  have hset : {x | MulAction.stabilizer G x = ⊥ ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C :=
    ext fun x ↦ ⟨And.right, fun hx ↦ ⟨hfree x hx, hx⟩⟩
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def, Measure.restrict_map
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable hC.measurableSet, ← hset]
  refine h.map_liouvilleMeasure_restrict_setOf_stabilizer_eq_bot_eq_withDensity hσ B hexp hRB hper
    hlat hN hC hi (fun c hc ↦ ?_) hπ hπsurj hfib hτ
  rw [hrange c hc]
  refine (inter_eq_left.2 fun x hx ↦ hfree x ?_).symm
  simp only [mem_preimage, mem_singleton_iff] at hx
  rwa [hx]

/-- **Reading a density in lattice-normalized form.** If a measure `ν` on `𝔤*` is `(2π)ⁿ` times
the image of Lebesgue measure under `a ↦ ∑ⱼ aⱼ Bⱼ` with density `f (∑ⱼ aⱼ Bⱼ)` for every basis
`B` dual to generators `R` of the period lattice, then `ν` is `(2π)ⁿ` times the lattice-normalized
measure with density `f`: take `B` dual to a basis of the period lattice. -/
private theorem eq_smul_withDensity_dualMeasure_of_forall_dual [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] (hn : finrank ℝ E = n) {ν : Measure (StrongDual ℝ E)}
    (f : StrongDual ℝ E → ENNReal)
    (hν : ∀ (R : Fin n → E) (B : Basis (Fin n) ℝ (StrongDual ℝ E)),
      (∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g) →
      (∀ i j, B j (R i) = if i = j then 1 else 0) →
      (∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1) →
      (∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
        ∀ j, ∃ k : ℤ, B j v = k) →
      ν = ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦ f (∑ j, a j • B j)).map
          fun a ↦ ∑ j, a j • B j) :
    ν = ENNReal.ofReal (2 * Real.pi) ^ n •
      (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity f := by
  set hL := isIntegralLattice_periodLatticeMap I G
  have := hL.free
  have := hL.finite
  let b : Basis (Fin n) ℤ (periodLattice I G) :=
    Module.finBasisOfFinrankEq ℤ _ (hL.finrank_eq.trans hn)
  set B := hL.dualBasis b
  rw [hν (fun i ↦ periodLatticeMap I G (b i)) B mulInvariantExp_surjective
    (fun i j ↦ hL.dualBasis_apply_apply b j i)
    (fun i ↦ (mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 ⟨b i, rfl⟩)
    (fun _ hv ↦ exists_dualBasis_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one b hv)]
  -- `a ↦ ∑ⱼ aⱼ Bⱼ` is the inverse of the dual coordinates, which carry `dualMeasure` to volume.
  have he (a : Fin n → ℝ) : ∑ j, a j • B j = B.equivFun.symm a := (B.equivFun_symm_apply a).symm
  simp only [he]
  exact congrArg _ (hL.map_withDensity_comp_dualBasis_equivFun_symm b f)

/-- **The Duistermaat–Heckman measure over free values, lattice-normalized.** For a Hamiltonian
action of a torus `G` of dimension `n` on a Lindelöf manifold of dimension `2N = 2 (r + n)` with a
nondegenerate two-form, and an open set `C` of values over which the action is free, the
Duistermaat–Heckman measure restricted to `C` is `(2π)ⁿ` times the Lebesgue measure for which the
weight lattice has covolume one, with density the reduced volume `vol(X_c, τ_c)`. This is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity` for
the basis of `𝔤*` dual to a basis of the period lattice. -/
theorem duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate) (hn : finrank ℝ E = n)
    (hN : r + n = N) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          (C.indicator fun c ↦ (τ c).liouvilleMeasure r univ) :=
  eq_smul_withDensity_dualMeasure_of_forall_dual hn _ fun _ B hexp hRB hper hlat ↦
    h.duistermaatHeckmanMeasure_restrict_eq_withDensity hσ B hexp hRB hper hlat hN hC hfree hi
      hrange hπ hπsurj hfib hτ

/-- **The Duistermaat–Heckman measure of an effective action.** Let `μ` be the momentum map of
Hamiltonian torus data for a nondegenerate two-form `σ` on a connected Lindelöf manifold `M` of
dimension `2N`, for an effective action, `B` a basis of `𝔤*` dual to generators `R` of the period
lattice, and `C` an open set of values, over which the action need not be free. For each `c ∈ C`
let `i c : P c → M` be a smooth embedding onto the free part of the level, the points `x` with
`μ(x) = c` and trivial stabilizer, and `π c : P c → X c` a differentiable surjection onto a
manifold of dimension `2r = 2N - 2n` whose fibres are the orbits, with `(π c)^* (τ c) = (i c)^* σ`:
`X c` is the free part of the reduced space with its reduced form `τ c`. Then the
Duistermaat–Heckman measure restricted to `C` is the lattice-normalised Lebesgue measure, the
image of Lebesgue measure under `a ↦ ∑ⱼ aⱼ Bⱼ`, with density `c ↦ (2π)ⁿ vol(X c, τ c)`: the points
with nontrivial stabilizer carry no Liouville measure. -/
theorem duistermaatHeckmanMeasure_restrict_eq_withDensity_of_faithfulSMul
    [FaithfulSMul G M] [PreconnectedSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} ∩
        {x | MulAction.stabilizer G x = ⊥})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)).map
          fun a ↦ ∑ j, a j • B j := by
  have : CompactSpace G :=
    compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one B hexp hRB hper
  -- The points with nontrivial stabilizer form a null set, so they carry no Liouville measure.
  have hnull : σ.liouvilleMeasure N {x | MulAction.stabilizer G x = ⊥}ᶜ = 0 := by
    let : MeasurableSpace E' := borel E'
    have : BorelSpace E' := ⟨rfl⟩
    have : ProperSpace E' := FiniteDimensional.proper_real E'
    have := ChartedSpace.secondCountable_of_lindelof E' M
    have := ChartedSpace.locallyCompactSpace E' M
    rw [liouvilleMeasure_def]
    exact RoughForm.measure_eq_zero_of_isNullSet _ (Lie.isNullSet_setOf_stabilizer_ne_bot I)
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def, Measure.restrict_map
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable hC.measurableSet,
    ← h.map_liouvilleMeasure_restrict_setOf_stabilizer_eq_bot_eq_withDensity hσ B hexp hRB hper
      hlat hN hC hi hrange hπ hπsurj hfib hτ]
  -- Up to the null set of points with nontrivial stabilizer, `μ⁻¹(C)` is the free locus over `C`.
  refine congrArg (Measure.map _) (Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩))
  · exact measure_mono_null (t := {x | MulAction.stabilizer G x = ⊥}ᶜ)
      (fun x hx hF ↦ hx.2 ⟨hF, hx.1⟩) hnull
  · exact measure_mono_null (fun x hx ↦ absurd hx.1.2 hx.2) measure_empty

/-- **The Duistermaat–Heckman measure of an effective action, lattice-normalized.** For an
effective Hamiltonian action of a torus `G` of dimension `n` on a connected Lindelöf manifold of
dimension `2N = 2 (r + n)` with a nondegenerate two-form, and an open set `C` of values, the
Duistermaat–Heckman measure restricted to `C` is `(2π)ⁿ` times the Lebesgue measure for which the
weight lattice has covolume one, with density the volume `vol(X_c, τ_c)` of the free part of the
reduced space. This is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity_of_faithfulSMul`
for the basis of `𝔤*` dual to a basis of the period lattice. -/
theorem duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure_of_faithfulSMul
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] [FaithfulSMul G M]
    [PreconnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate) (hn : finrank ℝ E = n)
    (hN : r + n = N) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} ∩
        {x | MulAction.stabilizer G x = ⊥})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          (C.indicator fun c ↦ (τ c).liouvilleMeasure r univ) :=
  eq_smul_withDensity_dualMeasure_of_forall_dual hn _ fun _ B hexp hRB hper hlat ↦
    h.duistermaatHeckmanMeasure_restrict_eq_withDensity_of_faithfulSMul hσ B hexp hRB hper hlat hN
      hC hi hrange hπ hπsurj hfib hτ

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
