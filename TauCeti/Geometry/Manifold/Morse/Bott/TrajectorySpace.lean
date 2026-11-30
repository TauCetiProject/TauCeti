/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.Morse.Bott.Transversality
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Spaces of unparametrized trajectories between critical submanifolds

Let `X` be a pseudo-gradient field adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold `M` of dimension `n`, and
let `C` and `D` be disjoint pieces of the critical set on the levels `c` and `d`: sets of critical
points on single levels, each containing every critical point near each of its points, such as two
critical submanifolds. Time translation acts on the trajectories from `C` to `D`, the points of

`W^u(C) ∩ W^s(D) = (⋃ p ∈ C, W^u(p)) ∩ ⋃ q ∈ D, W^s(q)`,

and the space `𝓜(C, D)` of *unparametrized* trajectories is the quotient by this action
(`Flow.orbitRelOn`), with the quotient topology. This file constructs its source and target maps
and its manifold structure; the declarations named below are in the namespace
`TauCeti.IsBottAdaptedPseudoGradient`.

* **Source and target.** A trajectory starts at the backward endpoint of any of its points, a point
  of `C`, and ends at the forward endpoint, a point of `D`. These endpoints are constant along
  orbits, so they descend to continuous maps `trajectorySource : 𝓜(C, D) → M` and
  `trajectoryTarget : 𝓜(C, D) → M`, with values in `C` and `D`.
* **Level slices.** `f` strictly decreases along each trajectory, from `c` to `d`, so the general
  results of `TauCeti.Dynamics.Flow.LevelCrossing` apply: time translation is a proper action
  (`isProperMap_restrict_pair`), and `𝓜(C, D)` is homeomorphic to every level slice
  `W^u(C) ∩ W^s(D) ∩ {f = e}` with `d < e < c` (`exists_orbitQuotient_homeomorph_levelSlice`).
* **Manifold structure.** If `W^u(C)` and `W^s(D)` meet transversally and the Morse indices of `-f`
  on `C` and of `f` on `D` are constant, equal to `k` and `l`, then the level slices are embedded
  submanifolds of dimension `n - k - l - 1`
  (`TauCeti.Geometry.Manifold.Morse.Bott.Transversality`). Transporting their charts makes
  `𝓜(C, D)` a smooth manifold of this dimension on which the source and target maps are smooth
  (`exists_isManifold_orbitQuotient`). When `C` lies in a Morse–Bott critical submanifold of
  dimension `dim C` on which `f` has index `λ_C`, and `f` has index `λ_D` on `D`, the dimension is
  `λ_C - λ_D + dim C - 1`
  (`exists_isManifold_orbitQuotient_of_isNondegenerateCriticalSubmanifold`).

For `C = {a}` and `D = {b}` these are the spaces of unparametrized Morse trajectories of
`TauCeti.Geometry.Manifold.Morse.Stable.TrajectorySpace`.

## Main definitions

* `trajectorySource`, `trajectoryTarget`: the source and target maps `𝓜(C, D) → M`.

## Main results

* `trajectorySource_mem`, `trajectoryTarget_mem`, `continuous_trajectorySource`,
  `continuous_trajectoryTarget`: the source and target maps are continuous, with values in `C`
  and `D`.
* `isProperMap_restrict_pair`: time translation on `W^u(C) ∩ W^s(D)` is a proper action.
* `exists_orbitQuotient_homeomorph_levelSlice`: `𝓜(C, D)` is homeomorphic to each intermediate
  level slice.
* `exists_isManifold_orbitQuotient`,
  `exists_isManifold_orbitQuotient_of_isNondegenerateCriticalSubmanifold`: under transversality
  and constant indices, `𝓜(C, D)` is a smooth manifold of dimension `n - k - l - 1`, that is
  `λ_C - λ_D + dim C - 1`, with smooth source and target maps.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (trajectory spaces between critical submanifolds,
  their endpoint maps and their dimension).
* D. M. Austin and P. J. Braam, *Morse–Bott theory and equivariant cohomology*, in *The Floer
  memorial volume*, Progr. Math. 133, Birkhäuser, 1995, Section 3.
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5
  (Morse–Bott functions).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C D : Set M} {c d e : ℝ}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)

/-! ### Source and target maps -/

section Endpoints

/-- The **source map** of the space of unparametrized trajectories from `C` to `D`: a trajectory
starts at the backward endpoint of any of its points, a point of `C`
(`TauCeti.IsBottAdaptedPseudoGradient.trajectorySource_mem`). -/
noncomputable def trajectorySource (C D : Set M) :
    Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) → M :=
  Quotient.lift (fun y ↦ hX.unstableEndpoint y.val) fun x y h ↦ by
    obtain ⟨t, ht⟩ := (Flow.orbitRelOn_apply x y).1 h
    rw [← ht, unstableEndpoint_flow]

/-- The **target map** of the space of unparametrized trajectories from `C` to `D`: a trajectory
ends at the forward endpoint of any of its points, a point of `D`
(`TauCeti.IsBottAdaptedPseudoGradient.trajectoryTarget_mem`). -/
noncomputable def trajectoryTarget (C D : Set M) :
    Quotient (hX.flow.orbitRelOn
      ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) → M :=
  Quotient.lift (fun y ↦ hX.stableEndpoint y.val) fun x y h ↦ by
    obtain ⟨t, ht⟩ := (Flow.orbitRelOn_apply x y).1 h
    rw [← ht, stableEndpoint_flow]

/-- The source of the trajectory through `y` is the backward endpoint of `y`. -/
@[simp]
theorem trajectorySource_mk
    (y : ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :
    hX.trajectorySource C D (Quotient.mk _ y) = hX.unstableEndpoint y :=
  (rfl)

/-- The target of the trajectory through `y` is the forward endpoint of `y`. -/
@[simp]
theorem trajectoryTarget_mk
    (y : ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) :
    hX.trajectoryTarget C D (Quotient.mk _ y) = hX.stableEndpoint y :=
  (rfl)

/-- A trajectory from `C` to `D` starts in `C`. -/
theorem trajectorySource_mem (γ : Quotient (hX.flow.orbitRelOn
    ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) :
    hX.trajectorySource C D γ ∈ C := by
  induction γ using Quotient.inductionOn with
  | h y =>
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 y.property.1
    rwa [trajectorySource_mk, hX.unstableEndpoint_eq_iff_mem_unstableSet.2 hyp]

/-- A trajectory from `C` to `D` ends in `D`. -/
theorem trajectoryTarget_mem (γ : Quotient (hX.flow.orbitRelOn
    ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) :
    hX.trajectoryTarget C D γ ∈ D := by
  induction γ using Quotient.inductionOn with
  | h y =>
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 y.property.2
    rwa [trajectoryTarget_mk, hX.stableEndpoint_eq_iff_mem_stableSet.2 hyq]

/-- **The source map is continuous.** If `C` is a set of points on the level `c` of `f` containing
every critical point near each of its points, the source map of the trajectories from `C` to `D`
is continuous for the quotient topology. -/
theorem continuous_trajectorySource (hC : ∀ p ∈ C, f p = c)
    (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C) :
    Continuous (hX.trajectorySource C D) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    ((hX.continuousOn_unstableEndpoint hC hCo).comp_continuous continuous_subtypeVal
      fun y ↦ y.property.1).congr fun y ↦ (hX.trajectorySource_mk y).symm

/-- **The target map is continuous.** If `D` is a set of points on the level `d` of `f` containing
every critical point near each of its points, the target map of the trajectories from `C` to `D`
is continuous for the quotient topology. -/
theorem continuous_trajectoryTarget (hD : ∀ q ∈ D, f q = d)
    (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D) :
    Continuous (hX.trajectoryTarget C D) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    ((hX.continuousOn_stableEndpoint hD hDo).comp_continuous continuous_subtypeVal
      fun y ↦ y.property.2).congr fun y ↦ (hX.trajectoryTarget_mk y).symm

end Endpoints

/-! ### Level slices -/

section LevelSlice

variable (hC : ∀ p ∈ C, f p = c) (hD : ∀ q ∈ D, f q = d)
include hX hC hD

/-- Some level is met by every trajectory from `C` to `D`: if there are trajectories, the level of
any point on one of them. -/
private theorem exists_forall_exists_flow_eq (hCD : Disjoint C D) :
    ∃ e, ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      ∃ t, f (hX.flow t y) = e := by
  rcases ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q).eq_empty_or_nonempty
    with h | ⟨y, hy⟩
  · exact ⟨0, by simp [h]⟩
  · have he := hX.mem_Ioo_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hC hD hCD hy
    exact ⟨f y, fun z hz ↦
      (hX.existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hC hD hz he.1
        he.2).exists⟩

/-- **Time translation on trajectories between pieces is a proper action.** For disjoint pieces `C`
and `D` on the levels `c` and `d`, the action map `(t, y) ↦ (φ_t y, y)` of the flow on
`W^u(C) ∩ W^s(D)`, with its subspace topology, is proper. -/
theorem isProperMap_restrict_pair (hCD : Disjoint C D) :
    IsProperMap fun ty : ℝ × ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩
        ⋃ q ∈ D, hX.flow.stableSet q) ↦
      ((hX.flow.restrict (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D))
        ty.1 ty.2, ty.2) := by
  obtain ⟨e, hex⟩ := hX.exists_forall_exists_flow_eq hC hD hCD
  exact Flow.isProperMap_restrict_pair
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet hX.flow C D)
    hX.mdifferentiable.continuous.continuousOn
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy) hex

/-- **Unparametrized trajectories between pieces are a level slice.** For pieces `C` and `D` on the
levels `c` and `d` and a value `e` with `d < e < c`, the space of unparametrized trajectories from
`C` to `D` is homeomorphic to the level slice `W^u(C) ∩ W^s(D) ∩ {f = e}`, by a homeomorphism
sending a point of the slice to its orbit class. -/
theorem exists_orbitQuotient_homeomorph_levelSlice (hde : d < e) (hec : e < c) :
    ∃ Φ : Quotient (hX.flow.orbitRelOn
          ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) ≃ₜ
        ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}),
      ∀ y, Φ.symm y = Quotient.mk _ ⟨y.val, y.property.1⟩ := by
  have hCD : Disjoint C D := disjoint_left.2 fun x hxC hxD ↦ by linarith [hC x hxC, hD x hxD]
  exact ⟨_, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet hX.flow C D)
    hX.mdifferentiable.continuous.continuousOn
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy)
    fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hC hD hy
      hde hec).exists⟩

/-- **The space of trajectories between pieces is a manifold.** Let `C` and `D` be disjoint pieces
of the critical set on the levels `c` and `d`, each containing every critical point near each of
its points, with the Morse index of `-f` equal to `k` on `C` and that of `f` equal to `l` on `D`.
If `W^u(C)` and `W^s(D)` meet transversally along `W^u(C) ∩ W^s(D)`, then the space of
unparametrized trajectories from `C` to `D` is a smooth manifold modelled on any subspace `L` of
dimension `n - k - l - 1`, on which the source and target maps are smooth. Its charts are those of
a level slice, transported along `exists_orbitQuotient_homeomorph_levelSlice`. -/
theorem exists_isManifold_orbitQuotient (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
    (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D) (hCD : Disjoint C D)
    {k l : ℕ} (hk : ∀ p ∈ C, manifoldMorseIndex 𝓘(ℝ, E) (-f) p = k)
    (hl : ∀ q ∈ D, manifoldMorseIndex 𝓘(ℝ, E) f q = l)
    (htr : ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L + k + l + 1 = Module.finrank ℝ E) :
    ∃ cs : ChartedSpace L (Quotient (hX.flow.orbitRelOn
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))),
      letI := cs
      IsManifold 𝓘(ℝ, L) ∞ (Quotient (hX.flow.orbitRelOn
          ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ (hX.trajectorySource C D) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ (hX.trajectoryTarget C D) := by
  obtain ⟨e, hex⟩ := hX.exists_forall_exists_flow_eq hC hD hCD
  obtain ⟨cs, hM, hemb⟩ :=
    hX.exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet_level hfs
      hC hCo hD hDo hCD (e := e) hk hl (fun y hy ↦ htr y hy.1) hL
  let := cs
  -- The space of trajectories is homeomorphic to the level slice at `e`.
  let Φ := Flow.orbitQuotientHomeomorphLevelSlice
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet hX.flow C D)
    hX.mdifferentiable.continuous.continuousOn
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy) hex
  -- Read through `Φ`, the source and target maps are the endpoint maps on the slice.
  have hsrc : hX.trajectorySource C D = (hX.unstableEndpoint ∘ Subtype.val) ∘ Φ := by
    funext γ
    induction γ using Quotient.inductionOn with
    | h y => simp [Φ, Flow.coe_orbitQuotientHomeomorphLevelSlice_mk]
  have htgt : hX.trajectoryTarget C D = (hX.stableEndpoint ∘ Subtype.val) ∘ Φ := by
    funext γ
    induction γ using Quotient.inductionOn with
    | h y => simp [Φ, Flow.coe_orbitQuotientHomeomorphLevelSlice_mk]
  let := Φ.pullbackChartedSpace (H := L)
  -- For the charts pulled back along `Φ`, the homeomorphism `Φ` is smooth.
  have hΦ : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ Φ := by
    have h := (Φ.pullbackDiffeomorph 𝓘(ℝ, L) ∞).contMDiff
    rwa [Homeomorph.coe_pullbackDiffeomorph] at h
  refine ⟨Φ.pullbackChartedSpace, Φ.pullback_isManifold 𝓘(ℝ, L) ∞, ?_, ?_⟩
  · rw [hsrc]
    exact (hX.contMDiff_unstableEndpoint_comp hC hCo hemb.contMDiff
      fun z ↦ z.property.1.1).comp hΦ
  · rw [htgt]
    exact (hX.contMDiff_stableEndpoint_comp hD hDo hemb.contMDiff
      fun z ↦ z.property.1.2).comp hΦ

/-- **The dimension of the space of Morse–Bott trajectories.** Let `C` be a nonempty piece of the
critical set on the level `c`, contained in a Morse–Bott critical submanifold `i : N → M` modelled
on `E'`, on which `f` has Morse index `m`, and let `D` be a piece on the level `d`, disjoint from
`C`, on which `f` has Morse index `l`. If `W^u(C)` and `W^s(D)` meet transversally along
`W^u(C) ∩ W^s(D)`, then the space of unparametrized trajectories from `C` to `D` is a smooth
manifold of dimension `m - l + dim N - 1`, on which the source and target maps are smooth. -/
theorem exists_isManifold_orbitQuotient_of_isNondegenerateCriticalSubmanifold
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
    {i : SmoothEmbedding J 𝓘(ℝ, E) n N M} (hi : i.IsNondegenerateCriticalSubmanifold f)
    (hn : n ≠ 0) (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
    (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D) (hCD : Disjoint C D)
    (hCi : C ⊆ range i) (hCne : C.Nonempty) {m l : ℕ}
    (hm : ∀ p ∈ C, manifoldMorseIndex 𝓘(ℝ, E) f p = m)
    (hl : ∀ q ∈ D, manifoldMorseIndex 𝓘(ℝ, E) f q = l)
    (htr : ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L + l + 1 = m + Module.finrank ℝ E') :
    ∃ cs : ChartedSpace L (Quotient (hX.flow.orbitRelOn
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))),
      letI := cs
      IsManifold 𝓘(ℝ, L) ∞ (Quotient (hX.flow.orbitRelOn
          ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q))) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ (hX.trajectorySource C D) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ (hX.trajectoryTarget C D) := by
  -- At each point of `C` the indices of `f` and `-f` and `dim N` add up to `n`, so the index of
  -- `-f` is `n - m - dim N` on `C`.
  have hind (p) (hp : p ∈ C) : manifoldMorseIndex 𝓘(ℝ, E) f p +
      manifoldMorseIndex 𝓘(ℝ, E) (-f) p + Module.finrank ℝ E' = Module.finrank ℝ E := by
    obtain ⟨s, rfl⟩ := hCi hp
    exact hi.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank hn s
  obtain ⟨p₀, hp₀⟩ := hCne
  have h₀ := hind p₀ hp₀
  rw [hm p₀ hp₀] at h₀
  refine hX.exists_isManifold_orbitQuotient hC hD hfs hCo hDo hCD
    (k := Module.finrank ℝ E - m - Module.finrank ℝ E') (fun p hp ↦ ?_) hl htr (by omega)
  have h := hind p hp
  rw [hm p hp] at h
  omega

end LevelSlice

end IsBottAdaptedPseudoGradient

end TauCeti
