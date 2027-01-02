/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.Continuous.Completion
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConstant
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Continuous.Restriction
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.RepresentationTheory.Subrepresentation.Comap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Smooth vectors of a representation on a normed space

Let `π` be a representation of a locally profinite group `G` by continuous operators on a normed
space `V`. Its smooth vectors, those with open stabilizer, form an algebraic representation `V^∞`
(`Representation.smoothVectors`). This file compares `V` with `V^∞`, and more generally with a dense
subrepresentation that is *admissible*: smooth, with finite-dimensional invariants under every
compact open subgroup.

The comparison rests on averaging over a compact subgroup `K`. If `S` is a dense smooth
subrepresentation, then averaging shows that the `K`-invariants of `S` are dense in those of `V`. If
they form a finite-dimensional space, they are closed, so they are all the `K`-invariants of `V`.
Hence a dense admissible subrepresentation contains every smooth vector.

## Main definitions

* `Representation.IntertwiningMap.equivSmoothVectors`: an injective intertwining map with dense
  image from an admissible representation `σ` to `π` is an equivalence of `σ` with the smooth
  vectors of `π`.
* `ContRepresentation.equivCompletionSmoothVectors`: an admissible representation on a normed space
  is equivalent to the smooth vectors of its completion.

## Main results

* `ContRepresentation.topologicalClosure_inf_invariants_restrict`: the `K`-invariants of a dense
  smooth subrepresentation are dense in the `K`-invariants.
* `Representation.IntertwiningMap.map_invariants_eq_of_denseRange`,
  `ContRepresentation.invariants_restrict_completion`: if the `K`-invariants of a smooth
  representation `σ` are finite-dimensional, then an intertwining map with dense image maps them
  onto the `K`-invariants of the target; in particular the completion has no others.
* `ContRepresentation.smoothVectors_eq_of_dense`,
  `Representation.IntertwiningMap.range_eq_smoothVectors`: a dense admissible subrepresentation, or
  a dense image of an admissible representation, is the space of smooth vectors.
* `ContRepresentation.mem_smoothVectors_completion_iff`: the smooth vectors of the completion of an
  admissible representation are the vectors of the representation.
* `ContRepresentation.dense_smoothVectors`: the smooth vectors of a strongly continuous
  representation on a Banach space are dense.
* `ContRepresentation.unitarilyEquivalent_completion_smoothVectors`: a strongly continuous
  representation of a locally profinite group on a Hilbert space is the completion of its smooth
  vectors.
* `ContRepresentation.isTopologicallyIrreducible_iff_of_denseRange`: a representation with a dense
  admissible subrepresentation `σ` is topologically irreducible exactly when `σ` is irreducible.
* `ContRepresentation.isTopologicallyIrreducible_iff_isIrreducible_smoothVectors`: a strongly
  continuous representation on a Banach space with admissible smooth vectors is topologically
  irreducible exactly when its smooth vectors form an irreducible representation.
* `ContRepresentation.isTopologicallyIrreducible_completion_iff`: the completion of an admissible
  representation is topologically irreducible exactly when the representation is irreducible.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995, §2.1, Propositions 2.1.5, 2.1.14 and 2.1.15, pp. 20–23.
-/

public section

open TauCeti Topology
open Representation.IntertwiningMap (mem_range mem_range')
open scoped ContRepresentation

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- **Averaging preserves density.** Let `S` be a dense smooth subrepresentation and `K` a compact
subgroup. Then the `K`-invariants of `S` are dense in the `K`-invariants of `V`. -/
theorem topologicalClosure_inf_invariants_restrict [IsTopologicalGroup G]
    {S : Subrepresentation π.toRepresentation}
    [Representation.IsSmooth S.toRepresentation] (hS : Dense (S : Set V)) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) :
    (S.toSubmodule ⊓ (π.restrict K.subtype).invariants).topologicalClosure =
      (π.restrict K.subtype).invariants := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Convexity is a statement over `ℝ`, so average over `K` in the underlying real representation.
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let σ := Representation.restrictScalars ℝ (S.toRepresentation.comp K.subtype)
  have : Representation.IsSmooth (S.toRepresentation.comp K.subtype) :=
    .comp continuous_subtypeVal
  -- The compact group `K` is a Baire space, so its operators are uniformly bounded.
  obtain ⟨C, -, hC⟩ := exists_norm_apply_le_of_isCompact_of_dense (π := π.restrict K.subtype) hS
    (fun v hv ↦ (continuous_subtypeVal.comp (Representation.isLocallyConstant_orbit
      (S.toRepresentation.comp K.subtype) ⟨v, hv⟩).continuous).congr fun k ↦ by
        simp [toRepresentation_apply]) isCompact_univ
  have hσ (k : K) (w : S.toSubmodule) : (σ k w : V) = π k w := by
    simp [σ, toRepresentation_apply]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ inf_le_right
    (isClosed_invariants _)) fun v hv ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hC' : 0 < max C 1 := by positivity
  obtain ⟨w, hw, hvw⟩ := Metric.dense_iff.1 hS v (ε / 2 / max C 1) (by positivity)
  have hord : HasUnitProOrder ℝ K := hK.hasUnitProOrder_of_algebra ℚ
  let u := σ.smoothAverage hord ⟨w, hvw⟩
  -- The orbit of `w` stays in the ball of radius `ε / 2` about `v`, hence so does its average.
  have hu : (u : V) ∈ Metric.closedBall v (ε / 2) := by
    refine ((convex_closedBall v (ε / 2)).linear_preimage
      (S.toSubmodule.subtype.restrictScalars ℝ)).smoothAverage_mem hord fun k ↦ ?_
    have hkv : π k v = v := mem_invariants_restrict.1 hv k k.property
    have hle : ‖w - v‖ ≤ ε / 2 / max C 1 := (mem_ball_iff_norm.1 hw).le
    simp only [Set.mem_preimage, LinearMap.coe_restrictScalars, Submodule.coe_subtype, hσ,
      mem_closedBall_iff_norm]
    calc ‖π k w - v‖ = ‖π k (w - v)‖ := by rw [map_sub, hkv]
      _ ≤ max C 1 * ‖w - v‖ := (hC k (Set.mem_univ k) _).trans (by gcongr; exact le_max_left _ _)
      _ ≤ ε / 2 := by rwa [le_div_iff₀' hC'] at hle
  refine ⟨u, ⟨u.property, mem_invariants_restrict.2 fun k hk ↦ ?_⟩, ?_⟩
  · rw [← hσ ⟨k, hk⟩, σ.apply_smoothAverage_apply]
  · rw [dist_comm]
    exact (Metric.mem_closedBall.1 hu).trans_lt (half_lt_self hε)

/-- Let `S` be a dense smooth subrepresentation and `K` a compact subgroup. If the `K`-invariants of
`S` form a finite-dimensional space, then they are all the `K`-invariants of `V`. -/
theorem invariants_restrict_le_of_dense [IsTopologicalGroup G]
    {S : Subrepresentation π.toRepresentation}
    [Representation.IsSmooth S.toRepresentation] (hS : Dense (S : Set V)) {K : Subgroup G}
    (hK : IsCompact (K : Set G))
    [Module.Finite 𝕜 (Representation.invariants (S.toRepresentation.comp K.subtype))] :
    (π.restrict K.subtype).invariants ≤ S.toSubmodule := by
  have hmap : S.toSubmodule ⊓ (π.restrict K.subtype).invariants =
      (Representation.invariants (S.toRepresentation.comp K.subtype)).map
        S.toSubmodule.subtype := by
    rw [Representation.map_subtype_invariants_toRepresentation_comp, ← toRepresentation_restrict,
      invariants_toRepresentation, inf_comm]
  have hclosed : IsClosed ((S.toSubmodule ⊓ (π.restrict K.subtype).invariants : Submodule 𝕜 V) :
      Set V) := by
    rw [hmap]
    exact Submodule.isClosed_of_finiteDimensional _
  rw [← topologicalClosure_inf_invariants_restrict hS hK,
    hclosed.submodule_topologicalClosure_eq]
  exact inf_le_left

/-- **The invariants of a dense image.** Let `f` be an intertwining map with dense image from a
smooth representation `σ` to `π`, and let `K` be a compact subgroup. If the `K`-invariants of `σ`
form a finite-dimensional space, for instance if `σ` is admissible and `K` is open, then `f` maps
them onto the `K`-invariants of `π`. -/
theorem _root_.Representation.IntertwiningMap.map_invariants_eq_of_denseRange
    [IsTopologicalGroup G] {U : Type*} [AddCommGroup U] [Module 𝕜 U] {σ : Representation 𝕜 G U}
    [Representation.IsSmooth σ] (f : σ.IntertwiningMap π.toRepresentation) (hf : DenseRange f)
    {K : Subgroup G} (hK : IsCompact (K : Set G))
    [Module.Finite 𝕜 (Representation.invariants (σ.comp K.subtype))] :
    (Representation.invariants (σ.comp K.subtype)).map f.toLinearMap =
      (π.restrict K.subtype).invariants := by
  have hle := (f.res K.subtype).map_invariants_le
  rw [f.toLinearMap_res] at hle
  rw [← invariants_toRepresentation, toRepresentation_restrict]
  refine le_antisymm hle fun v hv ↦ ?_
  -- Averaging over `K` maps the `K`-invariants of `σ` onto those of the image of `f`.
  let p := f.codRestrict f.range fun u ↦
    Subrepresentation.mem_toSubmodule.2 ((mem_range _ _ f _).2 ⟨u, rfl⟩)
  have hpf (u : U) : (p u : V) = f u := f.codRestrict_apply_coe _ _ u
  have hp : Function.Surjective p := fun w ↦ by
    obtain ⟨u, hu⟩ := (mem_range _ _ f w).1 (Subrepresentation.mem_toSubmodule.1 w.property)
    exact ⟨u, Subtype.ext ((hpf u).trans hu)⟩
  have := Representation.IsSmooth.of_surjective p hp
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Representation.IsSmooth (σ.comp K.subtype) := .comp continuous_subtypeVal
  have hpK := (p.res K.subtype).invariantsMap_surjective (hK.hasUnitProOrder_of_algebra ℚ)
    (by rwa [p.coe_res])
  have := Module.Finite.of_surjective _ hpK
  have hd : Dense (f.range : Set V) := Dense.mono (fun w ↦ (mem_range' _ _ f w).2) hf
  have hvS := invariants_restrict_le_of_dense hd hK
    (by rwa [← invariants_toRepresentation, toRepresentation_restrict])
  obtain ⟨w, hw, rfl⟩ :=
    (Representation.map_subtype_invariants_toRepresentation_comp f.range K.subtype).ge ⟨hv, hvS⟩
  obtain ⟨u, hu⟩ := hpK ⟨w, hw⟩
  have hu' : p u = w := by simpa using congrArg Subtype.val hu
  exact ⟨u, u.property, by rw [f.toLinearMap_apply, ← hpf, hu', Submodule.subtype_apply]⟩

/-- **The invariants of the completion.** Let `π` be smooth and `K` a compact subgroup. If the
`K`-invariants of `π` form a finite-dimensional space, for instance if `π` is admissible and `K` is
open, then they are all the `K`-invariants of the completion of `π`. -/
theorem invariants_restrict_completion [IsTopologicalGroup G] (π : ContRepresentation 𝕜 G V)
    [Representation.IsSmooth π.toRepresentation] {K : Subgroup G} (hK : IsCompact (K : Set G))
    [Module.Finite 𝕜 (Representation.invariants (π.toRepresentation.comp K.subtype))] :
    (π.completion.restrict K.subtype).invariants =
      (π.restrict K.subtype).invariants.map π.toCompletion.toIntertwiningMap.toLinearMap := by
  rw [← π.toCompletion.toIntertwiningMap.map_invariants_eq_of_denseRange
    π.denseRange_toCompletion hK, ← toRepresentation_restrict, invariants_toRepresentation]

section LocallyProfinite

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **A dense admissible image is the space of smooth vectors.** If an admissible representation `σ`
of a locally profinite group has an intertwining map with dense image to a representation `π` on a
normed space, then its image is the space of smooth vectors of `π`. -/
theorem _root_.Representation.IntertwiningMap.range_eq_smoothVectors
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {σ : Representation 𝕜 G U} [Representation.IsAdmissible σ]
    (f : σ.IntertwiningMap π.toRepresentation) (hf : DenseRange f) :
    f.range = π.toRepresentation.smoothVectors := by
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
  · obtain ⟨u, rfl⟩ := (mem_range _ _ f v).1 hv
    exact f.apply_mem_smoothVectors (Representation.IsSmooth.mem_smoothVectors u)
  obtain ⟨K, hK, hKv⟩ :=
    Representation.mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 hv
  have := Representation.IsAdmissible.finite_invariants (ρ := σ) K hK
  have hv' : v ∈ (π.restrict (K : Subgroup G).subtype).invariants :=
    mem_invariants_restrict.2 fun k hk ↦
      (toRepresentation_apply π k v).symm.trans (Representation.mem_stabilizer.1 (hKv hk))
  rw [← f.map_invariants_eq_of_denseRange hf hK] at hv'
  obtain ⟨u, -, hu⟩ := hv'
  exact (mem_range _ _ f v).2 ⟨u, hu⟩

/-- **A dense admissible subrepresentation is the space of smooth vectors.** In particular a
representation of a locally profinite group on a normed space has at most one dense admissible
subrepresentation. -/
theorem smoothVectors_eq_of_dense {S : Subrepresentation π.toRepresentation}
    [Representation.IsAdmissible S.toRepresentation] (hS : Dense (S : Set V)) :
    π.toRepresentation.smoothVectors = S := by
  rw [← S.subtype.range_eq_smoothVectors (by
    rw [Subrepresentation.coe_subtype]
    exact hS.denseRange_subtypeVal), S.range_subtype]

/-- An injective intertwining map with dense image from an admissible representation `σ` of a
locally profinite group to a representation `π` on a normed space, as an equivalence of `σ` with the
smooth vectors of `π`. -/
noncomputable def _root_.Representation.IntertwiningMap.equivSmoothVectors
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {σ : Representation 𝕜 G U} [Representation.IsAdmissible σ]
    (f : σ.IntertwiningMap π.toRepresentation) (hinj : Function.Injective f)
    (hf : DenseRange f) : σ.Equiv π.toRepresentation.smoothVectors.toRepresentation :=
  f.equivOfRange hinj <| by rw [← f.range_eq_smoothVectors hf, f.range_toSubmodule]

/-- The equivalence of `σ` with the smooth vectors of `π` is given by `f`. -/
@[simp]
theorem _root_.Representation.IntertwiningMap.coe_equivSmoothVectors_apply
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {σ : Representation 𝕜 G U} [Representation.IsAdmissible σ]
    (f : σ.IntertwiningMap π.toRepresentation) (hinj : Function.Injective f)
    (hf : DenseRange f) (u : U) :
    (f.equivSmoothVectors hinj hf u : V) = f u :=
  f.equivOfRange_apply_coe hinj _ u

variable [CompleteSpace V]

/-- The smooth vectors of a strongly continuous representation of a locally profinite group on a
Banach space are dense. -/
theorem dense_smoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v) :
    Dense (π.toRepresentation.smoothVectors : Set V) := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  refine (dense_setOf_exists_isCompact_mem_invariants_restrict π hπ).mono ?_
  rintro v ⟨J, -, hJ⟩
  exact Representation.mem_smoothVectors_iff_exists_openSubgroup.2
    ⟨J, fun g hg ↦ Representation.mem_stabilizer.2
      ((toRepresentation_apply π g v).trans (mem_invariants_restrict.1 hJ g hg))⟩

/-- **A representation on a Hilbert space is the completion of its smooth vectors**, if it is a
strongly continuous representation of a locally profinite group. -/
theorem unitarilyEquivalent_completion_smoothVectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {π : ContRepresentation 𝕜 G H}
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    (π.subrepresentation π.toRepresentation.smoothVectors.toSubmodule
      π.toRepresentation.smoothVectors.contRepresentation_apply_mem_toSubmodule
        ).completion.UnitarilyEquivalent π :=
  unitarilyEquivalent_completion_subrepresentation _ (dense_smoothVectors hπ)

/-- **Irreducible smooth vectors force topological irreducibility.** A strongly continuous
representation of a locally profinite group on a Banach space is topologically irreducible if its
smooth vectors form an irreducible representation. -/
theorem isTopologicallyIrreducible_of_isIrreducible_smoothVectors
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (h : π.toRepresentation.smoothVectors.toRepresentation.IsIrreducible) :
    π.IsTopologicallyIrreducible := by
  have := Representation.IsIrreducible.nontrivial h
  have : Nontrivial V :=
    π.toRepresentation.smoothVectors.toSubmodule.subtype_injective.nontrivial
  refine .mk fun U hU ↦ ?_
  have : CompleteSpace U.toSubmodule := hU.completeSpace_coe
  let πU := π.subrepresentation U.toSubmodule U.contRepresentation_apply_mem_toSubmodule
  have hdU : Dense (πU.toRepresentation.smoothVectors : Set U.toSubmodule) :=
    dense_smoothVectors (continuous_subrepresentation_apply hπ)
  -- The smooth vectors of `V` that lie in `U` form a subrepresentation of the smooth vectors.
  let T := U.comap π.toRepresentation.smoothVectors.subtype
  have hT' (v : π.toRepresentation.smoothVectors.toSubmodule) : v ∈ T ↔ (v : V) ∈ U := by
    simp [T]
  refine (h.eq_bot_or_eq_top T).imp (fun hT ↦ ?_) fun hT ↦ ?_
  · have hzero : πU.toRepresentation.smoothVectors.toSubmodule ≤ ⊥ := fun w hw ↦ by
      have hwV : (w : V) ∈ π.toRepresentation.smoothVectors :=
        π.subrepresentationInclusion_apply U w ▸
          Representation.IntertwiningMap.apply_mem_smoothVectors
            (π.subrepresentationInclusion U).toIntertwiningMap hw
      have hwT := (hT' ⟨w, hwV⟩).2 w.property
      rw [hT, Subrepresentation.mem_bot, Subtype.ext_iff] at hwT
      exact (Submodule.mem_bot 𝕜).2 (Subtype.ext hwT)
    have htop : (⊤ : Submodule 𝕜 U.toSubmodule) ≤ ⊥ :=
      (Submodule.dense_iff_topologicalClosure_eq_top.1 hdU).ge.trans
        (Submodule.topologicalClosure_minimal _ hzero (by simp))
    exact Subrepresentation.toSubmodule_injective
      ((Submodule.eq_bot_iff _).2 fun v hv ↦
        congrArg Subtype.val (htop (x := ⟨v, hv⟩) Submodule.mem_top))
  · have hle : (π.toRepresentation.smoothVectors : Set V) ⊆ U := fun v hv ↦
      (hT' ⟨v, hv⟩).1 (hT ▸ Subrepresentation.mem_top)
    exact SetLike.coe_injective ((hU.closure_eq.symm.trans
      ((dense_smoothVectors hπ).mono hle).closure_eq))

omit [CompleteSpace V]

/-- **Dense admissible subrepresentations of irreducible representations are irreducible.** If an
admissible representation `σ` has an injective intertwining map with dense image to a topologically
irreducible representation of a locally profinite group on a normed space, then `σ` is
irreducible. -/
theorem IsTopologicallyIrreducible.isIrreducible_of_denseRange (h : π.IsTopologicallyIrreducible)
    {U : Type*} [AddCommGroup U] [Module 𝕜 U] {σ : Representation 𝕜 G U}
    [Representation.IsAdmissible σ] (f : σ.IntertwiningMap π.toRepresentation)
    (hinj : Function.Injective f) (hf : DenseRange f) : σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial U := by
    obtain ⟨u, hu⟩ := hf.exists_mem_open isOpen_compl_singleton (exists_ne (0 : V))
    exact ⟨u, 0, fun h0 ↦ hu (by simp [h0])⟩
  refine ⟨fun T ↦ or_iff_not_imp_left.2 fun hT ↦ ?_⟩
  -- The closure of the image of `T` in `V` is invariant and nonzero, so the image is dense.
  let g := f.comp T.subtype
  have hg (t : T.toSubmodule) : g t = f t := by simp [g]
  have hgπ (x : G) {w : V} (hw : w ∈ g.range.toSubmodule) : π x w ∈ g.range.toSubmodule := by
    simpa only [toRepresentation_apply] using g.range.apply_mem_toSubmodule x hw
  have hgd : DenseRange g := by
    have hd : Dense (g.range.toSubmodule : Set V) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2
        ((((isTopologicallyIrreducible_iff_forall_closed_invariant π).1 h).2 _
          g.range.toSubmodule.isClosed_topologicalClosure fun x v hv ↦
            map_mem_closure (π x).continuous hv fun _ ↦ hgπ x).resolve_left fun h0 ↦ hT ?_)
    · exact hd.mono fun w hw ↦ (mem_range' _ _ g w).1 (Subrepresentation.mem_toSubmodule.1 hw)
    refine eq_bot_iff.2 fun t ht ↦ (Submodule.mem_bot 𝕜).2 (hinj ?_)
    rw [map_zero, ← hg ⟨t, ht⟩]
    exact (Submodule.mem_bot 𝕜).1 (h0.le (g.range.toSubmodule.le_topologicalClosure
      (Subrepresentation.mem_toSubmodule.2 ((mem_range _ _ g _).2 ⟨_, rfl⟩))))
  -- So both images are the space of smooth vectors.
  have hgf : g.range = f.range :=
    (g.range_eq_smoothVectors hgd).trans (f.range_eq_smoothVectors hf).symm
  refine eq_top_iff.2 fun u _ ↦ ?_
  obtain ⟨t, ht⟩ := (mem_range _ _ g (f u)).1 (hgf ▸ (mem_range _ _ f _).2 ⟨u, rfl⟩)
  exact hinj ((hg t).symm.trans ht) ▸ t.property

/-- A representation of a locally profinite group on a normed space that contains an admissible
representation `σ` as a dense subrepresentation is topologically irreducible exactly when `σ` is
irreducible. -/
theorem isTopologicallyIrreducible_iff_of_denseRange {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {σ : Representation 𝕜 G U} [Representation.IsAdmissible σ]
    (f : σ.IntertwiningMap π.toRepresentation) (hinj : Function.Injective f)
    (hf : DenseRange f) : π.IsTopologicallyIrreducible ↔ σ.IsIrreducible := by
  refine ⟨fun h ↦ h.isIrreducible_of_denseRange f hinj hf, fun h ↦
    isTopologicallyIrreducible_of_completion ?_⟩
  let F := π.toCompletion.toIntertwiningMap.comp f
  have hF (u : U) : F u = (f u : UniformSpace.Completion V) := by simp [F]
  have hFinj : Function.Injective F := fun u u' huu' ↦
    hinj (UniformSpace.Completion.coe_injective V (by rw [← hF, ← hF, huu']))
  have hFd : DenseRange F := by
    rw [funext hF]
    exact UniformSpace.Completion.denseRange_coe.comp hf (UniformSpace.Completion.continuous_coe V)
  let _ : NormedSpace ℝ (UniformSpace.Completion V) := NormedSpace.restrictScalars ℝ 𝕜 _
  have hπ : ∀ x, Continuous fun g ↦ π.completion g x := continuous_apply_of_dense hFd <| by
    rintro _ ⟨u, rfl⟩
    exact ((σ.isLocallyConstant_orbit u).comp F).continuous.congr fun g ↦ by
      rw [Function.comp_apply, F.isIntertwining, toRepresentation_apply]
  exact isTopologicallyIrreducible_of_isIrreducible_smoothVectors hπ
    ((F.equivSmoothVectors hFinj hFd).isIrreducible h)

/-- **Irreducibility is read off the smooth vectors.** A strongly continuous representation of a
locally profinite group on a Banach space, with admissible smooth vectors, is topologically
irreducible exactly when its smooth vectors form an irreducible representation. -/
theorem isTopologicallyIrreducible_iff_isIrreducible_smoothVectors [CompleteSpace V]
    [Representation.IsAdmissible π.toRepresentation.smoothVectors.toRepresentation]
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    π.IsTopologicallyIrreducible ↔
      π.toRepresentation.smoothVectors.toRepresentation.IsIrreducible :=
  isTopologicallyIrreducible_iff_of_denseRange π.toRepresentation.smoothVectors.subtype
    (by simp) <| by
      rw [Subrepresentation.coe_subtype]
      exact (dense_smoothVectors hπ).denseRange_subtypeVal

/-- **The smooth vectors of the completion** of an admissible representation `π` of a locally
profinite group are the vectors of `π` itself. -/
theorem mem_smoothVectors_completion_iff [Representation.IsAdmissible π.toRepresentation]
    {x : UniformSpace.Completion V} :
    x ∈ π.completion.toRepresentation.smoothVectors ↔ ∃ v : V, v = x := by
  rw [← π.toCompletion.toIntertwiningMap.range_eq_smoothVectors π.denseRange_toCompletion,
    mem_range]
  simp

/-- The equivalence of an admissible representation `π` of a locally profinite group with the smooth
vectors of its completion. -/
noncomputable def equivCompletionSmoothVectors (π : ContRepresentation 𝕜 G V)
    [Representation.IsAdmissible π.toRepresentation] :
    π.toRepresentation.Equiv π.completion.toRepresentation.smoothVectors.toRepresentation :=
  π.toCompletion.toIntertwiningMap.equivSmoothVectors π.toCompletion_injective
    π.denseRange_toCompletion

/-- The equivalence of an admissible representation with the smooth vectors of its completion is the
embedding into the completion. -/
@[simp]
theorem coe_equivCompletionSmoothVectors_apply (π : ContRepresentation 𝕜 G V)
    [Representation.IsAdmissible π.toRepresentation] (v : V) :
    (π.equivCompletionSmoothVectors v : UniformSpace.Completion V) = v :=
  (π.toCompletion.toIntertwiningMap.coe_equivSmoothVectors_apply _ _ v).trans
    (π.toCompletion_apply v)

/-- **Irreducibility of the completion.** The completion of an admissible representation of a
locally profinite group is topologically irreducible exactly when the representation is
irreducible. -/
theorem isTopologicallyIrreducible_completion_iff
    [Representation.IsAdmissible π.toRepresentation] :
    π.completion.IsTopologicallyIrreducible ↔ π.toRepresentation.IsIrreducible :=
  isTopologicallyIrreducible_iff_of_denseRange π.toCompletion.toIntertwiningMap
    π.toCompletion_injective π.denseRange_toCompletion

end LocallyProfinite

end ContRepresentation
