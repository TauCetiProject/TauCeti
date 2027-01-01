/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Invariants
public import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Star
import TauCeti.Topology.InverseSystem

/-!
# The local space of rooted maps

A local map is a coherent sequence of finite rooted-map balls. The ball of radius zero is always
the vertex map. A finite rooted map gives its sequence of balls, and these sequences are exactly
the eventually constant local maps.

The local space is Polish for the subspace topology of the product of discrete spaces of finite
rooted maps. Continuity and measurability of maps into the local space are tested on their balls
at each radius. Agreement at a fixed radius gives a clopen cylinder, and the cylinders form a
countable basis. Convergence is eventual agreement at each radius. Planarity at every radius
defines a closed subspace. The stars rooted at their centers show that the full local space is
noncompact.

This is the local topology of N. Curien, *Peeling random planar maps*, §2.1.2, Proposition 2.3.
The Polish-space and basis proofs for locally finite plane trees use the same constructions in
`TauCeti.LocallyFiniteTree.polishSpace` and
`TauCeti.LocallyFiniteTree.countable_and_isTopologicalBasis_range_setOf_truncate_eq`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace TauCeti

/-- A local map is a sequence of finite rooted maps in which taking the ball of radius `r`
of the next term gives the term at `r`. It inherits the product topology and σ-algebra
via the subtype. -/
abbrev LocalMap : Type :=
  {b : ℕ → RootedMap // ∀ r, RootedMap.ball r (b (r + 1)) = b r}

namespace LocalMap

/-- The finite rooted ball of radius `r` of a local map. -/
def ball (T : LocalMap) (r : ℕ) : RootedMap := T.val r

/-- Reading a ball from a sequence equipped with a coherence proof. -/
@[simp]
theorem ball_mk {b : ℕ → RootedMap} {hb : ∀ r, RootedMap.ball r (b (r + 1)) = b r}
    {r : ℕ} : ball ⟨b, hb⟩ r = b r := (rfl)

/-- Reading a ball is evaluation of the underlying sequence. -/
theorem ball_def (T : LocalMap) (r : ℕ) : T.ball r = T.val r := (rfl)

/-- Two local maps are equal when their balls agree at each radius. -/
@[ext]
theorem ext {T S : LocalMap} (h : ∀ r, T.ball r = S.ball r) : T = S :=
  Subtype.ext (funext fun r ↦ by simpa only [ball_def] using h r)

/-- Coherence of the balls at consecutive radii. -/
@[simp]
theorem ball_ball_succ (T : LocalMap) (r : ℕ) :
    RootedMap.ball r (T.ball (r + 1)) = T.ball r := by
  simpa only [ball_def] using T.property r

/-- Taking the radius-`r` ball of the radius-`R` ball gives the radius-`r` ball when `r ≤ R`. -/
theorem ball_ball (T : LocalMap) {r R : ℕ} (h : r ≤ R) :
    RootedMap.ball r (T.ball R) = T.ball r := by
  induction R, h using Nat.le_induction with
  | base =>
    rw [← T.ball_ball_succ r, RootedMap.ball_ball le_rfl]
  | succ R hR ih =>
    calc
      RootedMap.ball r (T.ball (R + 1)) =
          RootedMap.ball r (RootedMap.ball R (T.ball (R + 1))) :=
        (RootedMap.ball_ball hR _).symm
      _ = T.ball r := (congrArg (RootedMap.ball r) (T.ball_ball_succ R)).trans ih

/-- Taking the radius-`r` ball of the radius-`R` ball gives the ball at the smaller radius. -/
@[simp]
theorem ball_ball_eq_ball_min (T : LocalMap) (r R : ℕ) :
    RootedMap.ball r (T.ball R) = T.ball (min r R) := by
  rcases le_total r R with hrR | hRr
  · rw [min_eq_left hrR]
    exact T.ball_ball hrR
  · rw [min_eq_right hRr]
    exact RootedMap.ball_eq_self_of_le (T.ball_ball le_rfl) hRr

/-- The ball of radius zero is the vertex map. -/
@[simp]
theorem ball_zero (T : LocalMap) : T.ball 0 = .vertexMap := by
  rw [← T.ball_ball_succ 0, RootedMap.ball_zero]

/-- View a finite rooted map as the coherent sequence of all its balls. -/
noncomputable def ofRootedMap (b : RootedMap) : LocalMap :=
  ⟨fun r ↦ RootedMap.ball r b, fun _ ↦ RootedMap.ball_ball (Nat.le_succ _) b⟩

/-- The balls of a finite rooted map agree with its balls in the local space. -/
@[simp]
theorem ball_ofRootedMap (b : RootedMap) (r : ℕ) :
    (ofRootedMap b).ball r = RootedMap.ball r b := by
  unfold ofRootedMap
  exact ball_mk

/-- The local map with no edges, whose balls are all the vertex map. -/
def vertexMap : LocalMap := ⟨fun _ ↦ .vertexMap, RootedMap.ball_vertexMap⟩

/-- Every ball of the local vertex map is the finite vertex map. -/
@[simp]
theorem ball_vertexMap {r : ℕ} : vertexMap.ball r = .vertexMap := by
  unfold vertexMap
  exact ball_mk

/-- A local map has the finite vertex map as its ball exactly at radius zero or when it is the
local vertex map. -/
@[simp]
theorem ball_eq_vertexMap_iff (T : LocalMap) (r : ℕ) :
    T.ball r = .vertexMap ↔ r = 0 ∨ T = vertexMap := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inl hr
    refine Or.inr (ext fun R ↦ ?_)
    have hmax : T.ball (max r R) = .vertexMap :=
      (RootedMap.ball_eq_vertexMap_iff.1 ((T.ball_ball (le_max_left r R)).trans h)).resolve_left hr
    rw [← T.ball_ball (le_max_right r R), hmax, RootedMap.ball_vertexMap, ball_vertexMap]
  · rintro (rfl | rfl) <;> simp

/-- The finite vertex map gives the local vertex map. -/
@[simp]
theorem ofRootedMap_vertexMap : ofRootedMap .vertexMap = vertexMap := by
  ext r
  simp

/-- Finite rooted maps with the same local map are equal. -/
theorem ofRootedMap_injective : Function.Injective ofRootedMap := by
  intro b c h
  obtain ⟨r, hb, hc⟩ :=
    ((RootedMap.eventually_ball_eq_self b).and (RootedMap.eventually_ball_eq_self c)).exists
  simpa only [ball_ofRootedMap, hb, hc] using congrArg (fun T : LocalMap ↦ T.ball r) h

/-- The local maps coming from finite rooted maps are exactly the eventually constant sequences
of balls, including the vertex map. -/
theorem mem_range_ofRootedMap_iff (T : LocalMap) :
    T ∈ range ofRootedMap ↔ ∃ b, ∀ᶠ r in atTop, T.ball r = b := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, by simpa only [ball_ofRootedMap] using b.eventually_ball_eq_self⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ext fun r ↦ ?_⟩
    obtain ⟨R, hR, hball⟩ := ((eventually_ge_atTop r).and hb).exists
    rw [ball_ofRootedMap, ← hball, T.ball_ball hR]

/-- Coherence is a closed condition on the product of discrete spaces of finite rooted maps. -/
private theorem isClosed_setOf_ball_ball_succ :
    IsClosed {b : ℕ → RootedMap | ∀ r, RootedMap.ball r (b (r + 1)) = b r} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun r ↦ isClosed_eq ?_ (continuous_apply r)
  exact (continuous_of_discreteTopology : Continuous (RootedMap.ball r)).comp
    (continuous_apply (r + 1))

/-- The local space of rooted maps with its product subspace topology is Polish. -/
instance polishSpace : PolishSpace LocalMap :=
  isClosed_setOf_ball_ball_succ.polishSpace

/-- Reading the ball at any fixed radius is continuous. -/
@[fun_prop]
theorem continuous_ball {r : ℕ} : Continuous (fun T : LocalMap ↦ T.ball r) := by
  simp only [ball_def]
  exact (continuous_apply r).comp continuous_subtypeVal

/-- Reading the ball at any fixed radius is measurable for the product subspace σ-algebra. -/
@[fun_prop]
theorem measurable_ball {r : ℕ} : Measurable (fun T : LocalMap ↦ T.ball r) :=
  (continuous_ball (r := r)).measurable

/-- A map into the local space is continuous exactly when its ball at each radius is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LocalMap} :
    Continuous f ↔ ∀ r, Continuous fun x ↦ (f x).ball r := by
  have h : Continuous f ↔ Continuous (Subtype.val ∘ f) :=
    continuous_induced_rng
  simpa only [Function.comp_apply, ball_def] using h.trans continuous_pi_iff

/-- A map into the local space is measurable exactly when its ball at each radius is measurable. -/
theorem measurable_iff {X : Type*} [MeasurableSpace X] {f : X → LocalMap} :
    Measurable f ↔ ∀ r, Measurable fun x ↦ (f x).ball r := by
  have h : Measurable f ↔ Measurable (Subtype.val ∘ f) := measurable_comap_iff
  simpa only [Function.comp_apply, ball_def] using h.trans measurable_pi_iff

/-- Along any filter, local convergence is eventual agreement of the balls at each fixed radius. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → LocalMap} {T : LocalMap} :
    Tendsto f l (𝓝 T) ↔ ∀ r, ∀ᶠ i in l, (f i).ball r = T.ball r := by
  simp only [ball_def, tendsto_subtype_rng, tendsto_pi_nhds, nhds_discrete, tendsto_pure]

/-- The cylinder of local maps with the given ball at radius `r`. This is empty if `b`
cannot occur as a ball at that radius. -/
def ballCylinder (r : ℕ) (b : RootedMap) : Set LocalMap := (fun T ↦ T.ball r) ⁻¹' {b}

/-- A ball cylinder is the preimage of a singleton under the ball projection at its radius. -/
theorem ballCylinder_def {r : ℕ} (b : RootedMap) :
    ballCylinder r b = (fun T ↦ T.ball r) ⁻¹' {b} := (rfl)

/-- Membership in a ball cylinder is equality of the ball at the specified radius. -/
@[simp]
theorem mem_ballCylinder {T : LocalMap} {r : ℕ} {b : RootedMap} :
    T ∈ ballCylinder r b ↔ T.ball r = b := (Iff.rfl)

/-- The radius-zero cylinder of the vertex map is the whole local space. -/
@[simp]
theorem ballCylinder_zero : ballCylinder 0 .vertexMap = univ := by
  ext T
  simp

/-- Every ball cylinder is open and closed, including empty cylinders. -/
theorem isClopen_ballCylinder {r : ℕ} (b : RootedMap) : IsClopen (ballCylinder r b) := by
  rw [ballCylinder_def]
  exact (isClopen_discrete {b}).preimage (continuous_ball (r := r))

/-- Cylinders containing a local map at larger radii are contained in those at smaller radii. -/
theorem ballCylinder_subset_ballCylinder (T : LocalMap) {r R : ℕ} (h : r ≤ R) :
    ballCylinder R (T.ball R) ⊆ ballCylinder r (T.ball r) := by
  intro S hS
  have heq := congrArg (RootedMap.ball r) (mem_ballCylinder.1 hS)
  simpa only [mem_ballCylinder, ball_ball _ h] using heq

/-- At each local map, the cylinders of its own balls form a neighborhood basis, including the
radius-zero cylinder, which is the whole space. -/
theorem hasBasis_nhds_ballCylinder (T : LocalMap) :
    (𝓝 T).HasBasis (fun _ : ℕ ↦ True) (fun r ↦ ballCylinder r (T.ball r)) := by
  have hp : Topology.IsInducing fun (S : LocalMap) (r : ℕ) ↦ S.ball r := by
    simp only [ball_def]
    exact Topology.IsInducing.subtypeVal (t := Set.ofPred _)
  simpa only [ballCylinder_def, preimage_singleton] using
    hp.hasBasis_nhds_of_forall_map_eq (f := fun r _ _ ↦ RootedMap.ball r)
      (fun _ _ h S ↦ S.ball_ball h) T

/-- The ball cylinders, indexed by a radius and a finite rooted map, form a countable
topological basis. -/
theorem countable_and_isTopologicalBasis_ballCylinder :
    (range fun p : ℕ × RootedMap ↦ ballCylinder p.1 p.2).Countable ∧
      IsTopologicalBasis (range fun p : ℕ × RootedMap ↦ ballCylinder p.1 p.2) := by
  refine ⟨countable_range _, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro _ ⟨⟨r, b⟩, rfl⟩
    exact (isClopen_ballCylinder (r := r) b).isOpen
  · intro T U hTU hU
    obtain ⟨r, -, hr⟩ := (hasBasis_nhds_ballCylinder T).mem_iff.1 (hU.mem_nhds hTU)
    exact ⟨_, ⟨(r, T.ball r), rfl⟩, mem_ballCylinder.2 rfl, hr⟩

/-- The local space is noncompact. Its continuous radius-one ball map has infinite image,
since it takes the value of every finite star rooted at its center. -/
instance noncompactSpace : NoncompactSpace LocalMap := not_compactSpace_iff.1 fun _ ↦ by
  have hfinite := (isCompact_range (continuous_ball (r := 1))).finite_of_discrete
  have hinfinite : (range fun T : LocalMap ↦ T.ball 1).Infinite :=
    infinite_of_injective_forall_mem RootedMap.star_injective fun n ↦
      ⟨ofRootedMap (RootedMap.star n), by simp⟩
  exact hinfinite hfinite

/-- A local map is planar when its ball at every radius is planar. -/
def IsPlanar (T : LocalMap) : Prop := ∀ r, (T.ball r).IsPlanar

/-- Local planarity means planarity at every radius. -/
theorem isPlanar_iff (T : LocalMap) : T.IsPlanar ↔ ∀ r, (T.ball r).IsPlanar := (Iff.rfl)

/-- The planar local maps form a closed set. -/
theorem isClosed_setOf_isPlanar : IsClosed {T : LocalMap | T.IsPlanar} := by
  simp only [isPlanar_iff, Set.ofPred_forall]
  exact isClosed_iInter fun r ↦ (isClosed_discrete {b : RootedMap | b.IsPlanar}).preimage
    (continuous_ball (r := r))

/-- A finite rooted map is planar in the local space exactly when it is planar as a finite map. -/
@[simp]
theorem isPlanar_ofRootedMap (b : RootedMap) : (ofRootedMap b).IsPlanar ↔ b.IsPlanar := by
  simpa only [isPlanar_iff, ball_ofRootedMap] using
    (RootedMap.isPlanar_iff_forall_ball (b := b)).symm

/-- The vertex map is planar, since all its balls are the finite vertex map. -/
@[simp]
theorem isPlanar_vertexMap : vertexMap.IsPlanar := by
  rw [← ofRootedMap_vertexMap, isPlanar_ofRootedMap]
  exact RootedMap.isPlanar_vertexMap

end LocalMap

end TauCeti
