/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Chain
public import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.BrokenOrbit.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Order.Interval.Set.Infinite

/-!
# The compact space of broken orbits of a flow

Let `φ` be a flow of `ℝ` on a compact Hausdorff first-countable space `X` with finitely many rest
points, and let `f : X → ℝ` be a continuous strict Lyapunov function: it decreases strictly along
every orbit that is not a rest point. A sequence of orbits from a rest point `p` to a rest point
`q ≠ p`, taken modulo translations of time, need not converge to such an orbit: it may break into a
chain of orbits through intermediate rest points. This file constructs the compact space obtained by
adding all these broken orbits, and describes its boundary.

A *broken orbit* from `p` to `q` is a chain of points `p = y 0, y 1, …, y k = q`, consecutive ones
distinct, with a point `z j` whose orbit runs from `y j` to `y (j + 1)` for each `j`
(`Flow.IsBrokenOrbit`). To choose representatives modulo translations, fix a family of *levels*
`c i ∈ ℝ`, for `i` in a type `ι`, none of them the value of `f` at a rest point. A broken orbit
passes exactly once through each level strictly between `f q` and `f p`
(`Flow.IsBrokenOrbit.existsUnique_apply_eq`), so it is recorded by the family `w` of its points on
these levels. The space of broken orbits (`Flow.brokenOrbitSpace`) is the space of these records, a
subspace of a power of `X`.

Two further conditions on the levels are used. The results on compactness and on closed and open
embeddings assume that `ι` is countable. The results on the boundary and on the open subspace of
unbroken orbits assume that the levels *separate* the values at the rest points: some level lies
strictly between any two different ones. Then every orbit of a broken orbit crosses a level
(`Flow.IsBrokenOrbit.exists_flow_apply_eq_level`), and a record determines its broken orbit
(`Flow.IsBrokenOrbit.exists_eq_cast_of_forall_flow_eq`), so nothing is lost in passing to records.
Finitely many separating levels exist (`Flow.exists_finite_separating_levels`).

For a rest point `r` with `f q < f r < f p`, putting broken orbits from `p` to `r` and from `r` to
`q` end to end is a map of spaces of broken orbits (`Flow.brokenOrbitSpaceComp`), defined on the
whole product and strictly associative. If the levels separate the values at the rest points, the
boundary is the union of the images of these maps. The inequalities `f q < f r < f p` hold as soon
as there is a pair of such broken orbits, so the concatenation at `r` is defined for all `p` and
`q`, as soon as no level is equal to `f r` (`Flow.brokenOrbitSpaceConcat`). This is the form in
which the composition maps enter the chain systems on families of spaces indexed by all pairs of
rest points, such as `TauCeti.TwistingChainSystem` and `TauCeti.ContinuationChainSystem`.

The Morse complex and the Floer complex are built from such spaces: there `X` is a closed manifold
or a compact space of solutions of the Floer equation, `φ` is the negative gradient flow or the
translation flow, and `f` is the Morse function or the action. Solutions of an equation that depends
on time also fit, if the time is adjoined to `X` as a coordinate in `[-∞, ∞]`. Nothing is assumed
about the flow near its rest points, so nothing is said here about charts of the space of broken
orbits, or about which broken orbits are limits of unbroken ones.

The general argument on chains of orbits is in `TauCeti.Dynamics.Flow.BrokenOrbit.Chain`; this file
applies it to the orbits between the rest points of a flow with a strict Lyapunov function. The
other instance is `TauCeti.SmoothTwoForm.floerBrokenTrajectorySpace`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification`.

## Main definitions

* `Flow.IsBrokenOrbit`: broken orbits.
* `Flow.orbitRecords`, `Flow.brokenOrbitSpace`: the records of the unbroken orbits from `p` to `q`,
  and the space of broken orbits.
* `Flow.brokenOrbitSpaceBoundary`: its boundary, the broken orbits that are not unbroken.
* `Flow.brokenOrbitSpaceComp`: the composition maps, and `Flow.brokenOrbitSpaceConcat`: the
  concatenation at any point, defined on the whole product.
* `Flow.orbitRecord`: the map from the space of unparametrized orbits to the space of broken orbits.

## Main results

* `Flow.isCompact_brokenOrbitSpace`: for countably many levels, the space of broken orbits is
  compact.
* `Flow.isClosedEmbedding_brokenOrbitSpaceComp`: for countably many levels, the composition maps are
  closed embeddings; `Flow.brokenOrbitSpaceComp_assoc`: they are associative. Likewise
  `Flow.isClosedEmbedding_brokenOrbitSpaceConcat` and `Flow.brokenOrbitSpaceConcat_assoc` for the
  concatenations.
* `Flow.IsBrokenOrbit.forall_apply_eq_of_apply_eq`: a function that does not decrease along the
  orbits is constant on a broken orbit if it has the same value at its two ends.
* `Flow.IsBrokenOrbit.exists_eq_cast_of_forall_flow_eq`: a record on separating levels determines
  its broken orbit.
* `Flow.brokenOrbitSpaceBoundary_eq_iUnion`, `Flow.brokenOrbitSpaceBoundary_eq_iUnion_range_concat`:
  for separating levels, the boundary is the union of the images of the composition maps, and of
  the concatenations at the rest points.
* `Flow.isOpenEmbedding_orbitRecord`, `Flow.range_orbitRecord`: the space of unparametrized orbits
  is, for countably many separating levels, an open subspace of the space of broken orbits; its
  image is the complement of the boundary.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (the compactification of the spaces of trajectories by broken trajectories).
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces of every dimension and their
  product faces.
-/

public section

open Filter Function Set Topology TauCeti

namespace Flow

variable {X ι : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ} {c : ι → ℝ}
  {p q r x : X}

/-! ### Broken orbits and their records -/

/-- **Broken orbits.** The points `z j` form a broken orbit of `φ` through the points
`y 0, y 1, …, y k`: consecutive points are distinct, and the orbit of `z j` runs from `y j` to
`y (j + 1)`. The case `k = 0` is allowed: it is a single arbitrary point `y 0`, with no orbit. -/
abbrev IsBrokenOrbit (φ : _root_.Flow ℝ X) {k : ℕ} (y : Fin (k + 1) → X) (z : Fin k → X) : Prop :=
  IsOrbitChain (fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b) y z

/-- **The records of unbroken orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by
the levels of `c` strictly between `f q` and `f p`, for which there is one orbit from `p` to `q`
such that each `w i` is a point of this orbit with `f (w i) = c i`. -/
def orbitRecords (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (c ⁻¹' Ioo (f q) (f p) → X) :=
  unbrokenRecords φ f f (fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b) c p q

/-- **The space of broken orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by the
levels of `c` strictly between `f q` and `f p`, for which there is one broken orbit from `p` to `q`
such that each `w i` is a point of this broken orbit with `f (w i) = c i`. It is empty if
`p = q`. -/
def brokenOrbitSpace (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (c ⁻¹' Ioo (f q) (f p) → X) :=
  brokenRecords φ f f (fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b) c p q

/-- **The boundary of the space of broken orbits**: the broken orbits that are not unbroken. -/
def brokenOrbitSpaceBoundary (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (brokenOrbitSpace φ f c p q) :=
  brokenRecordsBoundary φ f f (fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b) c p q

/-- Membership in the records of unbroken orbits. -/
theorem mem_orbitRecords {w : c ⁻¹' Ioo (f q) (f p) → X} :
    w ∈ orbitRecords φ f c p q ↔
      p ≠ q ∧ ∃ x ∈ φ.unstableSet p ∩ φ.stableSet q, ∀ i, f (w i) = c i ∧ ∃ t, φ t x = w i :=
  mem_unbrokenRecords

/-- Membership in the space of broken orbits. -/
theorem mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X} :
    w ∈ brokenOrbitSpace φ f c p q ↔
      p ≠ q ∧ ∃ (k : ℕ) (y : Fin (k + 1) → X) (z : Fin k → X),
        IsBrokenOrbit φ y z ∧ y 0 = p ∧ y (Fin.last k) = q ∧
          ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i :=
  mem_brokenRecords

/-- The point of a record of a broken orbit on the level `c i` has value `c i`. -/
theorem apply_eq_of_mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) (i : c ⁻¹' Ioo (f q) (f p)) : f (w i) = c i := by
  obtain ⟨-, _, _, _, -, -, -, hw⟩ := mem_brokenOrbitSpace.1 hw
  exact (hw i).1

/-- Membership in the boundary of the space of broken orbits. -/
@[simp]
theorem mem_brokenOrbitSpaceBoundary {w : brokenOrbitSpace φ f c p q} :
    w ∈ brokenOrbitSpaceBoundary φ f c p q ↔ w.val ∉ orbitRecords φ f c p q :=
  mem_brokenRecordsBoundary

/-- The space of broken orbits from a point to itself is empty. -/
@[simp]
theorem brokenOrbitSpace_self (p : X) : brokenOrbitSpace φ f c p p = ∅ :=
  brokenRecords_self p

/-- **Unbroken orbits are broken orbits** with one component. -/
theorem orbitRecords_subset_brokenOrbitSpace :
    orbitRecords φ f c p q ⊆ brokenOrbitSpace φ f c p q :=
  unbrokenRecords_subset_brokenRecords

/-- **Separating levels exist.** If the flow has finitely many rest points, there is a finite set of
levels that contains no value at a rest point and contains a level between any two different
ones. -/
theorem exists_finite_separating_levels (f : X → ℝ) (hfin : {x | ∀ t, φ t x = x}.Finite) :
    ∃ C : Set ℝ, C.Finite ∧ (∀ x, (∀ t, φ t x = x) → f x ∉ C) ∧
      ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → (C ∩ Ioo (f x) (f y)).Nonempty := by
  obtain ⟨C, hC, hdisj, hsep⟩ := (hfin.image f).exists_finite_disjoint_inter_Ioo_nonempty
  exact ⟨C, hC, fun x hx ↦ disjoint_right.1 hdisj (mem_image_of_mem f hx),
    fun x y hx hy ↦ hsep _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)⟩

/-- **A function that does not decrease along orbits is constant on a broken orbit if its values at
the two ends agree.** Here `h` does not decrease from the first end of an orbit to any of its
points, and from there to the second end. -/
theorem IsBrokenOrbit.forall_apply_eq_of_apply_eq {α : Type*} [PartialOrder α] {h : X → α}
    (hh : ∀ {a b x}, x ∈ φ.unstableSet a ∩ φ.stableSet b → h a ≤ h x ∧ h x ≤ h b) {k : ℕ}
    {y : Fin (k + 1) → X} {z : Fin k → X} (hb : IsBrokenOrbit φ y z)
    (he : h (y 0) = h (y (Fin.last k))) :
    (∀ j, h (y j) = h (y 0)) ∧ ∀ j, h (z j) = h (y 0) := by
  have hmono : Monotone fun j ↦ h (y j) :=
    Fin.monotone_iff_le_succ.2 fun j ↦ (hh (hb.rel j)).1.trans (hh (hb.rel j)).2
  have hy (j : Fin (k + 1)) : h (y j) = h (y 0) :=
    ((hmono (Fin.le_last j)).trans he.ge).antisymm (hmono (Fin.zero_le j))
  exact ⟨hy, fun j ↦ ((hh (hb.rel j)).2.trans (hy _).le).antisymm
    ((hy _).ge.trans (hh (hb.rel j)).1)⟩

section Fixed

variable [T2Space X]

/-- The ends of an orbit from `a` to `b` are rest points. -/
private theorem fixed_and_fixed {a b x : X} (h : x ∈ φ.unstableSet a ∩ φ.stableSet b) :
    a ∈ {x | ∀ t, φ t x = x} ∧ b ∈ {x | ∀ t, φ t x = x} :=
  ⟨fixed_of_mem_unstableSet h.1, fixed_of_mem_stableSet h.2⟩

/-- The points through which a broken orbit with at least one component passes are rest points. -/
theorem IsBrokenOrbit.fixed {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}
    (h : IsBrokenOrbit φ y z) (hk : k ≠ 0) (j : Fin (k + 1)) (t : ℝ) : φ t (y j) = y j :=
  h.mem fixed_and_fixed hk j t

/-- If the space of broken orbits from `p` to `q` has a point, `p` is a rest point. -/
theorem left_fixed_of_mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) (t : ℝ) : φ t p = p :=
  left_mem_of_mem_brokenRecords fixed_and_fixed hw t

/-- If the space of broken orbits from `p` to `q` has a point, `q` is a rest point. -/
theorem right_fixed_of_mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) (t : ℝ) : φ t q = q :=
  right_mem_of_mem_brokenRecords fixed_and_fixed hw t

end Fixed

/-! ### Composition maps -/

section Comp

/-- **Putting two records together.** If `f r` lies strictly between `f q` and `f p` and is not a
level, a point of the space of broken orbits from `p` to `r` and one from `r` to `q` give a point of
the space of broken orbits from `p` to `q`. -/
theorem concatLevelRecords_mem_brokenOrbitSpace (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p))
    {w₁ : c ⁻¹' Ioo (f r) (f p) → X} {w₂ : c ⁻¹' Ioo (f q) (f r) → X}
    (h₁ : w₁ ∈ brokenOrbitSpace φ f c p r) (h₂ : w₂ ∈ brokenOrbitSpace φ f c r q) :
    concatLevelRecords c hr w₁ w₂ ∈ brokenOrbitSpace φ f c p q :=
  concatLevelRecords_mem_brokenRecords hr h h₁ h₂

/-- **The composition maps of the spaces of broken orbits.** If `f r` lies strictly between `f q`
and `f p` and is not a level, a broken orbit from `p` to `r` followed by one from `r` to `q` is a
broken orbit from `p` to `q`. -/
noncomputable def brokenOrbitSpaceComp (φ : _root_.Flow ℝ X) (f : X → ℝ) (hr : ∀ i, c i ≠ f r)
    (h : f r ∈ Ioo (f q) (f p)) :
    C(brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q, brokenOrbitSpace φ f c p q) :=
  brokenRecordsComp φ f _ hr h

variable (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_brokenOrbitSpaceComp_apply
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    (brokenOrbitSpaceComp φ f hr h w).val = concatLevelRecords c hr w.1.val w.2.val :=
  coe_brokenRecordsComp_apply hr h w

/-- The composition maps are embeddings. -/
theorem isEmbedding_brokenOrbitSpaceComp :
    IsEmbedding (brokenOrbitSpaceComp (c := c) φ f hr h) :=
  isEmbedding_brokenRecordsComp hr h

/-- **The composition maps are associative.** -/
theorem brokenOrbitSpaceComp_assoc {r' : X} (hr' : ∀ i, c i ≠ f r') (h' : f r' ∈ Ioo (f q) (f r))
    (u : brokenOrbitSpace φ f c p r) (v : brokenOrbitSpace φ f c r r')
    (w : brokenOrbitSpace φ f c r' q) :
    brokenOrbitSpaceComp φ f hr' ⟨h'.1, h'.2.trans h.2⟩
        (brokenOrbitSpaceComp φ f hr ⟨h'.2, h.2⟩ (u, v), w) =
      brokenOrbitSpaceComp φ f hr h (u, brokenOrbitSpaceComp φ f hr' h' (v, w)) :=
  brokenRecordsComp_assoc hr h hr' h' u v w

end Comp

/-! ### Broken orbits of a flow with a strict Lyapunov function -/

variable (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)

section T1

variable [T1Space X]

include hlt hf

namespace IsBrokenOrbit

variable {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}

/-- **The Lyapunov function drops along a broken orbit.** -/
theorem strictAnti_apply (h : IsBrokenOrbit φ y z) : StrictAnti fun j ↦ f (y j) :=
  strictAnti_of_isOrbitChain h (apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf)

/-- **A broken orbit passes exactly once through each level** between its ends that is not a value
at one of its rest points. -/
theorem existsUnique_apply_eq (h : IsBrokenOrbit φ y z) {a : ℝ}
    (ha : a ∈ Ioo (f (y (Fin.last k))) (f (y 0))) (hy : ∀ j, f (y j) ≠ a) :
    ∃! x, f x = a ∧ ∃ j t, φ t (z j) = x := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (y j)) hy ha.2 ha.1
  obtain ⟨t, ht⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous hf
    (h.rel j) hj
  refine ⟨φ t (z j), ⟨ht, j, t, rfl⟩, ?_⟩
  rintro _ ⟨hx, j', t', rfl⟩
  -- The level lies between the values at the ends of only one component.
  have hj' := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf (h.ne j')
    (isInvariant_unstableSet_inter_stableSet φ _ _ t' (h.rel j'))
  obtain rfl : j' = j := (strictAnti_apply hlt hf h).antitone.eq_of_mem_Ioo_of_mem_Icc_fin hj'
    (Ioo_subset_Icc_self (hx.symm ▸ hj))
  rw [(strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt (h.ne j') (h.rel j')).injective
    (hx.trans ht.symm)]

end IsBrokenOrbit

/-- The Lyapunov function drops from `p` to `q` if the space of broken orbits from `p` to `q` has a
point. -/
theorem apply_lt_of_mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) : f q < f p :=
  lt_of_mem_brokenRecords hw (apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf)

/-- The space of broken orbits from `p` to `q` is empty if `f p ≤ f q`. -/
theorem brokenOrbitSpace_eq_empty_of_le (h : f p ≤ f q) : brokenOrbitSpace φ f c p q = ∅ :=
  brokenRecords_eq_empty_of_le (apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf) h

/-- If there are broken orbits from `p` to `r` and from `r` to `q`, then `f r` lies strictly between
`f q` and `f p`. -/
theorem apply_mem_Ioo_of_mem_brokenOrbitSpace {w₁ : c ⁻¹' Ioo (f r) (f p) → X}
    {w₂ : c ⁻¹' Ioo (f q) (f r) → X} (h₁ : w₁ ∈ brokenOrbitSpace φ f c p r)
    (h₂ : w₂ ∈ brokenOrbitSpace φ f c r q) : f r ∈ Ioo (f q) (f p) :=
  mem_Ioo_of_mem_brokenRecords h₁ h₂ (apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf)

/-! ### Concatenation at any point -/

/-- **The concatenation of broken orbits at `r`**, if no level is equal to `f r`: a broken orbit
from `p` to `r` followed by one from `r` to `q` is a broken orbit from `p` to `q`. If `f r` does not
lie strictly between `f q` and `f p`, there are no such pairs, and otherwise this is
`Flow.brokenOrbitSpaceComp`. -/
noncomputable def brokenOrbitSpaceConcat (hr : ∀ i, c i ≠ f r) :
    C(brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q, brokenOrbitSpace φ f c p q) :=
  brokenRecordsConcat φ f _ (apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf) hr

/-- The record of a concatenation is the concatenation of the records. -/
@[simp]
theorem coe_brokenOrbitSpaceConcat_apply (hr : ∀ i, c i ≠ f r)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    (brokenOrbitSpaceConcat hlt hf hr w).val = concatLevelRecords c hr w.1.val w.2.val :=
  coe_brokenRecordsConcat_apply _ hr w

/-- If `f r` lies strictly between `f q` and `f p`, the concatenation at `r` is the composition map
at `r`. -/
theorem brokenOrbitSpaceConcat_eq_comp (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p)) :
    brokenOrbitSpaceConcat (c := c) hlt hf hr = brokenOrbitSpaceComp φ f hr h :=
  brokenRecordsConcat_eq_comp _ hr h

/-- Concatenation is an embedding. -/
theorem isEmbedding_brokenOrbitSpaceConcat (hr : ∀ i, c i ≠ f r) :
    IsEmbedding (brokenOrbitSpaceConcat (c := c) (p := p) (q := q) hlt hf hr) :=
  isEmbedding_brokenRecordsConcat _ hr

/-- **Concatenation is associative.** -/
theorem brokenOrbitSpaceConcat_assoc (hr : ∀ i, c i ≠ f r) {r' : X} (hr' : ∀ i, c i ≠ f r')
    (u : brokenOrbitSpace φ f c p r) (v : brokenOrbitSpace φ f c r r')
    (w : brokenOrbitSpace φ f c r' q) :
    brokenOrbitSpaceConcat hlt hf hr' (brokenOrbitSpaceConcat hlt hf hr (u, v), w) =
      brokenOrbitSpaceConcat hlt hf hr (u, brokenOrbitSpaceConcat hlt hf hr' (v, w)) :=
  brokenRecordsConcat_assoc _ hr hr' u v w

/-! ### Unparametrized orbits -/

/-- **The space of unparametrized orbits inside the space of broken orbits.** The class of an orbit
from `p` to `q ≠ p` is sent to its record, the family of its points on the levels strictly between
`f q` and `f p`. -/
noncomputable def orbitRecord (c : ι → ℝ) (hpq : p ≠ q) :
    C(Quotient (φ.connectingOrbitSetoid p q), brokenOrbitSpace φ f c p q) :=
  quotientRecord (fun _ hx ↦ hx) hpq (fun _ hb ↦ connectingOrbitHomeomorphLevelSlice hlt hf hpq hb)
    (fun _ hb ↦ connectingOrbitHomeomorphLevelSlice_symm_apply hlt hf hpq hb) c

/-- The record of a class of orbits consists of its representatives on the levels. -/
theorem coe_orbitRecord_apply (hpq : p ≠ q) (m : Quotient (φ.connectingOrbitSetoid p q))
    (i : c ⁻¹' Ioo (f q) (f p)) :
    (orbitRecord hlt hf c hpq m).val i =
      connectingOrbitHomeomorphLevelSlice hlt hf hpq i.property m :=
  coe_quotientRecord_apply _ hpq _ _ m i

/-- The record of the class of `x` consists of the points at which the orbit of `x` crosses the
levels. -/
@[simp]
theorem coe_orbitRecord_mk_apply (hpq : p ≠ q) (x : ↥(φ.unstableSet p ∩ φ.stableSet q))
    (i : c ⁻¹' Ioo (f q) (f p)) :
    (orbitRecord hlt hf c hpq (Quotient.mk _ x)).val i =
      φ (levelCrossingTime φ f (c i) x) x := by
  rw [coe_orbitRecord_apply, coe_connectingOrbitHomeomorphLevelSlice_mk]

/-- The image of the space of unparametrized orbits in the space of broken orbits is the complement
of the boundary: the unbroken orbits. -/
theorem range_orbitRecord (hpq : p ≠ q) :
    range (orbitRecord hlt hf c hpq) = (brokenOrbitSpaceBoundary φ f c p q)ᶜ :=
  range_quotientRecord _ hpq _ _ (fun _ hx ↦ hx) (isInvariant_unstableSet_inter_stableSet φ p q)

/-- The space of unparametrized orbits embeds in the space of broken orbits, as soon as there is a
level strictly between `f q` and `f p`. -/
theorem isEmbedding_orbitRecord (hpq : p ≠ q) (hlev : (c ⁻¹' Ioo (f q) (f p)).Nonempty) :
    IsEmbedding (orbitRecord hlt hf c hpq) :=
  isEmbedding_quotientRecord _ hpq _ _ hlev

end T1

variable [T2Space X]

include hlt hf

/-- The orbits between the rest points of a flow with a continuous strict Lyapunov function `f` form
a connecting relation, with the values of `f` at the rest points. -/
theorem isConnectingRelation_unstableSet_inter_stableSet :
    IsConnectingRelation φ f f {x | ∀ t, φ t x = x}
      fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b where
  flow h t := isInvariant_unstableSet_inter_stableSet φ _ _ t h
  apply_mem_Ioo hab h := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf hab h
  left_mem h := fixed_of_mem_unstableSet h.1
  right_mem h := fixed_of_mem_stableSet h.2
  left_unique h h' := by_contra fun hne ↦ disjoint_left.1 (disjoint_unstableSet hne) h.1 h'.1
  right_unique h h' := eq_of_mem_stableSet_of_mem_stableSet h.2 h'.2

namespace IsBrokenOrbit

variable {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}

/-- **Every broken orbit with at least one component has a record**, if no level is the value at a
rest point. -/
theorem exists_mem_brokenOrbitSpace (h : IsBrokenOrbit φ y z) (hk : k ≠ 0)
    (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x) :
    ∃ w ∈ brokenOrbitSpace φ f c (y 0) (y (Fin.last k)),
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i := by
  choose w hw using fun i : c ⁻¹' Ioo (f (y (Fin.last k))) (f (y 0)) ↦
    (existsUnique_apply_eq hlt hf h i.property fun j ↦ (hc _ (fixed h hk j) i).symm).exists
  refine ⟨w, mem_brokenOrbitSpace.2 ⟨fun e ↦ ?_, k, y, z, h, rfl, rfl, hw⟩, hw⟩
  exact (strictAnti_apply hlt hf h (Fin.pos_iff_ne_zero.2 (Fin.last_eq_zero_iff.not.2 hk))).ne'
    (congrArg f e)

section Separating

variable (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y →
  ∃ i, c i ∈ Ioo (f x) (f y))

include hsep

/-- **Every component of a broken orbit crosses a level**, if the levels separate the values at the
rest points. -/
theorem exists_flow_apply_eq_level (h : IsBrokenOrbit φ y z) (j : Fin k) :
    ∃ i t, f (φ t (z j)) = c i := by
  obtain ⟨i, hi⟩ := hsep _ _ (fixed_of_mem_stableSet (h.rel j).2)
    (fixed_of_mem_unstableSet (h.rel j).1) (strictAnti_apply hlt hf h j.castSucc_lt_succ)
  exact ⟨i, exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous hf (h.rel j) hi⟩

/-- **A record determines its broken orbit.** Let the levels separate the values at the rest points.
If `w` is a record of two broken orbits from `p` to `q`, these have the same number of components,
pass through the same rest points, and have the same orbits as components. -/
theorem exists_eq_cast_of_forall_flow_eq {k' : ℕ} {y' : Fin (k' + 1) → X} {z' : Fin k' → X}
    (h : IsBrokenOrbit φ y z) (h' : IsBrokenOrbit φ y' z') (hy0 : y 0 = p)
    (hyl : y (Fin.last k) = q) (hy0' : y' 0 = p) (hyl' : y' (Fin.last k') = q)
    {w : c ⁻¹' Ioo (f q) (f p) → X} (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hw' : ∀ i, ∃ j t, φ t (z' j) = w i) :
    ∃ e : k = k', (∀ j, y j = y' (Fin.cast (congrArg (· + 1) e) j)) ∧
      ∀ j, ∃ t, φ t (z j) = z' (Fin.cast e j) :=
  (isConnectingRelation_unstableSet_inter_stableSet hlt hf).exists_eq_cast_of_forall_flow_eq
    (fun a ha b hb ↦ hsep a b ha hb) h h' hy0 hyl hy0' hyl' hw hw'

end Separating

end IsBrokenOrbit

section Levels

variable (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x)

/-- **Splitting a broken orbit at its first breaking point.** Let no level be the value at a rest
point. A broken orbit from `p` to `q` is unbroken, or it consists of an unbroken orbit from `p` to a
rest point `r` followed by a broken orbit from `r` to `q`. -/
theorem mem_orbitRecords_or_exists_levelSplitHomeomorph_mem {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) :
    w ∈ orbitRecords φ f c p q ∨
      ∃ (r : X) (hr : ∀ t, φ t r = r) (h : f r ∈ Ioo (f q) (f p)),
        (levelSplitHomeomorph h.1.le h.2.le (hc r hr) w).1 ∈ orbitRecords φ f c p r ∧
          (levelSplitHomeomorph h.1.le h.2.le (hc r hr) w).2 ∈ brokenOrbitSpace φ f c r q :=
  (isConnectingRelation_unstableSet_inter_stableSet
    hlt hf).mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc hw

/-- **Composites are broken.** If some level lies between `f r` and `f p`, no composite at `r` is
unbroken. -/
theorem brokenOrbitSpaceComp_mem_brokenOrbitSpaceBoundary (hr : ∀ i, c i ≠ f r)
    (h : f r ∈ Ioo (f q) (f p)) (hne : (c ⁻¹' Ioo (f r) (f p)).Nonempty)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    brokenOrbitSpaceComp φ f hr h w ∈ brokenOrbitSpaceBoundary φ f c p q :=
  (isConnectingRelation_unstableSet_inter_stableSet
    hlt hf).brokenRecordsComp_mem_brokenRecordsBoundary hr h hne w

/-- **Concatenations are broken.** If some level lies between `f r` and `f p`, no concatenation at
`r` is unbroken. -/
theorem brokenOrbitSpaceConcat_mem_brokenOrbitSpaceBoundary (hr : ∀ i, c i ≠ f r)
    (hne : (c ⁻¹' Ioo (f r) (f p)).Nonempty)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    brokenOrbitSpaceConcat hlt hf hr w ∈ brokenOrbitSpaceBoundary φ f c p q :=
  (isConnectingRelation_unstableSet_inter_stableSet
    hlt hf).brokenRecordsConcat_mem_brokenRecordsBoundary hr hne w

/-! ### Compactness -/

section Compact

variable [CompactSpace X] [FirstCountableTopology X] (hfin : {x | ∀ t, φ t x = x}.Finite)

include hc hfin

/-- **Records of orbits converge to records of broken orbits.** Let the flow have finitely many rest
points, and let no level be the value at a rest point. Every sequence of records of orbits from `p`
to `q` has a subsequence converging to a point of the space of broken orbits. -/
theorem exists_subseq_tendsto_mem_brokenOrbitSpace {w : ℕ → c ⁻¹' Ioo (f q) (f p) → X}
    (hw : ∀ n, w n ∈ orbitRecords φ f c p q) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w₀ ∈ brokenOrbitSpace φ f c p q,
      Tendsto (w ∘ ψ) atTop (𝓝 w₀) := by
  have hpq := (mem_orbitRecords.1 (hw 0)).1
  choose x hx hrec using fun n ↦ (mem_orbitRecords.1 (hw n)).2
  obtain ⟨ψ, hψ, ℓ, τ, g, y, hy0, hyl, hy, hconv, -, hg, hval⟩ :=
    exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hf (antitone_apply_of_lt hlt)
      (fun x hx ↦ by_contra fun h ↦ (apply_lt_of_not_forall_eq hlt h one_pos).ne (hx 1)) hfin hpq hx
  have hb : IsBrokenOrbit φ y g :=
    ⟨fun j e ↦ ((hval j).1.trans (hval j).2).ne' (congrArg f e), hg⟩
  exact ⟨ψ, hψ, hb.exists_tendsto_mem_brokenRecords hpq hy0 hyl (fun j ↦ hc _ (hy j))
    (fun j i hi u hu ↦ exists_tendsto_flow_of_apply_eq hlt hf
      (not_forall_eq_of_ne_of_mem_unstableSet_inter_stableSet (hb.ne j) (hg j))
      (exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous hf (hg j) hi)
      (hconv j) hu) fun n ↦ hrec (ψ n)⟩

/-- **The space of broken orbits is sequentially compact**, if the flow has finitely many rest
points and no level is the value at one of them. -/
theorem isSeqCompact_brokenOrbitSpace : IsSeqCompact (brokenOrbitSpace φ f c p q) :=
  (isConnectingRelation_unstableSet_inter_stableSet hlt hf).isSeqCompact_brokenRecords hc hfin
    fun _ _ _ hw ↦ exists_subseq_tendsto_mem_brokenOrbitSpace hlt hf hc hfin hw

variable [Countable ι]

/-- **The space of broken orbits is compact**, if the flow has finitely many rest points and there
are countably many levels, none of them the value at a rest point. -/
theorem isCompact_brokenOrbitSpace : IsCompact (brokenOrbitSpace φ f c p q) :=
  (isConnectingRelation_unstableSet_inter_stableSet hlt hf).isCompact_brokenRecords hc hfin
    (fun _ _ _ hw ↦ exists_subseq_tendsto_mem_brokenOrbitSpace hlt hf hc hfin hw) isCompact_univ
    fun _ _ _ _ ↦ mem_univ _

/-- **Limits of orbits are broken orbits.** For countably many levels, none of them the value at one
of the finitely many rest points, the closure of the records of the unbroken orbits consists of
records of broken orbits. -/
theorem closure_orbitRecords_subset :
    closure (orbitRecords φ f c p q) ⊆ brokenOrbitSpace φ f c p q :=
  closure_minimal orbitRecords_subset_brokenOrbitSpace
    (isCompact_brokenOrbitSpace hlt hf hc hfin).isClosed

/-- **The composition maps are closed embeddings**, for countably many levels, none of them the
value at one of the finitely many rest points. -/
theorem isClosedEmbedding_brokenOrbitSpaceComp (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p)) :
    IsClosedEmbedding (brokenOrbitSpaceComp (c := c) φ f hr h) := by
  have hK {x y : X} : CompactSpace (brokenOrbitSpace φ f c x y) :=
    isCompact_iff_compactSpace.1 (isCompact_brokenOrbitSpace hlt hf hc hfin)
  have := hK (x := p) (y := r)
  have := hK (x := r) (y := q)
  exact (map_continuous _).isClosedEmbedding (isEmbedding_brokenOrbitSpaceComp hr h).injective

/-- **Concatenation is a closed embedding**, for countably many levels, none of them the value at
one of the finitely many rest points. -/
theorem isClosedEmbedding_brokenOrbitSpaceConcat (hr : ∀ i, c i ≠ f r) :
    IsClosedEmbedding (brokenOrbitSpaceConcat (c := c) (p := p) (q := q) hlt hf hr) := by
  have hK {x y : X} : CompactSpace (brokenOrbitSpace φ f c x y) :=
    isCompact_iff_compactSpace.1 (isCompact_brokenOrbitSpace hlt hf hc hfin)
  have := hK (x := p) (y := r)
  have := hK (x := r) (y := q)
  exact (map_continuous _).isClosedEmbedding
    (isEmbedding_brokenOrbitSpaceConcat hlt hf hr).injective

end Compact

/-! ### The boundary and the interior -/

variable (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y →
  ∃ i, c i ∈ Ioo (f x) (f y))

include hsep

/-- **The boundary is the union of the product faces.** Let the levels avoid and separate the values
at the rest points. The boundary of the space of broken orbits from `p` to `q` is the union, over
the rest points `r` with `f q < f r < f p`, of the images of the composition maps at `r`. -/
theorem brokenOrbitSpaceBoundary_eq_iUnion :
    brokenOrbitSpaceBoundary φ f c p q =
      ⋃ (r : {x | ∀ t, φ t x = x}) (h : f r ∈ Ioo (f q) (f p)),
        range (brokenOrbitSpaceComp φ f (hc r r.property) h) :=
  (isConnectingRelation_unstableSet_inter_stableSet hlt hf).brokenRecordsBoundary_eq_iUnion hc
    fun a ha b hb ↦ hsep a b ha hb

/-- **The boundary is the union of the images of the concatenations** at the rest points, if the
levels avoid and separate the values at the rest points. -/
theorem brokenOrbitSpaceBoundary_eq_iUnion_range_concat :
    brokenOrbitSpaceBoundary φ f c p q =
      ⋃ r : {x | ∀ t, φ t x = x}, range (brokenOrbitSpaceConcat hlt hf (hc r r.property)) :=
  (isConnectingRelation_unstableSet_inter_stableSet
    hlt hf).brokenRecordsBoundary_eq_iUnion_range_concat hc fun a ha b hb ↦ hsep a b ha hb

include hc in
/-- **The boundary is closed** in the space of broken orbits, if the flow has finitely many rest
points and the countably many levels avoid and separate the values at them: the unbroken orbits then
form an open subset. -/
theorem isClosed_brokenOrbitSpaceBoundary [CompactSpace X] [FirstCountableTopology X]
    [Countable ι] (hfin : {x | ∀ t, φ t x = x}.Finite) :
    IsClosed (brokenOrbitSpaceBoundary φ f c p q) :=
  (isConnectingRelation_unstableSet_inter_stableSet hlt hf).isClosed_brokenRecordsBoundary hc
    (fun a ha b hb ↦ hsep a b ha hb) hfin fun _ _ ↦ isCompact_brokenOrbitSpace hlt hf hc hfin

end Levels

/-- **The space of unparametrized orbits is an open subspace of the space of broken orbits.** Let
the flow have finitely many rest points, and let the countably many levels avoid and separate the
values at the rest points. Then the space of orbits from `p` to `q` modulo translation of time is an
open subspace of the compact space of broken orbits. -/
theorem isOpenEmbedding_orbitRecord [CompactSpace X] [FirstCountableTopology X] [Countable ι]
    (hfin : {x | ∀ t, φ t x = x}.Finite) (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x)
    (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
    (hpq : p ≠ q) : IsOpenEmbedding (orbitRecord hlt hf c hpq) := by
  refine isOpenEmbedding_quotientRecord _ hpq _ _ (fun _ hx ↦ hx)
    (isInvariant_unstableSet_inter_stableSet φ p q) (fun ⟨x, hx⟩ ↦ ?_)
    (isClosed_brokenOrbitSpaceBoundary hlt hf hc hsep hfin)
  have h := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf hpq hx
  exact hsep q p (fixed_of_mem_stableSet hx.2) (fixed_of_mem_unstableSet hx.1) (h.1.trans h.2)

end Flow
