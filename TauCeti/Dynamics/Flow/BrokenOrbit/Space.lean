/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Topology.Order.LevelSplit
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
subspace of a power of `X`. If the levels separate the values at the rest points, every orbit of a
broken orbit crosses a level, so nothing is lost in passing to records; finitely many such levels
exist (`Flow.exists_finite_separating_levels`).

For a rest point `r` with `f q < f r < f p`, putting broken orbits from `p` to `r` and from `r` to
`q` end to end is a map of spaces of broken orbits (`Flow.brokenOrbitSpaceComp`), defined on the
whole product and strictly associative. The boundary is the union of the images of these maps.

The Morse complex and the Floer complex are built from such spaces: there `X` is a closed manifold
or a compact space of solutions of the Floer equation, `φ` is the gradient flow or the translation
flow, and `f` is the Morse function or the action. Solutions of an equation that depends on time
also fit, if the time is adjoined to `X` as a coordinate in `[-∞, ∞]`. Nothing is assumed about the
flow near its rest points, so nothing is said here about charts of the space of broken orbits, or
about which broken orbits are limits of unbroken ones.

## Main definitions

* `Flow.IsBrokenOrbit`: broken orbits.
* `Flow.orbitRecords`, `Flow.brokenOrbitSpace`: the records of the unbroken orbits from `p` to `q`,
  and the space of broken orbits.
* `Flow.brokenOrbitSpaceBoundary`: its boundary, the broken orbits that are not unbroken.
* `Flow.brokenOrbitSpaceComp`: the composition maps.
* `Flow.orbitRecord`: the map from the space of unparametrized orbits to the space of broken orbits.

## Main results

* `Flow.isCompact_brokenOrbitSpace`: the space of broken orbits is compact.
* `Flow.isClosedEmbedding_brokenOrbitSpaceComp`, `Flow.brokenOrbitSpaceComp_assoc`: the composition
  maps are closed embeddings, and associative.
* `Flow.brokenOrbitSpaceBoundary_eq_iUnion`: the boundary is the union of the images of the
  composition maps.
* `Flow.isOpenEmbedding_orbitRecord`, `Flow.range_orbitRecord`: the space of unparametrized orbits
  is an open subspace of the space of broken orbits, the complement of the boundary.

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
`y (j + 1)`. -/
structure IsBrokenOrbit (φ : _root_.Flow ℝ X) {k : ℕ} (y : Fin (k + 1) → X) (z : Fin k → X) :
    Prop where
  /-- Consecutive points are distinct. -/
  ne : ∀ j : Fin k, y j.castSucc ≠ y j.succ
  /-- Each orbit runs between consecutive points. -/
  mem : ∀ j : Fin k, z j ∈ φ.unstableSet (y j.castSucc) ∩ φ.stableSet (y j.succ)

/-- **The records of unbroken orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by
the levels of `c` strictly between `f q` and `f p`, for which there is one orbit from `p` to `q`
such that each `w i` is a point of this orbit with `f (w i) = c i`. -/
def orbitRecords (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (c ⁻¹' Ioo (f q) (f p) → X) :=
  {w | p ≠ q ∧ ∃ x ∈ φ.unstableSet p ∩ φ.stableSet q, ∀ i, f (w i) = c i ∧ ∃ t, φ t x = w i}

/-- **The space of broken orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by the
levels of `c` strictly between `f q` and `f p`, for which there is one broken orbit from `p` to `q`
such that each `w i` is a point of this broken orbit with `f (w i) = c i`. It is empty if
`p = q`. -/
def brokenOrbitSpace (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (c ⁻¹' Ioo (f q) (f p) → X) :=
  {w | p ≠ q ∧ ∃ (k : ℕ) (y : Fin (k + 1) → X) (z : Fin k → X),
    IsBrokenOrbit φ y z ∧ y 0 = p ∧ y (Fin.last k) = q ∧
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i}

/-- **The boundary of the space of broken orbits**: the broken orbits that are not unbroken. -/
def brokenOrbitSpaceBoundary (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (p q : X) :
    Set (brokenOrbitSpace φ f c p q) :=
  {w | w.val ∉ orbitRecords φ f c p q}

/-- Membership in the records of unbroken orbits. -/
theorem mem_orbitRecords {w : c ⁻¹' Ioo (f q) (f p) → X} :
    w ∈ orbitRecords φ f c p q ↔
      p ≠ q ∧ ∃ x ∈ φ.unstableSet p ∩ φ.stableSet q, ∀ i, f (w i) = c i ∧ ∃ t, φ t x = w i :=
  Iff.rfl

/-- Membership in the space of broken orbits. -/
theorem mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X} :
    w ∈ brokenOrbitSpace φ f c p q ↔
      p ≠ q ∧ ∃ (k : ℕ) (y : Fin (k + 1) → X) (z : Fin k → X),
        IsBrokenOrbit φ y z ∧ y 0 = p ∧ y (Fin.last k) = q ∧
          ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i :=
  Iff.rfl

/-- Membership in the boundary of the space of broken orbits. -/
@[simp]
theorem mem_brokenOrbitSpaceBoundary {w : brokenOrbitSpace φ f c p q} :
    w ∈ brokenOrbitSpaceBoundary φ f c p q ↔ w.val ∉ orbitRecords φ f c p q :=
  Iff.rfl

/-- The space of broken orbits from a point to itself is empty. -/
@[simp]
theorem brokenOrbitSpace_self (p : X) : brokenOrbitSpace φ f c p p = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ hw.1 rfl

/-- An orbit between different points is a broken orbit with one component. -/
theorem isBrokenOrbit_one (hpq : p ≠ q) (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) :
    IsBrokenOrbit φ ![p, q] ![x] where
  ne j := by fin_cases j; exact hpq
  mem j := by fin_cases j; exact hx

/-- **Unbroken orbits are broken orbits** with one component. -/
theorem orbitRecords_subset_brokenOrbitSpace :
    orbitRecords φ f c p q ⊆ brokenOrbitSpace φ f c p q := by
  rintro w ⟨hpq, x, hx, hw⟩
  exact ⟨hpq, 1, _, _, isBrokenOrbit_one hpq hx, rfl, rfl, fun i ↦ ⟨(hw i).1, 0, (hw i).2⟩⟩

/-- **Separating levels exist.** If the flow has finitely many rest points, there is a finite set of
levels that contains no value at a rest point and contains a level between any two different
ones. -/
theorem exists_finite_separating_levels (f : X → ℝ) (hfin : {x | ∀ t, φ t x = x}.Finite) :
    ∃ C : Set ℝ, C.Finite ∧ (∀ x, (∀ t, φ t x = x) → f x ∉ C) ∧
      ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → (C ∩ Ioo (f x) (f y)).Nonempty := by
  obtain ⟨C, hC, hdisj, hsep⟩ := (hfin.image f).exists_finite_disjoint_inter_Ioo_nonempty
  exact ⟨C, hC, fun x hx ↦ disjoint_right.1 hdisj (mem_image_of_mem f hx),
    fun x y hx hy ↦ hsep _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)⟩

namespace IsBrokenOrbit

variable {k k₁ k₂ : ℕ}

/-- **Broken orbits can be put end to end.** -/
theorem append {y₁ : Fin (k₁ + 1) → X} {z₁ : Fin k₁ → X} {y₂ : Fin (k₂ + 1) → X}
    {z₂ : Fin k₂ → X} (h₁ : IsBrokenOrbit φ y₁ z₁) (h₂ : IsBrokenOrbit φ y₂ z₂)
    (h : y₁ (Fin.last k₁) = y₂ 0) :
    IsBrokenOrbit (k := k₁ + k₂) φ (Fin.append (Fin.init y₁) y₂ :) (Fin.append z₁ z₂) where
  ne := Fin.forall_append_init_castSucc_succ (z₁ := z₁) (z₂ := z₂) (P := fun a b _ ↦ a ≠ b) h
    h₁.ne h₂.ne
  mem := Fin.forall_append_init_castSucc_succ
    (P := fun a b x ↦ x ∈ φ.unstableSet a ∩ φ.stableSet b) h h₁.mem h₂.mem

/-- A broken orbit without its first component is a broken orbit. -/
theorem tail {y : Fin (k + 1 + 1) → X} {z : Fin (k + 1) → X} (h : IsBrokenOrbit φ y z) :
    IsBrokenOrbit φ (Fin.tail y) (Fin.tail z) where
  ne j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.ne j.succ
  mem j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.mem j.succ

/-- The points through which a broken orbit passes are rest points. -/
theorem fixed [T2Space X] {y : Fin (k + 1) → X} {z : Fin k → X} (h : IsBrokenOrbit φ y z)
    (hk : k ≠ 0) (j : Fin (k + 1)) (t : ℝ) : φ t (y j) = y j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction j using Fin.cases with
  | zero => exact fixed_of_mem_unstableSet (h.mem 0).1 t
  | succ j => exact fixed_of_mem_stableSet (h.mem j).2 t

end IsBrokenOrbit

/-- If the space of broken orbits from `p` to `q` has a point, `p` is a rest point. -/
theorem left_fixed_of_mem_brokenOrbitSpace [T2Space X] {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) (t : ℝ) : φ t p = p := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact h.fixed (by rintro rfl; exact hpq rfl) _ t

/-- If the space of broken orbits from `p` to `q` has a point, `q` is a rest point. -/
theorem right_fixed_of_mem_brokenOrbitSpace [T2Space X] {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) (t : ℝ) : φ t q = q := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact h.fixed (by rintro rfl; exact hpq rfl) _ t

/-! ### Composition maps -/

section Comp

/-- **Putting two records together.** If `f r` lies strictly between `f q` and `f p` and is not a
level, a point of the space of broken orbits from `p` to `r` and one from `r` to `q` give a point of
the space of broken orbits from `p` to `q`. -/
theorem concatLevelRecords_mem_brokenOrbitSpace (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p))
    {w₁ : c ⁻¹' Ioo (f r) (f p) → X} {w₂ : c ⁻¹' Ioo (f q) (f r) → X}
    (h₁ : w₁ ∈ brokenOrbitSpace φ f c p r) (h₂ : w₂ ∈ brokenOrbitSpace φ f c r q) :
    concatLevelRecords c hr w₁ w₂ ∈ brokenOrbitSpace φ f c p q := by
  obtain ⟨-, k₁, y₁, z₁, hb₁, rfl, hl₁, hw₁⟩ := h₁
  obtain ⟨-, k₂, y₂, z₂, hb₂, h0₂, rfl, hw₂⟩ := h₂
  have h₁₂ := hl₁.trans h0₂.symm
  refine ⟨fun e ↦ (h.1.trans h.2).ne' (congrArg f e), k₁ + k₂, _, _, hb₁.append hb₂ h₁₂,
    Fin.append_init_zero h₁₂, Fin.append_init_last, fun i ↦ ?_⟩
  refine concatLevelRecords_induction hr w₁ w₂
    (P := fun i x ↦ f x = c i ∧ ∃ j t, φ t (Fin.append z₁ z₂ j) = x) (fun i ↦ ?_) (fun i ↦ ?_) i
  · obtain ⟨ha, j, t, ht⟩ := hw₁ i
    exact ⟨ha, Fin.castAdd k₂ j, t, by rwa [Fin.append_left]⟩
  · obtain ⟨ha, j, t, ht⟩ := hw₂ i
    exact ⟨ha, Fin.natAdd k₁ j, t, by rwa [Fin.append_right]⟩

/-- **The composition maps of the spaces of broken orbits.** If `f r` lies strictly between `f q`
and `f p` and is not a level, a broken orbit from `p` to `r` followed by one from `r` to `q` is a
broken orbit from `p` to `q`. -/
noncomputable def brokenOrbitSpaceComp (φ : _root_.Flow ℝ X) (f : X → ℝ) (hr : ∀ i, c i ≠ f r)
    (h : f r ∈ Ioo (f q) (f p)) :
    C(brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q, brokenOrbitSpace φ f c p q) where
  toFun w := ⟨concatLevelRecords c hr w.1.val w.2.val,
    concatLevelRecords_mem_brokenOrbitSpace hr h w.1.property w.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords hr).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

variable (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_brokenOrbitSpaceComp_apply
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    (brokenOrbitSpaceComp φ f hr h w).val = concatLevelRecords c hr w.1.val w.2.val :=
  (rfl)

/-- The composition maps are embeddings. -/
theorem isEmbedding_brokenOrbitSpaceComp :
    IsEmbedding (brokenOrbitSpaceComp (c := c) φ f hr h) :=
  .of_comp (map_continuous _) continuous_subtypeVal
    ((isEmbedding_concatLevelRecords h.1.le h.2.le hr).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))

/-- **The composition maps are associative.** -/
theorem brokenOrbitSpaceComp_assoc {r' : X} (hr' : ∀ i, c i ≠ f r') (h' : f r' ∈ Ioo (f q) (f r))
    (u : brokenOrbitSpace φ f c p r) (v : brokenOrbitSpace φ f c r r')
    (w : brokenOrbitSpace φ f c r' q) :
    brokenOrbitSpaceComp φ f hr' ⟨h'.1, h'.2.trans h.2⟩
        (brokenOrbitSpaceComp φ f hr ⟨h'.2, h.2⟩ (u, v), w) =
      brokenOrbitSpaceComp φ f hr h (u, brokenOrbitSpaceComp φ f hr' h' (v, w)) :=
  Subtype.ext (concatLevelRecords_assoc hr hr' h'.2.le _ _ _)

end Comp

/-! ### Broken orbits of a flow with a strict Lyapunov function -/

variable [T2Space X] (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)

section Connecting

omit [T2Space X] in
/-- An orbit from `p` to `q` meets every level strictly between `f q` and `f p`. -/
private theorem exists_apply_eq_of_mem (hf : Continuous f)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) {b : ℝ}
    (hb : b ∈ Ioo (f q) (f p)) : ∃ t, f (φ t x) = b :=
  exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt hx hb

/-- A point whose orbit runs between different points is not a rest point. -/
private theorem not_forall_eq_of_mem (hpq : p ≠ q) (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) :
    ¬ ∀ t, φ t x = x :=
  fun h ↦ hpq ((eq_of_mem_unstableSet h hx.1).symm.trans (eq_of_mem_stableSet h hx.2))

include hlt

/-- **A strict Lyapunov function decreases strictly along an orbit between different points.** -/
theorem strictAnti_apply_of_mem_unstableSet_inter_stableSet (hpq : p ≠ q)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) : StrictAnti fun t ↦ f (φ t x) := by
  intro s t hst
  have hs := not_forall_eq_of_mem hpq (isInvariant_unstableSet_inter_stableSet φ p q s hx)
  simpa only [← φ.map_add, sub_add_cancel] using
    apply_lt_of_not_forall_eq hlt hs (sub_pos.2 hst)

/-- The values of a strict Lyapunov function along an orbit between different points lie strictly
between its values at these points. -/
theorem apply_mem_Ioo_of_mem_unstableSet_inter_stableSet (hf : Continuous f) (hpq : p ≠ q)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) : f x ∈ Ioo (f q) (f p) :=
  ⟨lt_of_mem_closure_stableSet hf hlt (subset_closure hx.2) (not_forall_eq_of_mem hpq hx),
    lt_of_mem_closure_unstableSet hf hlt (subset_closure hx.1) (not_forall_eq_of_mem hpq hx)⟩

end Connecting

variable (hf : Continuous f)

include hlt hf

/-- **The Lyapunov function drops along a broken orbit.** -/
theorem IsBrokenOrbit.strictAnti_apply {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}
    (h : IsBrokenOrbit φ y z) : StrictAnti fun j ↦ f (y j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    have hj := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf (h.ne j) (h.mem j)
    hj.1.trans hj.2

/-- **A broken orbit passes exactly once through each level** between its ends that is not a value
at one of its rest points. -/
theorem IsBrokenOrbit.existsUnique_apply_eq {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}
    (h : IsBrokenOrbit φ y z) {a : ℝ} (ha : a ∈ Ioo (f (y (Fin.last k))) (f (y 0)))
    (hy : ∀ j, f (y j) ≠ a) : ∃! x, f x = a ∧ ∃ j t, φ t (z j) = x := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (y j)) hy ha.2 ha.1
  obtain ⟨t, ht⟩ := exists_apply_eq_of_mem hf (h.mem j) hj
  refine ⟨φ t (z j), ⟨ht, j, t, rfl⟩, ?_⟩
  rintro _ ⟨hx, j', t', rfl⟩
  have hj' := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf (h.ne j')
    (isInvariant_unstableSet_inter_stableSet φ _ _ t' (h.mem j'))
  rw [hx] at hj'
  -- The level lies between the values at the ends of only one component.
  obtain rfl : j' = j := by
    have hanti := (h.strictAnti_apply hlt hf).antitone
    rcases lt_trichotomy j' j with hlt' | rfl | hlt'
    · exact absurd (hj.2.trans_le (hanti (Fin.succ_le_castSucc_iff.2 hlt'))) hj'.1.not_gt
    · rfl
    · exact absurd (hj'.2.trans_le (hanti (Fin.succ_le_castSucc_iff.2 hlt'))) hj.1.not_gt
  rw [(strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt (h.ne j') (h.mem j')).injective
    (hx.trans ht.symm)]

/-- **Every broken orbit has a record**, if no level is the value at a rest point. -/
theorem IsBrokenOrbit.exists_mem_brokenOrbitSpace {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}
    (h : IsBrokenOrbit φ y z) (hk : k ≠ 0) (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x) :
    ∃ w ∈ brokenOrbitSpace φ f c (y 0) (y (Fin.last k)),
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i := by
  choose w hw using fun i : c ⁻¹' Ioo (f (y (Fin.last k))) (f (y 0)) ↦
    (h.existsUnique_apply_eq hlt hf i.property fun j ↦ (hc _ (h.fixed hk j) i).symm).exists
  refine ⟨w, ⟨fun e ↦ ?_, k, y, z, h, rfl, rfl, hw⟩, hw⟩
  exact (h.strictAnti_apply hlt hf (Fin.pos_iff_ne_zero.2 (Fin.last_eq_zero_iff.not.2 hk))).ne'
    (congrArg f e)

/-- The Lyapunov function drops from `p` to `q` if the space of broken orbits from `p` to `q` has a
point. -/
theorem apply_lt_of_mem_brokenOrbitSpace {w : c ⁻¹' Ioo (f q) (f p) → X}
    (hw : w ∈ brokenOrbitSpace φ f c p q) : f q < f p := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact h.strictAnti_apply hlt hf (Fin.pos_iff_ne_zero.2 fun hk ↦ hpq (congrArg y hk).symm)

/-- The space of broken orbits from `p` to `q` is empty if `f p ≤ f q`. -/
theorem brokenOrbitSpace_eq_empty_of_le (h : f p ≤ f q) : brokenOrbitSpace φ f c p q = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ (apply_lt_of_mem_brokenOrbitSpace hlt hf hw).not_ge h

/-- **Points on a level of convergent orbits converge.** Let the points `v a`, on orbits from `p` to
`q`, tend to a point `x` on an orbit from `y` to `y'`, and let `b` lie strictly between the values
of `f` at the ends of both. If `w a` is the point of the orbit of `v a` on the level `b`, then the
`w a` tend to the point of the orbit of `x` on this level. The ends `y`, `y'` may differ from `p`,
`q`, as they do when the `v a` converge to a component of a broken orbit. -/
theorem exists_tendsto_flow_of_apply_eq {α : Type*} {l : Filter α} {v w : α → X} {y y' : X}
    {b : ℝ} (hb : b ∈ Ioo (f q) (f p)) (hb' : b ∈ Ioo (f y') (f y))
    (hv : ∀ a, v a ∈ φ.unstableSet p ∩ φ.stableSet q) (hx : x ∈ φ.unstableSet y ∩ φ.stableSet y')
    (hlim : Tendsto v l (𝓝 x)) (hw : ∀ a, f (w a) = b ∧ ∃ t, φ t (v a) = w a) :
    ∃ t, f (φ t x) = b ∧ Tendsto w l (𝓝 (φ t x)) := by
  have hmem {y y' z : X} (hb : b ∈ Ioo (f y') (f y)) (hz : z ∈ φ.unstableSet y ∩ φ.stableSet y') :
      (StrictAnti fun t ↦ f (φ t z)) ∧ ∃ t, f (φ t z) = b :=
    ⟨strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt
      (fun e ↦ (hb.1.trans hb.2).ne' (congrArg f e)) hz,
      exists_apply_eq_of_mem hf hz hb⟩
  -- The orbits cross the level at times that depend continuously on the point.
  have hτ : Tendsto (fun a ↦ levelCrossingTime φ f b (v a)) l (𝓝 (levelCrossingTime φ f b x)) :=
    (continuousOn_levelCrossingTime_of_continuous hf x (hmem hb' hx)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun a ↦ hmem hb (hv a)⟩)
  refine ⟨_, apply_flow_levelCrossingTime (hmem hb' hx).2,
    (((φ.continuous continuous_fst continuous_snd).tendsto (_, x)).comp
      (hτ.prodMk_nhds hlim)).congr fun a ↦ ?_⟩
  obtain ⟨hwb, t, ht⟩ := hw a
  have ht' := (eq_levelCrossingTime_iff (hmem hb (hv a)).1 (hmem hb (hv a)).2).2
    (show f (φ t (v a)) = b from ht ▸ hwb)
  simp only [comp_apply, ← ht', ht]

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
          (levelSplitHomeomorph h.1.le h.2.le (hc r hr) w).2 ∈ brokenOrbitSpace φ f c r q := by
  obtain ⟨hpq, k, y, z, hb, rfl, rfl, hw⟩ := hw
  obtain _ | _ | k := k
  · exact absurd rfl hpq
  · refine .inl ⟨hpq, z 0, hb.mem 0, fun i ↦ ⟨(hw i).1, ?_⟩⟩
    obtain ⟨-, j, t, ht⟩ := hw i
    exact ⟨t, by rwa [Fin.fin_one_eq_zero j] at ht⟩
  · have hanti := hb.strictAnti_apply hlt hf
    have h : f (y 1) ∈ Ioo (f (y (Fin.last (k + 2)))) (f (y 0)) :=
      ⟨hanti (by simp [Fin.lt_def]), hanti Fin.zero_lt_one⟩
    -- The component through a level is the first one exactly above the value at `y 1`.
    have hcomp (i) {j : Fin (k + 2)} {t : ℝ} (ht : φ t (z j) = w i) :
        c i ∈ Ioo (f (y j.succ)) (f (y j.castSucc)) := by
      rw [← (hw i).1, ← ht]
      exact apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf (hb.ne j)
        (isInvariant_unstableSet_inter_stableSet φ _ _ t (hb.mem j))
    refine .inr ⟨y 1, hb.fixed (by simp) _, h, ⟨hb.ne 0, z 0, hb.mem 0, fun i ↦ ?_⟩,
      ⟨fun e ↦ h.1.ne' (congrArg f e), k + 1, _, _, hb.tail, rfl, rfl, fun i ↦ ?_⟩⟩
    · obtain ⟨ha, j, t, ht⟩ := hw ⟨i, h.1.trans i.property.1, i.property.2⟩
      rw [levelSplitHomeomorph_apply_fst]
      refine ⟨ha, t, ?_⟩
      induction j using Fin.cases with
      | zero => exact ht
      | succ j =>
        exact absurd (((hcomp _ ht).2.trans_le (hanti.antitone (by simp [Fin.le_def]))).trans
          i.property.1) (lt_irrefl _)
    · obtain ⟨ha, j, t, ht⟩ := hw ⟨i, i.property.1, i.property.2.trans h.2⟩
      rw [levelSplitHomeomorph_apply_snd]
      induction j using Fin.cases with
      | zero => exact absurd ((hcomp _ ht).1.trans i.property.2) (lt_irrefl _)
      | succ j => exact ⟨ha, j, t, ht⟩

/-- **Composites are broken.** If some level lies between `f r` and `f p`, no composite at `r` is
unbroken. -/
theorem brokenOrbitSpaceComp_mem_brokenOrbitSpaceBoundary (hr : ∀ i, c i ≠ f r)
    (h : f r ∈ Ioo (f q) (f p)) (hne : (c ⁻¹' Ioo (f r) (f p)).Nonempty)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    brokenOrbitSpaceComp φ f hr h w ∈ brokenOrbitSpaceBoundary φ f c p q := by
  rintro ⟨-, x, hx, hw⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨-, k, y, z, hb, -, rfl, hp⟩ := w.1.property
  obtain ⟨-, t, ht⟩ := hw ⟨i, h.1.trans hi.1, hi.2⟩
  obtain ⟨-, j, t', ht'⟩ := hp ⟨i, hi⟩
  rw [coe_brokenOrbitSpaceComp_apply, concatLevelRecords_of_lt _ _ _ hi.1] at ht
  -- On the level `c i` the composite is a point of a component of its first factor, which ends at a
  -- rest point of value at least `f r`.
  have h₁ := isInvariant_stableSet φ q t hx.2
  rw [ht, ← ht'] at h₁
  have hq := eq_of_mem_stableSet_of_mem_stableSet h₁
    (isInvariant_stableSet φ _ t' (hb.mem j).2)
  have hle := (hb.strictAnti_apply hlt hf).antitone (Fin.le_last j.succ)
  exact (h.1.trans_le hle).ne (congrArg f hq)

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
  have hpq := (hw 0).1
  choose x hx hrec using fun n ↦ (hw n).2
  obtain ⟨ψ, hψ, ℓ, τ, g, y, hy0, hyl, hy, hconv, -, hg, hval⟩ :=
    exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hf (antitone_apply_of_lt hlt)
      (fun x hx ↦ by_contra fun h ↦ (apply_lt_of_not_forall_eq hlt h one_pos).ne (hx 1)) hfin hpq hx
  have hb : IsBrokenOrbit φ y g :=
    ⟨fun j e ↦ ((hval j).1.trans (hval j).2).ne' (congrArg f e), hg⟩
  -- The points on the level `c i` converge to a point of the component crossing it.
  have key (i : c ⁻¹' Ioo (f q) (f p)) : ∃ j t, f (φ t (g j)) = c i ∧
      Tendsto (fun n ↦ w (ψ n) i) atTop (𝓝 (φ t (g j))) := by
    obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (y j)) (c := c i)
      (fun j ↦ (hc _ (hy j) i).symm) (by simpa only [hy0] using i.property.2)
      (by simpa only [hyl] using i.property.1)
    refine ⟨j, exists_tendsto_flow_of_apply_eq hlt hf i.property hj
      (fun n ↦ isInvariant_unstableSet_inter_stableSet φ p q (τ j n) (hx (ψ n))) (hg j) (hconv j)
      fun n ↦ ⟨(hrec (ψ n) i).1, ?_⟩⟩
    obtain ⟨t, ht⟩ := (hrec (ψ n) i).2
    exact ⟨t - τ j n, by rw [← φ.map_add, sub_add_cancel, ht]⟩
  choose j t ht hlim using key
  exact ⟨ψ, hψ, fun i ↦ φ (t i) (g (j i)),
    ⟨hpq, ℓ + 1, y, g, hb, hy0, hyl, fun i ↦ ⟨ht i, j i, t i, rfl⟩⟩, tendsto_pi_nhds.2 hlim⟩

/-- **The space of broken orbits is sequentially compact.** -/
theorem isSeqCompact_brokenOrbitSpace : IsSeqCompact (brokenOrbitSpace φ f c p q) := by
  set P := {x | ∀ t, φ t x = x}
  -- Induct on the value at `p` over the finitely many rest points.
  suffices key : ∀ x ∈ P, IsSeqCompact (brokenOrbitSpace φ f c x q) by
    intro w hw
    exact key p (left_fixed_of_mem_brokenOrbitSpace (hw 0)) hw
  intro x hx
  have hwf := hfin.wellFoundedOn (r := InvImage (· < ·) f)
  refine hwf.induction (P := fun x ↦ IsSeqCompact (brokenOrbitSpace φ f c x q)) hx
    fun x _ ih w hw ↦ ?_
  by_cases hU : ∃ᶠ n in atTop, w n ∈ orbitRecords φ f c x q
  · obtain ⟨ψ, hψ, hwψ⟩ := extraction_of_frequently_atTop hU
    obtain ⟨θ, hθ, w₀, hw₀, hlim⟩ :=
      exists_subseq_tendsto_mem_brokenOrbitSpace hlt hf hc hfin hwψ
    exact ⟨w₀, hw₀, ψ ∘ θ, hψ.comp hθ, hlim⟩
  -- Infinitely many terms break first at the same rest point `r`.
  have : Finite P := hfin
  obtain ⟨⟨r, hr⟩, hfr⟩ : ∃ r : P, ∃ᶠ n in atTop, ∃ h : f r ∈ Ioo (f q) (f x),
      (levelSplitHomeomorph h.1.le h.2.le (hc r r.property) (w n)).1 ∈ orbitRecords φ f c x r ∧
      (levelSplitHomeomorph h.1.le h.2.le (hc r r.property) (w n)).2 ∈
        brokenOrbitSpace φ f c r q := by
    by_contra hcon
    obtain ⟨n, hn, hn'⟩ := ((not_frequently.1 hU).and
      (eventually_all.2 fun r ↦ not_frequently.1 (not_exists.1 hcon r))).exists
    obtain ⟨r, hr, h⟩ :=
      (mem_orbitRecords_or_exists_levelSplitHomeomorph_mem hlt hf hc (hw n)).resolve_left hn
    exact hn' ⟨r, hr⟩ h
  obtain ⟨ψ, hψ, hwψ⟩ := extraction_of_frequently_atTop hfr
  have h := (hwψ 0).choose
  have hw₁ n := (hwψ n).choose_spec.1
  have hw₂ n := (hwψ n).choose_spec.2
  obtain ⟨θ, hθ, a, ha, hlima⟩ := exists_subseq_tendsto_mem_brokenOrbitSpace hlt hf hc hfin hw₁
  obtain ⟨b, hb, η, hη, hlimb⟩ := ih r hr h.2 fun n ↦ hw₂ (θ n)
  refine ⟨_, concatLevelRecords_mem_brokenOrbitSpace (hc r hr) h ha hb, ψ ∘ θ ∘ η,
    hψ.comp (hθ.comp hη), ?_⟩
  exact (((continuous_concatLevelRecords (hc r hr)).tendsto (a, b)).comp
    ((hlima.comp hη.tendsto_atTop).prodMk_nhds hlimb)).congr fun n ↦
      concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc r hr) _

variable [Countable ι]

/-- **The space of broken orbits is compact.** -/
theorem isCompact_brokenOrbitSpace : IsCompact (brokenOrbitSpace φ f c p q) :=
  IsClosed.isCompact <| IsSeqClosed.isClosed fun w w₀ hw hlim ↦ by
    obtain ⟨w₁, hw₁, ψ, hψ, hlim₁⟩ := isSeqCompact_brokenOrbitSpace hlt hf hc hfin hw
    exact tendsto_nhds_unique hlim₁ (hlim.comp hψ.tendsto_atTop) ▸ hw₁

/-- **Limits of orbits are broken orbits.** The closure of the records of the unbroken orbits
consists of records of broken orbits. -/
theorem closure_orbitRecords_subset :
    closure (orbitRecords φ f c p q) ⊆ brokenOrbitSpace φ f c p q :=
  closure_minimal orbitRecords_subset_brokenOrbitSpace
    (isCompact_brokenOrbitSpace hlt hf hc hfin).isClosed

/-- **The composition maps are closed embeddings.** -/
theorem isClosedEmbedding_brokenOrbitSpaceComp (hr : ∀ i, c i ≠ f r) (h : f r ∈ Ioo (f q) (f p)) :
    IsClosedEmbedding (brokenOrbitSpaceComp (c := c) φ f hr h) := by
  have hK {x y : X} : CompactSpace (brokenOrbitSpace φ f c x y) :=
    isCompact_iff_compactSpace.1 (isCompact_brokenOrbitSpace hlt hf hc hfin)
  have := hK (x := p) (y := r)
  have := hK (x := r) (y := q)
  exact (map_continuous _).isClosedEmbedding (isEmbedding_brokenOrbitSpaceComp hr h).injective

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
        range (brokenOrbitSpaceComp φ f (hc r r.property) h) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (iUnion₂_subset fun r h ↦ range_subset_iff.2 fun w ↦ ?_)
  · obtain ⟨r, hr, h, h₁, h₂⟩ :=
      (mem_orbitRecords_or_exists_levelSplitHomeomorph_mem hlt hf hc w.property).resolve_left hw
    exact mem_iUnion₂.2 ⟨⟨r, hr⟩, h, ⟨⟨_, orbitRecords_subset_brokenOrbitSpace h₁⟩, ⟨_, h₂⟩⟩,
      Subtype.ext (concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc r hr) w.val)⟩
  · exact brokenOrbitSpaceComp_mem_brokenOrbitSpaceBoundary hlt hf _ h
      (hsep r p r.property (left_fixed_of_mem_brokenOrbitSpace w.1.property) h.2) w

include hc in
/-- **The boundary is closed** in the space of broken orbits: the unbroken orbits form an open
subset. -/
theorem isClosed_brokenOrbitSpaceBoundary [CompactSpace X] [FirstCountableTopology X]
    [Countable ι] (hfin : {x | ∀ t, φ t x = x}.Finite) :
    IsClosed (brokenOrbitSpaceBoundary φ f c p q) := by
  have : Finite {x | ∀ t, φ t x = x} := hfin
  rw [brokenOrbitSpaceBoundary_eq_iUnion hlt hf hc hsep]
  exact isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun h ↦
    (isClosedEmbedding_brokenOrbitSpaceComp hlt hf hc hfin _ h).isClosed_range

end Levels

/-- The unparametrized orbits from `p` to `q ≠ p`, represented by their points on a level. -/
private noncomputable def orbitLevelHomeomorph (hpq : p ≠ q) {b : ℝ} (hb : b ∈ Ioo (f q) (f p)) :
    Quotient (φ.connectingOrbitSetoid p q) ≃ₜ
      ↥(φ.unstableSet p ∩ φ.stableSet q ∩ {x | f x = b}) :=
  orbitQuotientHomeomorphLevelSlice (isInvariant_unstableSet_inter_stableSet φ p q) hf.continuousOn
    (fun _ hx ↦ strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt hpq hx)
    fun _ hx ↦ exists_apply_eq_of_mem hf hx hb

/-- The points of an orbit on the levels form the record of an unbroken orbit. -/
private theorem orbitLevelHomeomorph_mem_orbitRecords (hpq : p ≠ q)
    (m : Quotient (φ.connectingOrbitSetoid p q)) :
    (fun i : c ⁻¹' Ioo (f q) (f p) ↦ (orbitLevelHomeomorph hlt hf hpq i.property m : X)) ∈
      orbitRecords φ f c p q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep m
  exact ⟨hpq, x.val, x.property, fun i ↦
    ⟨(orbitLevelHomeomorph hlt hf hpq i.property _).property.2, _,
      (coe_orbitQuotientHomeomorphLevelSlice_mk _ _ _ _ x).symm⟩⟩

/-- **The space of unparametrized orbits inside the space of broken orbits.** The class of an orbit
from `p` to `q ≠ p` is sent to its record, the family of its points on the levels strictly between
`f q` and `f p`. -/
noncomputable def orbitRecord (c : ι → ℝ) (hpq : p ≠ q) :
    C(Quotient (φ.connectingOrbitSetoid p q), brokenOrbitSpace φ f c p q) where
  toFun m := ⟨fun i ↦ orbitLevelHomeomorph hlt hf hpq i.property m,
    orbitRecords_subset_brokenOrbitSpace (orbitLevelHomeomorph_mem_orbitRecords hlt hf hpq m)⟩
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal.comp
    (Homeomorph.continuous _)).subtype_mk _

/-- The record of the class of `x` consists of the points at which the orbit of `x` crosses the
levels. -/
@[simp]
theorem coe_orbitRecord_mk_apply (hpq : p ≠ q) (x : ↥(φ.unstableSet p ∩ φ.stableSet q))
    (i : c ⁻¹' Ioo (f q) (f p)) :
    (orbitRecord hlt hf c hpq (Quotient.mk _ x)).val i =
      φ (levelCrossingTime φ f (c i) x) x :=
  coe_orbitQuotientHomeomorphLevelSlice_mk _ _ _ _ x

/-- The image of the space of unparametrized orbits in the space of broken orbits is the complement
of the boundary: the unbroken orbits. -/
theorem range_orbitRecord (hpq : p ≠ q) :
    range (orbitRecord hlt hf c hpq) = (brokenOrbitSpaceBoundary φ f c p q)ᶜ := by
  ext w
  rw [mem_compl_iff, mem_brokenOrbitSpaceBoundary, not_not]
  constructor
  · rintro ⟨m, rfl⟩
    exact orbitLevelHomeomorph_mem_orbitRecords hlt hf hpq m
  · rintro ⟨-, x, hx, hw⟩
    refine ⟨Quotient.mk _ ⟨x, hx⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    obtain ⟨ha, t, ht⟩ := hw i
    rw [← ht] at ha
    rw [coe_orbitRecord_mk_apply, ← ht, ← (eq_levelCrossingTime_iff
      (strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt hpq hx) ⟨t, ha⟩).2 ha]

/-- The space of unparametrized orbits embeds in the space of broken orbits, as soon as there is a
level strictly between `f q` and `f p`. -/
theorem isEmbedding_orbitRecord (hpq : p ≠ q) (hlev : (c ⁻¹' Ioo (f q) (f p)).Nonempty) :
    IsEmbedding (orbitRecord hlt hf c hpq) := by
  obtain ⟨i, hi⟩ := hlev
  -- Reading a record on one level is an embedding of the space of unparametrized orbits.
  refine .of_comp (map_continuous _)
    ((continuous_apply (⟨i, hi⟩ : c ⁻¹' Ioo (f q) (f p))).comp continuous_subtypeVal) ?_
  exact IsEmbedding.subtypeVal.comp (orbitLevelHomeomorph hlt hf hpq hi).isEmbedding

/-- **The space of unparametrized orbits is an open subspace of the space of broken orbits.** Let
the flow have finitely many rest points, and let the countably many levels avoid and separate the
values at the rest points. Then the space of orbits from `p` to `q` modulo translation of time is an
open subspace of the compact space of broken orbits. -/
theorem isOpenEmbedding_orbitRecord [CompactSpace X] [FirstCountableTopology X] [Countable ι]
    (hfin : {x | ∀ t, φ t x = x}.Finite) (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x)
    (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
    (hpq : p ≠ q) : IsOpenEmbedding (orbitRecord hlt hf c hpq) := by
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty (Quotient (φ.connectingOrbitSetoid p q)) with hE | ⟨⟨m⟩⟩
    · exact .of_subsingleton _
    · obtain ⟨x, -⟩ := Quotient.exists_rep m
      have hx := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf hpq x.property
      exact isEmbedding_orbitRecord hlt hf hpq (hsep q p (fixed_of_mem_stableSet x.property.2)
        (fixed_of_mem_unstableSet x.property.1) (hx.1.trans hx.2))
  · rw [range_orbitRecord hlt hf hpq]
    exact (isClosed_brokenOrbitSpaceBoundary hlt hf hc hsep hfin).isOpen_compl

end Flow
