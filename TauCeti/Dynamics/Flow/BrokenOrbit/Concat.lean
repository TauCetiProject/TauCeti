/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Space

/-!
# Concatenation of broken orbits at any point

Let `f` be a continuous strict Lyapunov function of a flow `φ`, and let `c i ∈ ℝ` be levels. The
composition map `Flow.brokenOrbitSpaceComp` concatenates broken orbits from `p` to `r` and from `r`
to `q` if `f q < f r < f p`. These inequalities hold as soon as there is a pair of such broken
orbits. So the concatenation at `r` is defined for all `p` and `q`, as soon as no level is equal to
`f r` (`Flow.brokenOrbitSpaceConcat`). This is the form in which the composition maps enter the
chain systems on families of spaces indexed by all pairs of rest points, such as
`TauCeti.TwistingChainSystem` and `TauCeti.ContinuationChainSystem`.

## Main definitions

* `Flow.brokenOrbitSpaceConcat`: the concatenation of broken orbits at a point.

## Main results

* `Flow.brokenOrbitSpaceConcat_assoc`: concatenation is associative.
* `Flow.isClosedEmbedding_brokenOrbitSpaceConcat`: concatenation is a closed embedding, if the flow
  has finitely many rest points and there are countably many levels, none of them the value at a
  rest point.
* `Flow.brokenOrbitSpaceBoundary_eq_iUnion_range_concat`: for levels that avoid and separate the
  values at the rest points, the boundary of the space of broken orbits is the union of the images
  of the concatenations at the rest points.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (the compactification of the spaces of trajectories by broken trajectories).
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces of every dimension and their
  product faces.
-/

public section

open Function Set Topology TauCeti

namespace Flow

variable {X ι : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ} {c : ι → ℝ}
  {p q r r' : X}

section T1

variable [T1Space X] (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
  (hr : ∀ i, c i ≠ f r)

/-- If there are broken orbits from `p` to `r` and from `r` to `q`, then `f r` lies strictly between
`f q` and `f p`. -/
private theorem apply_mem_Ioo_of_mem_brokenOrbitSpace
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) : f r ∈ Ioo (f q) (f p) :=
  ⟨apply_lt_of_mem_brokenOrbitSpace hlt hf w.2.property,
    apply_lt_of_mem_brokenOrbitSpace hlt hf w.1.property⟩

/-- **The concatenation of broken orbits at `r`**, if no level is equal to `f r`: a broken orbit
from `p` to `r` followed by one from `r` to `q` is a broken orbit from `p` to `q`. If `f r` does not
lie strictly between `f q` and `f p`, there are no such pairs, and otherwise this is
`Flow.brokenOrbitSpaceComp`. -/
noncomputable def brokenOrbitSpaceConcat :
    C(brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q, brokenOrbitSpace φ f c p q) where
  toFun w := ⟨concatLevelRecords c hr w.1.val w.2.val,
    concatLevelRecords_mem_brokenOrbitSpace hr (apply_mem_Ioo_of_mem_brokenOrbitSpace hlt hf w)
      w.1.property w.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords hr).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

/-- The record of a concatenation is the concatenation of the records. -/
@[simp]
theorem coe_brokenOrbitSpaceConcat_apply
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    (brokenOrbitSpaceConcat hlt hf hr w).val = concatLevelRecords c hr w.1.val w.2.val :=
  (rfl)

/-- If `f r` lies strictly between `f q` and `f p`, the concatenation at `r` is the composition map
at `r`. -/
theorem brokenOrbitSpaceConcat_eq_comp (h : f r ∈ Ioo (f q) (f p)) :
    brokenOrbitSpaceConcat (c := c) hlt hf hr = brokenOrbitSpaceComp φ f hr h :=
  ContinuousMap.ext fun w ↦ Subtype.ext (coe_brokenOrbitSpaceComp_apply hr h w).symm

/-- **Concatenation is associative.** -/
theorem brokenOrbitSpaceConcat_assoc (hr' : ∀ i, c i ≠ f r') (u : brokenOrbitSpace φ f c p r)
    (v : brokenOrbitSpace φ f c r r') (w : brokenOrbitSpace φ f c r' q) :
    brokenOrbitSpaceConcat hlt hf hr' (brokenOrbitSpaceConcat hlt hf hr (u, v), w) =
      brokenOrbitSpaceConcat hlt hf hr (u, brokenOrbitSpaceConcat hlt hf hr' (v, w)) :=
  Subtype.ext <| concatLevelRecords_assoc hr hr'
    (apply_lt_of_mem_brokenOrbitSpace hlt hf v.property).le u.val v.val w.val

end T1

variable [T2Space X] (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
  (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x)

include hc in
/-- **Concatenation is a closed embedding**, if the flow has finitely many rest points and there are
countably many levels, none of them the value at a rest point. -/
theorem isClosedEmbedding_brokenOrbitSpaceConcat [CompactSpace X] [FirstCountableTopology X]
    [Countable ι] (hfin : {x | ∀ t, φ t x = x}.Finite) (hr : ∀ i, c i ≠ f r) :
    IsClosedEmbedding (brokenOrbitSpaceConcat (c := c) (p := p) (q := q) hlt hf hr) := by
  have hK {x y : X} : CompactSpace (brokenOrbitSpace φ f c x y) :=
    isCompact_iff_compactSpace.1 (isCompact_brokenOrbitSpace hlt hf hc hfin)
  have := hK (x := p) (y := r)
  have := hK (x := r) (y := q)
  refine (map_continuous _).isClosedEmbedding fun w w' hw ↦ ?_
  rw [brokenOrbitSpaceConcat_eq_comp hlt hf hr
    (apply_mem_Ioo_of_mem_brokenOrbitSpace hlt hf w)] at hw
  exact (isEmbedding_brokenOrbitSpaceComp hr _).injective hw

variable (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y →
  ∃ i, c i ∈ Ioo (f x) (f y))

include hsep in
/-- **Concatenations are broken**, if the levels separate the values at the rest points. -/
theorem brokenOrbitSpaceConcat_mem_brokenOrbitSpaceBoundary (hr : ∀ i, c i ≠ f r)
    (w : brokenOrbitSpace φ f c p r × brokenOrbitSpace φ f c r q) :
    brokenOrbitSpaceConcat hlt hf hr w ∈ brokenOrbitSpaceBoundary φ f c p q := by
  have h := apply_mem_Ioo_of_mem_brokenOrbitSpace hlt hf w
  rw [brokenOrbitSpaceConcat_eq_comp hlt hf hr h]
  exact brokenOrbitSpaceComp_mem_brokenOrbitSpaceBoundary hlt hf hr h
    (hsep r p (right_fixed_of_mem_brokenOrbitSpace w.1.property)
      (left_fixed_of_mem_brokenOrbitSpace w.1.property) h.2) w

include hsep in
/-- **The boundary is the union of the images of the concatenations** at the rest points, if the
levels avoid and separate the values at the rest points. -/
theorem brokenOrbitSpaceBoundary_eq_iUnion_range_concat :
    brokenOrbitSpaceBoundary φ f c p q =
      ⋃ r : {x | ∀ t, φ t x = x}, range (brokenOrbitSpaceConcat hlt hf (hc r r.property)) := by
  refine subset_antisymm ?_ (iUnion_subset fun r ↦ range_subset_iff.2 fun w ↦
    brokenOrbitSpaceConcat_mem_brokenOrbitSpaceBoundary hlt hf hsep _ w)
  rw [brokenOrbitSpaceBoundary_eq_iUnion hlt hf hc hsep]
  refine iUnion_mono fun r ↦ iUnion_subset fun h ↦ ?_
  rw [brokenOrbitSpaceConcat_eq_comp hlt hf _ h]

end Flow
