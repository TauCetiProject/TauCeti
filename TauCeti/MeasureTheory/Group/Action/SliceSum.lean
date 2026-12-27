/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over the arrows into a slice

Let a group `G` act on `M` and let `s : X → M` be a map, for instance a slice of the action. For a
function `f : X → ℝ≥0∞`, the sum of `f x` over the pairs `(g, x)` with `g • z = s x` depends only on
the orbit of `z`, so it defines a function `TauCeti.MulAction.sliceSum s f` on the orbit space. In
the action groupoid pulled back along `s`, these pairs are the arrows from `z` into the slice, so
`sliceSum s f` sums `f` over the targets of the arrows into the slice. It vanishes on the orbits
that do not meet the slice. If `s` maps openly to the orbit space and the sum is continuous along
the slice, it is measurable.

## Main definitions

* `TauCeti.MulAction.sliceSum s f`: the sum of `f` over the arrows into the slice `s`, as a
  function on the orbit space.

## Main results

* `TauCeti.MulAction.sliceSum_mk`: its value at the orbit of `z`.
* `TauCeti.MulAction.sliceSum_eq_zero`: it vanishes off the orbits meeting the slice.
* `TauCeti.MulAction.measurable_sliceSum`: it is measurable.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (sums of cutoff functions over the arrows of a groupoid).
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti.MulAction

variable {G M X : Type*} [Group G] [MulAction G M]

/-- The **sum over the arrows into a slice**. For a map `s : X → M` and a function `f` on `X`, its
value at the orbit of `z` is the sum of `f x` over the pairs `(g, x)` with `g • z = s x`. Replacing
`z` by `g₀ • z` multiplies the elements `g` by `g₀` on the right, so the sum depends only on the
orbit. -/
def sliceSum (s : X → M) (f : X → ℝ≥0∞) : MulAction.orbitRel.Quotient G M → ℝ≥0∞ :=
  Quotient.lift (fun z ↦ ∑' p : {p : G × X // p.1 • z = s p.2}, f p.val.2) <| by
    rintro _ z ⟨g, rfl⟩
    let e : {p : G × X // p.1 • g • z = s p.2} ≃ {p : G × X // p.1 • z = s p.2} :=
      ((Equiv.mulRight g).prodCongr (Equiv.refl X)).subtypeEquiv fun p ↦ by
        simp [mul_smul]
    exact e.tsum_eq fun p ↦ f p.val.2

/-- The sum over the arrows into a slice, at the orbit of `z`. -/
@[simp]
theorem sliceSum_mk (s : X → M) (f : X → ℝ≥0∞) (z : M) :
    sliceSum (G := G) s f (Quotient.mk _ z) =
      ∑' p : {p : G × X // p.1 • z = s p.2}, f p.val.2 :=
  (rfl)

/-- The sum over the arrows into a slice vanishes at the orbits which do not meet the slice. -/
theorem sliceSum_eq_zero {s : X → M} (f : X → ℝ≥0∞) {q : MulAction.orbitRel.Quotient G M}
    (hq : q ∉ range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)) : sliceSum s f q = 0 := by
  induction q using Quotient.inductionOn with | _ z
  rw [sliceSum_mk]
  have : IsEmpty {p : G × X // p.1 • z = s p.2} :=
    ⟨fun p ↦ hq ⟨p.val.2, Quotient.sound ⟨p.val.1, p.property⟩⟩⟩
  exact tsum_empty

/-- If the slice maps openly to the orbit space, and the sum over the arrows into it is continuous
on the slice, then the sum is a measurable function on the orbit space. -/
theorem measurable_sliceSum [TopologicalSpace X] [TopologicalSpace M]
    [MeasurableSpace (MulAction.orbitRel.Quotient G M)]
    [OpensMeasurableSpace (MulAction.orbitRel.Quotient G M)] {s : X → M} {f : X → ℝ≥0∞}
    (hs : IsOpenMap fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x))
    (hf : Continuous fun x ↦ sliceSum (G := G) s f (Quotient.mk _ (s x))) :
    Measurable (sliceSum (G := G) s f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  -- On the open set of orbits meeting the slice the sum is continuous, and it vanishes elsewhere.
  have : sliceSum (G := G) s f ⁻¹' U =
      (fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)) ''
          ((fun x ↦ sliceSum (G := G) s f (Quotient.mk _ (s x))) ⁻¹' U) ∪
        ((range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x))ᶜ ∩ {_q | (0 : ℝ≥0∞) ∈ U}) := by
    ext q
    by_cases hq : q ∈ range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)
    · obtain ⟨x, rfl⟩ := hq
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff, mem_range_self,
        not_true, false_and, or_false]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
    · simp only [mem_preimage, sliceSum_eq_zero f hq, mem_union, mem_inter_iff, mem_compl_iff, hq,
        not_false_iff, true_and, mem_ofPred_eq, iff_or_self]
      rintro ⟨x, -, rfl⟩
      exact (hq (mem_range_self x)).elim
  rw [this]
  exact (hs _ (hU.preimage hf)).measurableSet.union
    (hs.isOpen_range.measurableSet.compl.inter (.const _))

end TauCeti.MulAction
