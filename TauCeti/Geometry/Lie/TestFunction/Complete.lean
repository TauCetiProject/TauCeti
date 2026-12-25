/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Topology
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Lie.TestFunction.Continuity
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete

/-!
# Fixed-support spaces of test functions are Fréchet spaces

Let `G` be a Lie group and `C ⊆ G` a compact set. This file proves that the space
`LieTestFunction_C(G)` of test functions supported in `C`, with the topology of the fixed-support
seminorms `a ↦ sup_g |L_{X_w} a (g)|`, is complete
(`TauCeti.LieTestFunction.FixedSupport.completeSpace`). It is also locally convex
(`TauCeti.LieTestFunction.FixedSupport.instLocallyConvexSpace`) and metrizable
(`TauCeti.LieTestFunction.FixedSupport.instMetrizableSpace`), so it is a Fréchet space.

For a basis `b` of the Lie algebra, the right-invariant vector fields of `b` are a smooth global
frame of `G`, and the left differentiations `L_{b_w}` are the iterated derivatives along it. If
`(uₙ)` is Cauchy for every fixed-support seminorm, then the `L_{b_w} uₙ` are uniformly Cauchy, so
`uₙ` converges to a smooth function `h` with `L_{b_w} uₙ → L_{b_w} h` uniformly on `C`
(`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`). The function `h` vanishes
outside `C`, so it is a test function supported in `C`.

Compactness of `C` is needed: for `C = G = ℝ` the limit of test functions need not have compact
support.

## Main results

* `TauCeti.LieTestFunction.FixedSupport.completeSpace`: the fixed-support space of a compact set is
  complete.

## References

* J. Getz, *An introduction to automorphic representations*, course notes, §3.3, pp. 17–18.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Iterated left differentiation along a word in a family `b` of Lie algebra elements is iterated
differentiation along the right-invariant vector fields of `b`. -/
theorem coe_leftDerivWord_map {ι : Type*} (b : ι → GroupLieAlgebra I G) (w : List ι)
    (a : LieTestFunction I G) :
    ⇑(leftDerivWord (w.map b) a) =
      frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w a := by
  induction w with
  | nil => simp
  | cons j w ih =>
    funext g
    rw [List.map_cons, leftDerivWord_cons, LinearMap.comp_apply, leftDeriv_apply, ih,
      frameDerivWord_cons, frameDeriv_apply]

/-- Iterated left differentiation of test functions is the iterated derivative along
right-invariant vector fields. -/
theorem coe_leftDerivWord (w : List (GroupLieAlgebra I G)) (a : LieTestFunction I G) :
    ⇑(leftDerivWord w a) = frameDerivWord I mulRightInvariantVectorField w a := by
  simpa using coe_leftDerivWord_map id w a

namespace FixedSupport

variable [FiniteDimensional ℝ E] [I.Boundaryless] {C : Set G}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The left derivatives of a difference along a word in `b` measure the distance between the
derivatives along the right-invariant frame of `b`. -/
private theorem norm_leftDerivWord_map_inclusion_sub {ι : Type*} (b : ι → GroupLieAlgebra I G)
    (w : List ι) (u v : FixedSupport I G C) (g : G) :
    ‖leftDerivWord (w.map b) (inclusion I G C (u - v)) g‖ =
      dist (frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w (inclusion I G C u) g)
        (frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w
          (inclusion I G C v) g) := by
  simp only [← coe_leftDerivWord_map, map_sub, sub_apply, dist_eq_norm]

/-- **Fixed-support spaces are complete.** For a compact subset `C` of a Lie group, the test
functions supported in `C` form a complete space for the fixed-support seminorms. With
`instLocallyConvexSpace` and `instMetrizableSpace`, this says that they form a Fréchet space. -/
theorem completeSpace (hC : IsCompact C) : CompleteSpace (FixedSupport I G C) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  rw [(withSeminorms_basis (C := C) b).completeSpace_iff]
  intro u hu
  -- The left derivatives of the sequence are uniformly Cauchy, so it has a smooth limit `h`.
  obtain ⟨h, hh, hlim⟩ := (isLocalFrameOn_mulRightInvariantVectorField b)
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop)
      (f := fun n ↦ inclusion I G C (u n)) (fun n ↦ (inclusion I G C (u n)).contMDiff)
      fun w K _ ↦ Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hu w ε hε
        refine ⟨N, fun m hm n hn g _ ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        rw [seminormFamily_apply, ← norm_leftDerivWord_map_inclusion_sub]
        exact norm_leftDerivWord_le _ _ g
  -- The limit vanishes outside `C`, so it is a test function supported in `C`.
  have hsupp : tsupport h ⊆ C := closure_minimal (fun g hg ↦ by
    by_contra hgC
    have hg' := (hlim [] {g} isCompact_singleton).tendsto_at (mem_singleton g)
    simp only [frameDerivWord_nil] at hg'
    refine hg (tendsto_nhds_unique hg' ?_)
    refine tendsto_const_nhds.congr fun n ↦ (image_eq_zero_of_notMem_tsupport
      fun hg' ↦ hgC (tsupport_inclusion_subset (u n) hg')).symm) hC.isClosed
  let a : LieTestFunction I G := ⟨h, hh, hC.of_isClosed_subset (isClosed_tsupport h) hsupp⟩
  refine ⟨mk a hsupp, ((withSeminorms_basis (C := C) b).tendsto_nhds _ _).2 fun w ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim w C hC) (ε / 2) (half_pos hε)] with n hn
  rw [seminormFamily_apply]
  refine lt_of_le_of_lt (fixedSupportSeminorm_le_of_tsupport_subset (w.map b)
    (tsupport_inclusion_subset (u n - mk a hsupp)) (half_pos hε).le fun g hg ↦ ?_)
      (half_lt_self hε)
  rw [norm_leftDerivWord_map_inclusion_sub, inclusion_mk, dist_comm]
  exact (hn g hg).le

/-- The fixed-support space of a bundled compact set is complete. -/
instance instCompleteSpace (C : Compacts G) : CompleteSpace (FixedSupport I G (C : Set G)) :=
  completeSpace C.isCompact

end FixedSupport

end LieTestFunction

end TauCeti
