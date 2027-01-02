/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.Geometry.Manifold.Morse.Triad.Boundary.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Presentation marking on a four-dimensional boundary

A based map of a presentation complex into a five-dimensional absolute Morse triad induces a
marking of the boundary whenever the based map induces an isomorphism on fundamental groups.
The marking sends each presented generator to the unique boundary class whose image in the
ambient manifold is the image of the corresponding wedge-circle loop.

This is the fundamental-group comparison used in Tancer, arXiv:2310.07421v2, Proposition 5
and the nontrivial-group branch of Theorem 1.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.IsTriadFunction

variable {S E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {R : Set (FreeGroup S)}

variable (hf : IsTriadFunction I ∅ (I.boundary M) f)
  (hm : IsMorseOn I f (I.interior M)) (hdim : Module.finrank ℝ E = 5)
  (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2)
  (hcollar : IsCollared (Subtype.val : I.boundary M → M)) (b : I.boundary M)
  (g : C(PresentationComplex R, M)) (hg : g (PresentationComplex.basepoint R) = (b : M))
  (hπ : Bijective (FundamentalGroup.mapOfEq g hg))

/-- The marking of the boundary by the presented group, transported along the supplied based
comparison and the inverse boundary inclusion. -/
noncomputable def boundaryPresentationMarking :
    PresentedGroup R ≃* FundamentalGroup (I.boundary M) b :=
  ((PresentationComplex.fundamentalGroupMulEquiv R).symm.trans
    (MulEquiv.ofBijective (FundamentalGroup.mapOfEq g hg) hπ)).trans
      (hf.boundaryFundamentalGroupMulEquiv hm hdim.ge hindex hcollar b).symm

/-- Applying the boundary inclusion to the marked class recovers the image under the supplied
based comparison of the presentation-complex class. -/
theorem map_boundaryPresentationMarking (w : PresentedGroup R) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (I.boundary M)) b
        (hf.boundaryPresentationMarking hm hdim hindex hcollar b g hg hπ w) =
      FundamentalGroup.mapOfEq g hg (PresentationComplex.fundamentalGroupHom R w) := by
  rw [← hf.boundaryFundamentalGroupMulEquiv_apply hm hdim.ge hindex hcollar]
  simp only [boundaryPresentationMarking, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.ofBijective_apply, PresentationComplex.fundamentalGroupMulEquiv_symm_apply]
  rfl

/-- The image of the marked generator is the actual image of its oriented wedge-circle loop,
at the same ambient basepoint. -/
theorem map_boundaryPresentationMarking_of (s : S) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (I.boundary M)) b
        (hf.boundaryPresentationMarking hm hdim hindex hcollar b g hg hπ (PresentedGroup.of s)) =
      FundamentalGroup.mapOfEq
        (g.comp ((PresentationComplex.incl R).comp (WedgeSum.incl _ s)))
        ((congrArg g (congrArg (PresentationComplex.incl R) (WedgeSum.incl_apply_self s))).trans hg)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) := by
  rw [hf.map_boundaryPresentationMarking, PresentationComplex.fundamentalGroupHom_of]
  rw [FundamentalGroup.mapOfEq_comp]

end TauCeti.IsTriadFunction
