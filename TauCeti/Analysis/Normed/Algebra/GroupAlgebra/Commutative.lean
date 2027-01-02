/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Commutative

/-!
# The commutative L¹ group algebra

The commutativity of `MeasureTheory.Lp.convolutionL` on an abelian group makes its L¹
group algebra a nonunital normed commutative ring. In particular, the regular representation
of each element is a normal operator.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.L1GroupAlgebra

variable {G 𝕜 : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [RCLike 𝕜]

/-- The L¹ group algebra of an abelian group is commutative. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1GroupAlgebra 𝕜 μ) where
  mul_comm f g := by
    apply ofConv_injective
    rw [ofConv_mul, ofConv_mul, Lp.convolutionL_comm]

end TauCeti.L1GroupAlgebra
