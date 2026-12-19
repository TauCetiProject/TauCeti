/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Vertex.WeightOne
public import TauCeti.Algebra.Vertex.Borcherds.Basic

/-!
Ad-invariance of the vacuum-valued first product on the existing weight-one space.
Prepared by jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.GradedFormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [HasUniqueDiv V]
variable (A : GradedFormalVertexAxioms R V)

/-- The first product of weight-one states is invariant under every zero-mode action. -/
theorem firstProduct_ad_invariant (a : V) {b c : V}
    (hb : b ∈ A.grading 1) (hc : c ∈ A.grading 1) :
    ((A.field (((A.field a)[[0]]) b))[[1]]) c +
      ((A.field b)[[1]]) (((A.field a)[[0]]) c) = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (A.ncoeff_one_field_apply_mem_span_vacuum hb hc)
  have hz : ((A.field a)[[0]]) (((A.field b)[[1]]) c) = 0 := by
    rw [← hr, map_smul,
      A.ncoeff_field_apply_vacuum_of_nonneg a 0 (by norm_num), smul_zero]
  exact (A.ncoeff_zero_field_ncoeff_apply a b c 1).symm.trans hz

/-- The vacuum-valued first product is ad-invariant for the canonical weight-one Lie bracket. -/
theorem firstProduct_lie_invariant (x y z : A.grading 1) :
    ((A.field (⁅x, y⁆ : A.grading 1))[[1]]) z +
      ((A.field y)[[1]]) (⁅x, z⁆ : A.grading 1) = 0 := by
  simpa only [A.coe_lie] using firstProduct_ad_invariant A x y.property z.property

end TauCeti.GradedFormalVertexAxioms
