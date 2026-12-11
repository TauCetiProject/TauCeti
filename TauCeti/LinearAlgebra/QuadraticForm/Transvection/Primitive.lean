/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Elementary
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Stabilizer

/-!
# Primitivity of the elementary orthogonal group on singular points

Let `Q` be a quadratic form on a vector space `V` over a field `K`, with un-halved polar form
`B = polar Q`, and let `EO(Q)` (`QuadraticMap.elementaryOrthogonalGroup Q`) be the group generated
by the Eichler transvections. Suppose that `B` is nondegenerate and that the dimension of `V` is
greater than four. This file proves that a group `H` of isometries of `Q` that contains `EO(Q)`
and is transitive on the singular points of `Q` acts **primitively** on them
(`QuadraticMap.isPreprimitive_singularPointsSubMulAction`). Transitivity holds when `Q` vanishes
on a plane (`QuadraticMap.isPretransitive_singularPointsSubMulAction`). Primitivity is the
hypothesis on the action in Iwasawa's criterion for the simplicity of the central quotient of
`EO(Q)`.

**The orbits of a point stabilizer.** Call two singular points `[u]` and `[x]` orthogonal when
`B u x = 0`; this does not depend on the representatives
(`QuadraticMap.polar_rep_mk_eq_zero_iff`). The stabilizer in `H` of a singular point `a` joins any
two singular points other than `a` that are both orthogonal to `a`, or both not orthogonal to `a`
(`QuadraticMap.mem_orbit_stabilizer_singularPointsSubMulAction`): this is the statement
`QuadraticMap.exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul` about singular
vectors, read on points. So the action has rank at most three.

**Blocks.** By `MulAction.IsPreprimitive.of_rel_of_forall_mem_orbit_stabilizer`, it remains to
see that neither orthogonality class of a point `a = [u]`, together with `a`, can be a block:

* if `x ≠ a` is orthogonal to `a`, some singular point is orthogonal to `x` and not to `a`: there
  is a singular vector `s` with `B u s = 1` and `B x s = 0`
  (`QuadraticMap.exists_apply_eq_zero_and_polar_eq_one_and_polar_eq_zero`);
* if `x` is not orthogonal to `a` and `y = [w] ≠ a` is orthogonal to `a`, some singular point
  other than `a` is orthogonal to `a` and not to `x`: the point `y` itself if `B x w ≠ 0`, and
  `[w + u]` otherwise.

The bound on the dimension is sharp: in dimension four with Witt index two, the singular points
form a grid `ℙ¹ × ℙ¹`, and the lines of either ruling are blocks for `EO(Q)`.

The block argument is the one used for the symplectic and unitary groups in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Primitive` and
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Primitive`; here it is applied through
the general criterion.

## Main results

The declarations are in the namespace `QuadraticMap`.

* `mem_orbit_stabilizer_singularPointsSubMulAction`: the stabilizer of a singular point `a` has
  at most two orbits on the other singular points, those orthogonal to `a` and those not
  orthogonal to `a`.
* `isPreprimitive_singularPointsSubMulAction`: a group of isometries containing `EO(Q)` and
  transitive on the singular points is primitive on them.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
* L. C. Grove, *Classical Groups and Geometric Algebra* (2002), Chapters 6 and 14.
-/

public section

open TauCeti.QuadraticMap Module MulAction
open scoped LinearAlgebra.Projectivization

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  {H : Subgroup (V ≃ₗ[K] V)}

/-- **The stabilizer of a singular point has at most two orbits on the other singular points.**
Let the polar form `B` of `Q` be nondegenerate, let the dimension be greater than four, and let
`H` be a group of isometries containing the elementary orthogonal group. If `x` and `y` are
singular points other than the singular point `a`, both orthogonal to `a` or both not orthogonal
to `a`, then the stabilizer of `a` in `H` has an element sending `x` to `y`. Orthogonality is read
on the chosen representatives. -/
theorem mem_orbit_stabilizer_singularPointsSubMulAction (hQ : (polarBilin Q).Nondegenerate)
    (hV : 4 < Module.rank K V) (hEH : elementaryOrthogonalGroup Q ≤ H)
    (hH : H ≤ orthogonalGroup Q) {a x y : singularPointsSubMulAction hH} (hxa : x ≠ a)
    (hya : y ≠ a)
    (h : polar Q (a : ℙ K V).rep (x : ℙ K V).rep = 0 ↔
      polar Q (a : ℙ K V).rep (y : ℙ K V).rep = 0) :
    y ∈ orbit (stabilizer H a) x := by
  -- An element of `EO(Q)` fixes the representative of `a` and maps that of `x` into the line
  -- of that of `y`.
  obtain ⟨g, hg, c, -, hga, hgx⟩ :=
    exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul hQ hV
      (map_rep_eq_zero a) (map_rep_eq_zero x) (map_rep_eq_zero y) (a : ℙ K V).rep_ne_zero
      (rep_notMem_span_rep_of_ne hxa) (rep_notMem_span_rep_of_ne hya) h
  have hga' : (⟨g, hEH hg⟩ : H) • a = a :=
    Subtype.ext (TauCeti.Projectivization.smul_eq_of_smul_rep_eq_smul (c := 1)
      (by simpa using hga))
  exact ⟨⟨⟨g, hEH hg⟩, hga'⟩,
    Subtype.ext (TauCeti.Projectivization.smul_eq_of_smul_rep_eq_smul hgx)⟩

/-- **A group containing the elementary orthogonal group acts primitively on the singular
points.** Let the polar form of `Q` be nondegenerate, and let the dimension be greater than four.
Then every group `H` of isometries that contains the elementary orthogonal group and acts
transitively on the singular points of `Q` acts primitively on them. The action is transitive when
`Q` vanishes on a subspace of dimension at least two
(`QuadraticMap.isPretransitive_singularPointsSubMulAction`). -/
theorem isPreprimitive_singularPointsSubMulAction (hQ : (polarBilin Q).Nondegenerate)
    (hV : 4 < Module.rank K V) (hEH : elementaryOrthogonalGroup Q ≤ H)
    (hH : H ≤ orthogonalGroup Q) [IsPretransitive H (singularPointsSubMulAction hH)] :
    IsPreprimitive H (singularPointsSubMulAction hH) := by
  refine IsPreprimitive.of_rel_of_forall_mem_orbit_stabilizer
    (fun p q : singularPointsSubMulAction hH => polar Q (p : ℙ K V).rep (q : ℙ K V).rep = 0)
    (fun a x h => by rwa [polar_comm])
    (fun a x y => mem_orbit_stabilizer_singularPointsSubMulAction hQ hV hEH hH)
    (fun a x hxa hax => ?_) (fun a x y _ hax hya hay => ?_)
  · -- The point of a singular vector `s` orthogonal to `x` with `B a s = 1`.
    obtain ⟨s, hs, has, hxs⟩ := exists_apply_eq_zero_and_polar_eq_one_and_polar_eq_zero hQ
      (map_rep_eq_zero a) hax
      (Projectivization.linearIndependent_pair_iff_ne.mpr (Subtype.coe_ne_coe.mpr hxa.symm))
    have hs₀ : s ≠ 0 := by
      rintro rfl
      simp at has
    have has' : ¬polar Q (a : ℙ K V).rep (Projectivization.mk K s hs₀).rep = 0 := by
      simp [polar_rep_mk_eq_zero_iff, has]
    refine ⟨singularPointsSubMulAction.mk hH hs₀ hs, fun hsa => has' ?_, ?_, ?_⟩
    · -- A singular point is orthogonal to itself.
      rw [← singularPointsSubMulAction.coe_mk hH hs₀ hs, hsa, polar_self, map_rep_eq_zero a,
        smul_zero]
    · simpa [polar_rep_mk_eq_zero_iff] using hxs
    · simpa using has'
  · by_cases hxy : polar Q (x : ℙ K V).rep (y : ℙ K V).rep = 0
    swap
    · exact ⟨y, hya, hay, hxy⟩
    -- Both `a` and `x` are orthogonal to `y`: replace the representative `w` of `y` by `w + u`,
    -- for the representative `u` of `a`.
    have hadd : (y : ℙ K V).rep + (a : ℙ K V).rep ∉ K ∙ (a : ℙ K V).rep :=
      mt ((K ∙ (a : ℙ K V).rep).add_mem_iff_left (Submodule.mem_span_singleton_self _)).mp
        (rep_notMem_span_rep_of_ne hya)
    have hadd₀ : (y : ℙ K V).rep + (a : ℙ K V).rep ≠ 0 := fun h0 => hadd (h0 ▸ zero_mem _)
    have hQadd : Q ((y : ℙ K V).rep + (a : ℙ K V).rep) = 0 := by
      rw [QuadraticMap.map_add (⇑Q), map_rep_eq_zero y, map_rep_eq_zero a, polar_comm, hay]
      simp
    refine ⟨singularPointsSubMulAction.mk hH hadd₀ hQadd, fun hsa => hadd ?_, ?_, ?_⟩
    · exact (Projectivization.mk_eq_mk_iff_mem_span hadd₀ (a : ℙ K V).rep_ne_zero).mp
        ((singularPointsSubMulAction.coe_mk hH hadd₀ hQadd).symm.trans
          ((congrArg Subtype.val hsa).trans (a : ℙ K V).mk_rep.symm))
    · simp [polar_rep_mk_eq_zero_iff, polar_add_right, hay, polar_self, map_rep_eq_zero a]
    · simpa [polar_rep_mk_eq_zero_iff, polar_add_right, hxy, polar_comm Q (a : ℙ K V).rep]
        using hax

end QuadraticMap
