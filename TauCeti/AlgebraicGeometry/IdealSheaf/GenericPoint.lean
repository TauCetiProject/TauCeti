/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Generic points of closed subschemes

The image in `X` of the generic point of an irreducible closed subscheme `V(I)` is a generic point
of its support. When `V(I)` is integral, the ideal sheaf `I` is the vanishing ideal of the closure
of this point, and its stalk at the point is the maximal ideal of the local ring of `X` there:
the local ring of `V(I)` at its generic point is the function field of `V(I)`. An ideal
is contained in `I` exactly when it vanishes at this generic point. For a universally
closed morphism with irreducible source, such as a closed immersion, the range is the closure of the
image of the generic point (`AlgebraicGeometry.Scheme.Hom.closure_singleton_apply_genericPoint`).

These identify an integral closed subscheme with the point of `X` it determines, as used to
compare the class of an integral effective Cartier divisor with the class of a prime divisor.

## References

* The generic-point lemmas are adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IdealSheaf/Integral.lean`.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} (I : X.IdealSheafData)

/-- The range of a universally closed morphism with irreducible source, such as a closed immersion,
is the closure of the image of the generic point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.closure_singleton_apply_genericPoint
    {W : Scheme} [IrreducibleSpace W] (i : W ⟶ X) [UniversallyClosed i] :
    closure {i (genericPoint W)} = Set.range i := by
  rw [← Set.image_singleton, i.isClosedMap.closure_image_eq_of_continuous i.continuous,
    (genericPoint_spec W).def, Set.image_univ]

/-- An integral closed subscheme is isomorphic over the ambient scheme to the reduced
closure of the image of its generic point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_isIso_subschemeι_closure_genericPoint
    {W : Scheme} [IsIntegral W] (i : W ⟶ X) [IsClosedImmersion i] :
    ∃ e : W ⟶ (vanishingIdeal ⟨closure {i (genericPoint W)}, isClosed_closure⟩).subscheme,
      IsIso e ∧
        e ≫ (vanishingIdeal ⟨closure {i (genericPoint W)}, isClosed_closure⟩).subschemeι = i := by
  have hr : Set.range i = (⟨closure {i (genericPoint W)}, isClosed_closure⟩ : Closeds X) := by
    rw [Closeds.coe_mk, i.closure_singleton_apply_genericPoint]
  exact ⟨_, i.isIso_lift_subschemeι_vanishingIdeal hr, IsClosedImmersion.lift_fac _ _ _⟩

/-- An irreducible closed subscheme has support the closure of the image of its generic point. -/
theorem support_eq_closure_subschemeι_genericPoint [IrreducibleSpace I.subscheme] :
    (I.support : Set X) = closure {I.subschemeι (genericPoint I.subscheme)} := by
  rw [I.subschemeι.closure_singleton_apply_genericPoint, I.range_subschemeι]

/-- The vanishing ideal of the closure of the generic point of an integral closed subscheme is its
ideal sheaf. -/
theorem vanishingIdeal_closure_subschemeι_genericPoint [IsIntegral I.subscheme] :
    vanishingIdeal ⟨closure {I.subschemeι (genericPoint I.subscheme)}, isClosed_closure⟩ = I := by
  have h : (⟨closure {I.subschemeι (genericPoint I.subscheme)}, isClosed_closure⟩ :
      Closeds X) = I.support :=
    SetLike.coe_injective I.support_eq_closure_subschemeι_genericPoint.symm
  rw [h, vanishingIdeal_support]
  exact I.isReduced_subscheme_iff_radical_eq.mp inferInstance

/-- The stalk of the ideal sheaf of an integral closed subscheme at the image of its generic point
is the maximal ideal of the local ring of `X` there. -/
@[simp]
theorem stalkIdeal_subschemeι_genericPoint [IsIntegral I.subscheme] :
    I.stalkIdeal (I.subschemeι (genericPoint I.subscheme)) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι (genericPoint I.subscheme))) := by
  simpa only [I.subschemeι.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι] using
    IsLocalRing.ker_eq_maximalIdeal (K := I.subscheme.functionField) _
      (I.subschemeι.stalkMap_surjective (genericPoint I.subscheme))

/-- An ideal vanishes at the generic point of an integral closed subscheme exactly when it
is contained in the ideal of that subscheme. -/
theorem le_iff_subschemeι_genericPoint_mem_support (I J : X.IdealSheafData)
    [IsIntegral I.subscheme] :
    J ≤ I ↔ I.subschemeι (genericPoint I.subscheme) ∈ J.support := by
  conv_lhs => rw [← I.vanishingIdeal_closure_subschemeι_genericPoint]
  rw [← le_support_iff_le_vanishingIdeal]
  exact ⟨fun h ↦ h (subset_closure (Set.mem_singleton _)), fun h ↦
    closure_minimal (Set.singleton_subset_iff.mpr h) J.support.isClosed⟩

/-- A product vanishes on an integral closed subscheme precisely when one factor does. -/
theorem mul_le_iff_of_isIntegral (I J K : X.IdealSheafData) [IsIntegral I.subscheme] :
    J * K ≤ I ↔ J ≤ I ∨ K ≤ I := by
  simp only [le_iff_subschemeι_genericPoint_mem_support, support_mul, ← SetLike.mem_coe,
    TopologicalSpace.Closeds.coe_sup, Set.mem_union]

end AlgebraicGeometry.Scheme.IdealSheafData
