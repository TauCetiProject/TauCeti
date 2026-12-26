/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Stalk order of the ideal sheaf of a regular closed subscheme

Let `f : Z ⟶ X` be a closed immersion and `z` a point of `Z` at which `Z` has a regular local
ring. If the stalk of the ideal sheaf of `f` at `f z` is finitely generated, as it is when
`𝒪_{X,f z}` is Noetherian, and nonzero, then the ideal sheaf has order one there
(`AlgebraicGeometry.Scheme.Hom.stalkOrder_ker_apply_eq_one_of_isRegularLocalRing`): the quotient of
`𝒪_{X,f z}` by its stalk is the regular local ring `𝒪_{Z,z}`, so the stalk contains an element of
the maximal ideal of `𝒪_{X,f z}` outside its square.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}}

/-- **A closed subscheme has order one at its regular points.** Let `f : Z ⟶ X` be a closed
immersion and `z` a point of `Z` at which `Z` has a regular local ring. If the stalk of the ideal
sheaf of `f` at `f z` is finitely generated, as it is when `𝒪_{X,f z}` is Noetherian, and nonzero,
then the ideal sheaf has order one there: the stalk lies in the maximal ideal of `𝒪_{X,f z}` but not
in its square. Neither regularity of `X` nor an effective
Cartier hypothesis is needed. -/
theorem stalkOrder_ker_apply_eq_one_of_isRegularLocalRing (f : Z ⟶ X) [IsClosedImmersion f]
    (z : Z) [IsRegularLocalRing (Z.presheaf.stalk z)] (hfg : (f.ker.stalkIdeal (f z)).FG)
    (hne : f.ker.stalkIdeal (f z) ≠ ⊥) :
    f.ker.stalkOrder (f z) = 1 := by
  -- The quotient of `𝒪_{X,f z}` by the stalk of the ideal sheaf is the local ring `𝒪_{Z,z}`.
  have : IsRegularLocalRing (X.presheaf.stalk (f z) ⧸ f.ker.stalkIdeal (f z)) :=
    .of_ringEquiv ((Ideal.quotEquivOfEq (f.ker_stalkMap_of_isClosedImmersion z).symm).trans
      (RingHom.quotientKerEquivOfSurjective (f.stalkMap_surjective z))).symm
  obtain ⟨b, hb, hb₂⟩ :=
    (f.ker.stalkIdeal (f z)).exists_mem_notMem_maximalIdeal_sq_of_quotient hfg hne
  have hlt : f.ker.stalkOrder (f z) < 2 :=
    lt_of_not_ge fun h ↦ hb₂ (((f.ker.natCast_le_stalkOrder_iff _ 2).mp h) hb)
  have hle : 1 ≤ f.ker.stalkOrder (f z) := by
    rw [IdealSheafData.one_le_stalkOrder_iff, ← SetLike.mem_coe, support_ker]
    exact subset_closure (Set.mem_range_self z)
  exact le_antisymm (Order.le_of_lt_add_one hlt) hle

end AlgebraicGeometry.Scheme.Hom
