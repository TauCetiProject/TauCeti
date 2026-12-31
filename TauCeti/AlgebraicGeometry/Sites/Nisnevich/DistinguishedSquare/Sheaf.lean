/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Sites.Etale.DistinguishedSquare
import TauCeti.CategoryTheory.Sites.Pair
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Nisnevich sheaves on elementary distinguished squares

Every sheaf of sets `F` for the Nisnevich topology sends an elementary distinguished square
`U ×_X V → U, V → X` to a pullback square: the map `F(X) → F(U) ×_{F(U ×_X V)} F(V)` is bijective
(Morel–Voevodsky, §3.1, the only-if direction of Proposition 1.4). This is the sheaf condition for
the Nisnevich covering `{j, p}`, and needs no sheafification.

The only point beyond the definition of a sheaf is the compatibility of a section `b ∈ F(V)` with
itself on `V ×_X V`. The scheme `V ×_X V` is covered by the diagonal `V ⟶ V ×_X V`, an open
immersion because `p` is étale, and by its open part over `U`: over the reduced closed complement
`Z` of `U`, the base change of `p` is an isomorphism, so `V ×_X V` restricted to `Z` lies in the
diagonal. So two morphisms to `V` with the same composite to `X` agree locally, away from the
preimage of `U` (`AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem`), and the sheaf condition
follows from the general gluing theorem
`CategoryTheory.Presieve.IsSheaf.existsUnique_map_eq_of_ofTwoArrows_mem`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isPullback_of_isSheaf`:
  a Nisnevich sheaf of sets sends an elementary distinguished square to a pullback square.

## References

* F. Morel and V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999),
  §3.1, Proposition 1.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.IdealSheafData
  (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff)

universe v u

namespace TauCeti.AlgebraicGeometry.Scheme

namespace ElementaryDistinguishedSquare

variable {X : AlgebraicGeometry.Scheme.{u}} (Q : ElementaryDistinguishedSquare X)

variable {F : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v} (hF : Presieve.IsSheaf nisnevichTopology F)
include hF

/-- **Nisnevich sheaves on elementary distinguished squares** (Morel–Voevodsky, §3.1, the
only-if direction of Proposition 1.4): a sheaf of sets `F` for the Nisnevich topology sends an
elementary distinguished square to a pullback square, so
`F(X) → F(U) ×_{F(U ×_X V)} F(V)` is bijective. -/
theorem isPullback_of_isSheaf :
    IsPullback (F.map Q.j.op) (F.map Q.p.op) (F.map (Limits.pullback.fst Q.j Q.p).op)
      (F.map (Limits.pullback.snd Q.j Q.p).op) := by
  have hX : Sieve.ofTwoArrows Q.j Q.p ∈ nisnevichTopology X :=
    GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.2 (by
      rintro (_ | _)
      exacts [Sieve.ofArrows_mk _ _ WalkingPair.right, Sieve.ofArrows_mk _ _ WalkingPair.left]))
      Q.ofArrows_mem_nisnevichTopology
  have key (a : F.obj (op Q.U)) (b : F.obj (op Q.V))
      (hab : F.map (Limits.pullback.fst Q.j Q.p).op a =
        F.map (Limits.pullback.snd Q.j Q.p).op b) :
      ∃! t : F.obj (op X), F.map Q.j.op t = a ∧ F.map Q.p.op t = b := by
    refine hF.existsUnique_map_eq_of_ofTwoArrows_mem hX (fun Y k₁ k₂ hk ↦
      AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem zariskiTopology_le_nisnevichTopology
        Q.j Q.p _ (fun x hx ↦ (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ x).2 hx)
        k₁ k₂ hk) a b fun Y k₁ k₂ hk ↦ ?_
    rw [← Limits.pullback.lift_fst k₁ k₂ hk, op_comp, Functor.map_comp_apply, hab,
      ← Functor.map_comp_apply, ← op_comp, Limits.pullback.lift_snd]
  have w : F.map Q.j.op ≫ F.map (Limits.pullback.fst Q.j Q.p).op =
      F.map Q.p.op ≫ F.map (Limits.pullback.snd Q.j Q.p).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, Limits.pullback.condition]
  rw [Types.isPullback_iff]
  exact ⟨w, fun s t ⟨hj, hp⟩ ↦
    (key _ _ (ConcreteCategory.congr_hom w t)).unique ⟨hj, hp⟩ ⟨rfl, rfl⟩,
    fun a b hab ↦ (key a b hab).exists⟩

end ElementaryDistinguishedSquare

end TauCeti.AlgebraicGeometry.Scheme
