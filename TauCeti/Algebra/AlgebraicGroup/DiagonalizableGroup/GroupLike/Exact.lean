/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.GroupLike.Lift

/-!
# Exactness in intrinsic character coordinates

A sequence of diagonalizable affine groups is short exact precisely when its intrinsic
character sequence is short exact in the opposite direction. The characters are the
group-like elements of the coordinate Hopf algebras.

The statement requires no choice of presentations, finite generation, or smoothness.
In particular, it retains infinitesimal kernels such as `μ_p` in characteristic `p`.
The general form requires group-like elements to span all three coordinate algebras
and to be linearly independent in the middle and last ones. Over a domain, linear
independence holds for torsion-free modules and hence automatically over a field.

## Main declarations

* `TauCeti.DiagonalizableGroup.isShortExact_iff_mapGroupLike_of_linearIndependent`: the
  criterion over a commutative ring.
* `TauCeti.DiagonalizableGroup.isShortExact_iff_mapGroupLike`: the specialization to
  torsion-free middle and last coordinate algebras over a ring without zero divisors.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory

namespace TauCeti.DiagonalizableGroup

universe u v

variable {R : Type u} [CommRing R] {Q G N : CommHopfAlgCat.{v} R}

variable (hGl : LinearIndependent R (GroupLike.val (R := R) (A := G)))
variable (hNl : LinearIndependent R (GroupLike.val (R := R) (A := N)))
variable (hQ : Submodule.span R (Set.range (GroupLike.val (R := R) (A := Q))) = ⊤)
variable (hG : Submodule.span R (Set.range (GroupLike.val (R := R) (A := G))) = ⊤)
variable (hN : Submodule.span R (Set.range (GroupLike.val (R := R) (A := N))) = ⊤)
variable (p : Q ⟶ G) (i : G ⟶ N)

include hQ hG hN

include hGl hNl in
/-- Over a commutative ring, let `p : Q ⟶ G` and `i : G ⟶ N` be morphisms of commutative Hopf
algebras spanned by their group-like elements, which are linearly independent in `G` and
`N`. The sequence of affine groups is short exact if and only if the induced sequence of
group-like elements is short exact in the opposite direction. -/
theorem isShortExact_iff_mapGroupLike_of_linearIndependent :
    CommHopfAlgCat.IsShortExact p i ↔
      Function.Injective p.hom.mapGroupLike ∧
        Function.Surjective i.hom.mapGroupLike ∧
          p.hom.mapGroupLike.range = i.hom.mapGroupLike.ker := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- Over the zero ring every coordinate algebra is zero, so both sides hold trivially.
    have (H : CommHopfAlgCat.{v} R) : Subsingleton H := Module.subsingleton R H
    have (H : CommHopfAlgCat.{v} R) : Subsingleton (GroupLike R H) :=
      GroupLike.val_injective.subsingleton
    exact iff_of_true
      ⟨.of_bijective ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩,
        Function.surjective_to_subsingleton _, Subsingleton.elim _ _⟩
      ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _,
        Subsingleton.elim _ _⟩
  · by_cases hp : Function.Injective p.hom.mapGroupLike
    · -- Injectivity supplies the missing independence on Q by pulling back from G.
      have hQl := p.hom.linearIndep_groupLikeVal_of_mapGroupLike_injective hp hGl
      rw [← isShortExact_mapDomainBialgHom_iff R]
      refine (CommHopfAlgCat.isShortExact_iff_of_bialgEquiv
        (GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop R Q hQl hQ)
        (GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop R G hGl hG)
        (GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop R N hNl hN) ?_ ?_).symm
      · simpa only [BialgEquiv.toBialgHom_eq_ofClass,
          GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop_toBialgHom,
          CommHopfAlgCat.hom_ofHom] using p.hom.comp_liftGroupLikeBialgHom
      · simpa only [BialgEquiv.toBialgHom_eq_ofClass,
          GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop_toBialgHom,
          CommHopfAlgCat.hom_ofHom] using i.hom.comp_liftGroupLikeBialgHom
    · exact iff_of_false (fun h ↦ hp (BialgHom.mapGroupLike_injective h.faithfullyFlat.injective))
        (fun h ↦ hp h.1)

/-- Over a ring without zero divisors, let `p : Q ⟶ G` and `i : G ⟶ N` be morphisms of
commutative Hopf algebras spanned by their group-like elements, with `G` and `N` torsion-free.
They form a short exact sequence of affine groups exactly when the induced sequence of
group-like elements is short exact in the opposite direction. -/
theorem isShortExact_iff_mapGroupLike [NoZeroDivisors R]
    [Module.IsTorsionFree R G] [Module.IsTorsionFree R N] :
    CommHopfAlgCat.IsShortExact p i ↔
      Function.Injective p.hom.mapGroupLike ∧
        Function.Surjective i.hom.mapGroupLike ∧
          p.hom.mapGroupLike.range = i.hom.mapGroupLike.ker := by
  refine isShortExact_iff_mapGroupLike_of_linearIndependent ?_ ?_ hQ hG hN p i
  all_goals
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact linearIndependent_of_subsingleton
    · let := NoZeroDivisors.to_isDomain R
      exact linearIndep_groupLikeVal

end TauCeti.DiagonalizableGroup
