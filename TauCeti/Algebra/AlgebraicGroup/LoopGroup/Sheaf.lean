/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.IsSheafFor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.Pi

/-!
# The loop group and the positive loop group are fpqc sheaves

Let `H` be a Hopf algebra over a commutative ring `k`; if `H` is commutative, it is the coordinate
ring of an affine group `G`. This file shows that the loop group `LG(R) = G(R⸨t⸩)` and the positive
loop group (the group of arcs) `L⁺G(R) = G(R⟦t⟧)`, as presheaves of sets on the affine site of
commutative `k`-algebras `R`, are sheaves for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`.
Nonreduced algebras `R` are included.

There is no finiteness condition on `H`, which may also live in a different universe from `k`. The
reason is that `R ↦ R⸨t⸩` and `R ↦ R⟦t⟧` are themselves fpqc sheaves of algebras
(`TauCeti.CommAlgCat.isSheaf_laurentSeries_fpqcTopology`,
`TauCeti.CommAlgCat.isSheaf_powerSeries_fpqcTopology`), and the points of a Hopf algebra in a sheaf
of algebras always form a sheaf. If `H` is commutative and of finite type, and lies in the universe
of `k`, the loop group is moreover an increasing union of affine schemes
(`TauCeti.HopfAlgebra.poleBoundedCoconeIsColimit`).

The presheaves with values lifted to a larger universe are sheaves too, by
`CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf`. The lift of the loop group to
`Type (max (u + 1) v)` is the source of the projection
`TauCeti.HopfAlgebra.loopGrassmannianProjection` to the loop Grassmannian. The two conditions of
which the sheaf condition consists on affine schemes, descent along one faithfully flat map and
compatibility with finite products, are made explicit in
`TauCeti.Algebra.AlgebraicGroup.LoopGroup.Descent`.

## Main results

* `TauCeti.HopfAlgebra.isSheaf_loopGroup_fpqcTopology`: the loop group is an fpqc sheaf.
* `TauCeti.HopfAlgebra.isSheaf_positiveLoopGroup_fpqcTopology`: the positive loop group is an fpqc
  sheaf.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3, the
  loop group and the positive loop group.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1, the loop group as a functor of the coefficient algebra.
-/

public section

open CategoryTheory Opposite WithConv LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v w

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- **The loop group is an fpqc sheaf.** For every Hopf algebra `H` over a commutative ring `k`, the
presheaf of sets `R ↦ LG(R) = G(R⸨t⸩)` on the affine site of commutative `k`-algebras is a sheaf for
the fpqc topology. -/
theorem isSheaf_loopGroup_fpqcTopology :
    Presheaf.IsSheaf (CommAlgCat.fpqcTopology k)
      ((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mpr <|
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (CommAlgCat.isSheaf_laurentSeries_fpqcTopology k)).comp_pointsFunctor H

/-- **The positive loop group is an fpqc sheaf.** For every Hopf algebra `H` over a commutative ring
`k`, the presheaf of sets `R ↦ L⁺G(R) = G(R⟦t⟧)` on the affine site of commutative `k`-algebras is a
sheaf for the fpqc topology. -/
theorem isSheaf_positiveLoopGroup_fpqcTopology :
    Presheaf.IsSheaf (CommAlgCat.fpqcTopology k)
      ((unopUnop (CommAlgCat.{u} k) ⋙ positiveLoopGroup k H) ⋙ forget GrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mpr <|
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (CommAlgCat.isSheaf_powerSeries_fpqcTopology k)).comp_pointsFunctor H

noncomputable section

/-- The fpqc group sheaf of loops, lifted to the universe of the Grassmannian. -/
@[expose] def loopGroupSheaf : Sheaf (CommAlgCat.fpqcTopology k) GrpCat.{max (u + 1) v} where
  obj := (unopUnop _ ⋙ loopGroup k H) ⋙ GrpCat.uliftFunctor.{u + 1}
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
    (Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor (isSheaf_loopGroup_fpqcTopology k H))

/-- The fpqc group sheaf of positive loops in the same universe as the loop sheaf. -/
@[expose] def positiveLoopGroupSheaf :
    Sheaf (CommAlgCat.fpqcTopology k) GrpCat.{max (u + 1) v} where
  obj := (unopUnop _ ⋙ positiveLoopGroup k H) ⋙ GrpCat.uliftFunctor.{u + 1}
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
    (Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor
      (isSheaf_positiveLoopGroup_fpqcTopology k H))

/-- The inclusion of positive loops as a morphism of fpqc group sheaves. -/
abbrev positiveLoopToLoopSheaf : positiveLoopGroupSheaf k H ⟶ loopGroupSheaf k H :=
  ObjectProperty.homMk (Functor.whiskerRight (positiveLoopToLoopPresheaf k H)
    GrpCat.uliftFunctor)

end

section Checks

/-- The loop group with values lifted to a larger universe is an fpqc sheaf. For the lift
`uliftFunctor.{u + 1}` this is the source of the projection `loopGrassmannianProjection` to the loop
Grassmannian. -/
example :
    Presheaf.IsSheaf (CommAlgCat.fpqcTopology k)
      (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙ uliftFunctor.{w}) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor (isSheaf_loopGroup_fpqcTopology k H)

/-- Over the zero algebra there is one loop, as the empty covering of the zero algebra requires. -/
example (R : CommAlgCat.{w} k) [Subsingleton R] : Subsingleton ((loopGroup k H).obj R) :=
  ⟨fun _ _ ↦ WithConv.ofConv_injective (A := H →ₐ[k] R⸨X⸩) <|
    AlgHom.ext fun _ ↦ HahnSeries.ext <| funext fun _ ↦ Subsingleton.elim _ _⟩

/-- The loop group does not commute with infinite products. For the additive group, whose loops over
`R` are the elements of `R⸨t⸩`, and an infinite family of nontrivial commutative `k`-algebras `A i`,
a family of loops over the `A i` need not come from a loop over `∀ i, A i`: its poles may be
unbounded. This does not contradict the sheaf condition, as the projections of an infinite product
do not generate an fpqc covering sieve. -/
example {ι : Type*} [Infinite ι] (A : ι → Type*) [∀ i, CommSemiring (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)] :
    ¬ Function.Surjective
      (fun (g : WithConv (SymmetricAlgebra k k →ₐ[k] (∀ i, A i)⸨X⸩)) (i : ι) ↦
        AlgHom.mapValue (H := SymmetricAlgebra k k)
          (HahnSeries.mapAlgHom (Γ := ℤ) (Pi.evalAlgHom k A i)) g) := by
  intro h
  refine not_finite_iff_infinite.mpr ‹Infinite ι›
    ((LaurentSeries.surjective_mapRingHom_evalRingHom_iff (A := A)).mp fun y ↦ ?_)
  obtain ⟨g, hg⟩ := h fun i ↦ (AdditiveGroup.gaPointsMulEquiv (R := k)).symm
    (Multiplicative.ofAdd (y i))
  refine ⟨Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv g), funext fun i ↦ ?_⟩
  have hi := congrArg (fun f ↦ Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv f))
    (congrFun hg i)
  beta_reduce at hi
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, toAdd_ofAdd] at hi
  ext n
  simpa using congrArg (HahnSeries.coeff · n) hi

end Checks

end TauCeti.HopfAlgebra
