/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.MultiplicativeType
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Diagonalizable subgroups meet the unipotent radical trivially

Let `G` be a finite-type affine group over an algebraically closed field `k`. The unipotent
radical `R_u(G)` is smooth with unipotent points, so every diagonalizable closed subgroup of it
is trivial (`algebraMap_bijective_of_groupLikeSetSpan_eq_top_of_surjective` in the
`TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty` namespace).
The intersection of a diagonalizable closed subgroup `D` with `R_u(G)` is a closed subgroup of
both, hence diagonalizable and contained in a reduced unipotent group, hence trivial.
That the intersection is trivial holds over any field, as do the statements below on the unipotent
radical of a closed subgroup.

In Hopf coordinates, if `D` and `R_u(G)` are cut out by the Hopf ideals `I` and `I_u`, their
intersection is cut out by `I ⊔ I_u`, and the statement is `I ⊔ I_u = augmentation`. This is the
scheme-theoretic statement: it also excludes infinitesimal intersections such as `μₚ`.

The argument uses nothing about `R_u(G)` beyond smoothness and unipotence: it is the
specialisation to `R_u(G)` of
`TauCeti.FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent`,
for any closed subgroup with smooth unipotent coordinate algebra.

A torus of `G` also meets `R_u(G)` trivially, whether or not it is split, since it is a group of
multiplicative type. When `k` is algebraically closed and `G` is reduced, the composite
`D → G → G ⧸ R_u(G)` therefore has trivial scheme-theoretic kernel. For a smooth connected solvable
group and a maximal torus `T` this is the first half of the decomposition `G = R_u(G) ⋊ T` (Milne,
Theorem 16.33(d)). The two intersection theorems need no solvability, smoothness or connectedness of
`G`; the kernel theorems assume `G` reduced (over the algebraically closed `k`, equivalently
smooth), which identifies the kernel of `G → G ⧸ R_u(G)` with `R_u(G)`.

The same holds for the unipotent radical of a closed subgroup `B` of `G`, as a closed subgroup of
`G`. If `B` is itself diagonalizable then `R_u(B)` is trivial, and the Lie algebra of `R_u(B)` meets
that of every diagonalizable closed subgroup trivially.

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_groupLikeSpanned`: a diagonalizable
  closed subgroup meets the unipotent radical trivially.
* `sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_torus`: a torus meets the unipotent
  radical trivially.
* the `_of_groupLikeSpanned` and `_of_torus` forms of
  `kernelHopfIdeal_coinvariantsι_unipotentRadical_comp_mkQuotient_eq_augmentation`: for reduced
  `G`, a diagonalizable closed subgroup, or a torus, maps to `G ⧸ R_u(G)` with trivial kernel.

In the `TauCeti.HopfIdeal` namespace:

* `unipotentRadical_eq_augmentation_of_groupLikeSpanned`: a diagonalizable closed subgroup has
  trivial unipotent radical.
* `disjoint_lieSubalgebra_unipotentRadical`: the Lie algebras of the unipotent radical of a closed
  subgroup and of a diagonalizable closed subgroup meet trivially.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.18 and Theorem 16.33.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

omit [IsAlgClosed k] in
/-- **A diagonalizable closed subgroup meets the unipotent radical trivially**, over any field and
scheme-theoretically. If the Hopf ideal `I` cuts out a closed
subgroup whose coordinate algebra is spanned by its group-like elements, then `I` and the defining
ideal of the unipotent radical together generate the augmentation ideal. -/
theorem sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_groupLikeSpanned
    {I : HopfIdeal k G}
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G I)) :
    I ⊔ unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G :=
  sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hI
    (smoothUnipotent_unipotentRadical G)

omit [IsAlgClosed k] in
/-- **A torus meets the unipotent radical trivially**, over any field and scheme-theoretically: if
the Hopf ideal `I` cuts out a torus, then `I` and the defining ideal of the unipotent radical
together generate the augmentation ideal. -/
theorem sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_torus {I : HopfIdeal k G}
    (hI : torusCommHopfAlgProperty k (quotient G I)) :
    I ⊔ unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G :=
  sup_eq_augmentation_of_multiplicativeType_of_unipotent hI.multiplicativeType
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      (smoothUnipotent_unipotentRadical G)).2

/-- **A diagonalizable closed subgroup of a reduced group maps to the quotient by the unipotent
radical with trivial kernel**, over an algebraically closed field and scheme-theoretically. If
the Hopf ideal `I` cuts out a closed subgroup `D` whose coordinate algebra is spanned by its
group-like elements, the coordinate map of the composite `D → G → G ⧸ R_u(G)` has kernel Hopf
ideal the augmentation ideal. Here `O(G ⧸ R_u(G))` is the Hopf subalgebra of right
coinvariants. -/
theorem
kernelHopfIdeal_coinvariantsι_unipotentRadical_comp_mkQuotient_eq_augmentation_of_groupLikeSpanned
    [IsReduced G] {I : HopfIdeal k G}
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G I)) :
    CommHopfAlgCat.kernelHopfIdeal
        (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
          CommHopfAlgCat.mkQuotient G.obj I) =
      HopfIdeal.augmentation k (CommHopfAlgCat.quotient G.obj I) := by
  rw [CommHopfAlgCat.kernelHopfIdeal_comp_mkQuotient_eq_augmentation_iff,
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_of_isGeometricallyReduced
      (isNormal_unipotentRadicalDefiningIdeal G)]
  exact sup_unipotentRadicalDefiningIdeal_eq_augmentation_of_groupLikeSpanned G hI

/-- **A torus of a reduced group maps to the quotient by the unipotent radical with trivial
kernel**, over an algebraically closed field and scheme-theoretically: if the Hopf ideal `I` cuts
out a torus `T`, the coordinate map of the composite `T → G → G ⧸ R_u(G)` has kernel Hopf ideal the
augmentation ideal. -/
theorem kernelHopfIdeal_coinvariantsι_unipotentRadical_comp_mkQuotient_eq_augmentation_of_torus
    [IsReduced G] {I : HopfIdeal k G} (hI : torusCommHopfAlgProperty k (quotient G I)) :
    CommHopfAlgCat.kernelHopfIdeal
        (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
          CommHopfAlgCat.mkQuotient G.obj I) =
      HopfIdeal.augmentation k (CommHopfAlgCat.quotient G.obj I) :=
  kernelHopfIdeal_coinvariantsι_unipotentRadical_comp_mkQuotient_eq_augmentation_of_groupLikeSpanned
    G ((torusCommHopfAlgProperty.split k _ hI).groupLikeSpanned k _)

end TauCeti.FiniteTypeCommHopfAlgCat

namespace TauCeti.HopfIdeal

open FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B J : HopfIdeal k G}

/-- **A diagonalizable closed subgroup has trivial unipotent radical.** -/
theorem unipotentRadical_eq_augmentation_of_groupLikeSpanned
    (hB : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G B)) :
    B.unipotentRadical = augmentation k G := by
  rw [← sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hB
    B.smoothUnipotent_unipotentRadical, sup_eq_right.mpr B.le_unipotentRadical]

/-- The Lie algebras of the unipotent radical of a closed subgroup and of a diagonalizable closed
subgroup meet trivially. -/
theorem disjoint_lieSubalgebra_unipotentRadical (B : HopfIdeal k G)
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J)) :
    Disjoint (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
      (J.lieSubalgebra (B := k)).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro d hdN hdJ
  have h := (mem_lieSubalgebra_sup_iff J B.unipotentRadical d).mpr ⟨hdJ, hdN⟩
  rwa [sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hJ
    B.smoothUnipotent_unipotentRadical, lieSubalgebra_augmentation, LieSubalgebra.mem_bot] at h

end TauCeti.HopfIdeal
