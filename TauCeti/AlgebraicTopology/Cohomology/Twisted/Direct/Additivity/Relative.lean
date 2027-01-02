/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Additivity
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.CategoryTheory.Limits.Shapes.Products.Kernels

/-!
# Additivity of relative cohomology with values in a local system

Let `(Xᵢ, Aᵢ)` be a family of topological pairs, with disjoint union
`∐ᵢ (Xᵢ, Aᵢ) = (Σ i, Xᵢ, Σ i, Aᵢ)` (`TopPair.sigma`), and let `L` be a local coefficient system
on `Σ i, Xᵢ`. The relative cochains of the disjoint union with values in `L` are the product of the
relative cochains of the summands with values in the restricted systems
(`TopPair.isLimitFanDirectCochainComplex`), the projections being the pullbacks along the summand
inclusions of pairs (`TopPair.directCochainComplexMap`). Since products of modules are exact, the
same holds for relative cohomology in every degree (`TopPair.isLimitFanDirectCohomology`):

`Hⁿ(Σ i, Xᵢ, Σ i, Aᵢ; L) ≅ ∏ᵢ Hⁿ(Xᵢ, Aᵢ; L|Xᵢ)`.

No hypothesis is placed on the fibres of `L`. These are the cochains with values in `L` itself
(`TopPair.directCochainComplex`), not in its dual. The relative cochains of a pair are the kernel
of the restriction from the cochains of the ambient space to those of the subspace, and kernels
commute with products (`TauCeti.isLimitFanMkKernelFork`); so additivity passes from the absolute
cochains of the ambient spaces and of the subspaces
(`TauCeti.LocalCoefficientSystem.isLimitFanCochainComplex`) to relative cochains. On the
subspaces, the restriction of `L` to `Aᵢ` agrees with the pullback of `L|Σ i, Aᵢ` only up to the
canonical comparison `TopPair.subspaceSystemPullbackIso`, which the projections
`TopPair.directSubspaceCochainComplexMap` retain.

The characteristic maps of the `n`-cells of a CW complex form a map of pairs from a disjoint union
of disc pairs `(Dⁿ, Sⁿ⁻¹)` to the skeletal pair `(Xⁿ, Xⁿ⁻¹)`. Additivity splits the relative
cohomology of that disjoint union into one factor per cell, which is one of the inputs for reading
the cellular cochains with values in a local system (`TauCeti.directCellularCochainComplex`) as a
product over the cells. This is the cohomological counterpart of
`TopPair.isColimitCofanTwistedHomology`.

## Main declarations

* `TopPair.isLimitFanDirectSubspaceCochainComplex`: the cochains of the subspace of a disjoint
  union of pairs are the product of the cochains of the subspaces of the summands.
* `TopPair.isLimitFanDirectCochainComplex`: relative cochains of a disjoint union of pairs are the
  product of the relative cochains of the summands.
* `TopPair.isLimitFanDirectCohomology`: relative cohomology of a disjoint union of pairs is the
  product of the relative cohomologies of the summands.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 3.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] {ι : Type v} (P : ι → TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R (sigma P).fst)

/-- The cochains of the subspace `Σ i, Aᵢ` of a disjoint union of pairs, with values in the
restriction of `L`, are the product of the cochains of the subspaces `Aᵢ` with values in the
restrictions of `L|Xᵢ`. The projections are the pullbacks of cochains of the subspaces along the
summand inclusions, which include the canonical comparison of restricted systems. -/
def isLimitFanDirectSubspaceCochainComplex :
    IsLimit (Fan.mk ((sigma P).subspaceSystem L).cochainComplex
      (fun i ↦ directSubspaceCochainComplexMap (sigmaι P i) L)) := by
  let e :
      Discrete.functor (fun i ↦ ((LocalCoefficientSystem.pullback
        (TopCat.sigmaι (fun i ↦ (P i).snd) i).hom).obj
          ((sigma P).subspaceSystem L)).cochainComplex) ≅
      Discrete.functor (fun i ↦ ((P i).subspaceSystem
        ((LocalCoefficientSystem.pullback (Hom.fst (sigmaι P i)).hom).obj L)).cochainComplex) :=
    Discrete.natIso fun i ↦
      (cochainComplexFunctor R (P i.as).snd).mapIso
        (subspaceSystemPullbackIso (sigmaι P i.as) L).symm
  refine ((IsLimit.postcomposeHomEquiv e _).symm
    (isLimitFanCochainComplex (fun i ↦ (P i).snd)
      ((sigma P).subspaceSystem L))).ofIsoLimit (Cone.ext (Iso.refl _) fun i ↦ ?_)
  -- The subspace component of `sigmaι P i` is the summand inclusion of the subspaces, so the leg
  -- is the pullback along it followed by the coefficient comparison.
  simp only [Cone.postcompose_obj_π, NatTrans.comp_app, Fan.mk_π_app, e, Discrete.natIso_hom_app,
    Iso.refl_hom, Category.id_comp]
  rw [directSubspaceCochainComplexMap_def]
  -- The leg of the mapped symmetric isomorphism is the coefficient map of the inverse.
  exact (cochainComplexPullbackMap_def (Hom.snd (sigmaι P i.as))
    (subspaceSystemPullbackIso (sigmaι P i.as) L).inv).symm

/-- **Additivity of relative cochains with values in a local system.** The relative cochains of a
disjoint union of pairs with values in `L` are the product of the relative cochains of the
summands with values in the restricted systems. The projections are the pullbacks along the
summand inclusions of pairs. -/
def isLimitFanDirectCochainComplex :
    IsLimit (Fan.mk ((sigma P).directCochainComplex L)
      (fun i ↦ directCochainComplexMap (sigmaι P i) L)) :=
  isLimitFanMkKernelFork
    (fun i ↦ (P i).isLimitKernelForkDirectCochainComplexι
      ((LocalCoefficientSystem.pullback (Hom.fst (sigmaι P i)).hom).obj L))
    (isLimitFanCochainComplex (fun i ↦ (P i).fst) L)
    (isLimitFanDirectSubspaceCochainComplex P L)
    (fun i ↦ cochainComplexPullback_comp_directSubspaceCochainComplexMap (sigmaι P i) L)
    ((sigma P).isLimitKernelForkDirectCochainComplexι L) _
    (fun i ↦ directCochainComplexMap_comp_directCochainComplexι (sigmaι P i) L)

/-- **Additivity of relative cohomology with values in a local system.** In every degree, the
relative cohomology of a disjoint union of pairs with values in `L` is the product of the relative
cohomologies of the summands with values in the restricted systems. The projections are the maps
induced by the summand inclusions of pairs. -/
def isLimitFanDirectCohomology (n : ℕ) :
    IsLimit (Fan.mk ((sigma P).directCohomology L n)
      (fun i ↦ directCohomologyMap (sigmaι P i) L n)) := by
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{max v w} R) := ModuleCat.hasLimitsOfShape
  exact isLimitFanMkObjOfIsLimit (HomologicalComplex.homologyFunctor
    (ModuleCat.{max v w} R) (ComplexShape.up ℕ) n) _ _ (isLimitFanDirectCochainComplex P L)

end TopPair
