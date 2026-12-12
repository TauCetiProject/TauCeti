/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.ShortComplex.Limit
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Additivity

/-!
# Additivity of singular cochains with values in a local system

Let `L` be a local coefficient system of `R`-modules on a disjoint union `Σ i, X i`. A singular
cochain with values in `L` (`TauCeti.LocalCoefficientSystem.cochainComplex`) assigns to every
singular simplex an element of the fibre of `L` at its initial vertex, and every singular simplex
of the disjoint union lies in exactly one summand. So restricting a cochain to the summands
identifies the cochains of `Σ i, X i` with the product of the cochains of the `X i`, with values in
the restricted systems (`TauCeti.LocalCoefficientSystem.isLimitFanCochainComplex`). The
projections are the pullbacks along the inclusions of the summands, and the identification holds
as cochain complexes, so no hypothesis on the fibres of `L` is needed. Products of modules are
exact, so it passes to cohomology in every degree
(`TauCeti.LocalCoefficientSystem.isLimitFanCohomology`).

The degreewise statement only uses that every singular `n`-simplex of the target comes from
exactly one member of the family of maps
(`TauCeti.LocalCoefficientSystem.isLimitFanCochainComplexXOfBijective`), and the statement for
complexes only that this holds in every degree
(`TauCeti.LocalCoefficientSystem.isLimitFanCochainComplexOfBijective`).

Unlike `TauCeti.LocalCoefficientSystem.isLimitFanTwistedCochainComplex`, which applies
`Hom(-, M)` to twisted chains and so has coefficients in the dual of `L`, these cochains take
values in `L` itself. They compute the cohomology `H^p(B; ℋ)` of a base with values in a local
system, such as the fibre cohomology of a fibration. Additivity is one of the inputs that reduce
the cohomology of a skeletal pair of a CW complex to a product over its cells.

## Main results

* `TauCeti.LocalCoefficientSystem.isLimitFanCochainComplexXOfBijective`: in a degree in which
  every singular simplex of `Y` comes from exactly one member of a family of maps into `Y`, the
  cochains of `Y` are the product of the cochains of the members.
* `TauCeti.LocalCoefficientSystem.isLimitFanCochainComplexOfBijective`: the same for the cochain
  complexes, when this holds in every degree.
* `TauCeti.LocalCoefficientSystem.isLimitFanCochainComplex`: the cochain complex of a disjoint
  union is the product of the cochain complexes of its summands.
* `TauCeti.LocalCoefficientSystem.isLimitFanCohomology`: the cohomology of a disjoint union is the
  product of the cohomologies of its summands, in every degree.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 3.

The simplex decomposition is `TauCeti.toSSet_map_sigmaι_app_bijective`. The construction
follows the additivity of twisted chains,
`TauCeti.LocalCoefficientSystem.isColimitCofanTwistedChainComplexXOfBijective`, with Mathlib's
concrete product cone `ModuleCat.productConeIsLimit` in place of the coproduct.
-/

public section

noncomputable section

open CategoryTheory Limits TopCat
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

section Bijective

variable {R : Type u} [Ring R] {ι : Type v} {X : ι → TopCat.{v}}
  {Y : TopCat.{v}} (f : ∀ i, X i ⟶ Y)
  (L : LocalCoefficientSystem.{u, v, max v w} R Y)

/-- The restrictions of a cochain of `Y` to the members of a family of maps into `Y`, as one
linear map into the product of their cochain modules. -/
private def cochainComplexXRestrict (n : ℕ) :
    L.cochainComplex.X n →ₗ[R] ∀ i, (((pullback (f i).hom).obj L).cochainComplex).X n :=
  LinearMap.pi fun i ↦ ((cochainComplexPullback (f i) L).f n).hom

/-- The `i`-th restriction of a cochain is its pullback along `f i`. -/
private lemma cochainComplexXRestrict_apply (n : ℕ) (c : L.cochainComplex.X n) (i : ι) :
    cochainComplexXRestrict f L n c i = (cochainComplexPullback (f i) L).f n c := (rfl)

variable {f} {n : ℕ} (h : Function.Bijective
  (fun p : Σ i, (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦ (TopCat.toSSet.map (f p.1)).app _ p.2))
include h

/-- When every singular `n`-simplex of `Y` comes from exactly one member of the family, a cochain
of `Y` is determined by its restrictions to the members, and every family of cochains of the
members is the family of restrictions of a cochain of `Y`. -/
private lemma bijective_cochainComplexXRestrict :
    Function.Bijective (cochainComplexXRestrict f L n) := by
  let e := Equiv.ofBijective _ h
  refine ⟨fun c d hcd ↦ cochainComplex_ext _ fun σ ↦ ?_, fun d ↦ ?_⟩
  · -- Every simplex of `Y` is the image of a simplex of some member.
    obtain ⟨p, rfl⟩ := h.2 σ
    have hp := congrArg (cochainComplexEval _ n p.2) (congrFun hcd p.1)
    rwa [cochainComplexXRestrict_apply, cochainComplexXRestrict_apply,
      cochainComplexPullback_eval, cochainComplexPullback_eval] at hp
  · -- Reindexing the family of values of `d` along `e` gives a cochain of `Y`.
    refine ⟨(cochainComplexXIso L n).inv (Equiv.piCongrLeft (fun σ ↦ L.obj (initialVertex σ)) e
      fun p ↦ (cochainComplexXIso _ n).hom (d p.1) p.2), funext fun i ↦ ?_⟩
    refine cochainComplex_ext _ fun σ ↦ ?_
    rw [cochainComplexXRestrict_apply, cochainComplexPullback_eval, cochainComplexXIso_inv_eval,
      ← cochainComplexXIso_hom_apply]
    exact Equiv.piCongrLeft_apply_apply (fun σ ↦ L.obj (initialVertex σ)) e
      (fun p ↦ (cochainComplexXIso _ n).hom (d p.1) p.2) ⟨i, σ⟩

/-- **Degreewise additivity of cochains with values in a local system.** If every singular
`n`-simplex of `Y` comes from exactly one member of a family of maps `f i : X i ⟶ Y`, then the
cochains of `Y` of degree `n` with values in `L` are the product of the cochains of the `X i` with
values in the pulled-back systems, with the pullbacks along the `f i` as projections. -/
def isLimitFanCochainComplexXOfBijective :
    IsLimit (Fan.mk (L.cochainComplex.X n) (fun i ↦ (cochainComplexPullback (f i) L).f n) :
      Fan fun i ↦ (((pullback (f i).hom).obj L).cochainComplex).X n) :=
  IsLimit.ofIsoLimit (ModuleCat.productConeIsLimit _)
    (Fan.ext (LinearEquiv.ofBijective _ (bijective_cochainComplexXRestrict L h)).toModuleIso.symm
      fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
        -- The `i`-th leg of `ModuleCat.productCone` is `LinearMap.proj i`, and the inverse of
        -- `LinearEquiv.toModuleIso` is the inverse linear equivalence.
        change z i = (cochainComplexPullback (f i) L).f n
          ((LinearEquiv.ofBijective _ (bijective_cochainComplexXRestrict L h)).symm z)
        -- The restriction to `X i` of the preimage of `z` is the `i`-th member of `z`.
        have hz := congrFun ((LinearEquiv.ofBijective _
          (bijective_cochainComplexXRestrict L h)).apply_symm_apply z) i
        rw [LinearEquiv.ofBijective_apply, cochainComplexXRestrict_apply] at hz
        exact hz.symm)

end Bijective

section Complex

variable {R : Type u} [Ring R] {ι : Type v} {X : ι → TopCat.{v}}
  {Y : TopCat.{v}} (f : ∀ i, X i ⟶ Y)
  (L : LocalCoefficientSystem.{u, v, max v w} R Y)

/-- **Additivity of cochain complexes with values in a local system.** If in every degree every
singular simplex of `Y` comes from exactly one member of a family of maps `f i : X i ⟶ Y`, then
the cochain complex of `Y` with values in `L` is the product of the cochain complexes of the `X i`
with values in the pulled-back systems, with the pullbacks along the `f i` as projections. -/
def isLimitFanCochainComplexOfBijective (h : ∀ n : ℕ, Function.Bijective
    (fun p : Σ i, (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦ (TopCat.toSSet.map (f p.1)).app _ p.2)) :
    IsLimit (Fan.mk L.cochainComplex (fun i ↦ cochainComplexPullback (f i) L) :
      Fan fun i ↦ ((pullback (f i).hom).obj L).cochainComplex) :=
  HomologicalComplex.isLimitOfEval _ _ fun n ↦
    (isLimitMapConeFanMkEquiv
      (HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.up ℕ) n) _ _).symm
        (isLimitFanCochainComplexXOfBijective L (h n))

end Complex

variable {R : Type u} [Ring R] {ι : Type v} (X : ι → TopCat.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of (Σ i, X i)))

/-- **Additivity of cochains with values in a local system.** The cochain complex of a disjoint
union with values in `L` is the product of the cochain complexes of its summands with values in
the restricted systems. The projections are the pullbacks along the inclusions of the summands. -/
def isLimitFanCochainComplex :
    IsLimit (Fan.mk L.cochainComplex (fun i ↦ cochainComplexPullback (sigmaι X i) L) :
      Fan fun i ↦ ((pullback (sigmaι X i).hom).obj L).cochainComplex) :=
  isLimitFanCochainComplexOfBijective (sigmaι X) L fun n ↦
    toSSet_map_sigmaι_app_bijective X (Opposite.op ⦋n⦌)

/-- **Additivity of cohomology with values in a local system.** In every degree, the cohomology of
a disjoint union with values in `L` is the product of the cohomologies of its summands with values
in the restricted systems. The projections are the pullbacks along the inclusions of the
summands. -/
def isLimitFanCohomology (n : ℕ) :
    IsLimit (Fan.mk (L.cohomology n) (fun i ↦ cohomologyPullback (sigmaι X i) L n) :
      Fan fun i ↦ ((pullback (sigmaι X i).hom).obj L).cohomology n) := by
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{max v w} R) := ModuleCat.hasLimitsOfShape
  -- The pullback on cohomology is the map induced on homology by the pullback of cochains.
  simp only [cohomologyPullback_eq]
  exact isLimitFanMkObjOfIsLimit (HomologicalComplex.homologyFunctor
    (ModuleCat.{max v w} R) (ComplexShape.up ℕ) n) _ _ (isLimitFanCochainComplex X L)

end TauCeti.LocalCoefficientSystem
