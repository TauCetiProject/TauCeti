/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Differentials
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-!
# Twisted differentials on the normalization of a nodal curve

Let `X` be a nodal curve over a field `K` and `ν : X^ν ⟶ X` the blowup of its singular
subscheme, which separates the branches at the nodes. The pullback `ν^* c` of a morphism
`c : Ω_{X/K} ⟶ L` to a finite locally free sheaf factors uniquely through the differentials of
`X^ν`. If `L` is invertible and the cokernel of `c` has zeroth Fitting ideal the ideal of the
singular subscheme, then `ν^* L ≅ Ω_{X^ν/K}(D)`, where `D` is the exceptional divisor of `ν`: the
reduced divisor of the points of `X^ν` over the nodes. No hypothesis on the field is made.

The sources give this description for the dualizing sheaf of `X`. This file does not construct that
sheaf and does not prove that it has a morphism `c` with this property.

## Main results

* `AlgebraicGeometry.Scheme.isInvertible_relativeDifferentials_blowup_singularLocus`: the sheaf
  of differentials of `X^ν` over `K` is invertible.
* `AlgebraicGeometry.Scheme.existsUnique_cotangentMap_blowupToBase_singularLocus_comp_eq`: the
  pullback `ν^* c` of a morphism `c : Ω_{X/K} ⟶ L` to a finite locally free sheaf factors through
  exactly one morphism `Ω_{X^ν/K} ⟶ ν^* L`.
* `AlgebraicGeometry.Scheme.pullback_blowupToBase_singularLocus_mk`: if `L` is invertible and the
  zeroth Fitting ideal of the cokernel of `c` is the ideal of the singular subscheme, then
  `ν^* [L] = [Ω_{X^ν/K}] · [𝒪(D)]` in the Picard group of `X^ν`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), §1 (the dualizing sheaf of a nodal curve as the sheaf of differentials
  on the normalization with at most simple poles at the points over the nodes and opposite
  residues at the two points over each node).
* E. Arbarello, M. Cornalba and P. Griffiths, *Geometry of Algebraic Curves*, Volume II,
  Chapter X, §2 (the same description).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 10.3 (the
  restriction of the dualizing sheaf of a semistable curve to a component).
* The Stacks Project, Section 53.19, Tag 0C46 (nodal curves).
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [Flat (X ↘ Spec (.of K))] [LocallyOfFinitePresentation (X ↘ Spec (.of K))]
  [PureRelativeDimension 1 (X ↘ Spec (.of K))]
  [(X.singularLocus K).blowup.Over (Spec (.of K))]
  [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))]

/-- For a nodal curve `X` over a field `K` and the blowup `X^ν` along its singular subscheme, a
scheme over `K` through the blowup morphism, the sheaf of differentials `Ω_{X^ν/K}` is
invertible. -/
theorem isInvertible_relativeDifferentials_blowup_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    SheafOfModules.isInvertible (X.singularLocus K).blowup
      ((X.singularLocus K).blowup.relativeDifferentials K) := by
  have : SmoothOfRelativeDimension 1 ((X.singularLocus K).blowup ↘ Spec (.of K)) := by
    rw [← comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]
    exact X.smoothOfRelativeDimension_blowupToBase_singularLocus_comp hnodal
  exact isInvertible_relativeDifferentials K

/-- **Morphisms from the differentials to a finite locally free sheaf extend to the
normalization.** For a nodal curve `X` over a field `K`, the blowup `ν : X^ν ⟶ X` along its
singular subscheme, a scheme over `K` through `ν`, a finite locally free sheaf `L` on `X` and a
morphism `c : Ω_{X/K} ⟶ L`, there is exactly one morphism `ρ : Ω_{X^ν/K} ⟶ ν^* L` such that the
cotangent map of `ν` followed by `ρ` is `ν^* c`. -/
theorem existsUnique_cotangentMap_blowupToBase_singularLocus_comp_eq
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (L : FiniteLocallyFreeSheaf X)
    (c : X.relativeDifferentials K ⟶ L.obj) :
    ∃! ρ : (X.singularLocus K).blowup.relativeDifferentials K ⟶
        (Scheme.Modules.pullback (X.singularLocus K).blowupToBase).obj L.obj,
      cotangentMap K (X.singularLocus K).blowupToBase ≫ ρ =
        (Scheme.Modules.pullback (X.singularLocus K).blowupToBase).map c :=
  have := X.epi_cotangentMap_blowupToBase_singularLocus hnodal
  ⟨(X.singularLocus K).blowupCotangentDesc K L c,
    (X.singularLocus K).cotangentMap_comp_blowupCotangentDesc K L c,
    fun _ h ↦ (X.singularLocus K).eq_blowupCotangentDesc K L c h⟩

/-- **Invertible sheaves that pull back to the twisted differentials.** Let `X` be a nodal curve
over a field `K` and `ν : X^ν ⟶ X` the blowup along its singular subscheme, a scheme over `K`
through `ν`. Let `L` be an invertible sheaf on `X` and `c : Ω_{X/K} ⟶ L` a morphism such that the
zeroth Fitting ideal of its cokernel is the ideal of the singular subscheme. Then
`ν^* [L] = [Ω_{X^ν/K}] · [𝒪(D)]` in `Pic(X^ν)`, where `D` is the exceptional divisor of `ν`. -/
theorem pullback_blowupToBase_singularLocus_mk
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (c : X.relativeDifferentials K ⟶ L.obj)
    (hc : (cokernel c).fittingIdeal
      (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 =
        X.singularLocus K) :
    LineBundleClass.pullback (X.singularLocus K).blowupToBase (LineBundleClass.mk L) =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus hnodal⟩ *
        (X.singularLocus K).blowupExceptionalClass :=
  have := X.epi_cotangentMap_blowupToBase_singularLocus hnodal
  have := X.isInvertible_relativeDifferentials_blowup_singularLocus hnodal
  (X.singularLocus K).pullback_mk_eq_mk_differentials_mul_exceptionalClass K L c hc

end AlgebraicGeometry.Scheme
