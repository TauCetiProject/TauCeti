/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ResidualGerbe.Basic

/-!
# Residual gerbes of schemes

The residual gerbe of a scheme `S` at a point `s` exists and is `Spec κ(s)`, embedded by the
canonical monomorphism `Spec κ(s) ⟶ S` (Stacks, Example 100.11.9).

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.residualGerbeExists_schemeEquivPointSet`: residual
  gerbes of schemes exist.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.residualGerbe_schemeEquivPointSet`: the residual gerbe
  of `S` at `s` is `Spec κ(s)`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.residualGerbe_eq_ofMono`: it is also given by any
  other monomorphism from the spectrum of a field with image `s`.

## References

* [Stacks Project, Section 100.11](https://stacks.math.columbia.edu/tag/06ML)
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

/-- A monomorphism of schemes `j : Spec K ⟶ S`, with `K` a field, induces a residual gerbe of `S` at
the image of `j`. -/
theorem isResidualGerbe_ofSheafMap_yoneda_map {S : Scheme.{u}} {K : Type u} [Field K]
    (j : Spec (.of K) ⟶ S) [Mono j] (t : Spec (.of K)) :
    Hom.IsResidualGerbe (X := ofScheme S) (Y := ofScheme (Spec (.of K)))
      (ofSheafMap (Scheme.fppfTopology.yoneda.map j)) (schemeEquivPointSet S (j t)) where
  isAlgebraicStack := .ofScheme _
  isMonomorphism := (isMonomorphism_ofSheafMap_yoneda_map_iff j).2 inferInstance
  isFppfCoveredBySpecField := isFppfCoveredBySpecField_ofScheme_Spec K
  mem_range :=
    -- `ofScheme` is by definition the stack of the represented sheaf.
    let f : (ofScheme (Spec (.of K))).Hom (ofScheme S) :=
      ofSheafMap (Scheme.fppfTopology.yoneda.map j)
    ⟨schemeEquivPointSet _ t,
      (pointSetMap_schemeEquivPointSet f t).trans (pointSetOfHom_ofSheafMap_yoneda_map j t)⟩

/-- For a monomorphism of schemes `j : Spec K ⟶ S`, with `K` a field, the residual gerbe of `S` at
the image `s` of `j` is the substack given by `j`. -/
theorem residualGerbe_eq_ofMono {S : Scheme.{u}} {K : Type u} [Field K] (j : Spec (.of K) ⟶ S)
    [Mono j] {t : Spec (.of K)} {s : S} (hs : j t = s)
    (h : ResidualGerbeExists (X := ofScheme S) (schemeEquivPointSet S s)) :
    residualGerbe h = Substack.ofMono j := by
  subst hs
  rw [Substack.ofMono_eq_range]
  exact ((isResidualGerbe_ofSheafMap_yoneda_map j t).range_eq_residualGerbe h).symm

variable (S : Scheme.{u}) (s : S)

/-- Residual gerbes of schemes exist. -/
theorem residualGerbeExists_schemeEquivPointSet :
    ResidualGerbeExists (X := ofScheme S) (schemeEquivPointSet S s) := by
  let j : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  have : Mono j := inferInstanceAs (Mono (S.fromSpecResidueField s))
  have hs : j default = s := S.fromSpecResidueField_apply s default
  exact hs ▸ (isResidualGerbe_ofSheafMap_yoneda_map j default).residualGerbeExists

/-- **Residual gerbes of schemes** (Stacks, Example 100.11.9). The residual gerbe of a scheme `S` at
`s` is `Spec κ(s)`: its objects are the morphisms to `S` which factor through `Spec κ(s) ⟶ S`. -/
theorem residualGerbe_schemeEquivPointSet
    (h : ResidualGerbeExists (X := ofScheme S) (schemeEquivPointSet S s)) :
    residualGerbe h = Substack.ofMono (S.fromSpecResidueField s) := by
  let j : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  have : Mono j := inferInstanceAs (Mono (S.fromSpecResidueField s))
  exact residualGerbe_eq_ofMono j (S.fromSpecResidueField_apply s default) h

end TauCeti.AlgebraicGeometry.StackInGroupoids
