/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Minimal.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.SpecialFiber

/-!
# Regular models with irreducible special fibre are relatively minimal

A regular proper model `X` over a discrete valuation ring whose special fibre is irreducible has a
single component `C`, of self-intersection `(C · C) = 0`. An exceptional curve of the first kind
has negative self-intersection, so `C` is not one, and `X` is relatively minimal
(`TauCeti.Model.isRelativelyMinimal_of_irreducibleSpace`).

In particular the projective line `ℙ¹_R`, whose special fibre is `ℙ¹_k`, is a relatively minimal
regular proper model of `ℙ¹_K` (`TauCeti.Model.isRelativelyMinimal_projectiveLine`). Minimal
models of curves of genus zero are not unique, so this does not single out `ℙ¹_R` among the
models of `ℙ¹_K`.

## References

* [The Stacks Project, Definition 55.8.4 (Tag 0C2V)](https://stacks.math.columbia.edu/tag/0C2V),
  minimal models.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 9.3,
  on exceptional curves and minimal regular models.
-/

public section

open AlgebraicGeometry IsLocalRing Order
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

attribute [local instance] Model.isNoetherian_total

/-- **A regular proper model with irreducible special fibre is relatively minimal.** Its special
fibre has a single component, of self-intersection zero, which therefore is not an exceptional
curve of the first kind. -/
theorem isRelativelyMinimal_of_irreducibleSpace {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (M : Model R K C toK) [M.IsProper] [IsIntegral M.total] [IsRegular M.total]
    [IrreducibleSpace (specialFiber R M.toBase).left] (hX : ∀ x : M.total, coheight x ≤ 2) :
    M.IsRelativelyMinimal := by
  have hη := M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)
  have := M.toBase.subsingleton_toFinset_finite_setOf_base_eq_closedPoint hη
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [M.isRelativelyMinimal_iff]
  intro x hx
  exact M.toBase.not_isExceptionalCurveOfFirstKind_of_subsingleton hX hη
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)
    ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩

variable (R K)

/-- **`ℙ¹_R` is a relatively minimal model of `ℙ¹_K`.** The projective line over a discrete
valuation ring is a regular proper model of the projective line over its fraction field whose
special fibre `ℙ¹_k` is irreducible, hence relatively minimal. -/
theorem isRelativelyMinimal_projectiveLine : (projectiveLine R K).IsRelativelyMinimal :=
  have := isProper_projectiveLine R K
  (projectiveLine R K).isRelativelyMinimal_of_irreducibleSpace (coheight_le_two_projectiveLine R K)

end TauCeti.Model
