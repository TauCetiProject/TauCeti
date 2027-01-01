/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
import TauCeti.Algebra.AlgebraicGroup.Parabolic.AdjointDeterminant
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent

/-!
# The modular character of a parabolic subgroup over a local field

Let `E` be a nonarchimedean local field of any characteristic, let `k` be a field with a
homomorphism to `E`, for instance `k = E` or a number field with a completion `E`, and let `P` be a
parabolic subgroup of a connected affine group `G` of finite type over `k`, for instance of a
reductive group. Let `N` be a normal closed subgroup of `P` over `k` whose base change to an
algebraic closure of `k` is the unipotent radical of `P` there. This file proves that the modular
character of the locally compact group `P(E)` is

`δ_P(p) = |det (Ad p | Lie N)|_E`,

the normalized absolute value of the determinant of the adjoint action on the Lie algebra of `N`.

The modular character of `P(E)` is `|det (Ad p | Lie P)|_E` by
`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`, and the determinants on `Lie P` and
`Lie N` agree because `P ⧸ N` is a connected reductive group. With this convention the modular
character of the upper triangular Borel subgroup of `GL₂(E)` is `|a / d|_E` at `diag(a, d)`.

When `k` is perfect, for instance of characteristic zero, the unipotent radical of `P` over `k` is
such a subgroup `N`. When `k` is imperfect, the existence of `N` is a hypothesis: it is not proved
here, and it can fail when `G` is not reductive, already for `P = G`.

## Main declarations

* `TauCeti.LocalIntegration.
    modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_of_baseChangeHopfIdeal_eq`:
  the modular character of `P(E)`, for a given `N`.
* `TauCeti.LocalIntegration.
    modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_unipotentRadical`:
  the case of a perfect field `k`, with `N` the unipotent radical over `k`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5, p. 16.
-/

public section

open CategoryTheory MeasureTheory
open scoped NNReal TauCeti.PointTopology TensorProduct

universe u

namespace TauCeti.LocalIntegration

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {P : HopfIdeal k G}

/-- **The modular character of a parabolic subgroup** over a nonarchimedean local field `E` of any
characteristic is `|det (Ad p | Lie N)|_E`. Here `P` is a parabolic subgroup of a connected affine
group of finite type over a field `k` with a homomorphism to `E`, and `N` is a normal closed
subgroup of `P` whose base change to an algebraic closure of `k` is the unipotent radical of `P`
there. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_of_baseChangeHopfIdeal_eq
    (hP : HopfIdeal.IsParabolic k G.obj P)
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    {N : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient G P)} (hN : N.IsNormal)
    (hrad : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) N =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.quotient G P)))
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[k] E)) :
    Measure.modularCharacter p =
      (normalizedAbsoluteValue E (LinearMap.det (hN.adjointRepresentation E p)) : ℝ≥0) := by
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G P) :=
    (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  have : Algebra.Smooth E (E ⊗[k] FiniteTypeCommHopfAlgCat.quotient G P) := .baseChange k _ E
  rw [modularCharacter_eq_adjointModulus, adjointModulus_apply,
    hP.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq hG hN hrad]

/-- **The modular character of a parabolic subgroup** over a nonarchimedean local field `E` is
`|det (Ad p | Lie R_u(P))|_E`, for a parabolic subgroup `P` of a connected affine group of finite
type over a perfect field `k` with a homomorphism to `E`, for instance `k = E` of characteristic
zero. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_unipotentRadical
    [PerfectField k] (hP : HopfIdeal.IsParabolic k G.obj P)
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[k] E)) :
    Measure.modularCharacter p =
      (normalizedAbsoluteValue E (LinearMap.det
        ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient G P)).adjointRepresentation E p)) : ℝ≥0) :=
  modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_of_baseChangeHopfIdeal_eq hP hG _
    (FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_perfectField _) p

end TauCeti.LocalIntegration
