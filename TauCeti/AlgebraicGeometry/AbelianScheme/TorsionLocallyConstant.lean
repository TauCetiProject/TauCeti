/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.GaloisAction
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.LocallyConstant

/-!
# Torsion of abelian schemes is locally constant in the analytic topology

Let `L` be a complete normed field, for instance a finite extension of `ℚ_[r]`, which is an algebra
over a ring `k`, let `X` be a scheme over `k`, and let `A` be a commutative abelian scheme over `X`
(commutativity is automatic when `X` is locally Noetherian). For an integer `n` which is nonzero in
`L`, the `n`-torsion of the fibre `A_x` at an `L`-point `x` is locally constant in `x` for the
analytic topology on `X(L)`: every point `x₀` has a neighbourhood `Ω` such that `A_x[n] ≅ A_x₀[n]`
as group schemes over `L`, for all `x ∈ Ω`. This is the case of abelian schemes of
`TauCeti.GroupScheme.eventually_nonempty_torsion_iso`.

An isomorphism of torsion group schemes over `L` identifies their points over every `L`-algebra `B`
as groups with an action of the `L`-automorphisms of `B`. For `B` an algebraic closure of `L` this
is an isomorphism of Galois representations.

No trivialization of `A[n]` over `X`, nor over a neighbourhood, is asserted: the isomorphisms are
chosen for each `x` separately.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.finite_torsion_locally_constant`: the torsion of the
  fibres of a commutative abelian scheme is locally constant, equivariantly on points.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic
  fields*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 7.1.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Over TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open GroupScheme SchemePointTopology

variable {L : Type u} [NormedField L] [CompleteSpace L] {k : Type u} [CommRing k]
  [Algebra k L] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **The torsion of an abelian scheme is locally constant in the analytic topology.** Let `X` be a
scheme over a ring `k`, for instance over `k = L`, let `L` be a complete normed field which is a
`k`-algebra, let `A` be a commutative abelian scheme over `X`, and let `n` be an integer which is
nonzero in `L`. Every `x₀ ∈ X(L)` has an open neighbourhood `Ω` such that for `x ∈ Ω` there is an
isomorphism `φ : A_x[n] ≅ A_x₀[n]` of group schemes over `L`. The isomorphism that `φ` induces on
points with values in an `L`-algebra `B` commutes with the `L`-automorphisms of `B`; for `B` an
algebraic closure of `L` it is an isomorphism of Galois representations. Commutativity is automatic
over a locally Noetherian `X`, by `TauCeti.AlgebraicGeometry.AbelianScheme.isCommMonObj`. -/
theorem finite_torsion_locally_constant (A : AbelianScheme X) [IsCommMonObj A.toOver] {n : ℤ}
    (hn : (n : L) ≠ 0) (x₀ : Points (R := L) f) :
    ∃ Ω : Set (Points (R := L) f), IsOpen Ω ∧ x₀ ∈ Ω ∧ ∀ x ∈ Ω,
      ∃ φ : torsion (.mk (A.baseChange x.val).toOver) n ≅
          torsion (.mk (A.baseChange x₀.val).toOver) n,
        ∀ (B : Type u) [CommRing B] [Algebra L B] (σ : B ≃ₐ[L] B) (p),
          torsionPointsCongr _ φ (algebraTorsionPointsMulAut L B _ n σ p) =
            algebraTorsionPointsMulAut L B _ n σ (torsionPointsCongr _ φ p) := by
  obtain ⟨Ω, hΩ, hopen, hx₀⟩ := eventually_nhds_iff.mp
    (eventually_nonempty_torsion_iso (.mk A.toOver) hn x₀)
  refine ⟨Ω, hopen, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨φ⟩ := hΩ x hx
  exact ⟨φ, fun B _ _ σ p ↦ torsionPointsCongr_algebraTorsionPointsMulAut L B φ σ p⟩

end TauCeti.AlgebraicGeometry.AbelianScheme
