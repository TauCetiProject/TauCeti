/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Polystable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.ClosedOrbit

/-!
# Limits of polystable crossed cocycles

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, and let a
monoid `Q` act on `G`. If a crossed cocycle `c` with values in `G(k)` has a closed gauge orbit, then
this orbit contains each limit of `c` along a cocharacter of `G`. For a group `Γ` that is not
finitely generated, the crossed cocycles are in general not the points of a scheme of finite type,
and the condition on the orbit is replaced by the condition that `c` is polystable: its values have
closed orbits on large tuples. This file proves that the limits of a polystable crossed cocycle are
also gauge transforms of it. The limit of the restriction of `c` to a tuple is a gauge transform for
each tuple, and gauge equivalence is a condition on tuples.

## Main results

* `TauCeti.CrossedCocycle.IsCocharacterLimit.exists_smul_eq_of_isPolystable`: the limits of a
  polystable crossed cocycle are gauge transforms of it.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.2.
-/

public section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat TauCeti.crossedCocycleFunctor

universe u v w

namespace TauCeti.CrossedCocycle

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H]

/-- **The limits of a polystable crossed cocycle are gauge transforms of it.** Let `G = Spec H` be
of finite type over an algebraically closed field, and let `Γ` be a group, which does not have to
be finitely generated. If a crossed cocycle of `Γ` with values in `G` is polystable, then each limit
of it along a cocharacter of `G` is a gauge transform of it. -/
theorem IsCocharacterLimit.exists_smul_eq_of_isPolystable {Γ : Type w} [Group Γ]
    {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q} {l : H →ₐc[k] LaurentPolynomial k}
    {c d : CrossedCocycle ((pointsAction ρ k).comp η)} (hd : IsCocharacterLimit l c d)
    (hc : IsPolystable (fun R ↦ pointsAction ρ R) natural[ρ] (q := η) c) :
    ∃ g : WithConv (H →ₐ[k] k), g • c = d := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  refine (exists_smul_eq_iff_forall_exists_smul_apply_eq
    (φ := fun R : CommAlgCat.{u} k ↦ (pointsAction ρ R).comp η)
    (hφ := fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x)).2 fun n δ ↦ ?_
  obtain ⟨m, ε, t, rfl, hε⟩ := isPolystable_iff.1 hc n δ
  obtain ⟨g, hg⟩ := (hd.comap (FreeGroup.lift ε)).exists_smul_eq_of_hasClosedGaugeOrbit hε
  refine ⟨g, fun i ↦ ?_⟩
  have h : (g • c).comap (FreeGroup.lift ε) = d.comap (FreeGroup.lift ε) :=
    (c.comap_smul _ g).trans hg
  exact CrossedCocycle.comap_lift_eq_comap_lift_iff.1 h (t i)

end TauCeti.CrossedCocycle
