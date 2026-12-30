/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coordinate
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic

/-!
# FG-continuity of a crossed cocycle from its invariants

Let `G = Spec H` be an affine group over a topological ring `R`, for instance `R = ℤ_ℓ`, with an
action of a group `Q`. Let `L` be a field that is an `R`-algebra, without a topology. The base
change of `G` to `L` has to be linearly reductive, geometrically reduced and of finite type. Let `c`
be a crossed cocycle of a group `Γ` with values in `G(L)`, for the action through a homomorphism
`Γ →* Q`.

Let `δ` be a tuple in `Γ` that determines the stabilizer of `c`, and such that the values of `c` at
`δ` have a closed orbit. This file shows that the coordinates of `c` are FG-continuous along a
family `s : X → Γ` if the values of the invariants at the tuples `(δ, s x)` are FG-continuous in
`x`. The reason is that each coordinate of `c` is the evaluation of one invariant, by
`TauCeti.InvariantWordAlgebra.exists_invariants_forall_evalCocycle_eq`. The group `Γ` has no
topology, and the family `s` can be any function.

## Main results

* `TauCeti.InvariantWordAlgebra.fgContinuous_apply_of_fgContinuous_evalCocycle`: the statement
  above.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 11.7.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.crossedCocycleFunctor

universe u v w

namespace TauCeti.InvariantWordAlgebra

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " B "]" => HopfAlgebra.pointsFunctor (R := k) (H := B)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {L : Type u} [Field L] [Algebra R L]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType L (baseChange (K := L) H)]
  [Algebra.IsGeometricallyReduced L (baseChange (K := L) H)]
  {Q : Type v} [Group Q] {ρ : Q →* Aut H}

/-- **Continuous invariants give continuous coordinates.** Let `G = Spec H` be an affine group over
the topological ring `R` with a linearly reductive and geometrically reduced base change of finite
type to the field `L`. Let `c` be a crossed cocycle of a group `Γ` with values in `G(L)`, for the
action through a homomorphism `η : Γ →* Q`. Let `δ` be a tuple in `Γ` that determines the stabilizer
of `c`, and such that the values of `c` at `δ` have a closed orbit. Let `s : X → Γ` be a function on
a topological space. If the value of each invariant at the tuple `(δ, s x)` is FG-continuous in `x`,
then each coordinate of `c (s x)` is FG-continuous in `x`. -/
theorem fgContinuous_apply_of_fgContinuous_evalCocycle {Γ : Type w} [Group Γ]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} L (baseChange (K := L) H))
    {η : Γ →* Q} (c : CrossedCocycle ((pointsAction ρ L).comp η)) {n : ℕ} {δ : Fin n → Γ}
    (hδ : HasClosedGaugeOrbit 𝐏[L, baseChange (K := L) H]
      (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (𝟙 _)
      (θ := η.comp (FreeGroup.lift δ))
      ((baseChangeCocycleEquiv L L ρ η c).comap (FreeGroup.lift δ)))
    (hstab : DeterminesStabilizer 𝐏[L, baseChange (K := L) H]
      (fun S ↦ (pointsAction (baseChangeAction L ρ) S).comp η)
      (fun _ _ f _ x ↦ mapValue_pointsAction (baseChangeAction L ρ) (CommAlgCat.Hom.hom f) _ x)
      (baseChangeCocycleEquiv L L ρ η c) (Set.range δ))
    {X : Type*} [TopologicalSpace X] {s : X → Γ}
    (hinv : ∀ F : invariants 𝐏[L, baseChange (K := L) H]
        (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (n + 1),
      FGContinuous R fun x ↦ evalCocycle (R := .of L L) (baseChangeCocycleEquiv L L ρ η c)
        (ι _ _ natural[baseChangeAction L ρ] η (Fin.snoc δ (s x)) F)) (h : H) :
    FGContinuous R fun x ↦ (c (s x)).ofConv h := by
  obtain ⟨F, hF⟩ := exists_invariants_forall_evalCocycle_eq
    (φ := fun S ↦ pointsAction (baseChangeAction L ρ) S) (hφ := natural[baseChangeAction L ρ])
    (q := η) hH (baseChangeCocycleEquiv L L ρ η c) hδ hstab (1 ⊗ₜ h)
  refine (congrArg (FGContinuous R) (funext fun x ↦ ?_)).mp (hinv F)
  -- The value at `1 ⊗ h` of the base change of a point is the value of the point at `h`.
  exact (hF _).trans <| (congrArg (fun y : WithConv (baseChange (K := L) H →ₐ[L] L) ↦
    y.ofConv (1 ⊗ₜ h)) (baseChangeCocycleEquiv_apply ρ η c _)).trans <|
      (AlgHom.baseChangePointsMulEquiv_apply_tmul _ 1 h).trans (one_smul L _)

end TauCeti.InvariantWordAlgebra
