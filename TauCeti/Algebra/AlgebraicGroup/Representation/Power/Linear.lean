/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric

/-!
# Coherent actions that are linear over the representations of a quotient

Let `T` be a coherent action of the representations of the powers `G^I` of an affine group on an
`R`-linear monoidal category `E`, with actions of the powers of a monoid `Γ`
(`TauCeti.PowerRepAction`). Let `G ⟶ Q` be a homomorphism of affine groups and `q : Γ →* Q(R)` a
homomorphism to the group of `R`-points. A representation `M` of `Q^I` has an inflation `infl M` to
`G^I`, and `I → Γ` acts on `M` through `q`. This file defines the structure that makes `T` linear
over the representations of the powers `Q^I`: linear maps

`M → Hom(𝟙, T_I (infl M))`

that are natural and monoidal in `M`, central, compatible with the maps of finite types, and
equivariant for `I → Γ`. When `E` has the finite direct sums, such a map corresponds to a morphism
`M ⊗ 𝟙 ⟶ T_I (infl M)` for free `M`. The form with `Hom(𝟙, -)` needs no direct sums and no object
on which `E` acts.

For a finite group `Q` with its constant affine group, `q` is the composite of a homomorphism
`Γ →* Q` and `TauCeti.ConstantGroup.toPoints`.

## Main definitions

* `TauCeti.PowerRepAction.RepLinear`: the structure of linearity over the representations of the
  powers of `Q`.

## Main results

* `TauCeti.PowerRepAction.RepLinear.unitMap_unit_apply`: on the trivial representation the map sends
  a scalar to the multiple of the unit morphism.
* `TauCeti.PowerRepAction.RepLinear.unitMap_map_one`: at the image of `1` under a morphism `s` from
  the trivial representation, the map is the value of the functor at `s`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Functor.LaxMonoidal
open scoped TensorProduct

universe u v w x

namespace TauCeti

namespace PowerRepAction

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]

/-- The functor from the representations of `G^I` to `E`, without the action of `I → Γ`. -/
-- An abbreviation, so that the monoidal structure of the composite is found in this file and by
-- its users.
noncomputable abbrev underlying (T : PowerRepAction R H Γ E) (I : Type) [Finite I] :
    PowerRep R H I ⥤ E :=
  T.functor I ⋙ Action.forget E (I → Γ)

/-- Linearity of a coherent action `T` of the representations of the powers of `G` over the
representations of the powers of `Q`. Here `p : K ⟶ H` is the map of coordinate Hopf algebras of a
homomorphism `G ⟶ Q`, and `q` is a homomorphism from `Γ` to the `R`-points of `Q`.

The data are linear maps `M → Hom(𝟙, T_I (infl M))` for the representations `M` of `Q^I` on finite
projective modules. -/
@[ext]
structure RepLinear (T : PowerRepAction R H Γ E) {K : CommHopfAlgCat.{u} R} (p : K ⟶ H)
    (q : Γ →* WithConv (K →ₐ[R] R)) where
  /-- The map `M → Hom(𝟙, T_I (infl M))`. -/
  unitMap (I : Type) [Finite I] (M : PowerRep R K I) :
    M.obj →ₗ[R] (𝟙_ E ⟶ (T.underlying I).obj ((repInflateProjective R p I).obj M))
  /-- The maps are natural in the representation of `Q^I`. -/
  unitMap_naturality {I : Type} [Finite I] {M N : PowerRep R K I} (a : M ⟶ N) (m : M.obj) :
    unitMap I N (a.hom.hom.toLinearMap m) =
      unitMap I M m ≫ (T.underlying I).map ((repInflateProjective R p I).map a)
  /-- On the trivial representation the map sends `1` to the unit morphism. -/
  unitMap_one (I : Type) [Finite I] :
    unitMap I (𝟙_ (PowerRep R K I)) (1 : R) =
      ε (repInflateProjective R p I ⋙ T.underlying I)
  /-- The maps respect the tensor product. -/
  unitMap_tmul {I : Type} [Finite I] (M N : PowerRep R K I) (m : M.obj) (n : N.obj) :
    unitMap I (M ⊗ N) (m ⊗ₜ[R] n) =
      (λ_ (𝟙_ E)).inv ≫ (unitMap I M m ⊗ₘ unitMap I N n) ≫
        μ (repInflateProjective R p I ⋙ T.underlying I) M N
  /-- The maps are central: they respect the symmetry of `infl M` with each representation of
  `G^I`. -/
  unitMap_braiding {I : Type} [Finite I] (M : PowerRep R K I) (m : M.obj) (V : PowerRep R H I) :
    (λ_ ((T.underlying I).obj V)).inv ≫ unitMap I M m ▷ (T.underlying I).obj V ≫
        μ (T.underlying I) ((repInflateProjective R p I).obj M) V ≫
          (T.underlying I).map (β_ ((repInflateProjective R p I).obj M) V).hom =
      (ρ_ ((T.underlying I).obj V)).inv ≫ (T.underlying I).obj V ◁ unitMap I M m ≫
        μ (T.underlying I) V ((repInflateProjective R p I).obj M)
  /-- The maps are compatible with the pullback along a map `f : I → J` of finite types. -/
  unitMap_pullback {I J : Type} [Finite I] [Finite J] (f : I → J) (M : PowerRep R K I)
    (m : M.obj) :
    unitMap J ((repPullbackProjective R K f).obj M) m ≫
        (T.underlying J).map ((repInflateProjectivePullbackIso R p f).hom.app M) ≫
          ((T.pullbackIso f).hom.app ((repInflateProjective R p I).obj M)).hom =
      unitMap I M m
  /-- An element `γ : I → Γ` acts on the value at `m` through the point `i ↦ q (γ i)` of `Q^I`. -/
  unitMap_comp_ρ {I : Type} [Finite I] (M : PowerRep R K I) (m : M.obj) (γ : I → Γ) :
    unitMap I M m ≫ (((T.functor I).obj ((repInflateProjective R p I).obj M)).ρ γ).asHom =
      unitMap I M (Comodule.basePointsRepresentation (H := tensorPower R K I) M.obj
        ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) fun _ : I ↦ K).symm
          fun i ↦ q (γ i)) m)

namespace RepLinear

variable {T : PowerRepAction R H Γ E} {K : CommHopfAlgCat.{u} R} {p : K ⟶ H}
  {q : Γ →* WithConv (K →ₐ[R] R)} (L : T.RepLinear p q) {I : Type} [Finite I]

/-- On the trivial representation the map sends the scalar `r` to `r` times the unit morphism. -/
theorem unitMap_unit_apply (r : R) :
    L.unitMap I (𝟙_ (PowerRep R K I)) r =
      r • ε (repInflateProjective R p I ⋙ T.underlying I) := by
  rw [← L.unitMap_one I]
  -- The module of the trivial representation is `R`, so `r` is `r • 1` there.
  exact (congrArg (L.unitMap I (𝟙_ (PowerRep R K I))) (mul_one r).symm).trans
    (map_smul (L.unitMap I (𝟙_ (PowerRep R K I))) r (1 : R))

/-- At the image of `1` under a morphism `s` from the trivial representation, that is at an
invariant element of `M`, the map is the unit morphism followed by the value of the functor at
`s`. -/
theorem unitMap_map_one {M : PowerRep R K I} (s : 𝟙_ (PowerRep R K I) ⟶ M) :
    L.unitMap I M (s.hom.hom.toLinearMap (1 : R)) =
      ε (repInflateProjective R p I ⋙ T.underlying I) ≫
        (T.underlying I).map ((repInflateProjective R p I).map s) :=
  (L.unitMap_naturality s (1 : R)).trans (congrArg (· ≫ _) (L.unitMap_one I))

end RepLinear

end PowerRepAction

end TauCeti
