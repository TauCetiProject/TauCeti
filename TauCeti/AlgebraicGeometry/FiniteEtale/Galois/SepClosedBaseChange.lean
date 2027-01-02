/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism
import TauCeti.AlgebraicGeometry.FiniteEtale.GeometricallyConnected
import TauCeti.AlgebraicGeometry.FiniteEtale.Proper
import TauCeti.AlgebraicGeometry.Geometrically.SepClosed

/-!
# Fundamental groups under extension of a separably closed base field

Let `k` be a separably closed field, `X` a scheme over `k` and `X' = X ×_k T` its product with a
`k`-scheme `T`, with projection `g : X' ⟶ X`. The main case is `T = Spec L` for a field extension
`L` of `k`, so that `X'` is the base change of `X` to `L`.

* If `X` is connected, `π₁(X', x) → π₁(X, y)` is surjective, for every `T`: the geometric point `x`
  of `X'` lifts to the base change of `X` to the field of `x`, whose fundamental group already maps
  onto that of `X`.
* If every finite étale `X'`-scheme is the base change of a finite étale `X`-scheme, then
  `π₁(X', x) → π₁(X, y)` is bijective, whether or not `X` is connected, because base change of
  finite étale schemes along `g` is then an equivalence
  (`TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isSepClosed_of_essSurj`, in
  `TauCeti.AlgebraicGeometry.FiniteEtale.GeometricallyConnected`).

No finiteness hypothesis on `X` is needed and the characteristic is arbitrary. If `X` is proper
and `T = Spec L` for a separably closed extension field `L` of `k`, then base change is an
equivalence (`TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isProper`, in
`TauCeti.AlgebraicGeometry.FiniteEtale.Proper`), so `π₁(X', x) → π₁(X, y)` is bijective. For
`k ⊆ L` algebraically closed of characteristic zero the same holds for every `X` of finite type;
that case is not proved here. It fails for some non-proper `X` in positive characteristic.

`X'` is given by a cartesian square, so that the results apply to every model of the product.

## Main results

* `TauCeti.FiniteEtaleScheme.mapAutFiber_surjective_of_isSepClosed`: surjectivity on `π₁`.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_bijective_of_isSepClosed_of_essSurj`: bijectivity on `π₁`
  when base change along `g` is essentially surjective.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_bijective_of_isProper`: for `X` proper over `k`, base
  change to a separably closed extension field is an isomorphism on `π₁`.

## References

* A. Grothendieck, *SGA 1*, Exposé X, Corollary 1.8, and Exposé XIII, Corollary 3.2.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {k : Type u} [Field k] [IsSepClosed k] {T X X' : Scheme.{u}} {t : T ⟶ Spec (.of k)}
  {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Surjectivity on fundamental groups.** Let `X'` be the product of a connected scheme `X` over
a separably closed field `k` with a `k`-scheme, for instance the base change of `X` to a field
extension of `k`. Then `π₁(X', x) → π₁(X, y)` is surjective. -/
theorem mapAutFiber_surjective_of_isSepClosed [ConnectedSpace X] (H : IsPullback g p' p t)
    {x : Spec (.of Ω) ⟶ X'} {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) :
    Function.Surjective (mapAutFiber g h) := by
  -- `X''` is the base change of `X` to `Ω`, and `x` factors through `q : X'' ⟶ X'`.
  let s : Spec (.of Ω) ⟶ Spec (.of k) := x ≫ p' ≫ t
  let q : Limits.pullback p s ⟶ X' :=
    H.lift (Limits.pullback.fst p s) (Limits.pullback.snd p s ≫ x ≫ p')
      (by simpa [s] using Limits.pullback.condition)
  let z : Spec (.of Ω) ⟶ Limits.pullback p s := Limits.pullback.lift y (𝟙 _)
    (by simp [s, ← h, H.w])
  have hq : q ≫ g = Limits.pullback.fst p s := H.lift_fst ..
  have hz : z ≫ q = x := H.hom_ext (by simp [z, hq, h]) (by simp [z, q])
  have : GeometricallyConnected s := geometricallyConnected_of_isSepClosed s
  have : GeometricallyConnected (q ≫ g) := hq ▸ inferInstance
  have : UniversallyOpen (q ≫ g) := hq ▸ inferInstance
  have hzy : z ≫ q ≫ g = y := by rw [reassoc_of% hz, h]
  refine .of_comp (g := mapAutFiber q hz) ?_
  rw [← ContinuousMonoidHom.coe_comp, ← mapAutFiber_comp q g hz h hzy]
  exact mapAutFiber_surjective_of_geometricallyConnected (q ≫ g) hzy

/-- Let `X'` be the product of a scheme `X` over a separably closed field `k` with a `k`-scheme, for
instance the base change of `X` to a field extension of `k`. If every finite étale `X'`-scheme is
the base change of a finite étale `X`-scheme, then `π₁(X', x) → π₁(X, y)` is bijective. -/
theorem mapAutFiber_bijective_of_isSepClosed_of_essSurj (H : IsPullback g p' p t)
    [(pullback g).EssSurj] {x : Spec (.of Ω) ⟶ X'} {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) :
    Function.Bijective (mapAutFiber g h) :=
  have : Nonempty X' := .map x inferInstance
  have := connectedSpace_of_essSurj_pullback H
  have := isEquivalence_pullback_of_isSepClosed_of_essSurj H
  mapAutFiber_bijective_of_isEquivalence g h

section Proper

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K]
  {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p] {p' : X' ⟶ Spec (.of K)} {g : X' ⟶ X}

/-- **The fundamental group of a proper scheme does not change under extension of a separably
closed base field.** Let `X` be proper over a separably closed field `k` and `X'` its base change to
a separably closed extension field `K`. Then `π₁(X', x) → π₁(X, y)` is bijective. The characteristic
is arbitrary. -/
theorem mapAutFiber_bijective_of_isProper {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (H : IsPullback g p' p (Spec.algebraMap k K)) {x : Spec (.of Ω) ⟶ X'}
    {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) : Function.Bijective (mapAutFiber g h) :=
  have := isEquivalence_pullback_of_isProper H
  mapAutFiber_bijective_of_isEquivalence g h

end Proper

end TauCeti.FiniteEtaleScheme
