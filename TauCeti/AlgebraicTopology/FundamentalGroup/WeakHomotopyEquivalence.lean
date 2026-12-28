/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Weak homotopy equivalences induce equivalences of fundamental groupoids

A weak homotopy equivalence `f : X → Y` is a bijection on path components and on the fundamental
group at every base point. These are exactly the conditions for the functor
`FundamentalGroupoid.map f : Π₁(X) ⥤ Π₁(Y)` to be an equivalence of categories
(`ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_fundamentalGroupoidMap`):

* it is faithful and full because, in a groupoid, the morphisms `a ⟶ b` form a torsor under the
  automorphism group of `a` as soon as there is one, and `f` is bijective on these groups
  (`ContinuousMap.IsWeakHomotopyEquivalence.fundamentalGroup_map_bijective`) and on the existence
  of paths (`ContinuousMap.IsWeakHomotopyEquivalence.joined_iff`);
* it is essentially surjective because every point of `Y` is joined by a path to a point of the
  image of `f`.

So anything defined from the fundamental groupoid alone, such as the local coefficient systems on
a space, and the flat sections of such a system, transfers along a weak homotopy equivalence. This
is the case of the topological homotopy equivalences
(`FundamentalGroupoidFunctor.equivOfHomotopyEquiv`) for maps that need not have a homotopy
inverse, such as a CW approximation.

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.fundamentalGroup_map_bijective`: a weak homotopy
  equivalence induces a bijection of fundamental groups at every base point.
* `ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_fundamentalGroupoidMap`: a weak homotopy
  equivalence induces an equivalence of fundamental groupoids.
* `ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_localCoefficientSystemPullback`: pulling
  local coefficient systems back along a weak homotopy equivalence is an equivalence.
-/

public section

open CategoryTheory

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- A weak homotopy equivalence induces a bijection of fundamental groups at every base point. This
is `ContinuousMap.IsWeakHomotopyEquivalence.mapOfEq_bijective` for `FundamentalGroup.map`. -/
theorem fundamentalGroup_map_bijective (hf : f.IsWeakHomotopyEquivalence) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) := by
  rw [← FundamentalGroup.mapOfEq_rfl]
  exact hf.mapOfEq_bijective rfl

/-- A weak homotopy equivalence induces a bijection of the automorphism groups of every object of
the fundamental groupoid. -/
private theorem bijective_mapEnd (hf : f.IsWeakHomotopyEquivalence) (a : FundamentalGroupoid X) :
    Function.Bijective ((FundamentalGroupoid.map f).mapEnd a) :=
  -- `FundamentalGroup.map` is defined as `mapEnd` at `.mk a.as`, which is `a`.
  hf.fundamentalGroup_map_bijective a.as

/-- **A weak homotopy equivalence induces an equivalence of fundamental groupoids.** For a weak
homotopy equivalence `f : X → Y`, the functor `Π₁(X) ⥤ Π₁(Y)` induced by `f` is an equivalence of
categories. -/
theorem isEquivalence_fundamentalGroupoidMap (hf : f.IsWeakHomotopyEquivalence) :
    (FundamentalGroupoid.map f).IsEquivalence where
  faithful := ⟨fun {a b} p q hpq ↦ by
    -- The loop `p ≫ q⁻¹` at `a` maps to the identity, so it is the identity.
    have h : (FundamentalGroupoid.map f).mapEnd a (End.of (p ≫ inv q)) = 1 := by
      ext
      simp only [Functor.mapEnd_apply_asHom, Functor.map_comp, Functor.map_inv, hpq,
        IsIso.hom_inv_id, End.one_asHom]
    have h' : p ≫ inv q = 𝟙 a :=
      congrArg End.asHom ((bijective_mapEnd hf a).1 (h.trans (map_one _).symm))
    simpa using congrArg (· ≫ q) h'⟩
  full := ⟨fun {a b} r ↦ by
    -- There is a path from `a` to `b`, since there is one between their images; the morphisms
    -- `a ⟶ b` are then the composites of the loops at `a` with a fixed one.
    obtain ⟨γ⟩ := hf.joined_iff.1 ⟨(r : Path.Homotopic.Quotient (f a.as) (f b.as)).out⟩
    let p₀ : a ⟶ b := Path.Homotopic.Quotient.mk γ
    obtain ⟨e, he⟩ := (bijective_mapEnd hf a).2
      (End.of (r ≫ inv ((FundamentalGroupoid.map f).map p₀)))
    refine ⟨e.asHom ≫ p₀, ?_⟩
    have he' : (FundamentalGroupoid.map f).map e.asHom =
        r ≫ inv ((FundamentalGroupoid.map f).map p₀) := congrArg End.asHom he
    rw [Functor.map_comp, he', Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y.as
    exact ⟨⟨x⟩, ⟨(Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk γ)⟩⟩⟩

/-- **A weak homotopy equivalence induces an equivalence of categories of local coefficient
systems.** In particular every local system on `X` is the pullback of one on `Y`. -/
theorem isEquivalence_localCoefficientSystemPullback {R : Type*} [Ring R] {X Y : TopCat}
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    (TauCeti.LocalCoefficientSystem.pullback (R := R) f).IsEquivalence :=
  have := hf.isEquivalence_fundamentalGroupoidMap
  -- `pullback f` is by definition whiskering with `FundamentalGroupoid.map f`.
  inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f)).IsEquivalence

end ContinuousMap.IsWeakHomotopyEquivalence
