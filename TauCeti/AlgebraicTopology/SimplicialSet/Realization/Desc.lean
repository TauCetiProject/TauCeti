/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic

/-!
# Continuous maps out of a geometric realization, simplex by simplex

A continuous map out of the geometric realization `|X|` of a simplicial set `X` is the same as a
family of continuous maps `φ x : Δⁿ → T`, one for each simplex `x` of `X`, compatible with the
simplicial operators. The adjunction between geometric realization and singular simplices says this
for a space `T` in the universe of `X`. This file states it in terms of barycentric coordinates and
for a space `T` in an arbitrary universe.

## Main definitions

* `SSet.toTopDesc`: the continuous map `|X| → T` of a compatible family of maps on simplices.

## Main results

* `SSet.toTopDesc_toTopObjMk`: its value at the point of a simplex.
* `SSet.toTop_continuousMap_ext`: maps out of `|X|` are determined on the points of simplices.
-/

public section

open CategoryTheory Simplicial Convexity Opposite

universe w u

namespace SSet

variable {X : SSet.{u}} {T : Type w} [TopologicalSpace T]

/-- A compatible family of continuous maps on simplices, as a map from the universe lift of `X` to
the singular simplicial set of the universe lift of `T`. -/
private noncomputable def descSingular (φ : ∀ ⦃n : ℕ⦄, X _⦋n⦌ → C(StdSimplex ℝ (Fin (n + 1)), T))
    (h : ∀ ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))),
      φ (X.map θ.op x) w = φ x (w.map θ)) :
    uliftFunctor.{w, u}.obj X ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} T)) where
  app n := ↾fun x ↦ (TopCat.toSSetObjEquiv _ _).symm
    ((⟨ULift.up, continuous_uliftUp⟩ : C(T, ULift.{u} T)).comp (φ (n := n.unop.len) x.down))
  naturality {n m} θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    refine ContinuousMap.ext fun w ↦ ?_
    -- Unpack the concrete-category wrappers and the singular simplex equivalence.
    change ULift.up (φ (X.map θ x.down) w) = ULift.up (φ x.down (w.map θ.unop))
    exact congrArg ULift.up (h θ.unop x.down w)

/-- **Maps out of a geometric realization, simplex by simplex.** A family of continuous maps
`φ x : Δⁿ → T`, one for each simplex `x` of `X`, compatible with the simplicial operators, gives a
continuous map `|X| → T`. The space `T` may live in any universe. -/
noncomputable def toTopDesc (φ : ∀ ⦃n : ℕ⦄, X _⦋n⦌ → C(StdSimplex ℝ (Fin (n + 1)), T))
    (h : ∀ ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))),
      φ (X.map θ.op x) w = φ x (w.map θ)) : C(|X|, T) :=
  (⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} T, T)).comp
    (((sSetTopAdj.homEquiv _ _).symm (descSingular φ h)).hom.comp
      ⟨toTopUliftHomeomorph.{w, u} X, (toTopUliftHomeomorph.{w, u} X).continuous⟩)

/-- The map `toTopDesc φ h` is `φ x` on the points of the simplex `x`. -/
@[simp]
theorem toTopDesc_toTopObjMk (φ : ∀ ⦃n : ℕ⦄, X _⦋n⦌ → C(StdSimplex ℝ (Fin (n + 1)), T))
    (h : ∀ ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))),
      φ (X.map θ.op x) w = φ x (w.map θ)) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) : toTopDesc φ h (toTopObjMk x w) = φ x w := by
  have key := apply_toTopObjMk ((sSetTopAdj.homEquiv _ _).symm (descSingular φ h))
    (X.uliftFunctorObjEquiv.{w} (op ⦋n⦌) x) w
  rw [Equiv.apply_symm_apply] at key
  simp only [toTopDesc, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    toTopUliftHomeomorph_toTopObjMk]
  refine (congrArg ULift.down key).trans ?_
  change φ (X.uliftFunctorObjEquiv.{w} (op ⦋n⦌) x).down w = φ x w
  rw [uliftFunctorObjEquiv_down]

/-- Two continuous maps out of `|X|` agree once they agree on the points of all simplices. -/
theorem toTop_continuousMap_ext {f g : C(|X|, T)}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))),
      f (toTopObjMk x w) = g (toTopObjMk x w)) : f = g :=
  ContinuousMap.ext fun p ↦ by
    obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk p
    exact h n x w

end SSet
