/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Gelfand
public import TauCeti.Topology.ContinuousMap.StoneWeierstrass.Products
public import TauCeti.Topology.Algebra.Semigroup.Compact
public import TauCeti.Topology.Algebra.Group.Compact
import Mathlib.Algebra.Group.Ext

/-!
# Reconstructing a compact group from a coproduct on functions

In function coordinates a coproduct sends `f` to a function on the square. Coassociativity
can be tested by applying it to the two kinds of slices of this function. The dense spans
of products with functions of one coordinate recover cancellation on the opposite variable.

`AlgHom.existsUnique_group_iff` characterizes the coproducts on a nonempty compact Hausdorff
space arising from topological group laws. The identity and inversion come from compactness
and cancellation, with no counit or antipode among the data.
-/

public section

open ContinuousMap Submodule

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

namespace ContinuousMap

variable [T35Space X] [Mul X] [ContinuousMul X]

/-- Density of the span of `f(xy) g(x)` is equivalent to left cancellation. -/
theorem dense_span_mul_comp_fst_iff :
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = f.comp (fst * snd) * g.comp fst} : Set C(X × X, 𝕜)) ↔ IsLeftCancelMul X := by
  rw [dense_span_mul_comp_iff]
  simp only [Function.Injective, Prod.forall, prod_eval, mul_apply, fst_apply, snd_apply,
    Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun a b c hbc ↦ (h a b a c ⟨hbc, rfl⟩).2⟩
  · rintro h a b c d ⟨he, rfl⟩
    exact ⟨rfl, h.mul_left_cancel a he⟩

/-- Density of the span of `f(xy) g(y)` is equivalent to right cancellation. -/
theorem dense_span_mul_comp_snd_iff :
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = f.comp (fst * snd) * g.comp snd} : Set C(X × X, 𝕜)) ↔ IsRightCancelMul X := by
  rw [dense_span_mul_comp_iff]
  simp only [Function.Injective, Prod.forall, prod_eval, mul_apply, fst_apply, snd_apply,
    Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun a b c hbc ↦ (h b a c a ⟨hbc, rfl⟩).1⟩
  · rintro h a b c d ⟨he, rfl⟩
    exact ⟨h.mul_right_cancel b he, rfl⟩

end ContinuousMap

variable [CompactSpace X] [T2Space X]

/-- A coproduct on continuous functions is induced by a unique topological group structure
exactly when it is coassociative on slices and both cancellation spans are dense.
In the slice equation, the left side evaluates to `f((xy)z)` and the right to `f(x(yz))`. -/
theorem AlgHom.existsUnique_group_iff [Nonempty X] (Δ : C(X, 𝕜) →ₐ[𝕜] C(X × X, 𝕜)) :
    (∃! G : Group X, let := G
      IsTopologicalGroup X ∧ ∀ (f : C(X, 𝕜)) (x y : X), Δ f (x, y) = f (x * y)) ↔
    (∀ (f : C(X, 𝕜)) (x y z : X),
      Δ ((Δ f).comp ((ContinuousMap.id X).prodMk (const X z))) (x, y) =
      Δ ((Δ f).comp ((const X x).prodMk (ContinuousMap.id X))) (y, z)) ∧
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = Δ f * g.comp ContinuousMap.fst} : Set C(X × X, 𝕜)) ∧
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = Δ f * g.comp ContinuousMap.snd} : Set C(X × X, 𝕜)) := by
  constructor
  · rintro ⟨G, ⟨ht, hΔ⟩, -⟩
    have he (f : C(X, 𝕜)) : Δ f = f.comp (ContinuousMap.fst * ContinuousMap.snd) :=
      ContinuousMap.ext fun p ↦ hΔ f p.1 p.2
    refine ⟨fun f x y z ↦ ?_, ?_⟩
    · simp [hΔ, mul_assoc]
    · simp only [he, dense_span_mul_comp_fst_iff, dense_span_mul_comp_snd_iff]
      exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hassoc, hl, hr⟩
    obtain ⟨p, hp, -⟩ := Δ.existsUnique_continuousMap
    let : Mul X := ⟨fun x y ↦ p (x, y)⟩
    have hΔ (f : C(X, 𝕜)) (x y : X) : Δ f (x, y) = f (x * y) :=
      DFunLike.congr_fun (hp f) (x, y)
    let : Semigroup X :=
      { mul_assoc := by
          intro x y z
          by_contra hne
          obtain ⟨f, hf⟩ := exists_apply_ne_of_ne (𝕜 := 𝕜) hne
          exact hf (by simpa [hΔ] using hassoc f x y z) }
    have : ContinuousMul X := ⟨p.continuous⟩
    have he (f : C(X, 𝕜)) : Δ f = f.comp (ContinuousMap.fst * ContinuousMap.snd) :=
      ContinuousMap.ext fun q ↦ hΔ f q.1 q.2
    simp only [he] at hl hr
    have : IsCancelMul X :=
      { toIsLeftCancelMul := (dense_span_mul_comp_fst_iff (𝕜 := 𝕜)).mp hl
        toIsRightCancelMul := (dense_span_mul_comp_snd_iff (𝕜 := 𝕜)).mp hr }
    let G := Group.ofCompactCancelSemigroup (S := X) continuous_mul_const
    refine ⟨G, ⟨IsTopologicalGroup.of_compactSpace X, hΔ⟩, ?_⟩
    rintro H ⟨-, hH⟩
    apply Group.ext
    funext x y
    by_contra hne
    obtain ⟨f, hf⟩ := exists_apply_ne_of_ne (𝕜 := 𝕜) hne
    exact hf ((hH f x y).symm.trans (hΔ f x y))
