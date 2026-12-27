/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PolynomialPoints
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Polynomial interpolation of crossed cocycles

Let `H` be a Hopf algebra over a domain `k`, and let a group `W` act on the points of `H` with
values in `k[X]` and in `k`, compatibly with the evaluations at scalars `n i`. If infinitely many
scalars occur, a family of crossed cocycles whose values on a generating set are interpolated by
points over `k[X]` is interpolated by a crossed cocycle over `k[X]`.

## Main results

* `TauCeti.CrossedCocycle.exists_forall_map_eq`: interpolation of crossed cocycles.
-/

public section

open Polynomial WithConv

universe u

namespace TauCeti.CrossedCocycle

variable {k : Type u} [CommRing k] [IsDomain k] {H : Type*} [Semiring H] [_root_.HopfAlgebra k H]
  {W : Type*} [Group W] {α : W →* MulAut (WithConv (H →ₐ[k] k[X]))}
  {β : W →* MulAut (WithConv (H →ₐ[k] k))}

/-- Let the actions be compatible with evaluation at the scalars `n i`, and let infinitely many
scalars occur. Then a family of crossed cocycles, whose values at each element of a generating set
are interpolated by a point over `k[X]`, is interpolated by a crossed cocycle over `k[X]`. -/
theorem exists_forall_map_eq {ι : Type*} {n : ι → k} (hn : (Set.range n).Infinite)
    (hαβ : ∀ (i : ι) (γ : W) (z : WithConv (H →ₐ[k] k[X])),
      AlgHom.mapValue (aeval (n i)) (α γ z) = β γ (AlgHom.mapValue (aeval (n i)) z))
    (c : ι → CrossedCocycle β) {S : Set W} (hS : Subgroup.closure S = ⊤)
    (h : ∀ s ∈ S, ∃ z : WithConv (H →ₐ[k] k[X]), ∀ i, AlgHom.mapValue (aeval (n i)) z = c i s) :
    ∃ C : CrossedCocycle α, ∀ i, C.map (AlgHom.mapValue (aeval (n i))) (hαβ i) = c i := by
  have h' (γ : W) : ∃ z : WithConv (H →ₐ[k] k[X]), ∀ i, AlgHom.mapValue (aeval (n i)) z =
    c i γ := by
    have hγ : γ ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => exact ⟨1, fun i ↦ by rw [_root_.map_one, CrossedCocycle.apply_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hy
      refine ⟨z * α x z', fun i ↦ ?_⟩
      rw [map_mul, hαβ, hz, hz', CrossedCocycle.apply_mul]
    | inv x _ hx =>
      obtain ⟨z, hz⟩ := hx
      refine ⟨α x⁻¹ z⁻¹, fun i ↦ ?_⟩
      rw [hαβ, _root_.map_inv (AlgHom.mapValue (H := H)
        (aeval (n i) : k[X] →ₐ[k] k)), hz, CrossedCocycle.apply_inv]
  choose C hC using h'
  refine ⟨⟨C, fun x y ↦ hn.eq_of_mapValue_aeval_eq ?_⟩, fun i ↦ CrossedCocycle.ext fun γ ↦
    (CrossedCocycle.map_apply _ _ _ γ).trans (hC γ i)⟩
  rintro _ ⟨i, rfl⟩
  rw [map_mul, hαβ, hC, hC, hC, CrossedCocycle.apply_mul]

end TauCeti.CrossedCocycle
