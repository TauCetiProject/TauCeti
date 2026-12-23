/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Functor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial interpolation of crossed cocycles

Let a group act on an affine group `Spec H` over a domain `k`. A point of `Spec H` with values in
`k[X]` is determined by its values at infinitely many scalars. Hence a family of crossed cocycles
whose values on a generating set are interpolated by points over `k[X]` is interpolated by a
crossed cocycle over `k[X]`.

## Main results

* `TauCeti.HopfAlgebra.eq_of_infinite_mapValue_aeval_eq`: extensionality for points over `k[X]`.
* `TauCeti.crossedCocycleFunctor.exists_forall_map_eq`: interpolation of crossed cocycles.
-/

public section

open CategoryTheory Polynomial WithConv

universe u v w

namespace TauCeti.HopfAlgebra

variable {k H : Type u} [CommRing k] [IsDomain k] [CommRing H] [_root_.Bialgebra k H]

/-- Two points over `k[X]` are equal if their values at infinitely many scalars are equal. -/
theorem eq_of_infinite_mapValue_aeval_eq {S : Set k} (hS : S.Infinite)
    {x y : WithConv (H →ₐ[k] k[X])}
    (h : ∀ a ∈ S, AlgHom.mapValue (aeval a) x = AlgHom.mapValue (aeval a) y) : x = y := by
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun z ↦ eq_of_infinite_eval_eq _ _ (hS.mono fun a ha ↦ ?_)
  have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv (h a ha)) z
  simpa [aeval_def] using h1

end TauCeti.HopfAlgebra

namespace TauCeti.crossedCocycleFunctor

open _root_.TauCeti.HopfAlgebra

variable {k H : Type u} [CommRing k] [IsDomain k] [CommRing H] [_root_.HopfAlgebra k H]

/-- The value of a polynomial at `a`, as a morphism of commutative algebras. -/
local notation "ev" => fun a : k ↦
  (CommAlgCat.ofHom (aeval a) : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k)

/-- The group functor of points of `Spec H`. -/
local notation "𝒢" => pointsFunctor (R := k) (H := H)

variable {Q : Type v} [Group Q]
  (φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut ((pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q)
    (n : (pointsFunctor (R := k) (H := H)).obj R),
    (pointsFunctor (H := H)).map f (φ R q n) = φ T q ((pointsFunctor (H := H)).map f n))
  {W : Type w} [Group W] (η : W →* Q)

/-- A family of crossed cocycles, whose values at each element of a generating set are interpolated
by a point over `k[X]`, is interpolated by a crossed cocycle over `k[X]`. -/
theorem exists_forall_map_eq {ι : Type*} {n : ι → k} (hn : (Set.range n).Infinite)
    (c : ι → CrossedCocycle ((φ (.of k k)).comp η)) {S : Set W} (hS : Subgroup.closure S = ⊤)
    (h : ∀ s ∈ S, ∃ z : (𝒢).obj (.of k k[X]), ∀ i, ((𝒢).map (ev (n i))).hom z = c i s) :
    ∃ C : CrossedCocycle ((φ (.of k k[X])).comp η),
      ∀ i, C.map ((𝒢).map (ev (n i))).hom (fun γ x ↦ hφ (ev (n i)) (η γ) x) = c i := by
  have hφ' (a : k) (q : Q) (z : (𝒢).obj (.of k k[X])) :
      ((𝒢).map (ev a)).hom (φ _ q z) = φ _ q (((𝒢).map (ev a)).hom z) := hφ (ev a) q z
  have h' (γ : W) : ∃ z : (𝒢).obj (.of k k[X]), ∀ i, ((𝒢).map (ev (n i))).hom z = c i γ := by
    have hγ : γ ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => exact ⟨1, fun i ↦ by rw [map_one, CrossedCocycle.apply_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hy
      refine ⟨z * φ _ (η x) z', fun i ↦ ?_⟩
      rw [map_mul, hφ', hz, hz', CrossedCocycle.apply_mul, MonoidHom.comp_apply]
    | inv x _ hx =>
      obtain ⟨z, hz⟩ := hx
      refine ⟨φ _ (η x⁻¹) z⁻¹, fun i ↦ ?_⟩
      rw [hφ', map_inv ((𝒢).map (ev (n i))).hom, hz, CrossedCocycle.apply_inv, MonoidHom.comp_apply]
  choose C hC using h'
  refine ⟨⟨C, fun x y ↦ eq_of_infinite_mapValue_aeval_eq hn ?_⟩, fun i ↦ CrossedCocycle.ext fun γ ↦
    (CrossedCocycle.map_apply _ _ _ γ).trans (hC γ i)⟩
  rintro _ ⟨i, rfl⟩
  -- The points of `Spec H` over `R` are the value of `pointsFunctor` at `R` by definition.
  have key : ((𝒢).map (ev (n i))).hom (C (x * y)) =
      ((𝒢).map (ev (n i))).hom (C x * φ _ (η x) (C y)) := by
    rw [map_mul, hφ', hC, hC, hC, CrossedCocycle.apply_mul, MonoidHom.comp_apply]
  exact (pointsFunctor_map_eq_mapValue (ev (n i)) (C (x * y))).symm.trans
    (key.trans (pointsFunctor_map_eq_mapValue (ev (n i)) (C x * φ _ (η x) (C y))))

end TauCeti.crossedCocycleFunctor
