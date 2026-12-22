/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Tensor products of quotient modules

Let `(M i)` be a finite family of modules over a commutative ring `R`, and in each `M i` let
`S i` be a set of elements. The quotient maps `M i → M i ⧸ span (S i)` induce a surjection
`X ⊗ ⨂ᵢ M i → X ⊗ ⨂ᵢ (M i ⧸ span (S i))` for every module `X`. Its kernel is spanned by the pure
tensors `x ⊗ ⨂ₜ aᵢ` with some `aᵢ ∈ S i`; no flatness is needed. So the target is the quotient of
`X ⊗ ⨂ᵢ M i` by the relations that kill a pure tensor with an entry in one of the `S i`.

## Main results

* `PiTensorProduct.lTensor_map_mkQ_surjective`: the map is surjective.
* `PiTensorProduct.ker_lTensor_map_mkQ_span`: its kernel.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R ι : Type*} [CommRing R] (X : Type*) [AddCommGroup X] [Module R X] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- The map `X ⊗ ⨂ᵢ M i → X ⊗ ⨂ᵢ (M i ⧸ N i)` induced by the quotient maps is surjective. -/
theorem lTensor_map_mkQ_surjective (N : ∀ i, Submodule R (M i)) :
    Function.Surjective ((map fun i ↦ (N i).mkQ).lTensor X) := by
  refine LinearMap.lTensor_surjective X fun t ↦ ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r q =>
    choose a ha using fun i ↦ (N i).mkQ_surjective (q i)
    exact ⟨r • tprod R a, by rw [map_smul, map_tprod, funext ha]⟩
  | add s t hs ht =>
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact ⟨x + y, map_add _ x y⟩

/-- **The kernel of `X ⊗ ⨂ᵢ M i → X ⊗ ⨂ᵢ (M i ⧸ span (S i))`** is spanned by the pure tensors
`x ⊗ ⨂ₜ aᵢ` with some entry `aᵢ` in `S i`. -/
theorem ker_lTensor_map_mkQ_span [Finite ι] (S : ∀ i, Set (M i)) :
    LinearMap.ker ((map fun i ↦ (Submodule.span R (S i)).mkQ).lTensor X) =
      Submodule.span R {t | ∃ (x : X) (a : ∀ i, M i) (i : ι), a i ∈ S i ∧ x ⊗ₜ tprod R a = t} := by
  set D := Submodule.span R
    {t | ∃ (x : X) (a : ∀ i, M i) (i : ι), a i ∈ S i ∧ x ⊗ₜ[R] tprod R a = t}
  refine le_antisymm (fun t ht ↦ ?_) (Submodule.span_le.2 ?_)
  · -- The class of `x ⊗ ⨂ₜ aᵢ` modulo `D` is multilinear in `a` and descends to the quotients.
    -- This gives a map back to the quotient by `D`.
    let f : MultilinearMap (RingHom.id R) M (X →ₗ[R] (X ⊗[R] (⨂[R] i, M i)) ⧸ D) :=
      ((D.mkQ.compRight R) ∘ₗ (TensorProduct.mk R X (⨂[R] i, M i)).flip).compMultilinearMap
        (tprod R)
    have hf [DecidableEq ι] (a : ∀ i, M i) (i : ι) (y : M i) (hy : y ∈ Submodule.span R (S i)) :
        f (Function.update a i y) = 0 := by
      have h : Submodule.span R (S i) ≤ LinearMap.ker (f.toLinearMap a i) :=
        Submodule.span_le.2 fun s hs ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero D).2 <|
          Submodule.subset_span ⟨x, Function.update a i s, i, by simpa using hs, rfl⟩
      exact h hy
    let g : (X ⊗[R] (⨂[R] i, M i ⧸ Submodule.span R (S i))) →ₗ[R] (X ⊗[R] (⨂[R] i, M i)) ⧸ D :=
      TensorProduct.lift (lift (f.liftQ _ hf)).flip
    have hg : g ∘ₗ (map fun i ↦ (Submodule.span R (S i)).mkQ).lTensor X = D.mkQ :=
      TensorProduct.ext <| LinearMap.ext fun x ↦ PiTensorProduct.ext <|
        MultilinearMap.ext fun a ↦ by simp [g, f]
    rw [← D.ker_mkQ, ← hg, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.1 ht,
      map_zero]
  · rintro _ ⟨x, a, i, h, rfl⟩
    have h0 : (Submodule.span R (S i)).mkQ (a i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lTensor_tmul, map_tprod,
      (tprod R).map_coord_zero i h0, TensorProduct.tmul_zero]

end PiTensorProduct
