/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.TensorMap
public import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.Cancellation

/-!
# Coalgebra laws on C*-completions

Let `f : A → B` be a unital star homomorphism with dense range from a star algebra with a
coalgebra structure into a C*-algebra. A star homomorphism `Δ : B → B ⊗min B` which agrees with the
coproduct of `A` along `f` is coassociative, and it satisfies the counit laws for every star
homomorphism `ε : B → ℂ` which agrees with the counit of `A`. When `A` is a Hopf algebra, algebraic
cancellation gives the norm-dense cancellation spans of `Δ`. An extension of the antipode
inherits involutivity from the core and preserves any extended counit.

These statements apply to every C*-completion of a Hopf star algebra to which the coproduct
extends, such as the universal and the reduced one.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, Section 3.
-/

public section

open TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [Ring A] [StarRing A] [CStarAlgebra B]

section Coalgebra

variable [Algebra ℂ A] [StarModule ℂ A] [Coalgebra ℂ A] {f : A →⋆ₐ[ℂ] B}
  {Δ : B →⋆ₐ[ℂ] MinTensorProduct B B}

open scoped _root_.CStarAlgebra in
/-- A completed coproduct is coassociative for the minimal tensor associator. -/
theorem comul_coassoc_of_denseRange (hf : DenseRange f)
    (hΔ : ∀ a, Δ (f a) = tensorMap f f (Coalgebra.comul a)) (x : B) :
    assoc B B B (mapStarAlgHom Δ (StarAlgHom.id ℂ B) (Δ x)) =
      mapStarAlgHom (StarAlgHom.id ℂ B) Δ (Δ x) := by
  refine hf.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [hΔ, mapStarAlgHom_tensorMap, mapStarAlgHom_tensorMap,
    ← tensorMap_map (f := tensorMap f f) (g := f) (f' := Δ.comp f) (S := Coalgebra.comul) (T := .id)
      (by simp [hΔ]) (by simp),
    ← tensorMap_map (f := f) (g := tensorMap f f) (g' := Δ.comp f) (S := .id) (T := Coalgebra.comul)
      (by simp) (by simp [hΔ]),
    ← LinearMap.rTensor_def, ← LinearMap.lTensor_def, assoc_tensorMap, Coalgebra.coassoc_apply]

open scoped _root_.CStarAlgebra in
/-- Applying a completed counit in the first leg of a completed coproduct leaves the second leg. -/
theorem rTensor_counit_comul_of_denseRange (hf : DenseRange f)
    (hΔ : ∀ a, Δ (f a) = tensorMap f f (Coalgebra.comul a)) {ε : B →⋆ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (f a) = Coalgebra.counit a) (x : B) :
    mapStarAlgHom ε (StarAlgHom.id ℂ B) (Δ x) = includeRight (minCStarTensorNorm ℂ B) x := by
  refine hf.induction_on x (isClosed_eq (by fun_prop)
    ((continuous_of_tmul_right (minCStarTensorNorm_tmul_le (A := ℂ) (B := B)) 1).congr
      fun b => (includeRight_apply b).symm)) fun a => ?_
  rw [hΔ, mapStarAlgHom_tensorMap,
    ← tensorMap_map (f := StarAlgHom.id ℂ ℂ) (g := f) (f' := ε.comp f)
      (S := Coalgebra.counit) (T := .id) (by simp [hε]) (by simp),
    ← LinearMap.rTensor_def, Coalgebra.rTensor_counit_comul]
  simp

open scoped _root_.CStarAlgebra in
/-- Applying a completed counit in the second leg of a completed coproduct leaves the first leg. -/
theorem lTensor_counit_comul_of_denseRange (hf : DenseRange f)
    (hΔ : ∀ a, Δ (f a) = tensorMap f f (Coalgebra.comul a)) {ε : B →⋆ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (f a) = Coalgebra.counit a) (x : B) :
    mapStarAlgHom (StarAlgHom.id ℂ B) ε (Δ x) = includeLeft (minCStarTensorNorm B ℂ) x := by
  refine hf.induction_on x (isClosed_eq (by fun_prop)
    ((continuous_of_tmul_left (minCStarTensorNorm_tmul_le (A := B) (B := ℂ)) 1).congr
      fun b => (includeLeft_apply b).symm)) fun a => ?_
  rw [hΔ, mapStarAlgHom_tensorMap,
    ← tensorMap_map (f := f) (g := StarAlgHom.id ℂ ℂ) (g' := ε.comp f)
      (S := .id) (T := Coalgebra.counit) (by simp) (by simp [hε]),
    ← LinearMap.lTensor_def, Coalgebra.lTensor_counit_comul]
  simp

end Coalgebra

section Hopf

variable [HopfAlgebra ℂ A] [StarModule ℂ A] {f : A →⋆ₐ[ℂ] B} {Δ : B →⋆ₐ[ℂ] MinTensorProduct B B}

private theorem dense_span_of_mapsTo (hf : DenseRange f) {s : Set (A ⊗[ℂ] A)}
    {t : Set (MinTensorProduct B B)} (hs : Submodule.span ℂ s = ⊤)
    (hst : Set.MapsTo (tensorMap f f) s t) :
    Dense (Submodule.span ℂ t : Set (MinTensorProduct B B)) := by
  apply (denseRange_tensorMap hf hf).mono
  rintro _ ⟨x, rfl⟩
  have h : Submodule.span ℂ s ≤ (Submodule.span ℂ t).comap
      (tensorMap f f : A ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct B B) :=
    Submodule.span_le.mpr fun y hy => Submodule.subset_span (hst hy)
  exact h (by rw [hs]; trivial)

/-- The linear span of a completed coproduct times the right tensor leg is norm dense. -/
theorem dense_span_comul_mul_includeRight_of_denseRange (hf : DenseRange f)
    (hΔ : ∀ a, Δ (f a) = tensorMap f f (Coalgebra.comul a)) :
    Dense (Submodule.span ℂ {z | ∃ a b, Δ a * includeRight (minCStarTensorNorm B B) b = z} :
      Set (MinTensorProduct B B)) := by
  apply dense_span_of_mapsTo hf (HopfAlgebra.span_comul_mul_one_tmul (R := ℂ))
  rintro _ ⟨a, b, rfl⟩
  exact ⟨f a, f b, by simp [hΔ]⟩

/-- When the antipode of the dense core is bijective, the linear span of a completed coproduct
times the left tensor leg is norm dense. -/
theorem dense_span_comul_mul_includeLeft_of_denseRange (hf : DenseRange f)
    (hΔ : ∀ a, Δ (f a) = tensorMap f f (Coalgebra.comul a))
    (hS : Function.Bijective (HopfAlgebraStruct.antipode ℂ : A →ₗ[ℂ] A)) :
    Dense (Submodule.span ℂ {z | ∃ a b, Δ a * includeLeft (minCStarTensorNorm B B) b = z} :
      Set (MinTensorProduct B B)) := by
  apply dense_span_of_mapsTo hf (HopfAlgebra.span_comul_mul_tmul_one (R := ℂ) hS)
  rintro _ ⟨a, b, rfl⟩
  exact ⟨f a, f b, by simp [hΔ]⟩

end Hopf

end TauCeti.MinTensorProduct

namespace TauCeti

open MulOpposite
open scoped _root_.CStarAlgebra

variable {A B : Type*} [Semiring A] [Star A] [HopfAlgebra ℂ A] [CStarAlgebra B]
  {f : A →⋆ₐ[ℂ] B} {S : B →⋆ₐ[ℂ] Bᵐᵒᵖ}

/-- An extension of an involutive antipode from a dense core is involutive. -/
theorem antipode_involutive_of_denseRange (hf : DenseRange f)
    (hS : ∀ a, S (f a) = op (f (HopfAlgebra.antipode ℂ a)))
    (hi : Function.Involutive (HopfAlgebra.antipode ℂ : A → A)) :
    Function.Involutive (unop ∘ S) := by
  have hc := continuous_unop.comp (map_continuous S)
  intro x
  refine hf.induction_on x (isClosed_eq (hc.comp hc) continuous_id) fun a => ?_
  simp only [Function.comp_apply, hS, unop_op, hi a]

/-- Extensions of the antipode and counit from a dense core satisfy counit invariance. -/
theorem counit_unop_antipode_of_denseRange (hf : DenseRange f)
    (hS : ∀ a, S (f a) = op (f (HopfAlgebra.antipode ℂ a))) {ε : B →⋆ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (f a) = Coalgebra.counit a) (x : B) :
    ε (S x).unop = ε x := by
  have hc := map_continuous ε
  have hs := continuous_unop.comp (map_continuous S)
  refine hf.induction_on x (isClosed_eq (hc.comp hs) hc) fun a => ?_
  rw [hS, unop_op, hε, hε, HopfAlgebra.counit_antipode]

end TauCeti
