/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital

/-!
# Tensor products of star homomorphisms from star algebras into C*-algebras

Unital star homomorphisms `f : A → B` and `g : A' → B'` from complex star algebras into unital
C*-algebras induce a unital star homomorphism `A ⊗[ℂ] A' → B ⊗min B'`. No norm on `A` or `A'` is
needed. The map is natural in the C*-algebras, compatible with the associators, and has dense range
when `f` and `g` do, so it describes `B ⊗min B'` through dense star subalgebras of the factors.

## Main declarations

* `TauCeti.MinTensorProduct.tensorMap`: the induced map `A ⊗[ℂ] A' → B ⊗min B'`.
* `TauCeti.MinTensorProduct.denseRange_tensorMap`: it has dense range when both factors do.
* `TauCeti.MinTensorProduct.tensorMap_map`: precomposition with linear maps of the star algebras.
* `TauCeti.MinTensorProduct.mapStarAlgHom_tensorMap`: naturality in the C*-algebras.
* `TauCeti.MinTensorProduct.assoc_tensorMap`: compatibility with the associators.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A A' A'' B B' B'' : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A']
  [Ring A''] [StarRing A''] [Algebra ℂ A''] [StarModule ℂ A'']
  [CStarAlgebra B] [CStarAlgebra B'] [CStarAlgebra B'']

/-- The unital star homomorphism `A ⊗[ℂ] A' → B ⊗min B'`, `a ⊗ a' ↦ f a ⊗ g a'`, induced by unital
star homomorphisms `f` and `g` from star algebras into C*-algebras. -/
def tensorMap (f : A →⋆ₐ[ℂ] B) (g : A' →⋆ₐ[ℂ] B') : A ⊗[ℂ] A' →⋆ₐ[ℂ] MinTensorProduct B B' where
  __ := (ofStarAlgHom (minCStarTensorNorm B B')).toNonUnitalStarAlgHom.comp
    (Algebra.TensorProduct.mapNonUnitalStarAlgHom f.toNonUnitalStarAlgHom g.toNonUnitalStarAlgHom)
  map_one' := by
    simp [Algebra.TensorProduct.one_def, Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul]

/-- On elementary tensors, `tensorMap f g` is `a ⊗ a' ↦ f a ⊗ g a'`. -/
@[simp]
theorem tensorMap_tmul (f : A →⋆ₐ[ℂ] B) (g : A' →⋆ₐ[ℂ] B') (a : A) (a' : A') :
    tensorMap f g (a ⊗ₜ[ℂ] a') = CStarTensorProduct.of (minCStarTensorNorm B B') (f a ⊗ₜ g a') := by
  simp [tensorMap, Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom]

/-- If `f` and `g` have dense range, then so does `tensorMap f g`. -/
theorem denseRange_tensorMap {f : A →⋆ₐ[ℂ] B} {g : A' →⋆ₐ[ℂ] B'} (hf : DenseRange f)
    (hg : DenseRange g) : DenseRange (tensorMap f g) := by
  let R := LinearMap.range (tensorMap f g : A ⊗[ℂ] A' →ₗ[ℂ] MinTensorProduct B B')
  exact apply_mem_of_forall_tmul_mem (minCStarTensorNorm_tmul_le (A := B) (B := B'))
    (ContinuousLinearMap.id ℂ _) R.isClosed_topologicalClosure
    (hf.mono Submodule.subset_span) (hg.mono Submodule.subset_span)
    (by rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
        exact R.le_topologicalClosure ⟨a ⊗ₜ[ℂ] a', by simp⟩)

/-- Precomposing `tensorMap` with a tensor product of linear maps `S` and `T` gives `tensorMap` of
the composites, when these are star homomorphisms `f'` and `g'`. The maps `S` and `T` need not be
multiplicative, so this applies to the counit and coproduct of a coalgebra. -/
theorem tensorMap_map {C C' : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
    [Ring C'] [StarRing C'] [Algebra ℂ C'] [StarModule ℂ C'] {f : C →⋆ₐ[ℂ] B} {g : C' →⋆ₐ[ℂ] B'}
    {S : A →ₗ[ℂ] C} {T : A' →ₗ[ℂ] C'} {f' : A →⋆ₐ[ℂ] B} {g' : A' →⋆ₐ[ℂ] B'}
    (hf : ∀ a, f (S a) = f' a) (hg : ∀ a, g (T a) = g' a) (x : A ⊗[ℂ] A') :
    tensorMap f g (TensorProduct.map S T x) = tensorMap f' g' x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a a' => simp [hf, hg]

/-- Naturality of `tensorMap` in the C*-algebras. -/
theorem mapStarAlgHom_tensorMap {C C' : Type*} [CStarAlgebra C] [CStarAlgebra C']
    (φ : B →⋆ₐ[ℂ] C) (ψ : B' →⋆ₐ[ℂ] C') (f : A →⋆ₐ[ℂ] B) (g : A' →⋆ₐ[ℂ] B') (x : A ⊗[ℂ] A') :
    mapStarAlgHom φ ψ (tensorMap f g x) = tensorMap (φ.comp f) (ψ.comp g) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a a' => simp

/-- The associator of the minimal tensor product extends the algebraic associator along
`tensorMap`. -/
theorem assoc_tensorMap (f : A →⋆ₐ[ℂ] B) (g : A' →⋆ₐ[ℂ] B') (h : A'' →⋆ₐ[ℂ] B'')
    (x : (A ⊗[ℂ] A') ⊗[ℂ] A'') :
    assoc B B' B'' (tensorMap (tensorMap f g) h x) =
      tensorMap f (tensorMap g h) (TensorProduct.assoc ℂ A A' A'' x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b => simp

end TauCeti.MinTensorProduct
