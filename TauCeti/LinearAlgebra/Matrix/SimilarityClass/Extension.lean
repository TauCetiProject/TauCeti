/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.AEval
public import TauCeti.LinearAlgebra.Matrix.SimilarityClass
import TauCeti.Algebra.Module.LinearMap.End.Extension

/-!
# Similarity classes of block triangular maps and centralizers

The endomorphisms commuting with an endomorphism `g` of `V` are the `k[X]`-linear endomorphisms of
the module `Module.AEval' g`, on which `X` acts by `g`. Among the block triangular maps with given
diagonal blocks `a` and `b`, those similar to the block diagonal map `a ⊕ b` are exactly those with
the largest centralizer: any other one has a centralizer of strictly smaller dimension. This makes
the dimension of the centralizer an induction parameter for statements about similarity classes
which are tested on block triangular maps.

## Main results

* `TauCeti.SimilarityClass.ofEnd_blockTriangular_eq_or_finrank_end_lt`: a block triangular map is
  similar to its block diagonal part or has a centralizer of smaller dimension.
-/

public section

open Module Polynomial
open Module.End (blockTriangular)

namespace TauCeti.SimilarityClass

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- If the inclusion of the first block `(V, a)` in the block triangular map with blocks `a` and `b`
has a `k[X]`-linear retraction `r`, that map is similar to the block diagonal one:
`x = a ∘ s - s ∘ b` for `s w = r (0, w)`, and the shear by `s` conjugates one map to the other. -/
private theorem ofEnd_blockTriangular_eq_of_retraction {a : Module.End k V} {b : Module.End k W}
    {x : W →ₗ[k] V} (r : AEval' (blockTriangular a b x) →ₗ[k[X]] AEval' a)
    (hr : ∀ v : V, r (AEval'.of (blockTriangular a b x) (v, 0)) = AEval'.of a v) :
    ofEnd (blockTriangular a b x) = ofEnd (a.prodMap b) := by
  let g := blockTriangular a b x
  let s : W →ₗ[k] V := (AEval'.of a).symm.toLinearMap ∘ₗ r.restrictScalars k ∘ₗ
    (AEval'.of g).toLinearMap ∘ₗ LinearMap.inr k V W
  have hx : a ∘ₗ s - s ∘ₗ b + 0 = x := by
    ext w
    have h₁ := congrArg (AEval'.of a).symm (r.map_smul (X : k[X]) (AEval'.of g (0, w)))
    rw [AEval'.X_smul_of, AEval'.of_symm_X_smul] at h₁
    have h₂ : g (0, w) = (x w, 0) + (0, b w) := by simp [g]
    rw [h₂, map_add, map_add, map_add, hr (x w), LinearEquiv.symm_apply_apply] at h₁
    simp [s, ← h₁]
  refine ofEnd_eq_of_apply_eq s.shear fun q ↦ ?_
  have := LinearMap.shear_blockTriangular a b s 0 q
  rw [hx] at this
  simpa [g] using this

/-- **The block diagonal map has the largest centralizer.** The block triangular map
`(v, w) ↦ (a v + x w, b w)` is similar to the block diagonal map `a ⊕ b`, or its centralizer has
strictly smaller dimension than that of `a ⊕ b`. The centralizer of `g` is the algebra of
`k[X]`-linear endomorphisms of `Module.AEval' g`. -/
theorem ofEnd_blockTriangular_eq_or_finrank_end_lt (a : Module.End k V) (b : Module.End k W)
    (x : W →ₗ[k] V) :
    ofEnd (blockTriangular a b x) = ofEnd (a.prodMap b) ∨
      finrank k (Module.End k[X] (AEval' (blockTriangular a b x))) <
        finrank k (Module.End k[X] (AEval' (a.prodMap b))) := by
  set g := blockTriangular a b x
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  let e : AEval' (a.prodMap b) ≃ₗ[k[X]] AEval' a × AEval' b :=
    LinearEquiv.ofAEval _ ((AEval'.of a).prodCongr (AEval'.of b)) fun p ↦ by
      ext <;> simp [AEval'.X_smul_of]
  let i : AEval' a →ₗ[k[X]] AEval' g :=
    LinearMap.toAEval' (LinearMap.inl k V W ∘ₗ (AEval'.of a).symm.toLinearMap) fun v ↦ by
      simp [g]
  let p : AEval' g →ₗ[k[X]] AEval' b :=
    LinearMap.toAEval' (LinearMap.snd k V W ∘ₗ (AEval'.of g).symm.toLinearMap) fun v ↦ by
      simp [g]
  have : FiniteDimensional k (AEval' a) := .equiv (AEval'.of a)
  have : FiniteDimensional k (AEval' b) := .equiv (AEval'.of b)
  have : FiniteDimensional k (AEval' g) := .equiv (AEval'.of g)
  have hi_of (v : V) : i (AEval'.of a v) = AEval'.of g (v, 0) :=
    (LinearMap.toAEval'_apply _ _ _).trans (by simp)
  have hp_of (q : V × W) : p (AEval'.of g q) = AEval'.of b q.2 :=
    (LinearMap.toAEval'_apply _ _ _).trans (by simp)
  have hi : Function.Injective i := by
    refine (AEval'.of a).surjective.forall₂.2 fun v v' h ↦ ?_
    simpa [hi_of] using h
  have hp : Function.Surjective p := (AEval'.of b).surjective.forall.2 fun w ↦
    ⟨AEval'.of g (0, w), hp_of _⟩
  have hip : Function.Exact i p := (AEval'.of g).surjective.forall.2 fun ⟨v, w⟩ ↦ by
    refine ⟨fun h ↦ ⟨AEval'.of a v, ?_⟩, ?_⟩
    · have hw : w = 0 := by simpa [hp_of] using h
      rw [hi_of, hw]
    · rintro ⟨v', h⟩
      obtain ⟨v', rfl⟩ := (AEval'.of a).surjective v'
      rw [← h, hi_of, hp_of, map_zero]
  -- As the centralizers have the same dimension, the inclusion `i` has a retraction `r`.
  obtain ⟨r, hr⟩ := LinearMap.exists_comp_eq_id_of_finrank_end_prod_le (k := k) hi hip hp <| by
    have := (e.conjAlgEquiv k).toLinearEquiv.finrank_eq
    omega
  exact ofEnd_blockTriangular_eq_of_retraction r fun v ↦ by
    rw [← hi_of]
    exact LinearMap.congr_fun hr (AEval'.of a v)

end TauCeti.SimilarityClass
