/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Semilinear extension along a ring extension

Let `K` and `L` be commutative semirings, and let `L` be a `K`-algebra.
Let `σ` be a ring automorphism of `K`, and let `τ` be a ring automorphism of `L`.
The map `τ` restricts to `σ` on `K`.
A `σ`-semilinear map `F` of a `K`-module `V` extends to the `τ`-semilinear map
`l ⊗ v ↦ τ l ⊗ F v` on `L ⊗[K] V`.

## Main definitions

* `LinearMap.semilinearBaseChangeAddHom`: the additive map `l ⊗ v ↦ τ l ⊗ F v`.
* `LinearMap.semilinearBaseChange`: the `τ`-semilinear map with the same values.

## Main results

* `LinearMap.semilinearBaseChangeAddHom_tmul`: the additive map on a pure tensor.
* `LinearMap.semilinearBaseChange_tmul`: the extension on a pure tensor.
* `LinearMap.semilinearBaseChange_comm_baseChange`: a linear map that intertwines two
  semilinear maps intertwines their extensions.
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

variable {K : Type*} [CommSemiring K] {L : Type*} [CommSemiring L] [Algebra K L]
  {V : Type*} [AddCommMonoid V] [Module K V] {W : Type*} [AddCommMonoid W] [Module K W]
  {σ : K ≃+* K}

/-- The additive map `l ⊗ v ↦ τ l ⊗ F v` on `L ⊗[K] V`.
It is the map `TensorProduct.map` of `τ`, seen as a `σ`-semilinear map, and `F`.
The hypothesis `hστ` says that `τ` restricts to `σ` on `K`. -/
noncomputable def semilinearBaseChangeAddHom (F : V →ₛₗ[(σ : K →+* K)] V)
    (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k)) :
    L ⊗[K] V →+ L ⊗[K] V :=
  let fτ : L →ₛₗ[(σ : K →+* K)] L :=
    { toFun := τ
      map_add' := map_add τ
      map_smul' := fun k l => by
        -- `Algebra.smul_def` writes each scalar action as a multiplication by `algebraMap`.
        have h1 : τ (k • l) = σ k • τ l := by
          rw [Algebra.smul_def k l, map_mul, hστ, Algebra.smul_def (σ k) (τ l)]
        exact h1 }
  (TensorProduct.map fτ F).toAddMonoidHom

/-- The value of the additive map `semilinearBaseChangeAddHom` on a pure tensor. -/
@[simp]
theorem semilinearBaseChangeAddHom_tmul (F : V →ₛₗ[(σ : K →+* K)] V)
    (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k))
    (l : L) (v : V) :
    semilinearBaseChangeAddHom F τ hστ (l ⊗ₜ[K] v) = τ l ⊗ₜ[K] F v :=
  -- Holds by definition: the value of `TensorProduct.map` on a pure tensor is definitional.
  (rfl)

/-- The extension of a `σ`-semilinear map `F` to `L ⊗[K] V`, sending `l ⊗ v`
to `τ l ⊗ F v`.
The hypothesis `hστ` says that `τ` restricts to `σ` on `K`. -/
noncomputable def semilinearBaseChange (F : V →ₛₗ[(σ : K →+* K)] V)
    (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k)) :
    L ⊗[K] V →ₛₗ[(τ : L →+* L)] L ⊗[K] V where
  toFun := semilinearBaseChangeAddHom F τ hστ
  map_add' := map_add (semilinearBaseChangeAddHom F τ hστ)
  map_smul' c t := by
    induction t using TensorProduct.inductionOn
    next l v => simp [TensorProduct.smul_tmul', map_mul]
    next x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The underlying additive map of `semilinearBaseChange`. -/
@[simp]
theorem semilinearBaseChange_apply (F : V →ₛₗ[(σ : K →+* K)] V)
    (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k))
    (t : L ⊗[K] V) :
    F.semilinearBaseChange τ hστ t = semilinearBaseChangeAddHom F τ hστ t :=
  -- Holds by definition: `semilinearBaseChange` wraps `semilinearBaseChangeAddHom`.
  (rfl)

/-- The value of the extension `semilinearBaseChange` on a pure tensor.
The lemma is not a `simp` lemma, because `semilinearBaseChange_apply` and
`semilinearBaseChangeAddHom_tmul` rewrite its left-hand side first. -/
theorem semilinearBaseChange_tmul (F : V →ₛₗ[(σ : K →+* K)] V)
    (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k))
    (l : L) (v : V) :
    F.semilinearBaseChange τ hστ (l ⊗ₜ[K] v) = τ l ⊗ₜ[K] F v := by
  rw [semilinearBaseChange_apply, semilinearBaseChangeAddHom_tmul]

/-- A linear map `f` with `f ∘ F = G ∘ f` extends to a linear map with the
same property after scalar extension to `L`. -/
theorem semilinearBaseChange_comm_baseChange (F : V →ₛₗ[(σ : K →+* K)] V)
    (G : W →ₛₗ[(σ : K →+* K)] W) (τ : L ≃+* L)
    (hστ : ∀ k : K, τ (algebraMap K L k) = algebraMap K L (σ k))
    (f : V →ₗ[K] W)
    (hf : ∀ v, f (F v) = G (f v)) (t : L ⊗[K] V) :
    (f.baseChange L) (F.semilinearBaseChange τ hστ t) =
      G.semilinearBaseChange τ hστ ((f.baseChange L) t) := by
  induction t using TensorProduct.inductionOn
  next l v => simp only [semilinearBaseChange_tmul, LinearMap.baseChange_tmul, hf]
  next x y hx hy => simp only [map_add, hx, hy]

end LinearMap

end
