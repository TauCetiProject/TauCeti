/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Word coordinates for symmetric tensors

A basis of the coefficient module gives a basis of the symmetric tensors indexed by multisets.
Each basis vector has coefficient one on every word in its multiset and zero elsewhere.
-/

public section

open Module PiTensorProduct TensorPower
open scoped TensorProduct

namespace Module.Basis

variable {R M κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-- A symmetric tensor is determined by one coordinate for each multiset of basis letters. -/
private noncomputable def symmetricTensorsEquivFun (b : Basis κ R M) [Finite κ] :
    symmetricTensors R M n ≃ₗ[R] (Sym κ n → R) := by
  classical
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let w := Function.surjInv (Sym.ofFn_surjective (α := κ) (n := n))
  have hw : ∀ s, Sym.ofFn (w s) = s := Function.surjInv_eq _
  let read : symmetricTensors R M n →ₗ[R] (Sym κ n → R) :=
    { toFun := fun x s ↦ B.equivFun x (w s)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let expand : (Sym κ n → R) →ₗ[R] ((Fin n → κ) → R) :=
    { toFun := fun c v ↦ c (Sym.ofFn v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let write := B.equivFun.symm.toLinearMap ∘ₗ expand
  have hwrite (c : Sym κ n → R) (v : Fin n → κ) : B.repr (write c) v = c (Sym.ofFn v) := by
    rw [← B.equivFun_apply]
    exact congrFun (B.equivFun.apply_symm_apply (expand c)) v
  let writeSym := write.codRestrict (symmetricTensors R M n) fun c ↦ by
    refine (mem_symmetricTensors_iff_repr b).mpr fun σ v ↦ ?_
    rw [hwrite _ (v ∘ σ), hwrite _ v, Sym.ofFn_comp_perm]
  refine LinearEquiv.ofLinearMap read writeSym ?_ ?_
  · apply LinearMap.ext
    intro c
    funext s
    have he : B.equivFun (write c) (w s) = c s := by
      simp only [Basis.equivFun_apply, hwrite, hw]
    exact he
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply B.ext_elem
    intro v
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    -- The choice of a representative word is immaterial on invariant tensors.
    have h := (mem_symmetricTensors_iff_repr b).mp x.property
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (hw (Sym.ofFn v))
    have he := h σ (w (Sym.ofFn v))
    rw [hσ] at he
    exact (hwrite (read x) v).trans ((congrFun (B.equivFun_apply _) _).trans he.symm)

/-- The multiset basis of the symmetric tensors, with coefficient one on each word of the
given multiset. -/
noncomputable def symmetricTensors (b : Basis κ R M) [Finite κ] (n : ℕ) :
    Basis (Sym κ n) R (TensorPower.symmetricTensors R M n) := by
  classical
  letI := Fintype.ofFinite κ
  exact Basis.ofEquivFun b.symmetricTensorsEquivFun

/-- Read a multiset coordinate of an invariant tensor at any word representing it. -/
theorem symmetricTensors_repr_ofFn (b : Basis κ R M) [Finite κ]
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    (b.symmetricTensors n).repr x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  classical
  let := Fintype.ofFinite κ
  rw [symmetricTensors, Basis.ofEquivFun_repr_apply]
  let w := Function.surjInv (Sym.ofFn_surjective (α := κ) (n := n)) (Sym.ofFn v)
  have hw : Sym.ofFn w = Sym.ofFn v := Function.surjInv_eq _ _
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hw
  have h := (mem_symmetricTensors_iff_repr b).mp x.property σ w
  rw [hσ] at h
  -- The forward equivalence reads the coordinate at the chosen word.
  exact (congrFun (Basis.equivFun_apply (Basis.piTensorProduct fun _ : Fin n ↦ b) _) _).trans h.symm

/-- The word coordinate of a multiset basis vector is its indicator function. -/
@[simp]
theorem repr_symmetricTensors_apply (b : Basis κ R M) [Finite κ] [DecidableEq κ]
    (s : Sym κ n) (v : Fin n → κ) :
    (Basis.piTensorProduct (fun _ ↦ b)).repr (↑(b.symmetricTensors n s) : ⨂[R]^n M) v =
      if s = Sym.ofFn v then 1 else 0 := by
  classical
  rw [← symmetricTensors_repr_ofFn, Basis.repr_self, Finsupp.single_apply]

end Module.Basis

namespace TensorPower

variable {R M N κ ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {m n : ℕ}

/-- In the tensor of the ambient word bases, the inclusion of the tensor of the invariant
submodules reads the coefficient at the pair of underlying multisets. -/
theorem repr_map_symmetricTensors_subtype (b : Basis κ R M) (c : Basis ι R N)
    [Finite κ] [Finite ι]
    (x : symmetricTensors R M m ⊗[R] symmetricTensors R N n)
    (v : Fin m → κ) (w : Fin n → ι) :
    ((Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ c)).repr
        (TensorProduct.map (symmetricTensors R M m).subtype
          (symmetricTensors R N n).subtype x) (v, w) =
      ((b.symmetricTensors m).tensorProduct (c.symmetricTensors n)).repr x
        (Sym.ofFn v, Sym.ofFn w) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp [Basis.tensorProduct_repr_tmul_apply, Basis.symmetricTensors_repr_ofFn]
  | add x y hx hy => simp [hx, hy]

/-- For modules with finite bases, the tensor of the inclusions of the invariant submodules
is injective. -/
theorem map_symmetricTensors_subtype_injective (b : Basis κ R M) (c : Basis ι R N)
    [Finite κ] [Finite ι] :
    Function.Injective (TensorProduct.map (symmetricTensors R M m).subtype
      (symmetricTensors R N n).subtype) := by
  intro x y h
  apply ((b.symmetricTensors m).tensorProduct (c.symmetricTensors n)).ext_elem
  rintro ⟨s, t⟩
  obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨w, rfl⟩ := Sym.ofFn_surjective t
  rw [← repr_map_symmetricTensors_subtype b c, h, repr_map_symmetricTensors_subtype b c]

/-- A tensor belongs to the tensor product of the two invariant submodules exactly when
its word coordinates are constant under independent permutations in the two words. -/
theorem mem_range_map_symmetricTensors_subtype_iff (b : Basis κ R M) (c : Basis ι R N)
    [Finite κ] [Finite ι] (z : (⨂[R]^m M) ⊗[R] (⨂[R]^n N)) :
    z ∈ LinearMap.range (TensorProduct.map (symmetricTensors R M m).subtype
      (symmetricTensors R N n).subtype) ↔
    let B := (Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
      (Basis.piTensorProduct fun _ : Fin n ↦ c)
    ∀ (v : Fin m → κ) (w : Fin n → ι) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      B.repr z (v ∘ σ, w ∘ τ) = B.repr z (v, w) := by
  classical
  let B := (Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ c)
  let C := (b.symmetricTensors m).tensorProduct (c.symmetricTensors n)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    dsimp only
    intro v w σ τ
    simp only [repr_map_symmetricTensors_subtype b c, Sym.ofFn_comp_perm]
  · intro h
    let u := Function.surjInv (Sym.ofFn_surjective (α := κ) (n := m))
    let v := Function.surjInv (Sym.ofFn_surjective (α := ι) (n := n))
    refine ⟨C.equivFun.symm (fun p ↦ B.repr z (u p.1, v p.2)), ?_⟩
    apply B.ext_elem
    rintro ⟨s, t⟩
    rw [repr_map_symmetricTensors_subtype b c, ← C.equivFun_apply]
    simp only [LinearEquiv.apply_symm_apply]
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp
      (Function.surjInv_eq (Sym.ofFn_surjective (α := κ) (n := m)) (Sym.ofFn s))
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp
      (Function.surjInv_eq (Sym.ofFn_surjective (α := ι) (n := n)) (Sym.ofFn t))
    have hs : u (Sym.ofFn s) ∘ σ = s := hσ
    have ht : v (Sym.ofFn t) ∘ τ = t := hτ
    have he := h (u (Sym.ofFn s)) (v (Sym.ofFn t)) σ τ
    rw [hs, ht] at he
    exact he.symm

/-- Reindexing each tensor factor reindexes the corresponding word coordinate. -/
theorem repr_map_reindex_tensorPower (b : Basis κ R M) (c : Basis ι R N)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (z : (⨂[R]^m M) ⊗[R] (⨂[R]^n N)) (v : Fin m → κ) (w : Fin n → ι) :
    ((Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ c)).repr
        (TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
          (reindex R (fun _ ↦ N) τ).toLinearMap z) (v, w) =
      ((Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ c)).repr z (v ∘ σ, w ∘ τ) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp [Basis.tensorProduct_repr_tmul_apply]
  | add x y hx hy => simp [hx, hy]

end TensorPower
