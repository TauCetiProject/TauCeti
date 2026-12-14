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

For finite bases, the tensor product of the two invariant submodules injects into the
ambient tensor product. Its image consists of tensors invariant under independent
permutations of the two words. This criterion lets ambient constructions factor through
the tensor product of the symmetric tensors.
-/

public section

open Module PiTensorProduct TensorPower
open scoped TensorProduct

private theorem apply_surjInv_ofFn {κ X : Type*} {n : ℕ} (f : (Fin n → κ) → X)
    (hf : ∀ σ : Equiv.Perm (Fin n), ∀ v, f (v ∘ σ) = f v) (v : Fin n → κ) :
    f (Function.surjInv Sym.ofFn_surjective (Sym.ofFn v)) = f v := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp
    (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn v))
  exact (hf σ (Function.surjInv Sym.ofFn_surjective (Sym.ofFn v))).symm.trans (congrArg f hσ)

namespace Module.Basis

variable {R M κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

private noncomputable def symmetricTensorsRead (b : Basis κ R M) :
    symmetricTensors R M n →ₗ[R] (Sym κ n → R) where
  toFun x s := (Basis.piTensorProduct (fun _ : Fin n ↦ b)).repr (x : ⨂[R]^n M)
    (Function.surjInv Sym.ofFn_surjective s)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem symmetricTensorsRead_ofFn (b : Basis κ R M)
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    symmetricTensorsRead b x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  simpa only [symmetricTensorsRead, LinearMap.coe_mk, AddHom.coe_mk] using
    apply_surjInv_ofFn _ ((mem_symmetricTensors_iff_repr b).mp x.property) v

private noncomputable def symmetricTensorsWrite (b : Basis κ R M) [Finite κ] :
    (Sym κ n → R) →ₗ[R] symmetricTensors R M n := by
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let expand : (Sym κ n → R) →ₗ[R] ((Fin n → κ) → R) :=
    { toFun := fun c v ↦ c (Sym.ofFn v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let write := B.equivFun.symm.toLinearMap ∘ₗ expand
  refine write.codRestrict _ fun c ↦ (mem_symmetricTensors_iff_repr b).mpr fun σ v ↦ ?_
  change B.repr (write c) (v ∘ σ) = B.repr (write c) v
  simp [write, ← Basis.equivFun_apply, expand, Sym.ofFn_comp_perm]

private theorem symmetricTensorsWrite_repr (b : Basis κ R M) [Finite κ]
    (c : Sym κ n → R) (v : Fin n → κ) :
    (Basis.piTensorProduct (fun _ ↦ b)).repr
      (symmetricTensorsWrite b c : ⨂[R]^n M) v = c (Sym.ofFn v) := by
  simp [symmetricTensorsWrite, ← Basis.equivFun_apply]

/-- A symmetric tensor is determined by one coordinate for each multiset of basis letters. -/
private noncomputable def symmetricTensorsEquivFun (b : Basis κ R M) [Finite κ] :
    symmetricTensors R M n ≃ₗ[R] (Sym κ n → R) :=
  LinearEquiv.ofLinearMap (symmetricTensorsRead b) (symmetricTensorsWrite b)
    (LinearMap.ext fun c ↦ funext fun s ↦ by
      obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
      rw [LinearMap.comp_apply, LinearMap.id_apply, symmetricTensorsRead_ofFn,
        symmetricTensorsWrite_repr])
    (LinearMap.ext fun x ↦ Subtype.ext <| (Basis.piTensorProduct fun _ ↦ b).ext_elem fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, symmetricTensorsWrite_repr,
        symmetricTensorsRead_ofFn])

private theorem symmetricTensorsEquivFun_apply (b : Basis κ R M) [Finite κ]
    (x : TensorPower.symmetricTensors R M n) (s : Sym κ n) :
    b.symmetricTensorsEquivFun x s = symmetricTensorsRead b x s := by
  rw [symmetricTensorsEquivFun, LinearEquiv.coe_ofLinearMap]

/-- The multiset basis of the symmetric tensors, with coefficient one on each word of the
given multiset. -/
noncomputable def symmetricTensors (b : Basis κ R M) [Finite κ] (n : ℕ) :
    Basis (Sym κ n) R (TensorPower.symmetricTensors R M n) := by
  classical
  letI := Fintype.ofFinite κ
  exact Basis.ofEquivFun b.symmetricTensorsEquivFun

/-- Read a multiset coordinate of an invariant tensor at any word representing it. -/
@[simp]
theorem symmetricTensors_repr_ofFn (b : Basis κ R M) [Finite κ]
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    (b.symmetricTensors n).repr x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  classical
  let := Fintype.ofFinite κ
  rw [symmetricTensors, Basis.ofEquivFun_repr_apply, symmetricTensorsEquivFun_apply,
    symmetricTensorsRead_ofFn]

/-- The word coordinate of a multiset basis vector is its indicator function. -/
@[simp]
theorem piTensorProduct_repr_coe_symmetricTensors (b : Basis κ R M) [Finite κ] [DecidableEq κ]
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
    simp [Basis.tensorProduct_repr_tmul_apply]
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
    change B.repr z (u (Sym.ofFn s), v (Sym.ofFn t)) = B.repr z (s, t)
    rw [apply_surjInv_ofFn (fun s' ↦ B.repr z (s', v (Sym.ofFn t)))
      (fun σ s' ↦ by simpa using h s' (v (Sym.ofFn t)) σ (Equiv.refl _)),
      apply_surjInv_ofFn (fun t' ↦ B.repr z (s, t'))
        (fun τ t' ↦ by simpa using h s t' (Equiv.refl _) τ)]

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
