/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Word coordinates for symmetric tensors

A basis of the coefficient module gives a basis of the symmetric tensors indexed by multisets.
Each basis vector has coefficient one on every word in its multiset and zero elsewhere.

The tensor product of the two invariant submodules injects into the
ambient tensor product. Its image consists of tensors invariant under independent
permutations of the two words. This criterion lets ambient constructions factor through
the tensor product of the symmetric tensors.
-/

public section

open Module PiTensorProduct TensorPower
open scoped TensorProduct

namespace Module.Basis

variable {R M κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

private theorem finite_fiber_ofFn (s : Sym κ n) :
    (Sym.ofFn ⁻¹' {s}).Finite := by
  obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
  refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦ v ∘ σ)).subset ?_
  intro w hw
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Set.mem_singleton_iff.mp hw).symm
  exact ⟨σ, hσ⟩

private noncomputable def symmetricTensorsRead (b : Basis κ R M) :
    symmetricTensors R M n →ₗ[R] (Sym κ n →₀ R) where
  toFun x := Finsupp.comapDomain (Function.surjInv Sym.ofFn_surjective)
    ((Basis.piTensorProduct (fun _ : Fin n ↦ b)).repr (x : ⨂[R]^n M))
    (Function.injective_surjInv Sym.ofFn_surjective).injOn
  map_add' := by intros; ext; simp [Finsupp.comapDomain_apply]
  map_smul' := by intros; ext; simp [Finsupp.comapDomain_apply]

private theorem symmetricTensorsRead_ofFn (b : Basis κ R M)
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    symmetricTensorsRead b x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  simpa only [symmetricTensorsRead, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.comapDomain_apply] using
    Sym.apply_surjInv_ofFn _ ((mem_symmetricTensors_iff_repr b).mp x.property) v

private noncomputable def symmetricTensorsWrite (b : Basis κ R M) :
    (Sym κ n →₀ R) →ₗ[R] symmetricTensors R M n := by
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let expand : (Sym κ n →₀ R) →ₗ[R] ((Fin n → κ) →₀ R) :=
    { toFun := fun c ↦
        let h := c.hasFiniteSupport.preimage' fun s _ ↦ finite_fiber_ofFn s
        Finsupp.onFinset h.toFinset (c ∘ Sym.ofFn) fun w hw ↦ h.mem_toFinset.mpr hw
      map_add' := by intros; ext; simp [Finsupp.onFinset_apply]
      map_smul' := by intros; ext; simp [Finsupp.onFinset_apply] }
  let write := B.repr.symm.toLinearMap ∘ₗ expand
  refine write.codRestrict _ fun c ↦ (mem_symmetricTensors_iff_repr b).mpr fun σ v ↦ ?_
  simp [B, write, expand, Finsupp.onFinset_apply, Sym.ofFn_comp_perm]

private theorem symmetricTensorsWrite_repr (b : Basis κ R M)
    (c : Sym κ n →₀ R) (v : Fin n → κ) :
    (Basis.piTensorProduct (fun _ ↦ b)).repr
      (symmetricTensorsWrite b c : ⨂[R]^n M) v = c (Sym.ofFn v) := by
  simp [symmetricTensorsWrite, Finsupp.onFinset_apply]

/-- The multiset basis of the symmetric tensors, with coefficient one on each word of the
given multiset. -/
noncomputable def symmetricTensors (b : Basis κ R M) (n : ℕ) :
    Basis (Sym κ n) R (TensorPower.symmetricTensors R M n) :=
  Basis.ofRepr <| LinearEquiv.ofLinearMap (symmetricTensorsRead b) (symmetricTensorsWrite b)
    (LinearMap.ext fun c ↦ Finsupp.ext fun s ↦ by
      obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
      rw [LinearMap.comp_apply, LinearMap.id_apply, symmetricTensorsRead_ofFn,
        symmetricTensorsWrite_repr])
    (LinearMap.ext fun x ↦ Subtype.ext <| (Basis.piTensorProduct fun _ ↦ b).ext_elem fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, symmetricTensorsWrite_repr,
        symmetricTensorsRead_ofFn])

/-- Read a multiset coordinate of an invariant tensor at any word representing it. -/
@[simp]
theorem symmetricTensors_repr_ofFn (b : Basis κ R M)
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    (b.symmetricTensors n).repr x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  exact symmetricTensorsRead_ofFn b x v

/-- The word coordinate of a multiset basis vector is its indicator function. -/
@[simp]
theorem piTensorProduct_repr_coe_symmetricTensors (b : Basis κ R M) [DecidableEq κ]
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
@[simp]
theorem repr_map_symmetricTensors_subtype (b : Basis κ R M) (c : Basis ι R N)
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

/-- For free modules, the tensor of the inclusions of the invariant submodules
is injective. -/
theorem map_symmetricTensors_subtype_injective (b : Basis κ R M) (c : Basis ι R N) :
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
    (z : (⨂[R]^m M) ⊗[R] (⨂[R]^n N)) :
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
    let hu := Sym.ofFn_surjective (α := κ) (n := m)
    let hv := Sym.ofFn_surjective (α := ι) (n := n)
    let u := Function.surjInv hu
    let v := Function.surjInv hv
    let uv : Sym κ m × Sym ι n → (Fin m → κ) × (Fin n → ι) := Prod.map u v
    have huv : Function.Injective uv :=
      (Function.injective_surjInv hu).prodMap (Function.injective_surjInv hv)
    refine ⟨C.repr.symm (Finsupp.comapDomain uv (B.repr z) huv.injOn), ?_⟩
    apply B.ext_elem
    rintro ⟨s, t⟩
    rw [repr_map_symmetricTensors_subtype b c]
    -- Fold the tensor basis back into C to cancel repr against its inverse.
    change C.repr (C.repr.symm _) _ = _
    simp only [LinearEquiv.apply_symm_apply, Finsupp.comapDomain_apply, uv, Prod.map_apply]
    rw [Sym.apply_surjInv_ofFn (fun s' ↦ B.repr z (s', v (Sym.ofFn t)))
      (fun σ s' ↦ by simpa using h s' (v (Sym.ofFn t)) σ (Equiv.refl _)),
      Sym.apply_surjInv_ofFn (fun t' ↦ B.repr z (s, t'))
        (fun τ t' ↦ by simpa using h s t' (Equiv.refl _) τ)]

/-- Reindexing each tensor factor reindexes the corresponding word coordinate. -/
@[simp]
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

/-- The tensor of the invariant submodules consists of tensors fixed by independent
reindexings of the two factors. -/
theorem mem_range_map_symmetricTensors_subtype_iff_reindex (b : Basis κ R M) (c : Basis ι R N)
    (z : (⨂[R]^m M) ⊗[R] (⨂[R]^n N)) :
    z ∈ LinearMap.range (TensorProduct.map (symmetricTensors R M m).subtype
      (symmetricTensors R N n).subtype) ↔
    ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ N) τ).toLinearMap z = z := by
  rw [mem_range_map_symmetricTensors_subtype_iff b c]
  let B := (Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ c)
  refine ⟨fun h σ τ ↦ B.ext_elem ?_, fun h v w σ τ ↦ ?_⟩
  · rintro ⟨v, w⟩
    simpa only [B, repr_map_reindex_tensorPower] using h v w σ τ
  · rw [← repr_map_reindex_tensorPower b c, h]

end TensorPower
