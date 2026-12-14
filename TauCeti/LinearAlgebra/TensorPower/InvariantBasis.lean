/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Finsupp.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Word coordinates for symmetric tensors

A basis of the coefficient module gives a basis of the symmetric tensors indexed by multisets.
Each basis vector has coefficient one on every word in its multiset and zero elsewhere.
The coordinate equivalence uses Mathlib's `Setoid.liftFinsuppEquiv` for the finite classes
of words representing the same multiset.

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

private noncomputable def symmetricTensorsRepr (b : Basis κ R M) (n : ℕ) :
    symmetricTensors R M n ≃ (Sym κ n →₀ R) := by
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let f : (Fin n → κ) → Sym κ n := Sym.ofFn
  let e := Setoid.quotientKerEquivOfSurjective f Sym.ofFn_surjective
  let lift := Setoid.liftFinsuppEquiv (β := R) (Setoid.ker f)
    (fun v ↦ Sym.finite_preimage_ofFn_singleton (f v))
  refine (B.repr.toEquiv.subtypeEquiv (p := fun x ↦ x ∈ TensorPower.symmetricTensors R M n)
    ?_).trans (lift.trans (Finsupp.equivCongrLeft e))
  intro x
  rw [mem_symmetricTensors_iff_repr b]
  refine ⟨fun h v w hvw ↦ ?_, fun h σ v ↦ h _ _ (Sym.ofFn_comp_perm σ v)⟩
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hvw
  rw [← hσ]
  exact (h σ v).symm

private theorem symmetricTensorsRepr_ofFn (b : Basis κ R M)
    (x : symmetricTensors R M n) (v : Fin n → κ) :
    symmetricTensorsRepr b n x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  have hv : (Setoid.quotientKerEquivOfSurjective Sym.ofFn Sym.ofFn_surjective)
      (Quotient.mk _ v) = Sym.ofFn v := rfl
  rw [← hv]
  simp only [symmetricTensorsRepr, Equiv.trans_apply, Finsupp.equivCongrLeft_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, Equiv.subtypeEquiv_apply,
    LinearEquiv.coe_toEquiv]
  exact Setoid.liftFinsuppEquiv_apply_mk (s := Setoid.ker Sym.ofFn)
    (fun w ↦ Sym.finite_preimage_ofFn_singleton (Sym.ofFn w)) _ v

/-- The multiset basis of the symmetric tensors, with coefficient one on each word of the
given multiset. -/
noncomputable def symmetricTensors (b : Basis κ R M) (n : ℕ) :
    Basis (Sym κ n) R (TensorPower.symmetricTensors R M n) :=
  Basis.ofRepr
    { toEquiv := symmetricTensorsRepr b n
      map_add' := by
        intro x y
        ext s
        obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
        simp [symmetricTensorsRepr_ofFn]
      map_smul' := by
        intro r x
        ext s
        obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
        simp [symmetricTensorsRepr_ofFn] }

/-- Read a multiset coordinate of an invariant tensor at any word representing it. -/
@[simp]
theorem symmetricTensors_repr_ofFn (b : Basis κ R M)
    (x : TensorPower.symmetricTensors R M n) (v : Fin n → κ) :
    (b.symmetricTensors n).repr x (Sym.ofFn v) =
      (Basis.piTensorProduct (fun _ ↦ b)).repr (x : ⨂[R]^n M) v := by
  exact symmetricTensorsRepr_ofFn b x v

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
    ∀ (v : Fin m → κ) (w : Fin n → ι) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      ((Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ c)).repr z (v ∘ σ, w ∘ τ) =
      ((Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ c)).repr z (v, w) := by
  classical
  let B := (Basis.piTensorProduct fun _ : Fin m ↦ b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ c)
  let C := (b.symmetricTensors m).tensorProduct (c.symmetricTensors n)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩ v w σ τ
    simp only [repr_map_symmetricTensors_subtype b c, Sym.ofFn_comp_perm]
  · intro h
    let f : (Fin m → κ) × (Fin n → ι) → Sym κ m × Sym ι n := Prod.map Sym.ofFn Sym.ofFn
    let e := Setoid.quotientKerEquivOfSurjective f
      (Sym.ofFn_surjective.prodMap Sym.ofFn_surjective)
    have hconst (p q) (hpq : Setoid.ker f p q) : B.repr z p = B.repr z q := by
      have hpq' : f p = f q := hpq
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (congrArg Prod.fst hpq'.symm)
      obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp (congrArg Prod.snd hpq'.symm)
      exact (congrArg (B.repr z) (Prod.ext hσ hτ)).symm.trans (h q.1 q.2 σ τ)
    let coeffs := Finsupp.equivMapDomain e (Quotient.liftFinsupp (B.repr z) hconst)
    refine ⟨C.repr.symm coeffs, B.ext_elem ?_⟩
    rintro ⟨v, w⟩
    rw [repr_map_symmetricTensors_subtype b c]
    -- Fold the tensor basis back into C to cancel repr against its inverse.
    change C.repr (C.repr.symm coeffs) (Sym.ofFn v, Sym.ofFn w) = B.repr z (v, w)
    have hvw : e (Quotient.mk _ (v, w)) = (Sym.ofFn v, Sym.ofFn w) := rfl
    rw [LinearEquiv.apply_symm_apply, ← hvw, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply, Quotient.liftFinsupp_mk]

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
