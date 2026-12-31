/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Detecting subcomodules on geometric points

Let `C` be a reduced commutative algebra of finite type over a field `k`, equipped with a
coalgebra structure, and let `M` be a right `C`-comodule. A `k`-submodule `N` of `M` is a
subcomodule if its scalar extension is
preserved by every point of `C` valued in an algebraically closed extension of `k`.

The substantive direction is descent from pointwise stability. For `m ∈ N`, apply the quotient
map `M ⟶ M/N` to `coact m`. Every coordinate of the resulting tensor vanishes at every
geometric point, because the corresponding point action preserves the scalar extension of `N`.
Reduced finite-type point separation makes every coordinate zero. Right exactness of tensor
product then identifies `coact m` with a tensor in `N ⊗ C`.

For example, `TauCeti.HopfIdeal.IsNormal.weightSpaceOneSubcomodule` uses
`TauCeti.Subcomodule.ofEndOfPointStable` to show that the invariants of a normal closed subgroup
form a subcomodule of the ambient representation.

## Main declarations

* `Submodule.coact_mem_range_of_forall_endOfPoint_tmul_mem_baseChange`: pointwise
  stability implies the tensor-product stability condition defining a subcomodule.
* `TauCeti.Subcomodule.ofEndOfPointStable`: promote a point-stable submodule to a subcomodule.
* `Submodule.endOfPoint_one_tmul_mem_baseChange_iff`: whether a point sends `1 ⊗ m` into the
  scalar extension of a submodule, in terms of the coaction of `m`.
* `TauCeti.Subcomodule.endOfPoint_mapsTo_baseChange`: every algebra-valued point preserves
  the scalar extension of a subcomodule.
* `Submodule.endOfPoint_one_tmul_mem_span_image`: for a comodule over a scalar extension
  `A ⊗[R] C`, a point that takes values in a subalgebra `B` on `C` sends `1 ⊗ m` into the `B`-span
  of an `R`-submodule `W` if the restricted coaction of `m` comes from `W ⊗[R] C`.
* `TauCeti.Subcomodule.mapsTo_endOfPoint_span_image`: such a point preserves the `B`-span of every
  `C`-subcomodule.
* `TauCeti.Subcomodule.lid_rTensor_endOfPoint_mem`: contracting the action of an
  algebra-valued point against a linear functional preserves every subcomodule.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.2.
-/

public section

open scoped TensorProduct

universe u v w x

noncomputable section

namespace Submodule

open TauCeti

variable {k : Type u} {C : Type v} {M : Type w} {K : Type x}
variable [Field k] [CommRing C] [Algebra k C] [Coalgebra k C]
variable [Algebra.FiniteType k C] [IsReduced C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]
variable [Field K] [Algebra k K] [IsAlgClosed K]

/-- If every geometric point preserves the scalar extension of a submodule, the coaction of
each element of that submodule belongs to its tensor product with the coefficient coalgebra.

It is enough to test the pure tensors `1 ⊗ m`: the point action is linear over the value field,
so this is equivalent to preservation of the whole scalar-extended submodule. -/
theorem coact_mem_range_of_forall_endOfPoint_tmul_mem_baseChange
    (N : Submodule k M)
    (hN : ∀ (g : C →ₐ[k] K) {m : M}, m ∈ N →
      Comodule.endOfPoint M g (1 ⊗ₜ[k] m) ∈ N.baseChange K)
    {m : M} (hm : m ∈ N) :
    Comodule.coact (R := k) (C := C) (M := M) m ∈
      LinearMap.range (TensorProduct.map N.subtype (LinearMap.id : C →ₗ[k] C)) := by
  rw [N.coact_mem_range_iff_forall_matrixCoefficient_eq_zero]
  intro ψ
  apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := K)
  intro g
  rw [map_zero]
  exact N.apply_matrixCoefficient_comp_mkQ_eq_zero_of_endOfPoint_mem_baseChange g (hN g hm) ψ

end Submodule

namespace TauCeti

namespace Subcomodule

section Preservation

variable {R : Type u} {C : Type v} {M : Type w} {A : Type x}
variable [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [CommSemiring A] [Algebra R A]

/-- A point `g` sends `1 ⊗ m` into the scalar extension of a submodule `N` exactly when applying
`g` to the coefficients of the coaction of `m` gives an element of the image of `N ⊗ A`. -/
theorem _root_.Submodule.endOfPoint_one_tmul_mem_baseChange_iff (N : Submodule R M)
    (g : C →ₐ[R] A) {m : M} :
    Comodule.endOfPoint M g (1 ⊗ₜ[R] m) ∈ N.baseChange A ↔
      TensorProduct.map LinearMap.id g.toLinearMap (Comodule.coact (R := R) (C := C) m) ∈
        LinearMap.range (TensorProduct.map N.subtype (LinearMap.id : A →ₗ[R] A)) := by
  simp only [Submodule.baseChange, Comodule.endOfPoint_tmul, one_smul, LinearMap.mem_range,
    (TensorProduct.comm R N A).surjective.exists]
  refine exists_congr fun t ↦ ?_
  rw [← (TensorProduct.comm R M A).injective.eq_iff, ← TensorProduct.map_comm,
    LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def, LinearMap.lTensor_def]

/-- Every algebra-valued point preserves the scalar extension of a subcomodule. -/
theorem endOfPoint_tmul_mem_baseChange (N : Subcomodule R C M) (g : C →ₐ[R] A)
    (a : A) {m : M} (hm : m ∈ N) :
    Comodule.endOfPoint M g (a ⊗ₜ[R] m) ∈ N.toSubmodule.baseChange A := by
  obtain ⟨t, ht⟩ : Comodule.coact (R := R) (C := C) m ∈
      LinearMap.range (TensorProduct.map N.toSubmodule.subtype LinearMap.id) := N.coact_mem hm
  have h := (N.toSubmodule.endOfPoint_one_tmul_mem_baseChange_iff g (m := m)).mpr
    ⟨TensorProduct.map LinearMap.id g.toLinearMap t, by
      simp only [← ht, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]⟩
  simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    Submodule.smul_mem _ a h

/-- Every algebra-valued point maps the scalar extension of a subcomodule into itself. -/
theorem endOfPoint_mapsTo_baseChange (N : Subcomodule R C M) (g : C →ₐ[R] A) :
    Set.MapsTo (Comodule.endOfPoint M g) (N.toSubmodule.baseChange A)
      (N.toSubmodule.baseChange A) := by
  intro x hx
  rw [Submodule.baseChange] at hx
  obtain ⟨t, rfl⟩ := hx
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
      rw [map_add, map_add]
      exact (N.toSubmodule.baseChange A).add_mem hs ht
  | tmul a m =>
      rw [LinearMap.baseChange_tmul]
      exact N.endOfPoint_tmul_mem_baseChange g a m.property

/-- Contracting the action of an algebra-valued point against a linear functional on the value
algebra preserves every subcomodule. -/
theorem lid_rTensor_endOfPoint_mem (N : Subcomodule R C M) (g : C →ₐ[R] A) (ψ : A →ₗ[R] R)
    {m : M} (hm : m ∈ N) :
    TensorProduct.lid R M (LinearMap.rTensor M ψ (Comodule.endOfPoint M g (1 ⊗ₜ m))) ∈ N :=
  N.toSubmodule.lid_rTensor_mem_of_mem_baseChange ψ (N.endOfPoint_tmul_mem_baseChange g 1 hm)

end Preservation

section RestrictScalars

variable {R A C M L : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring C] [Algebra R C] [Coalgebra R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M]
  [CommSemiring L] [Algebra A L] [Algebra R L]

/-- Let `M` be a comodule over `A ⊗[R] C`, and `y` a point of `A ⊗[R] C` with values in a
commutative `A`-algebra `L`, whose values on `C` lie in an `R`-subalgebra `B` of `L`. If the
restricted coaction of `m` comes from `W ⊗[R] C` for an `R`-submodule `W` of `M`, then `y` sends
`1 ⊗ m` into the `B`-span of the elements `1 ⊗ w` with `w ∈ W`. -/
theorem _root_.Submodule.endOfPoint_one_tmul_mem_span_image (W : Submodule R M)
    (B : Subalgebra R L) {y : A ⊗[R] C →ₐ[A] L} (hy : ∀ c : C, y (1 ⊗ₜ[R] c) ∈ B) {m : M}
    (hm : Comodule.restrictScalarsCoact (R := R) (A := A) (C := C) m ∈
      LinearMap.range (W.subtype.rTensor C)) :
    Comodule.endOfPoint M y (1 ⊗ₜ[A] m) ∈
      Submodule.span B (TensorProduct.mk A L M 1 '' W) := by
  obtain ⟨t, ht⟩ := hm
  rw [Comodule.restrictScalarsCoact_apply, ← LinearEquiv.symm_apply_eq] at ht
  rw [Comodule.endOfPoint_tmul, one_smul, ← ht]
  clear ht
  induction t with
  | add s t hs ht => simpa only [map_add] using add_mem hs ht
  | tmul w c =>
    have hw : (1 : L) ⊗ₜ[A] (w : M) ∈ Submodule.span B (TensorProduct.mk A L M 1 '' W) :=
      Submodule.subset_span ⟨w, w.property, rfl⟩
    simpa [Subalgebra.smul_def, TensorProduct.smul_tmul'] using
      Submodule.smul_mem _ (⟨_, hy c⟩ : B) hw

/-- Let `M` be a comodule over `A ⊗[R] C`, and `y` a point of `A ⊗[R] C` with values in a
commutative `A`-algebra `L`, whose values on `C` lie in an `R`-subalgebra `B` of `L`. If `N` is a
`C`-subcomodule of `M`, the action of `y` on `L ⊗[A] M` preserves the `B`-span of the elements
`1 ⊗ n` with `n ∈ N`. -/
theorem mapsTo_endOfPoint_span_image
    (N : letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M); Subcomodule R C M)
    (B : Subalgebra R L) {y : A ⊗[R] C →ₐ[A] L} (hy : ∀ c : C, y (1 ⊗ₜ[R] c) ∈ B) :
    Set.MapsTo (Comodule.endOfPoint M y) (Submodule.span B (TensorProduct.mk A L M 1 '' N))
      (Submodule.span B (TensorProduct.mk A L M 1 '' N)) := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  suffices h : Submodule.span B (TensorProduct.mk A L M 1 '' N) ≤
      (Submodule.span B (TensorProduct.mk A L M 1 '' N)).comap
        ((Comodule.endOfPoint M y).restrictScalars B) from h
  rw [Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  have h := N.coact_mem hm
  rw [Comodule.restrictScalars_coact, ← toSubmodule_carrier, ← LinearMap.rTensor_def] at h
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, ← coe_toSubmodule]
  exact N.toSubmodule.endOfPoint_one_tmul_mem_span_image B hy h

end RestrictScalars

variable {k : Type u} {C : Type v} {M : Type w} {K : Type x}
variable [Field k] [CommRing C] [Algebra k C] [Coalgebra k C]
variable [Algebra.FiniteType k C] [IsReduced C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]
variable [Field K] [Algebra k K] [IsAlgClosed K]

/-- Promote a submodule whose scalar extension is preserved by every geometric point to a
subcomodule. -/
def ofEndOfPointStable (N : Submodule k M)
    (hN : ∀ (g : C →ₐ[k] K) {m : M}, m ∈ N →
      Comodule.endOfPoint M g (1 ⊗ₜ[k] m) ∈ N.baseChange K) :
    Subcomodule k C M :=
  ofSubmodule N
    (fun _ hm ↦
      Submodule.coact_mem_range_of_forall_endOfPoint_tmul_mem_baseChange N hN hm)

/-- The point-stable subcomodule has the prescribed underlying submodule. -/
@[simp]
theorem ofEndOfPointStable_toSubmodule (N : Submodule k M)
    (hN : ∀ (g : C →ₐ[k] K) {m : M}, m ∈ N →
      Comodule.endOfPoint M g (1 ⊗ₜ[k] m) ∈ N.baseChange K) :
    (ofEndOfPointStable N hN).toSubmodule = N :=
  (rfl)

/-- Membership in the point-stable subcomodule is membership in the prescribed submodule. -/
@[simp]
theorem mem_ofEndOfPointStable (N : Submodule k M)
    (hN : ∀ (g : C →ₐ[k] K) {m : M}, m ∈ N →
      Comodule.endOfPoint M g (1 ⊗ₜ[k] m) ∈ N.baseChange K) {m : M} :
    m ∈ ofEndOfPointStable N hN ↔ m ∈ N :=
  Iff.rfl

end Subcomodule

end TauCeti

end
