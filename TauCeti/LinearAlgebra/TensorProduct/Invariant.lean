/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Invariant submodules under scalar extension

Scalar extension preserves invariant submodules over semirings. Over rings this also identifies
invariant kernels of scalar-extended quotient maps, without a flatness assumption on the
coefficient algebra.

On the scalar extension of an `O`-algebra `D`, invariance under the action of `x : O` is invariance
under left multiplication by the image of `x` in `D`
(`Submodule.mem_invtSubmodule_baseChange_lsmul_iff`).

If a submodule of `A ⊗[R] D` is stable under left multiplication by `D`, then `D` acts on the
quotient (`Submodule.quotientLmul`). For a base change `D' = R' ⊗[R] D` of algebras and an
`R'`-algebra `A`, the stable submodules of `A ⊗[R'] D'` are those of `A ⊗[R] D`
(`IsBaseChange.forall_map_cancelBaseChange_mem_invtSubmodule_iff`), with isomorphic quotients
(`IsBaseChange.quotientEquiv`).
-/

public section

/-- Scalar extension preserves invariant submodules over semirings. -/
theorem Submodule.baseChange_mem_invtSubmodule {A B P : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid P] [Module A P] (N : Submodule A P)
    {s : Module.End A P} (hN : N ∈ Module.End.invtSubmodule s) :
    N.baseChange B ∈ Module.End.invtSubmodule (s.baseChange B) :=
  (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr fun _ hx ↦
    Submodule.baseChange_apply_mem_baseChange
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hN) hx

/-- Scalar extension preserves invariance of the kernel of a quotient map. -/
theorem Submodule.ker_baseChange_mkQ_mem_invtSubmodule {A B P : Type*} [CommRing A] [Ring B]
    [Algebra A B] [AddCommGroup P] [Module A P] (N : Submodule A P)
    {s : Module.End A P} (hN : N ∈ Module.End.invtSubmodule s) :
    (N.mkQ.baseChange B).ker ∈ Module.End.invtSubmodule (s.baseChange B) := by
  rw [LinearMap.ker_baseChange_of_surjective B _ N.mkQ_surjective, Submodule.ker_mkQ]
  exact N.baseChange_mem_invtSubmodule hN

/-- For an algebra `D` over an `R`-algebra `O`, a submodule of `A ⊗[R] D` is stable under the scalar
action of `x : O` on `D` if and only if it is stable under left multiplication by the image of `x`
in `D`. -/
theorem Submodule.mem_invtSubmodule_baseChange_lsmul_iff {R O A D : Type*} [CommSemiring R]
    [CommSemiring O] [Algebra R O] [Semiring A] [Algebra R A] [Semiring D] [Algebra R D]
    [Algebra O D] [IsScalarTower R O D] (N : Submodule A (TensorProduct R A D)) (x : O) :
    N ∈ Module.End.invtSubmodule ((Algebra.lsmul R R D x).baseChange A) ↔
      N ∈ Module.End.invtSubmodule ((LinearMap.mulLeft R (algebraMap O D x)).baseChange A) := by
  have h : Algebra.lsmul R R D x = LinearMap.mulLeft R (algebraMap O D x) :=
    LinearMap.ext fun d ↦ Algebra.smul_def x d
  rw [h]

open TensorProduct LinearMap

/-- The action of an `R`-algebra `D` by left multiplication on the quotient of `A ⊗[R] D` by a
submodule `N` which is stable under `D`. -/
noncomputable def Submodule.quotientLmul {R A D : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Ring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) :
    D →ₐ[R] Module.End A ((A ⊗[R] D) ⧸ N) :=
  .ofLinearMap
    { toFun d := N.mapQ N ((mulLeft R d).baseChange A) ((Module.End.mem_invtSubmodule _).1 (hN d))
      map_add' x y := by ext; simp [add_mul, tmul_add]
      map_smul' r x := by ext; simp }
    (by ext; simp) (fun x y ↦ by ext; simp)

/-- By definition `d` acts through the map which left multiplication by `d` induces on the
quotient. -/
theorem Submodule.quotientLmul_apply {R A D : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Ring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D) :
    N.quotientLmul hN d = N.mapQ N ((mulLeft R d).baseChange A)
      ((Module.End.mem_invtSubmodule _).1 (hN d)) := (rfl)

@[simp]
theorem Submodule.quotientLmul_mk {R A D : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Ring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D) (x : A ⊗[R] D) :
    N.quotientLmul hN d (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((mulLeft R d).baseChange A x) := (rfl)

namespace IsBaseChange

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] {D : Type*} {D' : Type*}
  [Ring D] [Algebra R D] [Ring D'] [Algebra R' D'] [Algebra R D'] [IsScalarTower R R' D']
  {f : D →ₐ[R] D'} (hf : IsBaseChange R' f.toLinearMap)
  (A : Type*) [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

/-- For an algebra homomorphism `f : D → D'` which is a base change along `R → R'`, left
multiplication by `f d` on `A ⊗[R'] D'` is left multiplication by `d` on `A ⊗[R] D`. -/
theorem conj_cancelBaseChange_baseChange_mulLeft (d : D) :
    (hf.cancelBaseChange A A).conj ((mulLeft R' (f d)).baseChange A) =
      (mulLeft R d).baseChange A := by
  ext x
  simp only [LinearEquiv.conj_apply, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    baseChange_tmul, mulLeft_apply, cancelBaseChange_symm_tmul]
  rw [AlgHom.toLinearMap_apply, ← map_mul, ← AlgHom.toLinearMap_apply f, cancelBaseChange_tmul]

variable {A}

/-- A submodule of `A ⊗[R'] D'` is stable under left multiplication by `D'` if and only if the
corresponding submodule of `A ⊗[R] D` is stable under left multiplication by `D`. -/
theorem forall_map_cancelBaseChange_mem_invtSubmodule_iff (N : Submodule A (A ⊗[R'] D')) :
    (∀ d, N.map (hf.cancelBaseChange A A).toLinearMap ∈
      Module.End.invtSubmodule ((mulLeft R d).baseChange A)) ↔
    ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R' d).baseChange A) := by
  simp only [← hf.conj_cancelBaseChange_baseChange_mulLeft A,
    LinearEquiv.map_mem_invtSubmodule_conj_iff]
  refine ⟨fun H d ↦ ?_, fun H d ↦ H _⟩
  induction d using hf.inductionOn with
  | tmul d => exact H d
  | smul r d hd =>
    rw [show mulLeft R' (r • d) = r • mulLeft R' d by ext; simp, baseChange_smul]
    exact Module.End.invtSubmodule_le_invtSubmodule_smul _ _ hd
  | add x y hx hy =>
    rw [show mulLeft R' (x + y) = mulLeft R' x + mulLeft R' y by ext; simp [add_mul],
      baseChange_add]
    exact Module.End.add hx hy

/-- Let `f : D → D'` be an algebra homomorphism which is a base change along `R → R'`. If the
submodules `N` of `A ⊗[R'] D'` and `N'` of `A ⊗[R] D` correspond to each other under
`IsBaseChange.cancelBaseChange`, then the quotients by them are isomorphic. -/
noncomputable def quotientEquiv {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
    (h : N.map (hf.cancelBaseChange A A).toLinearMap = N') :
    ((A ⊗[R'] D') ⧸ N) ≃ₗ[A] ((A ⊗[R] D) ⧸ N') :=
  Submodule.Quotient.equiv _ _ (hf.cancelBaseChange A A) h

@[simp]
theorem quotientEquiv_mk {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
    (h : N.map (hf.cancelBaseChange A A).toLinearMap = N') (x : A ⊗[R'] D') :
    hf.quotientEquiv h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (hf.cancelBaseChange A A x) := (rfl)

/-- The isomorphism `IsBaseChange.quotientEquiv` is equivariant for left multiplication by `D`. -/
theorem quotientEquiv_quotientLmul {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
    (h : N.map (hf.cancelBaseChange A A).toLinearMap = N')
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R' d).baseChange A))
    (hN' : ∀ d, N' ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D)
    (l : (A ⊗[R'] D') ⧸ N) :
    hf.quotientEquiv h (N.quotientLmul hN (f d) l) =
      N'.quotientLmul hN' d (hf.quotientEquiv h l) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  have := congr($(hf.conj_cancelBaseChange_baseChange_mulLeft A d) (hf.cancelBaseChange A A x))
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at this
  simp [this]

end IsBaseChange
