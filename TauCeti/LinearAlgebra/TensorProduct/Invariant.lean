/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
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
(`IsBaseChange.forall_map_cancelBaseChange_mem_invtSubmodule_iff`). The isomorphism of the
quotients is equivariant (`IsBaseChange.quotientEquiv_quotientLmul`), and it gives an action of `D'`
on the quotient of `A ⊗[R] D` which extends that of `D` (`IsBaseChange.quotientLmul`).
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
noncomputable def Submodule.quotientLmul {R A D : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) :
    D →ₐ[R] Module.End A ((A ⊗[R] D) ⧸ N) :=
  .ofLinearMap
    { toFun d := N.mapQ N ((mulLeft R d).baseChange A) ((Module.End.mem_invtSubmodule _).1 (hN d))
      map_add' x y := by ext; simp [add_mul, tmul_add]
      map_smul' r x := by ext; simp }
    (by ext; simp) (fun x y ↦ by ext; simp)

/-- By definition `d` acts through the map which left multiplication by `d` induces on the
quotient. -/
theorem Submodule.quotientLmul_apply {R A D : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D) :
    N.quotientLmul hN d = N.mapQ N ((mulLeft R d).baseChange A)
      ((Module.End.mem_invtSubmodule _).1 (hN d)) := (rfl)

@[simp]
theorem Submodule.quotientLmul_mk {R A D : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D) (x : A ⊗[R] D) :
    N.quotientLmul hN d (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((mulLeft R d).baseChange A x) := (rfl)

/-- An element `d` acts as zero on the quotient by `N` if and only if left multiplication by `d`
maps into `N`. -/
theorem Submodule.quotientLmul_eq_zero_iff {R A D : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring D] [Algebra R D] (N : Submodule A (A ⊗[R] D))
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D) :
    N.quotientLmul hN d = 0 ↔ range ((mulLeft R d).baseChange A) ≤ N := by
  rw [LinearMap.range_le_iff_comap, LinearMap.ext_iff, Submodule.eq_top_iff',
    (Submodule.Quotient.mk_surjective N).forall]
  simp

namespace IsBaseChange

variable {R R' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] {D : Type*} {D' : Type*}
  [Semiring D] [Algebra R D] [Semiring D'] [Algebra R' D'] [Algebra R D'] [IsScalarTower R R' D']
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

/-- Let `f : D → D'` be an algebra homomorphism which is a base change along `R → R'`, and let the
submodules `N` of `A ⊗[R'] D'` and `N'` of `A ⊗[R] D` correspond to each other under
`IsBaseChange.cancelBaseChange`. The induced isomorphism of the quotients is equivariant for left
multiplication by `D`. -/
theorem quotientEquiv_quotientLmul {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
    (h : N.map (hf.cancelBaseChange A A).toLinearMap = N')
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R' d).baseChange A))
    (hN' : ∀ d, N' ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)) (d : D)
    (l : (A ⊗[R'] D') ⧸ N) :
    Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h (N.quotientLmul hN (f d) l) =
      N'.quotientLmul hN' d (Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h l) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  have := congr($(hf.conj_cancelBaseChange_baseChange_mulLeft A d) (hf.cancelBaseChange A A x))
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at this
  simp [this]

/-- Let `f : D → D'` be an algebra homomorphism which is a base change along `R → R'`, and let `N`
be a submodule of `A ⊗[R'] D'` stable under left multiplication by `D'`, with corresponding
submodule `N'` of `A ⊗[R] D`. This is the action of `D'` on the quotient by `N'` which the
isomorphism with the quotient by `N` transports from `Submodule.quotientLmul`. It extends the action
of `D` (`IsBaseChange.quotientLmul_map`). -/
noncomputable def quotientLmul {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
    (h : N.map (hf.cancelBaseChange A A).toLinearMap = N')
    (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R' d).baseChange A)) :
    D' →ₐ[R'] Module.End A ((A ⊗[R] D) ⧸ N') :=
  ((Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h).conjAlgEquiv R').toAlgHom.comp
    (N.quotientLmul hN)

section QuotientLmul

variable {N : Submodule A (A ⊗[R'] D')} {N' : Submodule A (A ⊗[R] D)}
  (h : N.map (hf.cancelBaseChange A A).toLinearMap = N')
  (hN : ∀ d, N ∈ Module.End.invtSubmodule ((mulLeft R' d).baseChange A))

/-- The action `IsBaseChange.quotientLmul` is the conjugate of `Submodule.quotientLmul` by the
isomorphism of the quotients. -/
theorem quotientLmul_apply (y : D') :
    hf.quotientLmul h hN y =
      (Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h).conjAlgEquiv R'
        (N.quotientLmul hN y) := by
  rw [quotientLmul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- On the class of `x : A ⊗[R'] D'`, an element `y` acts by left multiplication. -/
@[simp]
theorem quotientLmul_mk_cancelBaseChange (y : D') (x : A ⊗[R'] D') :
    hf.quotientLmul h hN y (Submodule.Quotient.mk (hf.cancelBaseChange A A x)) =
      Submodule.Quotient.mk (hf.cancelBaseChange A A ((mulLeft R' y).baseChange A x)) := by
  have hx : Submodule.Quotient.mk (hf.cancelBaseChange A A x) =
      Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h (Submodule.Quotient.mk x) := by
    simp
  rw [quotientLmul_apply, LinearEquiv.conjAlgEquiv_apply, hx]
  simp

/-- The action `IsBaseChange.quotientLmul` of `D'` extends the action of `D`. -/
@[simp]
theorem quotientLmul_map (hN' : ∀ d, N' ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A))
    (d : D) : hf.quotientLmul h hN (f d) = N'.quotientLmul hN' d := by
  refine LinearMap.ext fun l ↦ ?_
  obtain ⟨l, rfl⟩ := (Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h).surjective l
  rw [← hf.quotientEquiv_quotientLmul h hN hN', quotientLmul_apply, LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- An element `y` acts as zero on the quotient by `N'` if and only if left multiplication by `y`
maps into `N`. -/
theorem quotientLmul_eq_zero_iff (y : D') :
    hf.quotientLmul h hN y = 0 ↔ range ((mulLeft R' y).baseChange A) ≤ N := by
  rw [quotientLmul_apply, EmbeddingLike.map_eq_zero_iff, N.quotientLmul_eq_zero_iff]

/-- The exterior power `⋀ ^ k` of the action of `y` is zero on the quotient by `N'` if and only if
it is zero on the quotient by `N`. -/
theorem exteriorPower_map_quotientLmul_eq_zero_iff (y : D') (k : ℕ) :
    exteriorPower.map k (hf.quotientLmul h hN y) = 0 ↔
      exteriorPower.map k (N.quotientLmul hN y) = 0 := by
  let e := Submodule.Quotient.equiv N N' (hf.cancelBaseChange A A) h
  have he : hf.quotientLmul h hN y =
      e.toLinearMap ∘ₗ N.quotientLmul hN y ∘ₗ e.symm.toLinearMap := by
    rw [quotientLmul_apply, LinearEquiv.conjAlgEquiv_apply]
  have he' : N.quotientLmul hN y =
      e.symm.toLinearMap ∘ₗ hf.quotientLmul h hN y ∘ₗ e.toLinearMap := by
    ext; simp [he]
  constructor <;> intro H
  · rw [he', exteriorPower.map_comp, exteriorPower.map_comp, H, zero_comp, comp_zero]
  · rw [he, exteriorPower.map_comp, exteriorPower.map_comp, H, zero_comp, comp_zero]

end QuotientLmul

end IsBaseChange
