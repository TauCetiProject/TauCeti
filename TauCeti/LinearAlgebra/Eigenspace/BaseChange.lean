/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Transport
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Eigenspaces after flat extension of scalars

An eigenspace is the kernel of a scalar translate of an endomorphism. Flat extension of scalars
therefore carries it to the eigenspace at the image of its eigenvalue. This allows a spanning
family of eigenspaces over a larger field to descend when its eigenvalues lie in the ground field.
Flat extension also carries a decomposition into eigenspaces to one. If the extension is faithfully
flat, for instance an extension of fields, it also follows that an element of the base ring is an
eigenvalue after the extension exactly when it is one before. Along an extension of a field to a
domain no transcendental eigenvalues appear, even on an infinite-dimensional space.

## Main results

* `Module.End.tmul_mem_eigenspace_baseChange`: pure tensors with an eigenvector are eigenvectors of
  the extension, without flatness.
* `Module.End.eigenspace_baseChange_of_flat`: flat extension of scalars commutes with eigenspaces.
* `Module.End.isInternal_eigenspace_baseChange`: flat extension of scalars carries a decomposition
  into eigenspaces to one.
* `Module.End.hasEigenvalue_baseChange_algebraMap_iff`: faithfully flat extension of scalars
  preserves and reflects the eigenvalues in the base ring.
* `IsBaseChange.hasEigenvalue_algebraMap_iff`: the same criterion for any extension of an
  endomorphism along a base change of modules.
* `Module.End.hasEigenvector_baseChange_one_tmul_iff`: for a torsion-free module over a domain, a
  vector `1 ⊗ x` is an eigenvector after a faithfully flat extension exactly when `x` is one before,
  and the eigenvalue is in the base ring.
* `Module.End.HasEigenvalue.isAlgebraic_of_baseChange`: every eigenvalue of an endomorphism after an
  extension of a field to a domain is algebraic over the field.
-/

public section

namespace Module.End

open scoped TensorProduct

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- If `x` is in the eigenspace of `f` at `μ`, then `a ⊗ x` is in the eigenspace of the extension of
`f` at the image of `μ`. Flatness is not needed. -/
theorem tmul_mem_eigenspace_baseChange {f : End R M} {μ : R} {x : M} (hx : x ∈ f.eigenspace μ)
    (a : A) : a ⊗ₜ[R] x ∈ eigenspace (f.baseChange A) (algebraMap R A μ) := by
  rw [mem_eigenspace_iff] at hx ⊢
  rw [LinearMap.baseChange_tmul, hx, algebraMap_smul, TensorProduct.tmul_smul]

/-- Flat extension of scalars commutes with the eigenspace at a specified eigenvalue. -/
theorem eigenspace_baseChange_of_flat [Module.Flat R A] (f : End R M) (μ : R) :
    eigenspace (f.baseChange A) (algebraMap R A μ) = (f.eigenspace μ).baseChange A := by
  rw [eigenspace_def, eigenspace_def, ← LinearMap.ker_baseChange_of_flat]
  simp

variable (A) in
/-- **Decompositions into eigenspaces after flat extension of scalars.** If the eigenspaces of `f`
at a family of eigenvalues decompose `M`, then the eigenspaces of the extension of `f` at their
images decompose `A ⊗ M`. -/
theorem isInternal_eigenspace_baseChange [Module.Flat R A] {ι : Type*} [DecidableEq ι]
    {f : End R M} {μ : ι → R} (h : DirectSum.IsInternal fun i ↦ f.eigenspace (μ i)) :
    DirectSum.IsInternal fun i ↦ eigenspace (f.baseChange A) (algebraMap R A (μ i)) := by
  simpa only [eigenspace_baseChange_of_flat] using DirectSum.IsInternal.baseChange (S := A) _ h

/-- Faithfully flat extension of scalars preserves and reflects the eigenvalues of an endomorphism
that lie in the base ring. The module need not be finite. -/
@[simp]
theorem hasEigenvalue_baseChange_algebraMap_iff [Module.FaithfullyFlat R A] {f : End R M} {μ : R} :
    HasEigenvalue (f.baseChange A) (algebraMap R A μ) ↔ HasEigenvalue f μ := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, eigenspace_baseChange_of_flat,
    ← Submodule.baseChange_bot, ne_eq, Submodule.baseChange_inj]

/-- If `i : M →ₗ[R] N` is a base change along a faithfully flat algebra and the linear endomorphism
`φ` extends `f`, then `φ` has the eigenvalue `algebraMap R A μ` exactly when `f` has the eigenvalue
`μ`. -/
theorem _root_.IsBaseChange.hasEigenvalue_algebraMap_iff [Module.FaithfullyFlat R A]
    {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {i : M →ₗ[R] N} (hi : IsBaseChange A i) {f : End R M} {φ : End A N}
    (h : ∀ x, φ (i x) = i (f x)) (μ : R) :
    HasEigenvalue φ (algebraMap R A μ) ↔ HasEigenvalue f μ := by
  have hinter : ∀ z : A ⊗[R] M, hi.equiv (f.baseChange A z) = φ (hi.equiv z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x => simp only [LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, map_smul, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← hasEigenvalue_baseChange_algebraMap_iff (A := A) (f := f) (μ := μ)]
  exact (TauCeti.hasEigenvalue_iff_of_intertwine (e := hi.equiv) hinter _).symm

/-- **Descent of an eigenvalue at a vector of the original module.** Let `A` be faithfully flat over
a domain `R` and let `M` be torsion-free. Then `1 ⊗ x` is an eigenvector of the extension of `f` for
`μ : A` exactly when `μ` is the image of some `c : R` and `x` is an eigenvector of `f` for `c`. -/
theorem hasEigenvector_baseChange_one_tmul_iff [IsDomain R] [Module.IsTorsionFree R M]
    [Module.FaithfullyFlat R A] {f : End R M} {μ : A} {x : M} :
    HasEigenvector (f.baseChange A) μ (1 ⊗ₜ x) ↔
      ∃ c : R, algebraMap R A c = μ ∧ HasEigenvector f c x := by
  have h0 : (1 : A) ⊗ₜ[R] x = 0 ↔ x = 0 :=
    (Module.FaithfullyFlat.tensorProduct_mk_injective M).eq_iff' (TensorProduct.tmul_zero _ _)
  simp only [hasEigenvector_iff, mem_eigenspace_iff, LinearMap.baseChange_tmul, ne_eq, h0]
  refine ⟨fun ⟨h, hx⟩ ↦ ?_, ?_⟩
  · -- `f x` is a multiple `c • x`, since `1 ⊗ f x` is a multiple of `1 ⊗ x`.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <|
      (Submodule.one_tmul_mem_baseChange_iff (A := A) (Submodule.span R {x}) (f x)).1 <| h ▸
        Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem _
          (Submodule.mem_span_singleton_self x))
    refine ⟨c, ?_, hc.symm, hx⟩
    -- The map `a ↦ a ⊗ x` is injective, as the extension of the injective map `r ↦ r • x`.
    have hxinj := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
      (LinearMap.toSpanSingleton R M x) (smul_left_injective R hx)
    refine (TensorProduct.rid R A).symm.injective (hxinj ?_)
    simpa [← hc, TensorProduct.smul_tmul', Algebra.smul_def] using h
  · rintro ⟨c, rfl, h, hx⟩
    exact ⟨by rw [h, algebraMap_smul, TensorProduct.tmul_smul], hx⟩

/-- **Eigenvalues after an extension of a field to a domain are algebraic.** Let `L` be a
domain over a field `K`. If `μ : L` is an eigenvalue of the extension to `L` of an endomorphism `f`
of a vector space over `K`, then `μ` is algebraic over `K`. The space need not be
finite-dimensional. -/
theorem HasEigenvalue.isAlgebraic_of_baseChange {K L V : Type*} [Field K] [CommRing L] [IsDomain L]
    [Algebra K L] [AddCommGroup V] [Module K V] {f : End K V} {μ : L}
    (h : HasEigenvalue (f.baseChange L) μ) : IsAlgebraic K μ := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  -- The coefficients of `x` are its contractions against the linear functionals `φ` on `L`.
  let y : V ⊗[K] L := TensorProduct.comm K L V x
  have hy (g : End K V) : TensorProduct.comm K L V (g.baseChange L x) = g.rTensor L y := by
    rw [LinearMap.rTensor_comm, LinearMap.baseChange_eq_lTensor]
  have hμ : f.rTensor L y = (DistribSMul.toLinearMap K L μ).lTensor V y := by
    rw [← hy, hx.apply_eq_smul, LinearMap.lTensor_comm, LinearMap.rTensor_def,
      TauCeti.tensorProductMap_toLinearMap_eq_smul]
  -- They span a finite-dimensional subspace, stable under `f`.
  let U : Submodule K V := Submodule.span K (Set.range fun φ : Dual K L ↦ φ.tensorComponent y)
  have hU : Module.Finite K U := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset y
    classical
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span K (S.image Prod.fst : Set V)) (Submodule.span_le.2 ?_)
    rintro _ ⟨φ, rfl⟩
    simp only [hS, map_sum, LinearMap.tensorComponent_tmul, SetLike.mem_coe]
    exact Submodule.sum_smul_mem _ _ fun p hp ↦
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
  have hfU : U ≤ U.comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, ← LinearMap.tensorComponent_rTensor, hμ,
      LinearMap.tensorComponent_lTensor]
    exact Submodule.subset_span ⟨_, rfl⟩
  -- A polynomial killing `f` on that subspace kills all coefficients of `x`, hence `x`.
  obtain ⟨p, hp, hpU⟩ := LinearMap.exists_monic_and_aeval_eq_zero K (f.restrict hfU)
  refine ⟨p, hp.ne_zero, (smul_eq_zero.1 ?_).resolve_right hx.2⟩
  rw [← Polynomial.eval_map_algebraMap, ← aeval_apply_of_hasEigenvector hx,
    Polynomial.aeval_map_algebraMap, ← baseChange_aeval,
    ← (TensorProduct.comm K L V).map_eq_zero_iff, hy]
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  rw [LinearMap.tensorComponent_rTensor, map_zero]
  exact LinearMap.mem_ker.1 ((aeval_restrict_eq_zero_iff f hfU p).1 hpU
    (Submodule.subset_span ⟨φ, rfl⟩))

end Module.End
