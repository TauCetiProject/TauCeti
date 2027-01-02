/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Nonnegative eigenspaces of a skew-adjoint endomorphism

Let `f` be an endomorphism, skew-adjoint for a bilinear form `B`, over an ordered ring without zero
divisors. The eigenspaces of eigenvalues `a` and `b` are orthogonal unless `a + b = 0`
(`LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_genEigenspace`). So the eigenspaces of positive
eigenvalue are orthogonal to those of nonnegative eigenvalue. Conversely, if the order is linear,
`f` is diagonalizable and `B` is nondegenerate, an element orthogonal to every eigenvector of
positive eigenvalue is a sum of eigenvectors of nonnegative eigenvalue. The example in mind is
`f = ad x` and `B` the Killing form of a Lie algebra.

## Main results

* `LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_iSup_pos_eigenspace`: the sum of the eigenspaces of
  positive eigenvalue is orthogonal to the sum of those of nonnegative eigenvalue.
* `LinearMap.IsSkewAdjoint.mem_nonnegEigenspaces_of_forall_apply_eq_zero`: the orthogonal of the
  eigenspaces of positive eigenvalue lies in the sum of those of nonnegative eigenvalue.
-/

public section

open Module

/-- For an endomorphism `f` skew-adjoint for a bilinear form `B` with values in a torsion-free
module, over an ordered ring without zero divisors, the sum of the eigenspaces of `f` of positive
eigenvalue is orthogonal to the sum of those of nonnegative eigenvalue. -/
theorem LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_iSup_pos_eigenspace {R M M₂ : Type*}
    [CommRing R] [Preorder R] [AddLeftMono R] [NoZeroDivisors R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] [IsTorsionFree R M₂] {B : M →ₗ[R] M →ₗ[R] M₂} {f : End R M}
    (hfB : B.IsSkewAdjoint f) {x y : M} (hx : x ∈ ⨆ (c : R) (_ : 0 < c), f.eigenspace c)
    (hy : y ∈ f.nonnegEigenspaces) : B x y = 0 := by
  rw [← LinearMap.flip_apply (f := B), ← LinearMap.mem_ker]
  refine (iSup₂_le fun c hc u hu ↦ ?_ : _ ≤ LinearMap.ker (B.flip y)) hx
  rw [LinearMap.mem_ker, LinearMap.flip_apply, ← LinearMap.mem_ker]
  refine End.nonnegEigenspaces_le_iff.mpr (fun d hd v hv ↦ LinearMap.mem_ker.mpr ?_) hy
  exact hfB.apply_eq_zero_of_mem_genEigenspace
    (IsRegular.of_ne_zero (add_pos_of_pos_of_nonneg hc hd).ne').isSMulRegular hu hv

/-- Let `f` be diagonalizable over a linearly ordered ring without zero divisors, and skew-adjoint
for a right-separating bilinear form `B` with values in a torsion-free module. An element orthogonal
to every eigenvector of `f` of positive eigenvalue is a sum of eigenvectors of nonnegative
eigenvalue. -/
theorem LinearMap.IsSkewAdjoint.mem_nonnegEigenspaces_of_forall_apply_eq_zero {R M M₂ : Type*}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [NoZeroDivisors R] [AddCommGroup M]
    [Module R M] [AddCommGroup M₂] [Module R M₂] [IsTorsionFree R M₂] {B : M →ₗ[R] M →ₗ[R] M₂}
    {f : End R M} (hfB : B.IsSkewAdjoint f) (hB : B.SeparatingRight)
    (hf : ⨆ c : R, f.eigenspace c = ⊤) {y : M}
    (hy : ∀ c > 0, ∀ u ∈ f.eigenspace c, B u y = 0) : y ∈ f.nonnegEigenspaces := by
  have htop : f.nonnegEigenspaces ⊔ ⨆ (c : R) (_ : c < 0), f.eigenspace c = ⊤ := by
    simpa only [hf, not_le, ← End.nonnegEigenspaces_def] using
      (iSup_split f.eigenspace (0 ≤ ·)).symm
  obtain ⟨q, hq, m, hm, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := y))
  -- The negative part `m` is orthogonal to every eigenvector of `f`, so it vanishes.
  suffices hm0 : m = 0 by rwa [hm0, add_zero]
  refine hB m fun u ↦ ?_
  rw [← LinearMap.flip_apply (f := B)]
  refine LinearMap.congr_fun (g := 0) (Submodule.hom_ext_of_iSup_eq_top hf fun c u hu ↦ ?_) u
  rw [LinearMap.zero_apply, LinearMap.flip_apply]
  rcases le_or_gt c 0 with hc | hc
  · suffices ⨆ (d : R) (_ : d < 0), f.eigenspace d ≤ LinearMap.ker (B u) from
      LinearMap.mem_ker.mp (this hm)
    exact iSup₂_le fun d hd v hv ↦ LinearMap.mem_ker.mpr <|
      hfB.apply_eq_zero_of_mem_genEigenspace
        (IsRegular.of_ne_zero (add_neg_of_nonpos_of_neg hc hd).ne).isSMulRegular hu hv
  · have hq0 : B u q = 0 := hfB.apply_eq_zero_of_mem_iSup_pos_eigenspace
      (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc hu)) hq
    simpa only [map_add, hq0, zero_add] using hy c hc u hu
