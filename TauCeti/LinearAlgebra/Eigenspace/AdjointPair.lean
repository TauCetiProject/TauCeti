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

Let `f` be a diagonalizable endomorphism, skew-adjoint for a bilinear form `B`, over a linearly
ordered ring without zero divisors. The eigenspaces of eigenvalues `a` and `b` are orthogonal unless
`a + b = 0` (`LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_genEigenspace`). So if `B` is
nondegenerate, an element orthogonal to every eigenvector of positive eigenvalue is a sum of
eigenvectors of nonnegative eigenvalue. The example in mind is `f = ad x` and `B` the Killing form
of a Lie algebra.

## Main results

* `LinearMap.IsSkewAdjoint.mem_nonnegEigenspaces_of_forall_apply_eq_zero`: the orthogonal of the
  eigenspaces of positive eigenvalue lies in the sum of those of nonnegative eigenvalue.
-/

public section

open Module

/-- Let `f` be diagonalizable over a linearly ordered ring without zero divisors, and skew-adjoint
for a right-separating bilinear form `B` with values in a torsion-free module. An element orthogonal
to every eigenvector of `f` of positive eigenvalue is a sum of eigenvectors of nonnegative
eigenvalue. -/
theorem LinearMap.IsSkewAdjoint.mem_nonnegEigenspaces_of_forall_apply_eq_zero {R M M₂ : Type*}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [NoZeroDivisors R] [AddCommGroup M]
    [Module R M] [AddCommGroup M₂] [Module R M₂] [IsTorsionFree R M₂] {B : M →ₗ[R] M →ₗ[R] M₂}
    (hB : B.SeparatingRight) {f : End R M} (hfB : B.IsSkewAdjoint f)
    (hf : ⨆ c : R, f.eigenspace c = ⊤) {y : M}
    (hy : ∀ c > 0, ∀ u ∈ f.eigenspace c, B u y = 0) : y ∈ f.nonnegEigenspaces := by
  have horth {c d : R} (hcd : c + d ≠ 0) {u : M} (hu : u ∈ f.eigenspace c) :
      f.eigenspace d ≤ LinearMap.ker (B u) := fun _ hw ↦ LinearMap.mem_ker.mpr <|
    hfB.apply_eq_zero_of_mem_genEigenspace (IsRegular.of_ne_zero hcd).isSMulRegular hu hw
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
  · exact LinearMap.mem_ker.mp <|
      (iSup₂_le fun d hd ↦ horth (add_neg_of_nonpos_of_neg hc hd).ne hu :
        _ ≤ LinearMap.ker (B u)) hm
  · have hq0 := LinearMap.mem_ker.mp <| End.nonnegEigenspaces_le_iff.mpr
      (fun d hd ↦ horth (add_pos_of_pos_of_nonneg hc hd).ne' hu) hq
    simpa only [map_add, hq0, zero_add] using hy c hc u hu
