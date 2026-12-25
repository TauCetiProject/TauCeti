/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Analysis.Matrix.Hermitian.Commutator

/-!
# Restricted root spaces of commuting symmetric matrices

Let `𝔞` be a space of commuting symmetric real matrices. For `H ∈ 𝔞` the commutator map
`Z ↦ H * Z - Z * H` is diagonalizable, and these maps commute, so the restricted root spaces of `𝔞`
in the Lie algebra of all matrices, which are the joint eigenspaces of these maps, span the
matrices. The same holds inside every subspace of the matrices stable under the commutators with
`𝔞`. This subspace need not be a Lie subalgebra, and need not contain `𝔞`.

## Main results

* `Submodule.iSup_inf_restrictedRootSpace`: a subspace of the matrices stable under the commutators
  with `𝔞` is the sum of its intersections with the restricted root spaces of `𝔞`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §4 and Ch. VII §2.
-/

public section

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Decomposition of an `ad 𝔞`-stable subspace**: a subspace of the matrices stable under the
commutators with the elements of `𝔞`, a space of commuting symmetric matrices, is the sum of its
intersections with the joint eigenspaces of `𝔞`. -/
theorem Submodule.iSup_inf_restrictedRootSpace {m : Type*} [Fintype m] [DecidableEq m]
    {𝔞 : Submodule ℝ (Matrix m m ℝ)} (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (p : Submodule ℝ (Matrix m m ℝ))
    (hp : ∀ H ∈ 𝔞, ∀ Z ∈ p, H * Z - Z * H ∈ p) :
    ⨆ μ : Dual ℝ 𝔞, p ⊓ 𝔞.restrictedRootSpace μ = p := by
  have htop : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ := by
    refine iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top
      (fun x hx y hy ↦ commute_iff_lie_eq.1 (hc x hx y hy)) fun H hH ↦ ?_
    have hH' : H.IsHermitian := isHermitian_iff_isSymm.2 (hs H hH)
    rw [← hH'.iSup_eigenspace_mulLeft_sub_mulRight_eq_top,
      LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply]
  simp only [restrictedRootSpace_eq_iInf] at htop ⊢
  have h := inf_iSup_iInf_eigenspace (f := fun H : 𝔞 ↦ LieAlgebra.ad ℝ (Matrix m m ℝ) H) p
    (fun H Z hZ ↦ by
      simpa only [SetLike.mem_coe, LieAlgebra.ad_apply, Ring.lie_def] using hp H H.property Z hZ)
    (fun (μ : Dual ℝ 𝔞) H ↦ μ H)
  rw [← h, htop, inf_top_eq]
