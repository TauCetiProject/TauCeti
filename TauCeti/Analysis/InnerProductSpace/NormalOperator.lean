/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Eigenspace.KernelChain

/-!
# Spectral theorems for commuting normal operators

A linear operator `T` on a finite-dimensional complex inner product space is **normal** when it
commutes with its adjoint, `IsStarNormal T`. The spectral theorem says that `T` is then
diagonalized by an orthonormal basis: there is an orthonormal basis of eigenvectors of `T`.
Mathlib proves this for symmetric (self-adjoint) operators,
`LinearMap.IsSymmetric.eigenvectorBasis`; this file extends it to normal ones.

The family theorem `TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute`
constructs a common orthonormal eigenbasis for any commuting family of normal operators,
including infinite families. It applies Mathlib's joint-eigenspace decomposition to all real
and imaginary parts; Fuglede's theorem ensures that these parts commute. The single-operator
spectral theorem follows by taking a singleton family.

Unlike the self-adjoint case, the eigenvalues are complex, and the statement is specific to
complex scalars: a rotation of the real plane is normal but has no real eigenvector.

*Eigenspaces of bounded normal operators.* For a normal bounded operator `T` on a Hilbert space,
`‖(T - μ) x‖ = ‖(T - μ)† x‖`, so `T x = μ x` exactly when `T† x = conj μ x`
(`IsStarNormal.adjoint_apply_eq_smul_iff`). Consequently the eigenspaces of `T` are mutually
orthogonal (`IsStarNormal.orthogonalFamily_eigenspaces`), each of them reduces `T`, so that its
orthogonal projection commutes with `T` (`IsStarNormal.commute_starProjection_eigenspace`), and the
orthogonal complement of all of them is invariant under `T`. Over `ℂ`, the eigenspace of `T` at
`μ` is the joint eigenspace of its real part `ℜ T` at `re μ` and its imaginary part `ℑ T` at
`im μ`. These facts need no finite dimensionality.

## Main results

* `TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute`: a common orthonormal
  eigenbasis for any commuting family of normal operators.

* `LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal`: **the spectral theorem for
  normal operators**, a normal operator on a finite-dimensional complex inner product space has
  an orthonormal basis of eigenvectors, indexed by any finite type of the right cardinality.

* `LinearMap.exists_orthonormalBasis_apply_eq_smul_of_map_eq_roots`: the spectral theorem with
  a prescribed listing of the eigenvalues, the roots of the characteristic polynomial with
  multiplicity.

* `LinearMap.rootMultiplicity_charpoly_of_isStarNormal`: the algebraic multiplicity of an
  eigenvalue of a normal operator is its geometric multiplicity, since a normal operator is
  semisimple (`LinearMap.isFinitelySemisimple_of_isStarNormal`).

* `IsStarNormal.adjoint_apply_eq_smul_iff`: for a normal bounded operator `T`,
  `T† x = conj μ • x ↔ T x = μ • x`.

* `ContinuousLinearMap.isStarNormal_of_forall_adjoint_apply_eq_smul`: conversely, on a
  finite-dimensional complex inner product space, an operator each of whose `μ`-eigenvectors is a
  `conj μ`-eigenvector of its adjoint is normal.

* `IsStarNormal.orthogonalFamily_eigenspaces` and `IsStarNormal.orthogonalFamily_iInf_eigenspaces`:
  the eigenspaces of a normal bounded operator and the joint eigenspaces of a family of such
  operators are mutually orthogonal.

* `IsStarNormal.commute_starProjection_eigenspace`: the orthogonal projection onto an eigenspace of
  a normal bounded operator commutes with the operator, and
  `IsStarNormal.starProjection_eigenspace_mul_starProjection_eigenspace`: the projections onto two
  distinct eigenspaces annihilate each other.

* `IsStarNormal.isStarNormal_sub_sum_smul_starProjection_eigenspace`: subtracting finitely many
  terms `μ • P μ`, with `P μ` the projection onto the eigenspace at `μ`, from a normal bounded
  operator leaves a normal operator, each of whose nonzero eigenvalues is an omitted eigenvalue
  (`IsStarNormal.hasEigenvalue_of_hasEigenvalue_sub_sum_smul_starProjection_eigenspace`). For any
  bounded operator, normal or not, the norm of such a remainder bounds every omitted eigenvalue in
  absolute value (`ContinuousLinearMap.norm_le_norm_sub_sum_smul_starProjection_eigenspace`).

## References

* S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), Theorem 7.24 (the complex
  spectral theorem).
-/

public section

namespace ContinuousLinearMap

open Module.End Polynomial Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A bounded operator acts on the range of the orthogonal projection onto its eigenspace at `μ`
as multiplication by `μ`. -/
theorem mul_starProjection_eigenspace (T : E →L[𝕜] E) (μ : 𝕜)
    [(eigenspace (T : Module.End 𝕜 E) μ).HasOrthogonalProjection] :
    T * (eigenspace (T : Module.End 𝕜 E) μ).starProjection =
      μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection := by
  ext x
  exact mem_eigenspace_iff.1 ((eigenspace (T : Module.End 𝕜 E) μ).starProjection_apply_mem x)

/-- An eigenvalue `ν` of a bounded operator `T` on a Hilbert space outside a finite set `F` is
bounded in absolute value by the norm of `T - ∑ μ ∈ F, μ • P μ`, where `P μ` is the orthogonal
projection onto the eigenspace of `T` at `μ`. No normality is needed: compressing to the orthogonal
complement of the closed `T`-invariant subspace `ker ∏ μ ∈ F, (T - μ)` kills every `P μ` with
`μ ∈ F` and leaves the eigenvalue `ν`. -/
theorem norm_le_norm_sub_sum_smul_starProjection_eigenspace [CompleteSpace E] (T : E →L[𝕜] E)
    {F : Finset 𝕜} {ν : 𝕜} (hν : HasEigenvalue (T : Module.End 𝕜 E) ν) (hνF : ν ∉ F) :
    ‖ν‖ ≤ ‖T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection‖ := by
  -- `K = ker p(T)` with `p = ∏ μ ∈ F, (X - μ)` is closed and `T`-invariant, it contains the
  -- eigenspaces at `μ ∈ F`, and it contains no eigenvector at `ν`.
  set p : 𝕜[X] := ∏ μ ∈ F, (X - C μ)
  set A : E →L[𝕜] E := aeval T p
  have hA {x : E} {μ : 𝕜} (hx : T x = μ • x) : A x = p.eval μ • x := by
    -- Evaluating `p` commutes with the forgetful algebra map into `Module.End 𝕜 E`.
    have h : ((aeval T p : E →L[𝕜] E) : Module.End 𝕜 E) = aeval (T : Module.End 𝕜 E) p :=
      (aeval_algHom_apply ({ toLinearMapRingHom with commutes' := fun _ ↦ rfl } :
        (E →L[𝕜] E) →ₐ[𝕜] Module.End 𝕜 E) T p).symm
    exact (LinearMap.congr_fun h x).trans (aeval_apply_of_mem_apply_eq_smul hx)
  set K : Submodule 𝕜 E := LinearMap.ker (A : E →ₗ[𝕜] E)
  have hKK : Kᗮᗮ = K := by
    rw [orthogonal_orthogonal_eq_closure]
    exact A.isClosed_ker.submodule_topologicalClosure_eq
  have hTK {x : E} (hx : x ∈ K) : T x ∈ K := by
    have : A * T = T * A := by
      simpa only [map_mul, aeval_X] using congrArg (aeval T) (mul_comm p X)
    change A (T x) = 0
    rw [← mul_apply_eq_comp, this, mul_apply_eq_comp, show A x = 0 from hx, map_zero]
  set Q := Kᗮ.starProjection
  have hQK {x : E} (hx : x ∈ K) : Q x = 0 :=
    (starProjection_apply_eq_zero_iff _).2 (hKK.symm ▸ hx)
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hTv : T v = ν • v := mem_eigenspace_iff.1 hv.1
  -- `Q` kills each `P μ` with `μ ∈ F`, and `T (v - Q v) ∈ K`, so `Q (S (Q v)) = ν • Q v`.
  have hQS : Q ((T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection) (Q v)) =
      ν • Q v := by
    have hvK : v - Q v ∈ K := hKK ▸ sub_starProjection_mem_orthogonal v
    rw [sub_apply, sum_apply, map_sub, map_sum, Finset.sum_eq_zero fun μ hμ ↦ ?_, sub_zero]
    · rw [← sub_sub_cancel v (Q v), map_sub, map_sub, hQK (hTK hvK), sub_zero, hTv, map_smul,
        sub_sub_cancel]
    · refine hQK ?_
      rw [smul_apply]
      refine K.smul_mem μ ?_
      have hmem := (eigenspace (T : Module.End 𝕜 E) μ).starProjection_apply_mem (Q v)
      change A _ = 0
      rw [hA (mem_eigenspace_iff.1 hmem), eval_prod, Finset.prod_eq_zero hμ (by simp), zero_smul]
  have hQv : Q v ≠ 0 := by
    intro h
    have hvK : v ∈ K := hKK ▸ (starProjection_apply_eq_zero_iff _).1 h
    change A v = 0 at hvK
    rw [hA hTv, eval_prod, smul_eq_zero] at hvK
    refine hvK.elim (fun h0 ↦ ?_) hv.2
    obtain ⟨μ, hμ, h0⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    exact hνF (h0 ▸ hμ)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hQv)
  rw [← norm_smul, ← hQS]
  exact (norm_starProjection_apply_le _ _).trans (le_opNorm _ _)

end ContinuousLinearMap

namespace IsStarNormal

open Module.End ContinuousLinearMap ComplexStarModule
open scoped InnerProductSpace ComplexConjugate

/-! ### Eigenspaces of bounded normal operators -/

section Normal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E}

/-- A vector is an eigenvector of the adjoint of a normal operator `T` with eigenvalue `conj μ`
exactly when it is an eigenvector of `T` with eigenvalue `μ`. -/
theorem adjoint_apply_eq_smul_iff (hT : IsStarNormal T) (μ : 𝕜) (x : E) :
    adjoint T x = conj μ • x ↔ T x = μ • x := by
  have hN : IsStarNormal (T - μ • 1) :=
    Commute.isStarNormal_sub (by simpa using (Commute.one_right T).smul_right (conj μ))
  simpa [sub_eq_zero, ← star_eq_adjoint] using
    ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hN x

/-- The eigenspace of the adjoint of a normal operator at `conj μ` is the eigenspace of the
operator at `μ`. -/
theorem eigenspace_adjoint (hT : IsStarNormal T) (μ : 𝕜) :
    eigenspace (adjoint T : Module.End 𝕜 E) (conj μ) = eigenspace (T : Module.End 𝕜 E) μ := by
  ext x
  simpa only [mem_eigenspace_iff, coe_coe] using hT.adjoint_apply_eq_smul_iff μ x

/-- The eigenspaces of a normal operator are mutually orthogonal. -/
theorem orthogonalFamily_eigenspaces (hT : IsStarNormal T) :
    OrthogonalFamily 𝕜 (fun μ ↦ eigenspace (T : Module.End 𝕜 E) μ)
      fun μ ↦ (eigenspace (T : Module.End 𝕜 E) μ).subtypeₗᵢ := by
  rintro μ ν hμν ⟨v, hv⟩ ⟨w, hw⟩
  rw [mem_eigenspace_iff, coe_coe] at hv hw
  have h := adjoint_inner_left T w v
  rw [(hT.adjoint_apply_eq_smul_iff μ v).2 hv, hw, inner_smul_left, inner_smul_right,
    RCLike.conj_conj] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left hμν

/-- The orthogonal projection onto an eigenspace of a normal operator commutes with the operator:
the eigenspace of `T` at `μ` is invariant under `T`, and under `T†` as its eigenspace at
`conj μ`, so it reduces `T`. -/
theorem commute_starProjection_eigenspace (hT : IsStarNormal T) (μ : 𝕜) :
    Commute (eigenspace (T : Module.End 𝕜 E) μ).starProjection T := by
  refine Submodule.isReducing_coe_iff_commute_starProjection.1
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.2
      ⟨eigenspace_mem_invtSubmodule _ μ, ?_⟩)
  rw [← hT.eigenspace_adjoint μ]
  exact eigenspace_mem_invtSubmodule _ _

/-- The orthogonal projections onto two distinct eigenspaces of a normal operator annihilate each
other. -/
theorem starProjection_eigenspace_mul_starProjection_eigenspace (hT : IsStarNormal T) {μ ν : 𝕜}
    (h : μ ≠ ν) :
    (eigenspace (T : Module.End 𝕜 E) μ).starProjection *
      (eigenspace (T : Module.End 𝕜 E) ν).starProjection = 0 :=
  (hT.orthogonalFamily_eigenspaces.isOrtho h).starProjection_comp_starProjection

/-- For a normal operator `T` and a finite set `F`, the remainder `T - ∑ μ ∈ F, μ • P μ` is normal,
where `P μ` is the orthogonal projection onto the eigenspace of `T` at `μ`: the eigenprojections
commute with `T`, with `T†` and with each other. -/
theorem isStarNormal_sub_sum_smul_starProjection_eigenspace (hT : IsStarNormal T)
    (F : Finset 𝕜) :
    IsStarNormal (T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection) := by
  set P : 𝕜 → E →L[𝕜] E := fun μ ↦ (eigenspace (T : Module.End 𝕜 E) μ).starProjection
  have hPsa (μ : 𝕜) : star (P μ) = P μ := (isSelfAdjoint_starProjection _).star_eq
  have hPT (μ : 𝕜) : Commute (P μ) T := hT.commute_starProjection_eigenspace μ
  have hPT' (μ : 𝕜) : Commute (P μ) (star T) := by
    simpa only [hPsa] using (hPT μ).star_star
  have hPP (μ ν : 𝕜) : Commute (P μ) (P ν) := by
    rcases eq_or_ne μ ν with rfl | h
    · exact .refl _
    · exact (hT.starProjection_eigenspace_mul_starProjection_eigenspace h).trans
        (hT.starProjection_eigenspace_mul_starProjection_eigenspace h.symm).symm
  -- `set` does not abstract `P μ` under the binder of the sum, so fold it by hand.
  have hsum : ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection =
      ∑ μ ∈ F, μ • P μ := rfl
  refine ⟨?_⟩
  rw [hsum, star_sub, star_sum]
  simp only [star_smul, hPsa]
  refine .sub_left (.sub_right hT.star_comm_self
    (.sum_right _ _ _ fun (μ : 𝕜) _ ↦ (hPT' μ).symm.smul_right μ))
    (.sum_left _ _ _ fun (ν : 𝕜) _ ↦ ?_)
  exact ((hPT ν).sub_right (.sum_right _ _ _ fun (μ : 𝕜) _ ↦ (hPP ν μ).smul_right μ)).smul_left _

/-- For a normal operator `T` and a finite set `F`, a nonzero eigenvalue of the remainder
`T - ∑ μ ∈ F, μ • P μ` is an eigenvalue of `T` outside `F`, where `P μ` is the orthogonal
projection onto the eigenspace of `T` at `μ`. -/
theorem hasEigenvalue_of_hasEigenvalue_sub_sum_smul_starProjection_eigenspace
    (hT : IsStarNormal T) {F : Finset 𝕜} {ν : 𝕜} (hν0 : ν ≠ 0)
    (hν : HasEigenvalue
      ((T - ∑ μ ∈ F, μ • (eigenspace (T : Module.End 𝕜 E) μ).starProjection : E →L[𝕜] E) :
        Module.End 𝕜 E) ν) :
    HasEigenvalue (T : Module.End 𝕜 E) ν ∧ ν ∉ F := by
  set P : 𝕜 → E →L[𝕜] E := fun μ ↦ (eigenspace (T : Module.End 𝕜 E) μ).starProjection
  set S := T - ∑ μ ∈ F, μ • P μ with hS
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hSv : S v = ν • v := mem_eigenspace_iff.1 hv.1
  -- For `μ ∈ F`, `P μ S = μ P μ - μ P μ = 0`, so `ν P μ v = P μ (S v) = 0`.
  have hPv {μ : 𝕜} (hμ : μ ∈ F) : P μ v = 0 := by
    have h0 : P μ * S = 0 := by
      rw [hS, mul_sub, Finset.mul_sum, Finset.sum_eq_single μ (fun l _ h ↦ by
        rw [mul_smul_comm, hT.starProjection_eigenspace_mul_starProjection_eigenspace h.symm,
          smul_zero]) (fun h ↦ (h hμ).elim), mul_smul_comm,
        (hT.commute_starProjection_eigenspace μ).eq, mul_starProjection_eigenspace,
        (Submodule.isIdempotentElem_starProjection _).eq, sub_self]
    have : ν • P μ v = 0 := by
      rw [← map_smul, ← hSv, ← mul_apply_eq_comp, h0, zero_apply]
    exact (smul_eq_zero.1 this).resolve_left hν0
  -- Hence `T v = S v + ∑ μ ∈ F, μ • P μ v = ν v`.
  have hTv : T v = ν • v := by
    rw [show T v = S v + ∑ μ ∈ F, μ • P μ v by simp [hS], hSv,
      Finset.sum_eq_zero fun μ hμ ↦ by rw [hPv hμ, smul_zero], add_zero]
  refine ⟨hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hTv, hv.2⟩, fun hνF ↦ hv.2 ?_⟩
  rw [← hPv hνF]
  exact (Submodule.starProjection_eq_self_iff.2 (mem_eigenspace_iff.2 hTv)).symm

/-- Joint eigenspaces for distinct eigenvalue functions of a normal family are orthogonal.
Commutativity and finite dimensionality are not required for orthogonality. -/
theorem orthogonalFamily_iInf_eigenspaces {ι : Type*} {S : ι → E →L[𝕜] E}
    (hS : ∀ i, IsStarNormal (S i)) :
    OrthogonalFamily 𝕜 (fun χ : ι → 𝕜 ↦ ↥(⨅ i, eigenspace (S i : Module.End 𝕜 E) (χ i)))
      (fun χ ↦ (⨅ i, eigenspace (S i : Module.End 𝕜 E) (χ i)).subtypeₗᵢ) := by
  intro χ ψ hχψ x y
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hχψ
  exact (hS i).orthogonalFamily_eigenspaces hi
    ⟨x, (Submodule.mem_iInf _).mp x.property i⟩ ⟨y, (Submodule.mem_iInf _).mp y.property i⟩

/-- The orthogonal complement of the eigenspaces of a normal operator is invariant under the
operator. -/
theorem orthogonalComplement_iSup_eigenspaces_invariant (hT : IsStarNormal T) ⦃v : E⦄
    (hv : v ∈ (⨆ μ, eigenspace (T : Module.End 𝕜 E) μ)ᗮ) :
    T v ∈ (⨆ μ, eigenspace (T : Module.End 𝕜 E) μ)ᗮ := by
  rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf] at hv ⊢
  intro μ
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← adjoint_inner_left, (hT.adjoint_apply_eq_smul_iff μ u).2 (mem_eigenspace_iff.mp hu),
    inner_smul_left, Submodule.inner_right_of_mem_orthogonal hu (hv μ), mul_zero]

end Normal

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

/-- The eigenspace of a normal operator at `μ` is the joint eigenspace of its real part at
`re μ` and its imaginary part at `im μ`. -/
theorem eigenspace_eq_eigenspace_realPart_inf_eigenspace_imaginaryPart (hT : IsStarNormal T)
    (μ : ℂ) :
    eigenspace (T : Module.End ℂ E) μ =
      eigenspace ((ℜ T : E →L[ℂ] E) : Module.End ℂ E) μ.re ⊓
        eigenspace ((ℑ T : E →L[ℂ] E) : Module.End ℂ E) μ.im := by
  ext x
  simp only [Submodule.mem_inf, mem_eigenspace_iff, coe_coe]
  constructor
  · intro hx
    have hx' := (hT.adjoint_apply_eq_smul_iff μ x).2 hx
    simp only [realPart_apply_coe, imaginaryPart_apply_coe, star_eq_adjoint, add_apply, sub_apply,
      smul_apply, hx, hx', ← add_smul, ← sub_smul, Complex.add_conj, Complex.sub_conj, smul_smul,
      ← Complex.coe_smul]
    constructor
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      linear_combination (-(μ.im : ℂ)) * Complex.I_sq
  · rintro ⟨hre, him⟩
    rw [← realPart_add_I_smul_imaginaryPart T, add_apply, smul_apply, hre, him, smul_smul,
      ← add_smul, mul_comm, Complex.re_add_im]

end Complex

end IsStarNormal

namespace ContinuousLinearMap

open Module.End
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- **A normality criterion.** On a finite-dimensional complex inner product space, an operator
`T` each of whose `μ`-eigenvectors is a `conj μ`-eigenvector of its adjoint is normal. This is
the converse of `IsStarNormal.adjoint_apply_eq_smul_iff`. It needs complex scalars: over `ℝ` the
hypothesis holds vacuously for the matrix `!![0, 1; -2, 0]`, which has no real eigenvalue and is
not normal. -/
theorem isStarNormal_of_forall_adjoint_apply_eq_smul {T : E →L[ℂ] E}
    (h : ∀ (μ : ℂ) (x : E), T x = μ • x → adjoint T x = conj μ • x) : IsStarNormal T := by
  set f : Module.End ℂ E := (T : E →ₗ[ℂ] E)
  -- `T` has no Jordan chains of length two, so its eigenvectors span `E`: a `μ`-eigenvector
  -- `w = T v - μ v` is orthogonal to the range of `T - μ`, which contains it, so `w = 0`.
  have hsemi (μ : ℂ) : f.maxGenEigenspace μ = f.eigenspace μ := by
    refine f.maxGenEigenspace_eq_eigenspace_of_ker_sq_le fun v hv ↦ ?_
    have hv2 : (f - μ • 1) ((f - μ • 1) v) = 0 := by simpa [sq] using hv
    have hw : T (T v - μ • v) = μ • (T v - μ • v) := by
      rw [← sub_eq_zero, ← hv2]
      simp [f]
    have hinner : ⟪T v - μ • v, T v - μ • v⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, ← adjoint_inner_left, h μ _ hw, inner_smul_left,
        RCLike.conj_conj, sub_self]
    simpa [f] using inner_self_eq_zero.1 hinner
  have htop : ⨆ μ, f.eigenspace μ = ⊤ := by
    simpa [hsemi] using f.iSup_maxGenEigenspace_eq_top
  -- On a `μ`-eigenvector both `T† T` and `T T†` act as `|μ|²`.
  have hle : ⨆ μ, f.eigenspace μ ≤
      LinearMap.eqLocus ((star T * T : E →L[ℂ] E) : E →ₗ[ℂ] E) (T * star T : E →L[ℂ] E) := by
    refine iSup_le fun μ x hx ↦ ?_
    replace hx : T x = μ • x := by simpa [f] using mem_eigenspace_iff.1 hx
    rw [LinearMap.mem_eqLocus]
    simp only [coe_coe, star_eq_adjoint, mul_apply_eq_comp]
    rw [hx, map_smul, h μ x hx, map_smul, hx, smul_comm]
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ ⨆ μ, f.eigenspace μ := by
    rw [htop]
    exact Submodule.mem_top
  simpa only [coe_coe] using LinearMap.mem_eqLocus.1 (hle hv)

end ContinuousLinearMap

open Function Module Module.End ComplexStarModule LinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

namespace LinearMap

/-- On a joint eigenspace of the real and imaginary parts of `T`, where `ℜ T` acts by `a` and
`ℑ T` by `b`, the operator `T` acts by `a + i b`. Normality is not needed here; finite
dimensionality only enters because the adjoint, hence `ℜ T` and `ℑ T`, is defined on
finite-dimensional spaces. -/
theorem apply_eq_smul_of_mem_eigenspace_realPart_imaginaryPart (T : E →ₗ[ℂ] E)
    {a b : ℂ} {v : E} (ha : v ∈ eigenspace (ℜ T : E →ₗ[ℂ] E) a)
    (hb : v ∈ eigenspace (ℑ T : E →ₗ[ℂ] E) b) :
    T v = (a + Complex.I * b) • v := by
  rw [← realPart_add_I_smul_imaginaryPart T, LinearMap.add_apply, LinearMap.smul_apply,
    mem_eigenspace_iff.mp ha, mem_eigenspace_iff.mp hb, add_smul, mul_smul]

end LinearMap

namespace Commute

/-- Finite-dimensional Fuglede: an operator commuting with a normal operator also commutes
with its adjoint. -/
theorem star_right_of_isStarNormal {T S : E →ₗ[ℂ] E} [IsStarNormal S]
    (h : Commute T S) : Commute T (star S) := by
  have := FiniteDimensional.completeSpace ℂ E
  -- Transfer commutation along the endomorphism algebra equivalence in both directions.
  have hc := h.map (Module.End.toContinuousLinearMap (𝕜 := ℂ) E)
  have hs := IsStarNormal.commute_star_right (a := S.toContinuousLinearMap) inferInstance hc
  rw [← toContinuousLinearMap_star] at hs
  exact hs.of_map (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).injective

/-- If `T` is normal and commutes with `S`, then the real and imaginary parts of `T` and `S`
commute in all four combinations. -/
theorem realPart_imaginaryPart_of_isStarNormal {T S : E →ₗ[ℂ] E}
    [IsStarNormal T] (h : Commute T S) :
    Commute (ℜ T : E →ₗ[ℂ] E) (ℜ S : E →ₗ[ℂ] E) ∧
      Commute (ℜ T : E →ₗ[ℂ] E) (ℑ S : E →ₗ[ℂ] E) ∧
      Commute (ℑ T : E →ₗ[ℂ] E) (ℜ S : E →ₗ[ℂ] E) ∧
      Commute (ℑ T : E →ₗ[ℂ] E) (ℑ S : E →ₗ[ℂ] E) := by
  have h₃ := h.symm.star_right_of_isStarNormal.symm
  have h₂ : Commute T (star S) := by
    simpa using h.symm.star_right_of_isStarNormal.star_star.symm
  have h₄ := h.star_star
  -- Expand multiplication, use the four commutation relations, then normalize scalars.
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [realPart_apply_coe, imaginaryPart_apply_coe, commute_iff_eq,
      smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
      h.eq, h₂.eq, h₃.eq, h₄.eq]
    module

end Commute

namespace TauCeti

/-- A commuting family of normal operators has a common orthonormal eigenbasis, indexed by
any finite type of cardinality equal to the dimension. No finiteness of the family is needed. -/
theorem exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (T : ι → E →ₗ[ℂ] E) (hT : ∀ i, IsStarNormal (T i))
    (hC : Pairwise (Commute on T))
    {κ : Type*} [Fintype κ] (hκ : Fintype.card κ = finrank ℂ E) :
    ∃ (b : OrthonormalBasis κ ℂ E) (μ : ι → κ → ℂ),
      ∀ i j, T i (b j) = μ i j • b j := by
  classical
  have := FiniteDimensional.completeSpace ℂ E
  have hcomm (i j : ι) : Commute (T i) (T j) :=
    if h : i = j then h ▸ Commute.refl _ else hC h
  -- All real and imaginary parts are symmetric and commute with one another.
  let S : ι × Bool → E →ₗ[ℂ] E := fun p => if p.2 then ℑ (T p.1) else ℜ (T p.1)
  have hS (p : ι × Bool) : (S p).IsSymmetric := by
    rw [isSymmetric_iff_isSelfAdjoint]
    rcases p with ⟨i, _ | _⟩
    exacts [(ℜ (T i)).property, (ℑ (T i)).property]
  have hSC : Pairwise (Commute on S) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ -
    have := hT i
    have h := (hcomm i j).realPart_imaginaryPart_of_isStarNormal
    cases a <;> cases b
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  obtain ⟨b, μ, hμ⟩ :=
    IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute hS hSC hκ
  refine ⟨b, fun i j => μ (i, false) j + Complex.I * μ (i, true) j, fun i j => ?_⟩
  exact (T i).apply_eq_smul_of_mem_eigenspace_realPart_imaginaryPart
    (by simpa [S, mem_eigenspace_iff] using hμ (i, false) j)
    (by simpa [S, mem_eigenspace_iff] using hμ (i, true) j)

end TauCeti

namespace LinearMap

/-- **The spectral theorem for normal operators.** A normal operator on a finite-dimensional
complex inner product space has an orthonormal basis of eigenvectors. The basis may be indexed by
any finite type whose cardinality is the dimension of the space. -/
theorem exists_orthonormalBasis_apply_eq_smul_of_isStarNormal (T : E →ₗ[ℂ] E) [IsStarNormal T]
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℂ E) :
    ∃ (b : OrthonormalBasis ι ℂ E) (μ : ι → ℂ), ∀ i, T (b i) = μ i • b i := by
  obtain ⟨b, μ, hb⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (fun _ : Unit => T) (fun _ => inferInstance) (fun _ _ _ => Commute.refl _) hι
  exact ⟨b, μ (), hb ()⟩

end LinearMap

namespace LinearIsometryEquiv

/-- A linear isometric automorphism on a finite-dimensional inner product space is normal. -/
instance isStarNormal_toLinearMap {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (U : V ≃ₗᵢ[𝕜] V) :
    IsStarNormal U.toLinearMap := by
  refine ⟨?_⟩
  rw [commute_iff_eq, LinearMap.star_eq_adjoint, U.adjoint_toLinearMap_eq_symm]
  ext x
  simp

end LinearIsometryEquiv

namespace LinearMap

/-- A normal operator on a finite-dimensional complex inner product space is semisimple: by the
spectral theorem its eigenspaces span the space. -/
theorem isFinitelySemisimple_of_isStarNormal (T : E →ₗ[ℂ] E) [IsStarNormal T] :
    IsFinitelySemisimple T := by
  obtain ⟨b, ν, hb⟩ := T.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (ι := Fin (finrank ℂ E)) (Fintype.card_fin _)
  have htop : ⨆ μ, eigenspace T μ = ⊤ := by
    rw [eq_top_iff, ← b.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (ν i) (mem_eigenspace_iff.2 (by simpa using hb i))
  exact (TauCeti.isSemisimple_of_iSup_eigenspace_eq_top htop).isFinitelySemisimple

/-- For a normal operator on a finite-dimensional complex inner product space, the algebraic
multiplicity of an eigenvalue, its multiplicity as a root of the characteristic polynomial, is its
geometric multiplicity. -/
theorem rootMultiplicity_charpoly_of_isStarNormal (T : E →ₗ[ℂ] E) [IsStarNormal T] (μ : ℂ) :
    T.charpoly.rootMultiplicity μ = finrank ℂ (eigenspace T μ) :=
  (T.isFinitelySemisimple_of_isStarNormal).rootMultiplicity_charpoly μ

end LinearMap

namespace LinearMap

/-- **The spectral theorem for normal operators, with a prescribed listing of the eigenvalues.**
If `α : ι → ℂ` lists the roots of the characteristic polynomial of a normal operator `T`, with
multiplicity, then `T` has an orthonormal basis `b` of eigenvectors indexed by `ι` with
`T (b i) = α i • b i`. -/
theorem exists_orthonormalBasis_apply_eq_smul_of_map_eq_roots (T : E →ₗ[ℂ] E) [IsStarNormal T]
    {ι : Type*} [Fintype ι] {α : ι → ℂ}
    (hα : Multiset.map α Finset.univ.val = T.charpoly.roots) :
    ∃ b : OrthonormalBasis ι ℂ E, ∀ i, T (b i) = α i • b i := by
  classical
  obtain ⟨b, μ, hb⟩ := T.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (ι := Fin (finrank ℂ E)) (Fintype.card_fin _)
  have hμ := b.toBasis.roots_charpoly_of_apply T (a := μ) (by simpa using hb)
  -- Match the listing `α` with the eigenvalues `μ` of the basis `b`, then reindex `b`.
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_occCount_eq (u := α) (v := μ) fun c ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ, hα, hμ]
  refine ⟨b.reindex σ.symm, fun i ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hb, ← hσ, Function.comp_apply]

end LinearMap
