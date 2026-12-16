/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Group.HomCompletion
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm
public import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
public import TauCeti.Analysis.Normed.Operator.NormedAddGroupHom
public import TauCeti.Analysis.Variational.QuadraticEnergy
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Order.Northcott.Enumeration

/-!
# The spectrum of a coercive variational problem

Let `B` be a bounded coercive bilinear form on a real Hilbert space `V` and let `J : V →L[ℝ] H`
be a continuous linear map into a real inner-product space.  The **variational eigenvalue
problem** attached to this pair asks for `κ : ℝ` and `u ≠ 0` with

`B u v = κ ⟪J u, J v⟫` for every `v : V`.

This file studies that problem through the **solution operator** on `H`.  For `h : H`,
Lax--Milgram produces the unique `u : V` with `B u v = ⟪h, J v⟫` for all `v`; the map
`h ↦ u` is `IsCoercive.formSolutionMap`, and composing it with `J` gives
`IsCoercive.formSolutionOperator`, an operator `S : H →L[ℝ] H`. These constructions, their
kernel and eigenvector correspondence, and their compactness, symmetry and positivity properties
do not require `H` to be complete. Spectral existence and triviality of the orthogonal complement
of the eigenspaces also hold without completeness; the Hilbert-basis theorem, density of the range
of `S` and invertibility of `I + S` assume it.

`S` is the right object to spectralize.  It is compact as soon as `J` is, it is symmetric as
soon as `B` is, and its nonzero eigenvalues are exactly the reciprocals of the variational
eigenvalues: `S` has eigenvalue `κ⁻¹` at `κ • J u` precisely when `u` solves the variational
eigenvalue problem for `κ`. Mathlib's spectral theorem for compact symmetric operators applies
on the completion of `H`. The factorization through `V` brings eigenvectors at nonzero eigenvalues
back into `H`, yielding spectral existence and trivial orthogonal complement of the eigenspaces.
Eigenspaces at *nonzero* eigenvalues are finite dimensional. The eigenspace at `0` is the kernel
of `S`, which is `(range J)ᗮ` and so can be infinite dimensional; it vanishes when `J` has dense
range.

Coercivity forces every variational eigenvalue to be positive, and quantitatively to be at
least the coercivity constant whenever `J` is a contraction; this is the abstract form of the
statement that the first eigenvalue of a Dirichlet problem is bounded below by the constant in
the corresponding Poincaré inequality.  These estimates only need a real normed source and a
seminormed inner-product target, without completeness of either space.

The kernel of `S` is the orthogonal complement of the range of `J`
(`IsCoercive.ker_formSolutionOperator`), so dense range of `J` makes `S` injective.
This is the hypothesis under which every eigenvector of `S` comes from a variational
eigenfunction.

## Main declarations

* `IsCoercive.formSolutionMap`: the Lax--Milgram solution map `H →L[ℝ] V` of the forcing
  `v ↦ ⟪h, J v⟫`, characterized by `IsCoercive.apply_formSolutionMap`; for symmetric `B` it is
  the global minimizer of the quadratic energy
  (`IsCoercive.isMinOn_quadraticEnergy_iff_eq_formSolutionMap`).
* `IsCoercive.formSolutionOperator`: the induced solution operator `S : H →L[ℝ] H`, with
  `IsCoercive.isCompactOperator_formSolutionOperator`,
  `IsCoercive.isSymmetric_formSolutionOperator` and
  `IsCoercive.inner_formSolutionOperator_self_nonneg`.
* `IsCoercive.formSolutionMap_eq` and `IsCoercive.formSolutionOperator_eq`: these maps are the
  sesquilinear Lax--Milgram solution maps `InnerProductSpace.formSolutionMap` and
  `InnerProductSpace.formSolutionOperator` of `B` at `𝕜 = ℝ`.
* `IsCoercive.ker_formSolutionOperator`: the kernel of `S` is `(range J)ᗮ`, and
  `IsCoercive.formSolutionOperator_injective`: `S` is injective when `J` has dense range.
* `IsCoercive.denseRange_formSolutionOperator`: `S` has dense range when `H` is complete and `J`
  has dense range.
* `IsCoercive.isUnit_one_add_formSolutionOperator`: `I + S` is invertible when `H` is complete.
* `IsCoercive.hasEigenvalue_formSolutionOperator_iff`: the reciprocal correspondence between
  the nonzero eigenvalues of `S` and the variational eigenvalues.
* `IsCoercive.exists_ne_zero_forall_apply_eq_smul_inner`: existence of a variational
  eigenvalue.
* `IsCoercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner`: the reciprocal of the norm
  of the solution operator is a variational eigenvalue.
* `IsCoercive.pos_of_forall_apply_eq_smul_inner` and
  `IsCoercive.le_of_forall_apply_eq_smul_inner`: positivity of a variational eigenvalue, and
  the lower bound by the coercivity constant.
* `IsCoercive.orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot` and
  `IsCoercive.orthogonalComplement_iSup_eigenspaces_ne_zero_formSolutionOperator_eq_bot`: the
  eigenspaces of `S` have trivial orthogonal complement, and only the nonzero eigenvalues are
  needed when `S` is injective.
* `IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`: the variational eigenfunctions
  form an orthonormal basis of `H`.
* `IsCoercive.exists_hilbertBasis_nat_monotone`: when `H` is infinite-dimensional, that basis is
  indexed by `ℕ` with nondecreasing eigenvalues tending to infinity that exhaust the variational
  spectrum.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.5 (eigenvalues of symmetric elliptic
operators); H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 6.4.
-/

public section

noncomputable section

open Filter Module.End UniformSpace
open scoped InnerProductSpace

namespace IsCoercive

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-! ### The solution map and the solution operator -/

/-- The **Lax--Milgram solution map** of a coercive form `B` along `J : V →L[ℝ] H`: it sends
`h : H` to the unique `u : V` solving `B u v = ⟪h, J v⟫` for every `v : V`.  It is characterized
by `IsCoercive.apply_formSolutionMap` together with `IsCoercive.eq_formSolutionMap`. -/
def formSolutionMap (hB : IsCoercive B) (J : V →L[ℝ] H) : H →L[ℝ] V :=
  hB.solutionOfFunctional.comp (ContinuousLinearMap.toSesqForm J)

/-- The solution map solves the forcing functional `v ↦ ⟪h, J v⟫`. -/
theorem formSolutionMap_apply (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    hB.formSolutionMap J h = hB.solutionOfFunctional (ContinuousLinearMap.toSesqForm J h) := by
  simp only [formSolutionMap, ContinuousLinearMap.comp_apply]

/-- **The variational equation solved by the solution map.** -/
@[simp]
theorem apply_formSolutionMap (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) (v : V) :
    B (hB.formSolutionMap J h) v = ⟪h, J v⟫_ℝ := by
  simp only [formSolutionMap_apply, apply_solutionOfFunctional_eq,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- A vector solving the variational equation of `h` is the solution map's value at `h`. -/
theorem eq_formSolutionMap (hB : IsCoercive B) (J : V →L[ℝ] H) {h : H} {u : V}
    (hu : ∀ v : V, B u v = ⟪h, J v⟫_ℝ) : u = hB.formSolutionMap J h := by
  rw [formSolutionMap_apply]
  apply eq_solutionOfFunctional hB
  simpa only [ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] using hu

/-- For a symmetric coercive form and the forcing `v ↦ ⟪h, J v⟫`, the global minimizer of the
quadratic energy is the solution map's value `formSolutionMap J h`. -/
theorem isMinOn_quadraticEnergy_iff_eq_formSolutionMap (hB : IsCoercive B)
    (hsymm : ∀ u v, B u v = B v u) (J : V →L[ℝ] H) (h : H) {u : V} :
    IsMinOn (B.quadraticEnergy (ContinuousLinearMap.toSesqForm J h)) Set.univ u ↔
      u = hB.formSolutionMap J h := by
  rw [formSolutionMap_apply]
  exact hB.isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional hsymm _

/-- Value of `B.quadraticEnergy ((innerSL ℝ h).comp J)` at `hB.formSolutionMap J h` (its global
minimum value when `B` is symmetric), stated in `simp`-normal form for
`ContinuousLinearMap.toSesqForm J h` (`ContinuousLinearMap.toSesqForm_apply_coe`). -/
@[simp]
theorem quadraticEnergy_innerSL_comp_formSolutionMap (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    B.quadraticEnergy ((innerSL ℝ h).comp J) (hB.formSolutionMap J h) =
      -⟪h, J (hB.formSolutionMap J h)⟫_ℝ := by
  rw [ContinuousLinearMap.quadraticEnergy_real_apply, hB.apply_formSolutionMap]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

/-- The form perturbation operator on `V` is the solution map precomposed with `J`, where the
solution operator on `H` is the same pair of maps composed in the other order. -/
theorem formPerturbationOperator_eq_comp (hB : IsCoercive B) (J : V →L[ℝ] H) :
    hB.formPerturbationOperator J = (hB.formSolutionMap J).comp J := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  exact eq_formSolutionMap hB J fun v => hB.apply_formPerturbationOperator J u v

/-- The **solution operator** of a coercive form `B` along `J : V →L[ℝ] H`: it sends `h : H` to
`J u`, where `u` is the solution of `B u v = ⟪h, J v⟫`.  For a coercive elliptic form and the
inclusion of a Sobolev space into `L²` it is the operator inverting the elliptic problem, whose
nonzero eigenvalues are the reciprocals of the variational eigenvalues. -/
def formSolutionOperator (hB : IsCoercive B) (J : V →L[ℝ] H) : H →L[ℝ] H :=
  J.comp (hB.formSolutionMap J)

/-- The solution operator is `J` applied to the solution of the variational equation. -/
@[simp]
theorem formSolutionOperator_apply (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    hB.formSolutionOperator J h = J (hB.formSolutionMap J h) := by
  rw [formSolutionOperator, ContinuousLinearMap.comp_apply]

/-- Over `ℝ`, the solution map of a coercive form is the sesquilinear Lax--Milgram solution map
`InnerProductSpace.formSolutionMap` of the same form. -/
theorem formSolutionMap_eq (hB : IsCoercive B) (J : V →L[ℝ] H)
    (hB' : IsUnit (InnerProductSpace.continuousLinearMapOfBilin B)) :
    hB.formSolutionMap J = InnerProductSpace.formSolutionMap B hB' J :=
  ContinuousLinearMap.ext fun h =>
    InnerProductSpace.eq_formSolutionMap B hB' J (hB.apply_formSolutionMap J h)

/-- Over `ℝ`, the solution operator of a coercive form is the sesquilinear Lax--Milgram solution
operator `InnerProductSpace.formSolutionOperator` of the same form. -/
theorem formSolutionOperator_eq (hB : IsCoercive B) (J : V →L[ℝ] H)
    (hB' : IsUnit (InnerProductSpace.continuousLinearMapOfBilin B)) :
    hB.formSolutionOperator J = InnerProductSpace.formSolutionOperator B hB' J := by
  rw [formSolutionOperator, InnerProductSpace.formSolutionOperator_eq_comp,
    hB.formSolutionMap_eq J hB']

/-- Passing the target to its completion preserves the solution map on the original space. -/
@[simp]
theorem formSolutionMap_toComplL_apply (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    hB.formSolutionMap (Completion.toComplL.comp J) (h : Completion H) =
      hB.formSolutionMap J h := by
  apply (hB.eq_formSolutionMap (Completion.toComplL.comp J) ?_).symm
  intro v
  simp only [apply_formSolutionMap, ContinuousLinearMap.comp_apply, Completion.coe_toComplL,
    Completion.inner_coe]

/-- The solution operator on the completion agrees with the original operator on embedded
vectors. -/
-- Rewrite the completion action before the generic `formSolutionOperator_apply` expansion.
@[simp high]
theorem formSolutionOperator_toComplL_apply (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    hB.formSolutionOperator (Completion.toComplL.comp J) (h : Completion H) =
      (hB.formSolutionOperator J h : Completion H) := by
  simp only [formSolutionOperator_apply, formSolutionMap_toComplL_apply,
    ContinuousLinearMap.comp_apply, Completion.coe_toComplL]

/-- Passing the target to its completion preserves the norm of the solution operator. -/
@[simp]
theorem norm_formSolutionOperator_toComplL (hB : IsCoercive B) (J : V →L[ℝ] H) :
    ‖hB.formSolutionOperator (Completion.toComplL.comp J)‖ = ‖hB.formSolutionOperator J‖ := by
  let S := hB.formSolutionOperator J
  -- Use the bounded-additive completion norm theorem through the underlying function.
  let Sg := S.toAddMonoidHom.mkNormedAddGroupHom ‖S‖ S.le_opNorm
  have hSg : ⇑Sg = S := by
    simpa only [LinearMap.toAddMonoidHom_coe (S : H →ₗ[ℝ] H),
      ContinuousLinearMap.coe_coe S] using
      NormedAddGroupHom.coe_mkNormedAddGroupHom S.toAddMonoidHom ‖S‖ S.le_opNorm
  have hext : ⇑(hB.formSolutionOperator (Completion.toComplL.comp J)) = Sg.completion := by
    apply Completion.ext (hB.formSolutionOperator (Completion.toComplL.comp J)).continuous
      Sg.completion.continuous
    intro h
    simp only [formSolutionOperator_toComplL_apply, NormedAddGroupHom.completion_coe, hSg, S]
  calc
    ‖hB.formSolutionOperator (Completion.toComplL.comp J)‖ = ‖Sg.completion‖ :=
      ContinuousLinearMap.norm_eq_normedAddGroupHom _ _ (congrFun hext)
    _ = ‖Sg‖ := Sg.norm_completion
    _ = ‖hB.formSolutionOperator J‖ :=
      (S.norm_eq_normedAddGroupHom Sg fun h => (congrFun hSg h).symm).symm

/-! ### Compactness, symmetry, positivity -/

/-- The solution operator is compact as soon as `J` is. -/
theorem isCompactOperator_formSolutionOperator (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) : IsCompactOperator (hB.formSolutionOperator J) := by
  rw [formSolutionOperator]
  exact hJ.comp_clm (hB.formSolutionMap J)

/-- The solution operator is symmetric as soon as the form is. -/
theorem isSymmetric_formSolutionOperator (hB : IsCoercive B) (J : V →L[ℝ] H)
    (hsymm : ∀ u v : V, B u v = B v u) :
    LinearMap.IsSymmetric (hB.formSolutionOperator J : H →ₗ[ℝ] H) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, formSolutionOperator_apply]
  calc ⟪J (hB.formSolutionMap J x), y⟫_ℝ
      = ⟪y, J (hB.formSolutionMap J x)⟫_ℝ := real_inner_comm _ _
    _ = B (hB.formSolutionMap J y) (hB.formSolutionMap J x) :=
        (apply_formSolutionMap hB J y _).symm
    _ = B (hB.formSolutionMap J x) (hB.formSolutionMap J y) := hsymm _ _
    _ = ⟪x, J (hB.formSolutionMap J y)⟫_ℝ := apply_formSolutionMap hB J x _

/-- The quadratic form of the solution operator is the energy of the solution. -/
theorem inner_formSolutionOperator_self (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    ⟪h, hB.formSolutionOperator J h⟫_ℝ =
      B (hB.formSolutionMap J h) (hB.formSolutionMap J h) :=
  (apply_formSolutionMap hB J h _).symm

/-- The solution operator is positive semidefinite: its quadratic form is the energy of the
solution, which coercivity keeps nonnegative. -/
theorem inner_formSolutionOperator_self_nonneg (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    0 ≤ ⟪h, hB.formSolutionOperator J h⟫_ℝ := by
  rw [inner_formSolutionOperator_self]
  exact hB.apply_self_nonneg _

/-! ### The kernel of the solution operator -/

/-- The solution operator kills exactly the vectors orthogonal to the range of `J`. -/
theorem formSolutionOperator_apply_eq_zero_iff (hB : IsCoercive B) (J : V →L[ℝ] H) (h : H) :
    hB.formSolutionOperator J h = 0 ↔ ∀ v : V, ⟪h, J v⟫_ℝ = 0 := by
  constructor
  · intro hzero v
    obtain ⟨C, hC, hle⟩ := id hB
    have hself : B (hB.formSolutionMap J h) (hB.formSolutionMap J h) = 0 := by
      rw [apply_formSolutionMap, ← formSolutionOperator_apply, hzero, inner_zero_right]
    have hnorm : ‖hB.formSolutionMap J h‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖hB.formSolutionMap J h‖ := (norm_nonneg _).lt_of_ne (Ne.symm hne)
      have h2 : 0 < C * ‖hB.formSolutionMap J h‖ * ‖hB.formSolutionMap J h‖ :=
        mul_pos (mul_pos hC hpos) hpos
      linarith [hle (hB.formSolutionMap J h)]
    have hzero' : hB.formSolutionMap J h = 0 := norm_eq_zero.mp hnorm
    rw [← apply_formSolutionMap hB J h v, hzero']
    simp
  · intro horth
    have hsol : (0 : V) = hB.formSolutionMap J h :=
      eq_formSolutionMap hB J fun v => by rw [horth v]; simp
    rw [formSolutionOperator_apply, ← hsol, map_zero]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The solution operator is nonzero whenever the map defining it is nonzero. -/
theorem formSolutionOperator_ne_zero (hB : IsCoercive B) {J : V →L[ℝ] H} (hJ : J ≠ 0) :
    hB.formSolutionOperator J ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : V, J w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hJ
  intro hzero
  have hJw : hB.formSolutionOperator J (J w) = 0 := by rw [hzero, zero_apply]
  exact hw (inner_self_eq_zero.mp
    ((hB.formSolutionOperator_apply_eq_zero_iff J (J w)).mp hJw w))

/-- **The kernel of the solution operator** is the orthogonal complement of the range of `J`;
`IsCoercive.eigenspace_formSolutionOperator_zero_eq_bot` draws the consequence for a `J` with
dense range. -/
theorem ker_formSolutionOperator (hB : IsCoercive B) (J : V →L[ℝ] H) :
    LinearMap.ker (hB.formSolutionOperator J : H →ₗ[ℝ] H) =
      (LinearMap.range (J : V →ₗ[ℝ] H))ᗮ := by
  ext h
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    formSolutionOperator_apply_eq_zero_iff hB J h, Submodule.mem_orthogonal]
  constructor
  · rintro hh - ⟨v, rfl⟩
    rw [real_inner_comm]
    exact hh v
  · intro hh v
    rw [real_inner_comm]
    exact hh (J v) ⟨v, rfl⟩

/-- With `J` of dense range, `0` is not an eigenvalue of the solution operator. -/
theorem eigenspace_formSolutionOperator_zero_eq_bot (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : DenseRange J) :
    eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) 0 = ⊥ := by
  rw [eigenspace_zero]
  refine le_antisymm (fun h hh => ?_) bot_le
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    formSolutionOperator_apply_eq_zero_iff hB J h] at hh
  exact (Submodule.mem_bot ℝ).mpr (hJ.eq_zero_of_inner_left ℝ hh)

/-- With `J` of dense range, the solution operator is injective. -/
theorem formSolutionOperator_injective (hB : IsCoercive B) {J : V →L[ℝ] H} (hJ : DenseRange J) :
    Function.Injective (hB.formSolutionOperator J) :=
  LinearMap.ker_eq_bot.1 ((eigenspace_zero _).symm.trans
    (hB.eigenspace_formSolutionOperator_zero_eq_bot hJ))

/-- When `H` is complete and `J` has dense range, the solution operator has dense range. -/
theorem denseRange_formSolutionOperator [CompleteSpace H] (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : DenseRange J) : DenseRange (hB.formSolutionOperator J) := by
  have horth : (LinearMap.range (hB.formSolutionOperator J : H →ₗ[ℝ] H))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have hself : ⟪g, hB.formSolutionOperator J g⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hg _ (LinearMap.mem_range_self _ g)
    rw [inner_formSolutionOperator_self] at hself
    have hw : hB.formSolutionMap J g = 0 := by
      by_contra hne
      exact (hB.apply_self_pos hne).ne' hself
    refine (injective_iff_map_eq_zero _).1 (hB.formSolutionOperator_injective hJ) g ?_
    rw [formSolutionOperator_apply, hw, map_zero]
  simpa [DenseRange, LinearMap.coe_range] using Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 horth)

/-- When `H` is complete, `I + S` is invertible for the solution operator `S`. -/
theorem isUnit_one_add_formSolutionOperator [CompleteSpace H] (hB : IsCoercive B)
    (J : V →L[ℝ] H) : IsUnit (1 + hB.formSolutionOperator J) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ one_pos fun h => ?_
  have hS := hB.inner_formSolutionOperator_self_nonneg J h
  simp only [NNReal.coe_one, mul_one, add_apply, one_apply_eq_self, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm] at hS ⊢
  exact (le_add_of_nonneg_right hS).trans (Real.le_norm_self _)

/-! ### Variational eigenvalues -/

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- A variational eigenvalue is positive: coercivity bounds the energy of an eigenfunction
below by a positive multiple of its squared norm. -/
theorem pos_of_forall_apply_eq_smul_inner (hB : IsCoercive B) (J : V →L[ℝ] H) {kappa : ℝ}
    {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ) : 0 < kappa := by
  have henergy := hB.apply_self_pos hu
  rw [heq u] at henergy
  exact pos_of_mul_pos_left henergy real_inner_self_nonneg

/-- **A variational eigenvalue is at least the coercivity constant**, when `J` is a
contraction.  For the Dirichlet problem this is the statement that the first eigenvalue is
bounded below by the constant appearing in the Poincaré inequality. -/
theorem le_of_forall_apply_eq_smul_inner (hB : IsCoercive B) {J : V →L[ℝ] H} {C : ℝ}
    (hlower : ∀ w : V, C * ‖w‖ ^ 2 ≤ B w w) (hJ : ∀ w : V, ‖J w‖ ≤ ‖w‖) {kappa : ℝ} {u : V}
    (hu : u ≠ 0) (heq : ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ) : C ≤ kappa := by
  have hkappa : 0 < kappa := hB.pos_of_forall_apply_eq_smul_inner J hu heq
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hself : B u u = kappa * ‖J u‖ ^ 2 := by
    rw [heq u, real_inner_self_eq_norm_sq]
  have hJu : ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have := hJ u
    nlinarith [norm_nonneg (J u)]
  have hstep : kappa * ‖J u‖ ^ 2 ≤ kappa * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hJu hkappa.le
  have hsq : 0 < ‖u‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by linarith [hlower u]) hsq

/-- **A variational eigenfunction has nonzero image in `H`.**  If `J u` vanished, the
eigenvalue equation would make the energy of `u` vanish too, which coercivity forbids for
`u ≠ 0`. -/
theorem apply_ne_zero_of_forall_apply_eq_smul_inner (hB : IsCoercive B) (J : V →L[ℝ] H)
    {kappa : ℝ} {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ) :
    J u ≠ 0 := by
  intro hzero
  obtain ⟨C, hC, hle⟩ := id hB
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hself : B u u = 0 := by rw [heq u, hzero, inner_zero_left, mul_zero]
  have h2 : 0 < C * ‖u‖ * ‖u‖ := mul_pos (mul_pos hC hpos) hpos
  linarith [hle u]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- A variational eigenfunction produces an eigenvector of the solution operator with
eigenvalue `κ⁻¹`; coercivity ensures that `κ` is positive. -/
theorem hasEigenvector_formSolutionOperator (hB : IsCoercive B) (J : V →L[ℝ] H) {kappa : ℝ}
    {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ) :
    HasEigenvector (hB.formSolutionOperator J : H →ₗ[ℝ] H) kappa⁻¹ (kappa • J u) := by
  have hkappa := (hB.pos_of_forall_apply_eq_smul_inner J hu heq).ne'
  have hsol : u = hB.formSolutionMap J (kappa • J u) :=
    eq_formSolutionMap hB J fun v => by rw [heq v, real_inner_smul_left]
  refine ⟨mem_eigenspace_iff.mpr ?_,
    smul_ne_zero hkappa (hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hu heq)⟩
  rw [ContinuousLinearMap.coe_coe, formSolutionOperator_apply, ← hsol, smul_smul,
    inv_mul_cancel₀ hkappa, one_smul]

/-- On a variational eigenfunction `u` with nonzero eigenvalue `κ`, the solution operator acts as
`S (J u) = κ⁻¹ J u`. -/
theorem formSolutionOperator_apply_eq_inv_smul (hB : IsCoercive B) {J : V →L[ℝ] H}
    {u : V} {κ : ℝ} (hκ : κ ≠ 0) (heq : ∀ v, B u v = κ * ⟪J u, J v⟫_ℝ) :
    hB.formSolutionOperator J (J u) = κ⁻¹ • J u := by
  have hsol : κ⁻¹ • u = hB.formSolutionMap J (J u) :=
    hB.eq_formSolutionMap J fun v ↦ by
      rw [_root_.map_smul, _root_.smul_apply, heq, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hκ,
        one_mul]
  rw [formSolutionOperator_apply, ← hsol, _root_.map_smul]

/-- An eigenvector of the solution operator with nonzero eigenvalue produces a variational
eigenfunction for the reciprocal eigenvalue. -/
theorem exists_forall_apply_eq_smul_inner (hB : IsCoercive B) (J : V →L[ℝ] H) {mu : ℝ}
    (hmu : mu ≠ 0) (h : HasEigenvalue (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu) :
    ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = mu⁻¹ * ⟪J u, J v⟫_ℝ := by
  obtain ⟨w, hw, hwne⟩ := h.exists_hasEigenvector
  have hSw : J (hB.formSolutionMap J w) = mu • w := by
    have := mem_eigenspace_iff.mp hw
    rwa [ContinuousLinearMap.coe_coe, formSolutionOperator_apply] at this
  refine ⟨hB.formSolutionMap J w, ?_, fun v => ?_⟩
  · intro hzero
    rw [hzero, map_zero] at hSw
    rcases smul_eq_zero.mp hSw.symm with hz | hz
    · exact hmu hz
    · exact hwne hz
  · rw [apply_formSolutionMap, hSw, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hmu,
      one_mul]

/-- **The variational eigenvalues are the reciprocals of the nonzero eigenvalues of the
solution operator.** -/
theorem hasEigenvalue_formSolutionOperator_iff (hB : IsCoercive B) (J : V →L[ℝ] H) {kappa : ℝ}
    (hkappa : kappa ≠ 0) :
    HasEigenvalue (hB.formSolutionOperator J : H →ₗ[ℝ] H) kappa⁻¹ ↔
      ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ := by
  constructor
  · intro h
    obtain ⟨u, hu, heq⟩ :=
      hB.exists_forall_apply_eq_smul_inner J (inv_ne_zero hkappa) h
    exact ⟨u, hu, by simpa only [inv_inv] using heq⟩
  · rintro ⟨u, hu, heq⟩
    exact hasEigenvalue_of_hasEigenvector
      (hB.hasEigenvector_formSolutionOperator J hu heq)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **The reciprocal of the norm of the solution operator is a variational eigenvalue.**
Compactness of `J` is what makes `‖S‖` itself an eigenvalue of `S`, and positivity of `S` is what
excludes `-‖S‖`. -/
private theorem exists_ne_zero_forall_apply_eq_inv_norm_smul_inner_of_completeSpace
    [CompleteSpace H] (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) (hsymm : ∀ u v : V, B u v = B v u)
    (hJne : J ≠ 0) :
    ∃ u : V, u ≠ 0 ∧
      ∀ v : V, B u v = ‖hB.formSolutionOperator J‖⁻¹ * ⟪J u, J v⟫_ℝ := by
  obtain ⟨w, hw⟩ : ∃ w : V, J w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hJne
  have _ : Nontrivial H := nontrivial_of_ne (J w) 0 hw
  set S := hB.formSolutionOperator J with hS
  have hSne : S ≠ 0 := by
    rw [hS]
    exact hB.formSolutionOperator_ne_zero hJne
  have hnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hSne
  have hcompact : IsCompactOperator S := hB.isCompactOperator_formSolutionOperator hJ
  have hsym : LinearMap.IsSymmetric (S : H →ₗ[ℝ] H) :=
    hB.isSymmetric_formSolutionOperator J hsymm
  have hnorm_or_neg : ‖S‖ ∈ spectrum ℝ S ∨ -‖S‖ ∈ spectrum ℝ S := by
    simp_rw [spectrum, Set.mem_compl_iff]
    by_contra! h
    obtain ⟨d, hd, hle⟩ := S.abs_rayleighQuotient_le_of_norm_mem_resolventSet h.1 h.2
    have hsup := ciSup_le hle
    have heq := ContinuousLinearMap.norm_eq_iSup_rayleighQuotient S hsym
    linarith
  have hnorm_mem : ‖S‖ ∈ spectrum ℝ S := hnorm_or_neg.resolve_right fun hneg => by
    have hneg_eigen : HasEigenvalue (S : H →ₗ[ℝ] H) (-‖S‖) :=
      (hcompact.hasEigenvalue_iff_mem_spectrum (neg_ne_zero.mpr hnorm_pos.ne')).mpr hneg
    have hnonneg : 0 ≤ -‖S‖ := eigenvalue_nonneg_of_nonneg hneg_eigen fun f => by
      simpa [hS] using hB.inner_formSolutionOperator_self_nonneg J f
    linarith
  have hnorm_eigen : HasEigenvalue (S : H →ₗ[ℝ] H) ‖S‖ :=
    (hcompact.hasEigenvalue_iff_mem_spectrum hnorm_pos.ne').mpr hnorm_mem
  refine (hB.hasEigenvalue_formSolutionOperator_iff J (inv_ne_zero hnorm_pos.ne')).mp ?_
  simpa only [hS, inv_inv] using hnorm_eigen

/-- **The reciprocal of the norm of the solution operator is a variational eigenvalue.**
Compactness of `J` ensures attainment, even when `H` is incomplete. -/
theorem exists_ne_zero_forall_apply_eq_inv_norm_smul_inner (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = B v u) (hJne : J ≠ 0) :
    ∃ u : V, u ≠ 0 ∧
      ∀ v : V, B u v = ‖hB.formSolutionOperator J‖⁻¹ * ⟪J u, J v⟫_ℝ := by
  have hJc : (Completion.toComplL : H →L[ℝ] Completion H).comp J ≠ 0 := by
    intro hz
    apply hJne
    ext v
    apply Completion.coe_injective
    simpa only [ContinuousLinearMap.comp_apply, Completion.coe_toComplL, zero_apply,
      Completion.coe_zero] using DFunLike.congr_fun hz v
  simpa only [norm_formSolutionOperator_toComplL, ContinuousLinearMap.comp_apply,
    Completion.coe_toComplL, Completion.inner_coe] using
    hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner_of_completeSpace
      (hJ.clm_comp (Completion.toComplL : H →L[ℝ] Completion H)) hsymm hJc

/-- **Existence of a variational eigenvalue.** For a symmetric form and a nonzero compact `J`,
the variational eigenvalue problem has a nonzero eigenvalue with an eigenfunction. -/
theorem exists_ne_zero_forall_apply_eq_smul_inner (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) (hsymm : ∀ u v : V, B u v = B v u) (hJne : J ≠ 0) :
    ∃ kappa : ℝ, kappa ≠ 0 ∧ ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ := by
  obtain ⟨u, hu, heq⟩ := hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ hsymm hJne
  exact ⟨_, inv_ne_zero (norm_ne_zero_iff.mpr (hB.formSolutionOperator_ne_zero hJne)),
    u, hu, heq⟩

/-! ### The spectral theorem for the solution operator -/

/-- Eigenspaces of the solution operator at nonzero eigenvalues are finite dimensional. -/
theorem finiteDimensional_eigenspace_formSolutionOperator (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) {mu : ℝ} (hmu : mu ≠ 0) :
    FiniteDimensional ℝ (eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu) :=
  IsCompactOperator.finiteDimensional_eigenspace
    (hB.isCompactOperator_formSolutionOperator hJ) hmu

/-- Every vector in an eigenspace of the completed solution operator at a nonzero eigenvalue
comes from the same eigenspace of the original operator. -/
theorem exists_mem_eigenspace_formSolutionOperator_of_mem_eigenspace_toComplL
    (hB : IsCoercive B) (J : V →L[ℝ] H) {mu : ℝ} {w : Completion H} (hmu : mu ≠ 0)
    (hw : w ∈ eigenspace
      (hB.formSolutionOperator (Completion.toComplL.comp J) : Completion H →ₗ[ℝ] Completion H)
      mu) :
    ∃ y ∈ eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu, (y : Completion H) = w := by
  let Jc : V →L[ℝ] Completion H := Completion.toComplL.comp J
  have heq : hB.formSolutionOperator Jc w = mu • w := mem_eigenspace_iff.mp hw
  let y : H := mu⁻¹ • J (hB.formSolutionMap Jc w)
  have hy : (y : Completion H) = w := by
    have hfactor : (J (hB.formSolutionMap Jc w) : Completion H) =
        hB.formSolutionOperator Jc w := by
      simp only [formSolutionOperator_apply, Jc, ContinuousLinearMap.comp_apply,
        Completion.coe_toComplL]
    simp only [y, Completion.coe_smul, hfactor, heq, smul_smul, inv_mul_cancel₀ hmu, one_smul]
  refine ⟨y, mem_eigenspace_iff.mpr ?_, hy⟩
  apply Completion.coe_injective
  simpa only [ContinuousLinearMap.coe_coe, ← formSolutionOperator_toComplL_apply, hy,
    Completion.coe_smul] using heq

/-- **The spectral theorem for the solution operator**: its eigenspaces have trivial orthogonal
complement in `H`, even when `H` is incomplete. -/
theorem orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = B v u) :
    (⨆ mu : ℝ, eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu)ᗮ = ⊥ := by
  let Jc : V →L[ℝ] Completion H := Completion.toComplL.comp J
  let Sc := hB.formSolutionOperator Jc
  have hsym := hB.isSymmetric_formSolutionOperator Jc hsymm
  have htotal := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (hB.isCompactOperator_formSolutionOperator
      (hJ.clm_comp (Completion.toComplL : H →L[ℝ] Completion H))) hsym
  refine le_antisymm (fun x hx => ?_) bot_le
  -- Test the image of `x` against the completed eigenspaces; it is automatically orthogonal
  -- to the kernel, and nonzero eigenvectors come from `H` through the factorization by `J`.
  have hScx : Sc (x : Completion H) = 0 := by
    apply (Submodule.mem_bot ℝ).mp
    rw [← htotal, ← Submodule.iInf_orthogonal]
    simp only [Submodule.mem_iInf, Submodule.mem_orthogonal']
    intro mu w hw
    have heq : Sc w = mu • w := mem_eigenspace_iff.mp hw
    have hinner : ⟪Sc (x : Completion H), w⟫_ℝ = ⟪(x : Completion H), Sc w⟫_ℝ := hsym _ _
    rw [hinner, heq, inner_smul_right]
    rcases eq_or_ne mu 0 with rfl | hmu
    · simp
    · obtain ⟨y, hy_eigen, hy⟩ :=
        hB.exists_mem_eigenspace_formSolutionOperator_of_mem_eigenspace_toComplL J hmu hw
      have hxy := (Submodule.mem_orthogonal' _ x).mp hx y (Submodule.mem_iSup_of_mem mu hy_eigen)
      rw [← hy, Completion.inner_coe, hxy, mul_zero]
  have hx_eigen : x ∈ eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) 0 := by
    apply mem_eigenspace_iff.mpr
    apply Completion.coe_injective
    simpa only [ContinuousLinearMap.coe_coe, Sc, Jc, formSolutionOperator_toComplL_apply,
      Completion.coe_smul, zero_smul, Completion.coe_zero] using hScx
  exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' _ x).mp hx x (Submodule.mem_iSup_of_mem 0 hx_eigen)))

/-- **The nonzero eigenspaces of the solution operator have trivial orthogonal complement**
when `J` is compact, the form is symmetric, and the solution operator is injective. -/
theorem orthogonalComplement_iSup_eigenspaces_ne_zero_formSolutionOperator_eq_bot
    (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    (hzero : eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) 0 = ⊥)
    (hsymm : ∀ u v : V, B u v = B v u) :
    (⨆ mu : ℝ, ⨆ _ : mu ≠ 0,
      eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu)ᗮ = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← hB.orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot hJ hsymm]
  refine Submodule.orthogonal_le (iSup_le fun mu => ?_)
  rcases eq_or_ne mu 0 with rfl | hne
  · rw [hzero]
    exact bot_le
  · exact le_iSup₂ (f := fun mu (_ : mu ≠ 0) =>
      eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H) mu) mu hne

/-- **The variational eigenfunctions form an orthonormal basis of `H`.**  For a symmetric form
and a compact `J` of dense range, `H` has an orthonormal basis `b` each of whose vectors is `J u`
for an eigenfunction `u` of the variational problem at a positive eigenvalue `κ`, and the
solution operator is diagonal in that basis: its value, equivalently the `J`-image of the
solution of `B u v = ⟪h, J v⟫`, is the eigenfunction expansion `∑ κ⁻¹ ⟪b i, h⟫ b i`.
This is the abstract form of the eigenfunction expansion of a symmetric elliptic operator; `H`
is not assumed separable, so the basis is indexed by a set of vectors of `H` as in
`exists_hilbertBasis`. -/
theorem exists_hilbertBasis_forall_apply_eq_smul_inner [CompleteSpace H] (hB : IsCoercive B)
    {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) (hJdense : DenseRange J) (hsymm : ∀ u v : V, B u v = B v u) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (kappa : s → ℝ) (u : s → V),
      ⇑b = ((↑) : s → H) ∧ (∀ x : s, 0 < kappa x) ∧ (∀ x : s, u x ≠ 0) ∧
      (∀ x : s, J (u x) = (x : H)) ∧
      (∀ (x : s) (v : V), B (u x) v = kappa x * ⟪J (u x), J v⟫_ℝ) ∧
      ∀ h : H, HasSum (fun x : s => (kappa x)⁻¹ • b.repr h x • b x)
        (hB.formSolutionOperator J h) := by
  have hker : LinearMap.ker (hB.formSolutionOperator J : H →ₗ[ℝ] H) = ⊥ := by
    rw [← eigenspace_zero]
    exact hB.eigenspace_formSolutionOperator_zero_eq_bot hJdense
  obtain ⟨s, b, nu, hb, hnu, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
    (hB.isCompactOperator_formSolutionOperator hJ)
    (hB.isSymmetric_formSolutionOperator J hsymm) hker
  have hdiag : ∀ x : s, hB.formSolutionOperator J (b x) = nu x • b x := by
    intro x
    rw [hb]
    simpa only [ContinuousLinearMap.coe_coe] using mem_eigenspace_iff.mp (hev x).1
  have hSx : ∀ x : s, J (hB.formSolutionMap J (x : H)) = nu x • (x : H) := by
    intro x
    simpa only [ContinuousLinearMap.coe_coe, formSolutionOperator_apply] using
      mem_eigenspace_iff.mp (hev x).1
  have hJu : ∀ x : s, J ((nu x)⁻¹ • hB.formSolutionMap J (x : H)) = (x : H) := fun x => by
    rw [map_smul, hSx, smul_smul, inv_mul_cancel₀ (hnu x), one_smul]
  have heq : ∀ (x : s) (v : V), B ((nu x)⁻¹ • hB.formSolutionMap J (x : H)) v =
      (nu x)⁻¹ * ⟪J ((nu x)⁻¹ • hB.formSolutionMap J (x : H)), J v⟫_ℝ := fun x v => by
    rw [hJu, map_smul, smul_apply, smul_eq_mul, apply_formSolutionMap]
  have hune : ∀ x : s, (nu x)⁻¹ • hB.formSolutionMap J (x : H) ≠ 0 := by
    intro x hzero
    have h0 := hJu x
    rw [hzero, map_zero] at h0
    exact (hev x).2 h0.symm
  refine ⟨s, b, fun x => (nu x)⁻¹, fun x => (nu x)⁻¹ • hB.formSolutionMap J (x : H), hb,
    fun x => hB.pos_of_forall_apply_eq_smul_inner J (hune x) (heq x), hune, hJu, heq, fun h => ?_⟩
  simpa only [inv_inv] using
    (hB.formSolutionOperator J).hasSum_smul_repr_of_apply_eq_smul b nu hdiag h

/-- **Finitely many variational eigenvalues below any bound.** For a compact `J` and an
orthonormal family of images `J uᵢ` of variational eigenfunctions with positive eigenvalues `κᵢ`,
only finitely many `κᵢ` lie below any given bound. -/
theorem finite_setOf_le_of_orthonormal (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJc : IsCompactOperator J) {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) {u : ι → V} (hJu : ∀ i, J (u i) = v i)
    (heq : ∀ i w, B (u i) w = κ i * ⟪J (u i), J w⟫_ℝ) (C : ℝ) :
    {i : ι | κ i ≤ C}.Finite := by
  rcases le_or_gt C 0 with hC | hC
  · refine Set.finite_empty.subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi
    linarith [hκ i]
  · have hS (i : ι) : hB.formSolutionOperator J (v i) = (κ i)⁻¹ • v i := by
      simpa only [hJu] using hB.formSolutionOperator_apply_eq_inv_smul (hκ i).ne' (heq i)
    have hfin := IsCompactOperator.finite_setOf_le_norm_of_orthonormal
      (hB.isCompactOperator_formSolutionOperator hJc)
      (T := (hB.formSolutionOperator J : H →ₗ[ℝ] H)) (μ := fun i ↦ (κ i)⁻¹)
      hv hS (inv_pos.2 hC)
    refine hfin.subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_inv, abs_of_pos (hκ i)] at hi ⊢
    exact inv_anti₀ (hκ i) hi

/-- **The variational eigenvalues as a nondecreasing sequence.** For a symmetric form and a
compact `J` of dense range into an infinite-dimensional Hilbert space `H`, there are a
nondecreasing sequence `0 < κ₀ ≤ κ₁ ≤ ⋯ → ∞` and an orthonormal basis `(bₖ)` of `H` with
`bₖ = J uₖ` and `B uₖ v = κₖ ⟪J uₖ, J v⟫` for every `v`. The sequence lists the variational
spectrum with multiplicity: `B w v = κ ⟪J w, J v⟫` has a nonzero solution `w` exactly when
`κ = κₖ` for some `k`. The solution operator is diagonal, `S h = ∑ₖ κₖ⁻¹ ⟪bₖ, h⟫ bₖ`. This lists
the basis of `IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`, whose eigenvalues have
finite sublevel sets (`IsCoercive.finite_setOf_le_of_orthonormal`), in nondecreasing order. -/
theorem exists_hilbertBasis_nat_monotone [CompleteSpace H] (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) (hJdense : DenseRange J)
    (hsymm : ∀ u v : V, B u v = B v u) (hH : ¬ FiniteDimensional ℝ H) :
    ∃ (b : HilbertBasis ℕ ℝ H) (kappa : ℕ → ℝ) (u : ℕ → V),
      Monotone kappa ∧ Tendsto kappa atTop atTop ∧ (∀ k, 0 < kappa k) ∧
      (∀ k, J (u k) = b k) ∧
      (∀ (k : ℕ) (v : V), B (u k) v = kappa k * ⟪J (u k), J v⟫_ℝ) ∧
      (∀ kappa' : ℝ, (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = kappa' * ⟪J w, J v⟫_ℝ) ↔
        ∃ k, kappa k = kappa') ∧
      ∀ h : H, HasSum (fun k => (kappa k)⁻¹ • b.repr h k • b k) (hB.formSolutionOperator J h) := by
  obtain ⟨s, B', kappa, u, hB', hpos, hune, hJu, heq, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ hJdense hsymm
  have hJu' (x : s) : J (u x) = B' x := by rw [hJu, hB']
  have hfin (R : ℝ) : {x : s | kappa x ≤ R}.Finite :=
    hB.finite_setOf_le_of_orthonormal hJ B'.orthonormal hpos hJu' heq R
  -- The basis is infinite, since `H` is infinite-dimensional.
  have : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact hH (Module.Finite.of_basis B'.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  -- Reindex the eigenbasis along the nondecreasing enumeration `e`.
  let b := B'.reindex e.symm
  have hb (k : ℕ) : b k = B' (e k) := by simp [b]
  -- A variational eigenvalue occurs in the sequence: otherwise its eigenfunction would be
  -- orthogonal to the whole eigenbasis.
  have hiff (kappa' : ℝ) :
      (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = kappa' * ⟪J w, J v⟫_ℝ) ↔ ∃ k, kappa (e k) = kappa' := by
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨u (e k), hune (e k), hk ▸ heq (e k)⟩⟩
    by_contra! hne
    refine hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hw hweq
      (B'.repr.map_eq_zero_iff.1 (lp.ext (funext fun x ↦ ?_)))
    have h := hsymm w (u x)
    rw [hweq, heq, hJu', real_inner_comm] at h
    rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    exact (mul_eq_mul_right_iff.1 h.symm).resolve_left (by simpa using hne (e.symm x))
  refine ⟨b, kappa ∘ e, u ∘ e, he, TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective,
    fun k ↦ hpos (e k), fun k ↦ by rw [hb]; exact hJu' (e k), fun k v ↦ heq (e k) v, hiff,
    fun h ↦ ?_⟩
  convert (e.hasSum_iff).2 (hsum h) using 1
  funext k
  simp only [Function.comp_apply, b, HilbertBasis.repr_reindex_apply, HilbertBasis.reindex_apply,
    Equiv.symm_symm]

end IsCoercive
