/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Homotopy
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity
import TauCeti.Analysis.Matrix.SymplecticGroup.PolarDisc
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.LinearAlgebra.Eigenspace.Det
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Circle.MonotoneArc

/-!
# The Conley–Zehnder index classifies nondegenerate symplectic paths in dimension two

The Conley–Zehnder index of a path of symplectic matrices from the identity to a matrix without
the eigenvalue `1` is invariant under homotopies through such paths
(`TauCeti.GLSymplectic.conleyZehnderIndex_eq_of_homotopy_of_not_hasEigenvalue_one`). This file
proves the converse for `2 × 2` matrices: two such paths with the same index are homotopic through
such paths (`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`), so the index is a
complete invariant of their homotopy classes
(`TauCeti.GLSymplectic.conleyZehnderIndex_eq_iff_exists_homotopy`). Here `Sp(2, ℝ)` is
`TauCeti.GLSymplectic ι ℝ` for a one-element index type `ι`, such as `Fin 1`.

In Taubes's count of pseudoholomorphic tori in `S¹ × Y_φ`, the four-twist label of an orbit torus
is read from the determinant signs of its twisted normal operators, and these are compared with the
signs `sgn det (1 ∓ P)` of the return map `P` by deforming the normal loop of the torus to a model
loop through loops along which those signs do not vanish. The fundamental solution of a loop is a
path in `Sp(2, ℝ)` from the identity to its return map. By this classification, the fundamental
solutions of two loops whose return maps have no eigenvalue `1` can be deformed into each other
through paths from the identity to matrices without the eigenvalue `1` exactly when their
Conley–Zehnder indices agree.

The proof has three steps.

* **Loops.** In the polar coordinates `Sp(2, ℝ) ≃ₜ D × S¹`
  (`TauCeti.GLSymplectic.polarDiscHomeomorph`) the disc is contractible and the circle coordinate is
  the map `ρ` whose degree along a loop is its Maslov index. So loops with the same Maslov index are
  homotopic (`TauCeti.GLSymplectic.homotopic_of_maslovIndex_eq`). Since a loop has
  Conley–Zehnder index `-2 μ`, paths with the same endpoints and the same index are homotopic
  relative to their endpoints (`TauCeti.GLSymplectic.homotopic_of_conleyZehnderIndex_eq`).
* **The endpoints.** Writing `A = √(A Aᵀ) realify (z)`, the positive factor is symmetric of
  determinant one, so its trace `T` is at least `2`, with equality only at the identity, and
  `trace A = T Re z`. Since `det (1 - A) = 2 - trace A`, the matrices with `det (1 - A) > 0` are
  joined to `-1` by turning `z` to `-1` and contracting the positive factor
  (`TauCeti.GLSymplectic.isPathConnected_setOf_det_one_sub_pos`), and those with
  `det (1 - A) < 0` are joined to each other by turning `z` to `1` and moving the positive factor
  in a punctured disc (`TauCeti.GLSymplectic.isPathConnected_setOf_det_one_sub_neg`).
* **Paths.** Paths `γ₀`, `γ₁` with the same index end in the same one of these two sets, because
  the parity of the index is the sign of `det (1 - B)`
  (`TauCeti.GLSymplectic.exists_int_conleyZehnderIndex_eq_of_one`). Sliding the endpoint of `γ₀`
  to that of `γ₁` inside this set does not change the index, by the homotopy axiom, and then the
  two paths are homotopic relative to their endpoints.

The same classification holds in `Sp(2n, ℝ)`, through the two components of the nondegenerate
matrices and `π₁(Sp(2n, ℝ)) = ℤ`; only the rank-two case, the normal bundle of a curve in a
four-manifold, is treated here, where the polar coordinates make both inputs explicit.

## Main results

* `TauCeti.GLSymplectic.maslovIndex_eq_iff_homotopic`: loops in `Sp(2, ℝ)` are homotopic exactly
  when they have the same Maslov index.
* `TauCeti.GLSymplectic.conleyZehnderIndex_eq_iff_homotopic`: paths in `Sp(2, ℝ)` with the same
  endpoints are homotopic relative to them exactly when they have the same Conley–Zehnder index.
* `TauCeti.GLSymplectic.isPathConnected_setOf_det_one_sub_pos`,
  `TauCeti.GLSymplectic.isPathConnected_setOf_det_one_sub_neg`: the two sets of matrices of
  `Sp(2, ℝ)` with `det (1 - A) > 0` and with `det (1 - A) < 0` are path connected.
* `TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`,
  `TauCeti.GLSymplectic.conleyZehnderIndex_eq_iff_exists_homotopy`: the Conley–Zehnder index
  classifies paths from the identity to matrices without the eigenvalue `1` up to homotopy through
  such paths.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999 (the Conley–Zehnder index of nondegenerate symplectic paths).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press, 2017, Section 2.2.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. **314** (1999),
  127–158, Lemma 3.2.
-/

public section

open Matrix Metric TauCeti
open scoped unitInterval

namespace TauCeti.GLSymplectic

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Unique ι]

/-! ### Loops -/

/-- **Loops in `Sp(2, ℝ)` with the same Maslov index are homotopic.** In the polar coordinates
`Sp(2, ℝ) ≃ₜ D × S¹` (`TauCeti.GLSymplectic.polarDiscHomeomorph`) the disc factor is contractible,
and the circle factor of a loop is the loop `ρ ∘ γ` whose degree is the Maslov index. -/
theorem homotopic_of_maslovIndex_eq {A : GLSymplectic ι ℝ} {γ₀ γ₁ : Path A A}
    (h : maslovIndex γ₀ = maslovIndex γ₁) : γ₀.Homotopic γ₁ := by
  set Φ := polarDiscHomeomorph ι
  have hdeg (γ : Path A A) :
      Circle.degree ((γ.map Φ.continuous).map continuous_snd) = maslovIndex γ := by
    rw [maslovIndex_def]
    exact Circle.degree_congr _ _ fun t ↦ by simp [Φ]
  have hc : ((γ₀.map Φ.continuous).map continuous_snd).Homotopic
      ((γ₁.map Φ.continuous).map continuous_snd) := by
    have h' : FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((γ₀.map Φ.continuous).map continuous_snd)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((γ₁.map Φ.continuous).map continuous_snd)) := by
      refine (Circle.fundamentalGroupMulEquiv _).injective ?_
      rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
        hdeg, hdeg, h]
    exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h')
  have hd : ((γ₀.map Φ.continuous).map continuous_fst).Homotopic
      ((γ₁.map Φ.continuous).map continuous_fst) := by
    have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact SimplyConnectedSpace.paths_homotopic _ _
  have hp : (γ₀.map Φ.continuous).Homotopic (γ₁.map Φ.continuous) := by
    have key (γ : Path A A) : Path.Homotopic.Quotient.mk (γ.map Φ.continuous) =
        Path.Homotopic.prod (Path.Homotopic.Quotient.mk ((γ.map Φ.continuous).map continuous_fst))
          (Path.Homotopic.Quotient.mk ((γ.map Φ.continuous).map continuous_snd)) :=
      (Path.Homotopic.prod_projLeft_projRight (a₁ := (Φ A).1) (b₁ := (Φ A).2)
        (Path.Homotopic.Quotient.mk (γ.map Φ.continuous))).symm
    exact Path.Homotopic.Quotient.exact ((key γ₀).trans ((congrArg₂ Path.Homotopic.prod
      (Path.Homotopic.Quotient.eq.2 hd) (Path.Homotopic.Quotient.eq.2 hc)).trans (key γ₁).symm))
  obtain ⟨F⟩ := hp
  exact ⟨(F.compContinuousMap Φ.symm.toContinuousMap).cast (by ext t; simp) (by ext t; simp)⟩

/-- **The Maslov index classifies loops in `Sp(2, ℝ)`**: two loops at the same base point are
homotopic relative to it exactly when they have the same Maslov index. -/
theorem maslovIndex_eq_iff_homotopic {A : GLSymplectic ι ℝ} {γ₀ γ₁ : Path A A} :
    maslovIndex γ₀ = maslovIndex γ₁ ↔ γ₀.Homotopic γ₁ :=
  ⟨homotopic_of_maslovIndex_eq, maslovIndex_eq_of_homotopic⟩

/-- **Paths in `Sp(2, ℝ)` with the same endpoints and the same Conley–Zehnder index are homotopic**
relative to their endpoints: the loop `γ₀ γ₁⁻¹` has index `0 = -2 μ`, hence Maslov index `0`. -/
theorem homotopic_of_conleyZehnderIndex_eq {A B : GLSymplectic ι ℝ} {γ₀ γ₁ : Path A B}
    (h : conleyZehnderIndex γ₀ = conleyZehnderIndex γ₁) : γ₀.Homotopic γ₁ := by
  have hμ : maslovIndex (γ₀.trans γ₁.symm) = maslovIndex (Path.refl A) := by
    have := conleyZehnderIndex_eq_neg_two_mul_maslovIndex (γ₀.trans γ₁.symm)
    rw [conleyZehnderIndex_trans, conleyZehnderIndex_symm, h, add_neg_cancel] at this
    rw [maslovIndex_refl]
    exact_mod_cast (mul_eq_zero.1 this.symm).resolve_left (by norm_num)
  have hl := Path.Homotopic.Quotient.eq.2 (homotopic_of_maslovIndex_eq hμ)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at hl
  refine Path.Homotopic.Quotient.exact ?_
  rw [← Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ₀),
    ← Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk γ₁),
    ← Path.Homotopic.Quotient.trans_assoc, hl, Path.Homotopic.Quotient.refl_trans]

/-- **The Conley–Zehnder index classifies paths in `Sp(2, ℝ)` with fixed endpoints**: two paths with
the same endpoints are homotopic relative to them exactly when they have the same index. -/
theorem conleyZehnderIndex_eq_iff_homotopic {A B : GLSymplectic ι ℝ} {γ₀ γ₁ : Path A B} :
    conleyZehnderIndex γ₀ = conleyZehnderIndex γ₁ ↔ γ₀.Homotopic γ₁ :=
  ⟨homotopic_of_conleyZehnderIndex_eq, conleyZehnderIndex_eq_of_homotopic⟩

/-! ### The trace in polar coordinates -/


omit [DecidableEq ι] in
/-- The trace of a matrix indexed by `ι ⊕ ι`, for a one-element type `ι`. -/
private theorem trace_sum_unique (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    M.trace = M (.inl default) (.inl default) + M (.inr default) (.inr default) := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- `det (1 - A) = 2 - trace A` for `A ∈ Sp(2, ℝ)`, read in `Fin 2` coordinates through
`Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one`. -/
private theorem det_one_sub_eq_two_sub_trace (A : GLSymplectic ι ℝ) :
    (1 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det =
      2 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).trace := by
  let e : ι ⊕ ι ≃ Fin 2 :=
    ((Equiv.ofUnique ι (Fin 1)).sumCongr (Equiv.ofUnique ι (Fin 1))).trans finSumFinEquiv
  rw [← det_one_sub_reindex e, det_one_sub_eq_two_sub_trace_of_det_eq_one
    (by rw [det_reindex_self, SymplecticGroup.det_eq_one
      (mem_iff_mem_symplecticGroup.1 A.property)]), trace_reindex_self]

open scoped MatrixOrder in
/-- The positive polar factor of `Φ⁻¹ (v, z)` does not depend on `z`. -/
private theorem sqrt_polarDiscHomeomorph_symm (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (z z' : Circle) :
    CFC.sqrt ((((polarDiscHomeomorph ι).symm (v, z) : GL (ι ⊕ ι) ℝ) :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * star (((polarDiscHomeomorph ι).symm (v, z) :
          GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      CFC.sqrt ((((polarDiscHomeomorph ι).symm (v, z') : GL (ι ⊕ ι) ℝ) :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * star (((polarDiscHomeomorph ι).symm (v, z') :
          GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
  rw [sqrt_mul_star_eq_exp_spSymmMatrix, sqrt_mul_star_eq_exp_spSymmMatrix]
  simp only [Homeomorph.apply_symm_apply]

open scoped MatrixOrder in
/-- **The polar factorization in coordinates**: `A = √(A Aᵀ) realify (ρ(A))`. -/
private theorem coe_eq_sqrt_mul_realify (A : GLSymplectic ι ℝ) :
    ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *
        (diagonal fun _ : ι ↦ (maslovPhase A : ℂ)).realify := by
  have h := val_polarDiscHomeomorph_symm_apply (ι := ι) (polarDiscHomeomorph ι A)
  rw [Homeomorph.symm_apply_apply, polarDiscHomeomorph_apply_snd] at h
  rw [sqrt_mul_star_eq_exp_spSymmMatrix]
  exact h


open scoped MatrixOrder in
/-- **The trace of the positive polar factor.** For `A ∈ Sp(2, ℝ)` the positive polar factor
`P = √(A Aᵀ)` is positive semidefinite of determinant one, so `trace P ≥ 2`, with equality only
for `P = 1`. -/
private theorem two_le_trace_sqrt (A : GLSymplectic ι ℝ) :
    2 ≤ (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).trace ∧
      ((CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).trace = 2 →
        CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
          star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) = 1) := by
  have hP : (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
      star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  -- The positive polar factor is `exp [[a, b], [b, -a]]`, of determinant `exp 0 = 1`.
  have hdet : (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
      star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).det = 1 := by
    rw [sqrt_mul_star_eq_exp_spSymmMatrix]
    simp only [det_exp, trace_sum_unique, spSymmMatrix_apply_inl_inl, spSymmMatrix_apply_inr_inr,
      ite_true, add_neg_cancel, NormedSpace.exp_zero]
  set P := CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
      star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
  have hsymm : P (.inr default) (.inl default) = P (.inl default) (.inr default) := by
    simpa using hP.isHermitian.apply (.inl default) (.inr default)
  have hp : 0 ≤ P (.inl default) (.inl default) := hP.diag_nonneg
  have hs : 0 ≤ P (.inr default) (.inr default) := hP.diag_nonneg
  rw [det_sum_unique, hsymm] at hdet
  rw [trace_sum_unique]
  refine ⟨by nlinarith [sq_nonneg (P (.inl default) (.inl default) -
    P (.inr default) (.inr default)), sq_nonneg (P (.inl default) (.inr default))], fun h ↦ ?_⟩
  have hq : P (.inl default) (.inr default) = 0 := by
    nlinarith [sq_nonneg (P (.inl default) (.inl default) - P (.inr default) (.inr default)),
      sq_nonneg (P (.inl default) (.inr default))]
  have hps : P (.inl default) (.inl default) = P (.inr default) (.inr default) := by
    nlinarith [sq_nonneg (P (.inl default) (.inl default) - P (.inr default) (.inr default)),
      sq_nonneg (P (.inl default) (.inr default))]
  ext (i | i) (j | j) <;> rw [Subsingleton.elim i default, Subsingleton.elim j default] <;>
    simp only [one_apply_eq, one_apply_ne Sum.inl_ne_inr, one_apply_ne Sum.inr_ne_inl, hq,
      hsymm] <;> linarith

omit [DecidableEq ι] in
/-- The trace of `P realify (z)` for a matrix `P` indexed by `ι ⊕ ι` with equal off-diagonal
entries is `Re z · trace P`. -/
private theorem trace_mul_realify_diagonal [DecidableEq ι] {P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hP : P (.inr default) (.inl default) = P (.inl default) (.inr default)) (z : ℂ) :
    (P * (diagonal fun _ : ι ↦ z).realify).trace = z.re * P.trace := by
  have hl : (P * (diagonal fun _ : ι ↦ z).realify) (.inl default) (.inl default) =
      P (.inl default) (.inl default) * z.re + P (.inl default) (.inr default) * z.im := by
    rw [Matrix.mul_apply]
    simp
  have hr : (P * (diagonal fun _ : ι ↦ z).realify) (.inr default) (.inr default) =
      -(P (.inr default) (.inl default) * z.im) + P (.inr default) (.inr default) * z.re := by
    rw [Matrix.mul_apply]
    simp
  rw [trace_sum_unique, trace_sum_unique, hl, hr, hP]
  ring

open scoped MatrixOrder in
/-- **The trace in polar coordinates.** For `A ∈ Sp(2, ℝ)`, `trace A = Re ρ(A) · trace √(A Aᵀ)`. -/
private theorem trace_eq_re_mul_trace_sqrt (A : GLSymplectic ι ℝ) :
    ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).trace = (maslovPhase A : ℂ).re *
      (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).trace := by
  have hP : (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
      star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  conv_lhs => rw [coe_eq_sqrt_mul_realify A]
  exact trace_mul_realify_diagonal
    (by simpa using hP.isHermitian.apply (.inl default) (.inr default)) _

open scoped MatrixOrder in
/-- The trace of the positive polar factor of the matrix with polar coordinates `(v, 1)`; the trace
of the matrix with polar coordinates `(v, z)` is `Re z` times it
(`TauCeti.GLSymplectic.trace_polarDiscHomeomorph_symm`). -/
private noncomputable def polarTrace (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (CFC.sqrt ((((polarDiscHomeomorph ι).symm (v, 1) : GL (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * star (((polarDiscHomeomorph ι).symm (v, 1) :
      GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).trace

private theorem trace_polarDiscHomeomorph_symm (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (z : Circle) :
    (((polarDiscHomeomorph ι).symm (v, z) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).trace =
      (z : ℂ).re * polarTrace (ι := ι) v := by
  rw [trace_eq_re_mul_trace_sqrt, polarTrace, sqrt_polarDiscHomeomorph_symm v z 1,
    ← polarDiscHomeomorph_apply_snd, Homeomorph.apply_symm_apply]

private theorem two_le_polarTrace (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    2 ≤ polarTrace (ι := ι) v :=
  (two_le_trace_sqrt _).1

private theorem two_lt_polarTrace {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hv : v ≠ ⟨0, mem_ball_self one_pos⟩) : 2 < polarTrace (ι := ι) v := by
  refine (two_le_polarTrace v).lt_of_ne fun h ↦ hv ?_
  have h1 := (two_le_trace_sqrt ((polarDiscHomeomorph ι).symm (v, 1))).2 h.symm
  have hA : (polarDiscHomeomorph ι).symm (v, 1) = 1 := by
    refine Subtype.ext (Units.ext ?_)
    rw [coe_eq_sqrt_mul_realify, h1, ← polarDiscHomeomorph_apply_snd,
      Homeomorph.apply_symm_apply]
    simp
  have := congrArg (fun A ↦ (polarDiscHomeomorph ι A).1) hA
  simpa using this

private theorem polarTrace_zero : polarTrace (ι := ι) ⟨0, mem_ball_self one_pos⟩ = 2 := by
  have h := trace_polarDiscHomeomorph_symm (ι := ι) ⟨0, mem_ball_self one_pos⟩ 1
  rw [← polarDiscHomeomorph_one (ι := ι), Homeomorph.symm_apply_apply] at h
  simpa [trace_sum_unique] using h.symm


/-! ### The two components of the nondegenerate matrices -/

/-- **The matrices `A ∈ Sp(2, ℝ)` with `det (1 - A) > 0` form a path-connected set**: the elliptic
and negative hyperbolic matrices, and `-1`. In polar coordinates `A = √(A Aᵀ) realify (z)` the
condition reads `Re z · trace √(A Aᵀ) < 2`; turning `z` to `-1` decreases the left side, and then
the positive factor contracts to `1`, so every such matrix is joined to `-1`. -/
theorem isPathConnected_setOf_det_one_sub_pos :
    IsPathConnected {A : GLSymplectic ι ℝ |
      0 < (1 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det} := by
  set Φ := polarDiscHomeomorph ι
  have hK (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (z : Circle) :
      Φ.symm (v, z) ∈ {A : GLSymplectic ι ℝ |
        0 < (1 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det} ↔
        (z : ℂ).re * polarTrace (ι := ι) v < 2 := by
    rw [Set.mem_ofPred_eq, det_one_sub_eq_two_sub_trace, trace_polarDiscHomeomorph_symm, sub_pos]
  have hball : PathConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball 0 1).isPathConnected ⟨0, mem_ball_self one_pos⟩)
  let o : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, mem_ball_self one_pos⟩
  have hneg (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ((-1 : Circle) : ℂ).re * polarTrace (ι := ι) v < 2 := by
    have := two_le_polarTrace (ι := ι) v
    simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    linarith
  refine ⟨Φ.symm (o, -1), (hK _ _).2 (hneg o), fun {A} hA ↦ ?_⟩
  rw [← Φ.symm_apply_apply A] at hA ⊢
  generalize Φ A = p at hA ⊢
  obtain ⟨v, z⟩ := p
  -- Contract the positive factor at `z = -1`.
  have h₁ := (joinedIn_univ.2 (PathConnectedSpace.joined o v)).map
    (f := fun w ↦ Φ.symm (w, -1))
    (Φ.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  -- Turn the circle coordinate to `-1`.
  have h₂ := (Circle.joinedIn_neg_one z).symm.map (f := fun w ↦ Φ.symm (v, w))
    (Φ.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine (h₁.mono ?_).trans (h₂.mono ?_)
  · rintro _ ⟨w, -, rfl⟩
    exact (hK _ _).2 (hneg w)
  · rintro _ ⟨w, hw, rfl⟩
    refine (hK _ _).2 (lt_of_le_of_lt ?_ ((hK _ _).1 hA))
    exact mul_le_mul_of_nonneg_right (show (w : ℂ).re ≤ (z : ℂ).re from hw)
      (by linarith [two_le_polarTrace (ι := ι) v])

omit [DecidableEq ι] [Fintype ι] [Unique ι] in
/-- The punctured open unit disc of the plane is path connected: it is the image of the punctured
plane under `Homeomorph.unitBall`, which fixes the centre. -/
private theorem isPathConnected_compl_center :
    IsPathConnected
      ({⟨0, mem_ball_self one_pos⟩}ᶜ : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have ho : Homeomorph.unitBall (0 : EuclideanSpace ℝ (Fin 2)) = ⟨0, mem_ball_self one_pos⟩ :=
    Subtype.ext (by simp [Homeomorph.unitBall_apply_coe])
  rw [← ho, ← Set.image_singleton, ← Homeomorph.image_compl]
  exact (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).image
    Homeomorph.unitBall.continuous

/-- **The matrices `A ∈ Sp(2, ℝ)` with `det (1 - A) < 0` form a path-connected set**: the positive
hyperbolic matrices. In polar coordinates `A = √(A Aᵀ) realify (z)` the condition reads
`Re z · trace √(A Aᵀ) > 2`; turning `z` to `1` increases the left side, and the symmetric
matrices `√(A Aᵀ) ≠ 1` of determinant one form a punctured plane. -/
theorem isPathConnected_setOf_det_one_sub_neg :
    IsPathConnected {A : GLSymplectic ι ℝ |
      (1 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det < 0} := by
  set Φ := polarDiscHomeomorph ι
  have hK (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (z : Circle) :
      Φ.symm (v, z) ∈ {A : GLSymplectic ι ℝ |
        (1 - ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det < 0} ↔
        2 < (z : ℂ).re * polarTrace (ι := ι) v := by
    rw [Set.mem_ofPred_eq, det_one_sub_eq_two_sub_trace, trace_polarDiscHomeomorph_symm, sub_neg]
  set S : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := {⟨0, mem_ball_self one_pos⟩}ᶜ
  have hS : IsPathConnected S := isPathConnected_compl_center
  have hone {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1} (hv : v ∈ S) :
      2 < ((1 : Circle) : ℂ).re * polarTrace (ι := ι) v := by
    simpa using two_lt_polarTrace (ι := ι) hv
  obtain ⟨v₀, hv₀⟩ := hS.nonempty
  refine ⟨Φ.symm (v₀, 1), (hK _ _).2 (hone hv₀), fun {A} hA ↦ ?_⟩
  rw [← Φ.symm_apply_apply A] at hA ⊢
  generalize Φ A = p at hA ⊢
  obtain ⟨v, z⟩ := p
  have hA' := (hK _ _).1 hA
  have hT := two_le_polarTrace (ι := ι) v
  have hz : (z : ℂ).re ≤ 1 := by
    simpa using Complex.re_le_norm (z : ℂ)
  -- The disc coordinate is not the centre, where the trace of the positive factor is `2`.
  have hv : v ∈ S := fun h ↦ by
    rw [Set.mem_singleton_iff.1 h, polarTrace_zero] at hA'
    linarith
  -- Move the disc coordinate within the punctured disc at `z = 1`.
  have h₁ := (hS.joinedIn _ hv₀ _ hv).map (f := fun w ↦ Φ.symm (w, 1))
    (Φ.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  -- Turn the circle coordinate to `1`.
  have h₂ := (Circle.joinedIn_one z).symm.map (f := fun w ↦ Φ.symm (v, w))
    (Φ.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine (h₁.mono ?_).trans (h₂.mono ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact (hK _ _).2 (hone hw)
  · rintro _ ⟨w, hw, rfl⟩
    refine (hK _ _).2 (lt_of_lt_of_le hA' ?_)
    exact mul_le_mul_of_nonneg_right (show (z : ℂ).re ≤ (w : ℂ).re from hw) (by linarith)

/-! ### The classification of nondegenerate paths -/

omit [Unique ι] in
/-- A matrix `B` with `det (1 - B) ≠ 0` does not have the eigenvalue `1`. -/
private theorem not_hasEigenvalue_one_of_det_one_sub_ne_zero {B : GLSymplectic ι ℝ}
    (hB : (1 - ((B : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0) :
    ¬Module.End.HasEigenvalue
      (toLin' ((B : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) 1 := by
  have h1 : toLin' ((B : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - 1 =
      toLin' (((B : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - 1) :=
    LinearMap.ext fun x ↦ by simp
  rw [Module.End.hasEigenvalue_iff_det_sub_eq_zero, one_smul, h1, Matrix.toLin'_apply',
    Matrix.det_mulVecLin,
    ← neg_sub, det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hB

/-- Two paths from the identity to matrices `B₀`, `B₁` without the eigenvalue `1` and with the same
Conley–Zehnder index end in the same component of `det (1 - B) ≠ 0`, so they are joined by a path
in it. -/
private theorem exists_path_forall_det_one_sub_ne_zero {B₀ B₁ : GLSymplectic ι ℝ}
    (γ₀ : Path 1 B₀) (γ₁ : Path 1 B₁)
    (hB₀ : (1 - ((B₀ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0)
    (hB₁ : (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0)
    (h : conleyZehnderIndex γ₀ = conleyZehnderIndex γ₁) :
    ∃ δ : Path B₀ B₁, ∀ t,
      (1 - (((δ t : GLSymplectic ι ℝ) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0 := by
  -- The two indices are the same integer, so `det (1 - B₀)` and `det (1 - B₁)` have the same sign.
  obtain ⟨k₀, hk₀, hs₀⟩ := exists_int_conleyZehnderIndex_eq_of_one γ₀ hB₀
  obtain ⟨k₁, hk₁, hs₁⟩ := exists_int_conleyZehnderIndex_eq_of_one γ₁ hB₁
  have hk : k₀ = k₁ := Int.cast_injective (hk₀.symm.trans (h.trans hk₁))
  have hs : SignType.sign (1 - ((B₀ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det =
      SignType.sign (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det := by
    have hinj : ∀ a b : SignType, (a : ℤ) = b → a = b := by decide
    exact hinj _ _ (by rw [← hs₀, ← hs₁, hk])
  rcases hB₀.lt_or_gt with h₀ | h₀
  · have h₁ : (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det < 0 := by
      rwa [← sign_eq_neg_one_iff, ← hs, sign_eq_neg_one_iff]
    obtain ⟨δ, hδ⟩ := isPathConnected_setOf_det_one_sub_neg.joinedIn B₀ h₀ B₁ h₁
    exact ⟨δ, fun t ↦ (hδ t).ne⟩
  · have h₁ : 0 < (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det := by
      rwa [← sign_eq_one_iff, ← hs, sign_eq_one_iff]
    obtain ⟨δ, hδ⟩ := isPathConnected_setOf_det_one_sub_pos.joinedIn B₀ h₀ B₁ h₁
    exact ⟨δ, fun t ↦ (hδ t).ne'⟩

omit [DecidableEq ι] [Fintype ι] [Unique ι] in
/-- **Sliding the endpoint of a path along a path.** For paths `γ` from `A` to `B` and `δ` from `B`
to `C`, the paths `G (s, ·)`, which run through `γ` and then through `δ` up to time `s`, form a
homotopy from `γ` to `γ.trans δ` that fixes the starting point and moves the endpoint along `δ`. -/
private theorem exists_homotopy_trans {X : Type*} [TopologicalSpace X] {A B C : X} (γ : Path A B)
    (δ : Path B C) :
    ∃ G : C(I × I, X), (∀ t, G (0, t) = γ t) ∧ (∀ t, G (1, t) = γ.trans δ t) ∧
      (∀ s, G (s, 0) = A) ∧ ∀ s, G (s, 1) = δ s := by
  -- `Γ` runs through `γ` on `[0, 1]` and through `δ` on `[1, 2]`, and `G (s, t) = Γ ((1 + s) t)`.
  let Γ : ℝ → X := fun u ↦ if u ≤ 1 then γ.extend u else δ.extend (u - 1)
  have hΓ : Continuous Γ :=
    Continuous.if_le γ.continuous_extend (δ.continuous_extend.comp (continuous_sub_right 1))
      continuous_id continuous_const fun u hu ↦ by simp [hu]
  refine ⟨⟨fun p ↦ Γ ((1 + p.1) * p.2), hΓ.comp (by fun_prop)⟩, fun t ↦ ?_, fun t ↦ ?_,
    fun s ↦ by simp [Γ], fun s ↦ ?_⟩
  · simp [Γ, t.property.2]
  · simp only [ContinuousMap.coe_mk, Γ, Path.trans_apply, Set.Icc.coe_one]
    split_ifs with h₁ h₂ h₂
    · rw [Path.extend_apply _ ⟨by nlinarith [t.property.1], h₁⟩]
      norm_num
    · exact absurd (by linarith) h₂
    · exact absurd (by linarith) h₁
    · rw [Path.extend_apply _ ⟨by linarith, by linarith [t.property.2]⟩]
      norm_num
  · simp only [ContinuousMap.coe_mk, Γ, Set.Icc.coe_one, mul_one]
    split_ifs with hs
    · obtain rfl : s = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.property.1])
      simp
    · rw [add_sub_cancel_left, Path.extend_extends']

/-- **Nondegenerate paths with the same index are homotopic.** Let `γ₀` and `γ₁` be paths of
symplectic `2 × 2` matrices from the identity to matrices `B₀` and `B₁` without the eigenvalue `1`,
with the same Conley–Zehnder index. Then there is a homotopy `F` from `γ₀` to `γ₁` through paths
from the identity to matrices without the eigenvalue `1`. -/
theorem exists_homotopy_of_conleyZehnderIndex_eq {B₀ B₁ : GLSymplectic ι ℝ}
    (γ₀ : Path 1 B₀) (γ₁ : Path 1 B₁)
    (hB₀ : (1 - ((B₀ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0)
    (hB₁ : (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0)
    (h : conleyZehnderIndex γ₀ = conleyZehnderIndex γ₁) :
    ∃ F : C(I × I, GLSymplectic ι ℝ), (∀ t, F (0, t) = γ₀ t) ∧ (∀ t, F (1, t) = γ₁ t) ∧
      (∀ s, F (s, 0) = 1) ∧ ∀ s,
        (1 - ((F (s, 1) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0 := by
  -- Slide the endpoint of `γ₀` to `B₁` along a path `δ` of nondegenerate matrices. This keeps the
  -- index, by the homotopy axiom.
  obtain ⟨δ, hδ⟩ := exists_path_forall_det_one_sub_ne_zero γ₀ γ₁ hB₀ hB₁ h
  obtain ⟨G, hG₀, hG₁, hGs₀, hGs₁⟩ := exists_homotopy_trans γ₀ δ
  have hCZ : conleyZehnderIndex (γ₀.trans δ) = conleyZehnderIndex γ₁ := by
    rw [← h]
    exact (conleyZehnderIndex_eq_of_homotopy_of_not_hasEigenvalue_one γ₀ (γ₀.trans δ) G hG₀ hG₁
      hGs₀ fun s ↦ hGs₁ s ▸ not_hasEigenvalue_one_of_det_one_sub_ne_zero (hδ s)).symm
  -- Then `γ₀.trans δ` and `γ₁` have the same endpoints and index, so they are homotopic relative
  -- to their endpoints; concatenate the two homotopies.
  obtain ⟨H⟩ := homotopic_of_conleyZehnderIndex_eq hCZ
  let GH : ContinuousMap.Homotopy γ₀.toContinuousMap (γ₀.trans δ).toContinuousMap :=
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := hG₁ }
  refine ⟨(GH.trans H.toHomotopy).toContinuousMap, (GH.trans H.toHomotopy).apply_zero,
    (GH.trans H.toHomotopy).apply_one, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [ContinuousMap.Homotopy.coe_toContinuousMap, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hGs₀ _
    · exact H.source _
  · rw [ContinuousMap.Homotopy.coe_toContinuousMap, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact (hGs₁ _).symm ▸ hδ _
    · exact (H.target _).symm ▸ hB₁

/-- **The Conley–Zehnder index classifies nondegenerate paths in `Sp(2, ℝ)`.** Two paths of
symplectic `2 × 2` matrices from the identity to matrices `B₀` and `B₁` without the eigenvalue `1`
have the same Conley–Zehnder index exactly when they are homotopic through paths from the identity
to matrices without the eigenvalue `1`. The reverse implication is the homotopy axiom
`TauCeti.GLSymplectic.conleyZehnderIndex_eq_of_homotopy_of_not_hasEigenvalue_one`. -/
theorem conleyZehnderIndex_eq_iff_exists_homotopy {B₀ B₁ : GLSymplectic ι ℝ}
    (γ₀ : Path 1 B₀) (γ₁ : Path 1 B₁)
    (hB₀ : (1 - ((B₀ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0)
    (hB₁ : (1 - ((B₁ : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0) :
    conleyZehnderIndex γ₀ = conleyZehnderIndex γ₁ ↔
      ∃ F : C(I × I, GLSymplectic ι ℝ), (∀ t, F (0, t) = γ₀ t) ∧ (∀ t, F (1, t) = γ₁ t) ∧
        (∀ s, F (s, 0) = 1) ∧ ∀ s,
          (1 - ((F (s, 1) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det ≠ 0 :=
  ⟨exists_homotopy_of_conleyZehnderIndex_eq γ₀ γ₁ hB₀ hB₁, fun ⟨F, h₀, h₁, hs₀, hs₁⟩ ↦
    conleyZehnderIndex_eq_of_homotopy_of_not_hasEigenvalue_one γ₀ γ₁ F h₀ h₁ hs₀ fun s ↦
      not_hasEigenvalue_one_of_det_one_sub_ne_zero (hs₁ s)⟩

end TauCeti.GLSymplectic
