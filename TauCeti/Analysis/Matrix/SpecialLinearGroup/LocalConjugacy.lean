/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Local conjugacy of real centralizers in SL₂

The centralizers in `SL₂(ℝ)` of real two-by-two matrices are locally conjugate on the open
set of matrices with nonzero discriminant. On the trace-zero subspace this amounts to
nonzero determinant. We rescale a nearby traceless matrix to match the determinant,
then use the intertwiner from
`Matrix.mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two`.

The sign matters. An elliptic centralizer contains a trace-zero matrix, while a hyperbolic
or parabolic one cannot. This separates, for example,
the rotations centralizing the quarter turn from the diagonal subgroup centralizing
`diag(1, -1)`.
-/

public section

open Filter Topology MulAction ConjAct
open scoped MatrixGroups

namespace Matrix

variable {X Y : Matrix (Fin 2) (Fin 2) ℝ}

/-- Near a regular semisimple element of the real trace-zero subspace, every traceless matrix
is conjugate under `SL₂(ℝ)` to a positive multiple of the given element. -/
theorem eventually_exists_specialLinearGroup_smul_eq_smul_fin_two
    (ht : X.trace = 0) (hd : X.det ≠ 0) :
    ∀ᶠ Y in 𝓝 X, Y.trace = X.trace → ∃ (g : ConjAct SL(2, ℝ)) (c : ℝ), 0 < c ∧ g • X = c • Y := by
  let c := fun Y : Matrix (Fin 2) (Fin 2) ℝ ↦ Real.sqrt (X.det / Y.det)
  let P := fun Y ↦ X.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (c Y • Y) * X
  have hc : ContinuousAt c X :=
    (continuousAt_const.div continuous_id.matrix_det.continuousAt hd).sqrt
  have hP : ContinuousAt P X := continuousAt_const.sub ((hc.smul continuousAt_id).mul
    continuousAt_const)
  have hcX : c X = 1 := by simp [c, hd]
  have hPX : P X = (X.det + X.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [P, hcX, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two, ht, add_smul]
  have hp : 0 < (P X).det := by
    rw [hPX, det_smul, Fintype.card_fin, det_one, mul_one]
    exact sq_pos_of_ne_zero (by simpa [← two_mul] using mul_ne_zero two_ne_zero hd)
  filter_upwards [hc.eventually (eventually_gt_nhds (by rw [hcX]; exact zero_lt_one)),
    (continuous_id.matrix_det.continuousAt.comp hP).eventually (eventually_gt_nhds hp)]
    with Y hy hpy hty
  have hr : 0 < X.det / Y.det := Real.sqrt_pos.mp hy
  have hdy := (ne_of_apply_ne (X.det / ·) (by simpa using hr.ne') : Y.det ≠ 0)
  have hdet : (c Y • Y).det = X.det := by
    rw [det_smul, Fintype.card_fin, Real.sq_sqrt hr.le, div_mul_cancel₀ _ hdy]
  have htr : (c Y • Y).trace = X.trace := by simp [trace_smul, hty, ht]
  have hint : P Y * X = (c Y • Y) * P Y := by
    apply sub_eq_zero.mp
    simpa [P, sub_eq_add_neg] using
      mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two htr hdet X.det 0 (-1)
  dsimp only [Function.comp_apply, id_eq] at hpy
  let g : SL(2, ℝ) := ⟨(Real.sqrt (P Y).det)⁻¹ • P Y, by
    rw [det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hpy.le, inv_mul_cancel₀ hpy.ne']⟩
  refine ⟨toConjAct g, c Y, hy, ?_⟩
  rw [← toConjAct_toGL_smul, units_smul_def, ofConjAct_toConjAct,
    Units.mul_inv_eq_iff_eq_mul, SpecialLinearGroup.coe_GL_coe_matrix]
  simp only [g, Matrix.smul_mul, Matrix.mul_smul, hint]

/-- Near a real two-by-two matrix with distinct eigenvalues over the complex numbers,
all centralizers in `SL₂(ℝ)` are conjugate. -/
theorem eventually_stabilizer_eq_map_conj_fin_two (hd : X.discr ≠ 0) :
    ∀ᶠ Y in 𝓝 X, ∃ g : ConjAct SL(2, ℝ),
      stabilizer (ConjAct SL(2, ℝ)) Y =
        (stabilizer (ConjAct SL(2, ℝ)) X).map (MulAut.conj g).toMonoidHom := by
  let Z := fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A - (A.trace / 2) • (1 : Matrix _ _ ℝ)
  have ht (A) : (Z A).trace = 0 := by
    simp [Z, trace_sub, trace_smul, trace_one]
  have hz : (Z X).det ≠ 0 := by
    have h : (Z X).discr = X.discr := by
      simpa [Z] using discr_smul_sub_smul_one_fin_two X 1 (X.trace / 2)
    intro he
    exact hd (by rw [← h, discr_fin_two, ht, he]; norm_num)
  have hc : Continuous Z := continuous_id.sub
    ((continuous_id.matrix_trace.div_const 2).smul continuous_const)
  have hs (A) : stabilizer (ConjAct SL(2, ℝ)) (Z A) = stabilizer (ConjAct SL(2, ℝ)) A := by
    ext k
    simp only [mem_stabilizer_iff, Z, specialLinearGroup_smul_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← SpecialLinearGroup.coe_mul,
      mul_inv_cancel, SpecialLinearGroup.coe_one, sub_left_inj]
  filter_upwards [hc.continuousAt.eventually
    (eventually_exists_specialLinearGroup_smul_eq_smul_fin_two (ht X) hz)] with Y h
  obtain ⟨g, c, hc', hg⟩ := h ((ht Y).trans (ht X).symm)
  refine ⟨g, ?_⟩
  rw [← hs Y, ← hs X, ← stabilizer_smul_eq_stabilizer_map_conj, hg]
  ext k
  simp only [mem_stabilizer_iff, specialLinearGroup_smul_def, Matrix.mul_smul, Matrix.smul_mul,
    (smul_right_injective _ hc'.ne').eq_iff]

/-- A nonscalar real matrix is elliptic exactly when its `SL₂(ℝ)` centralizer contains an
element of trace zero, necessarily a square root of `-1`. -/
theorem isElliptic_iff_exists_trace_zero_mem_stabilizer
    (hx : X ∉ Set.range (Matrix.scalar (Fin 2))) :
    X.IsElliptic ↔ ∃ g : SL(2, ℝ), toConjAct g ∈ stabilizer (ConjAct SL(2, ℝ)) X ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
  have hmem (g : SL(2, ℝ)) : toConjAct g ∈ stabilizer (ConjAct SL(2, ℝ)) X ↔
      Commute X (g : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_stabilizer_iff, ← toConjAct_toGL_smul, units_smul_eq_self_iff,
      ofConjAct_toConjAct, SpecialLinearGroup.coe_GL_coe_matrix, Commute.symm_iff]
  constructor
  · intro hd
    let Z := (2 : ℝ) • X - X.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have ht : Z.trace = 0 := by simp [Z, trace_sub, trace_smul, trace_one, mul_comm]
    have hp : 0 < Z.det := by
      have h : Z.discr = 2 ^ 2 * X.discr := discr_smul_sub_smul_one_fin_two X 2 X.trace
      rw [discr_fin_two, ht] at h
      unfold IsElliptic at hd
      linarith
    let g : SL(2, ℝ) := ⟨(Real.sqrt Z.det)⁻¹ • Z, by
      rw [det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']⟩
    refine ⟨g, (hmem g).mpr ?_, ?_⟩
    · simp [g, Z, commute_iff_eq, Matrix.mul_sub, Matrix.sub_mul]
    · simp [g, trace_smul, ht]
  · rintro ⟨g, hg, htg⟩
    obtain ⟨a, b, hab⟩ := (TauCeti.commute_fin_two_iff hx).mp ((hmem g).mp hg)
    have h : (g : Matrix (Fin 2) (Fin 2) ℝ).discr = b ^ 2 * X.discr := by
      rw [hab, add_comm, scalar_apply, ← smul_one_eq_diagonal]
      simpa using discr_smul_sub_smul_one_fin_two X b (-a)
    apply neg_of_mul_neg_right _ (sq_nonneg b)
    rw [← h, discr_fin_two, htg, g.det_coe]
    norm_num

/-- No conjugate of an elliptic centralizer lies in a hyperbolic or parabolic centralizer.
In particular the compact and split maximal tori of `SL₂(ℝ)` are not conjugate. -/
theorem IsElliptic.not_map_conj_stabilizer_le (hx : X.IsElliptic)
    (hy : Y ∉ Set.range (Matrix.scalar (Fin 2))) (hne : ¬ Y.IsElliptic)
    (g : ConjAct SL(2, ℝ)) :
    ¬ (stabilizer (ConjAct SL(2, ℝ)) X).map (MulAut.conj g).toMonoidHom ≤
      stabilizer (ConjAct SL(2, ℝ)) Y := by
  rw [← stabilizer_smul_eq_stabilizer_map_conj]
  intro he
  have hg : (g • X).IsElliptic := by simpa [IsElliptic, discr_fin_two] using hx
  have hn : g • X ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    exact fun h ↦ hg.b_ne_zero h.1
  obtain ⟨k, hk, ht⟩ := (isElliptic_iff_exists_trace_zero_mem_stabilizer hn).mp hg
  exact hne ((isElliptic_iff_exists_trace_zero_mem_stabilizer hy).mpr ⟨k, he hk, ht⟩)

end Matrix
