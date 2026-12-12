/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralPower
public import TauCeti.LinearAlgebra.Matrix.Control.Regulator
public import TauCeti.LinearAlgebra.Matrix.Control.ValueIteration
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Topology.Instances.Matrix

/-!
# Stabilizing solutions of the discrete regulator equation

Write `T` for `riccatiMap Aᵀ Bᵀ Q R`, `K(P)` for the regulator gain and `L(P) = A + B K(P)`.
In the closed-loop formula for `T(P)`, the gain on the left may be chosen independently.
Taking it to be the gain for a second weight gives the exact difference formula

`T(P) - T(S) = L(S)ᵀ (P - S) L(P)`.

This implies uniqueness among stabilizing fixed points without definiteness assumptions.
For `Q = Cᵀ C`, detectability and a positive definite control weight imply that every
positive semidefinite fixed point is stabilizing. An eigenvector with eigenvalue outside
the open unit disk would be annihilated by both the gain and the output matrix, contradicting
stability of the observer.

Finally, given such a fixed point, the iterates converge to it from every positive semidefinite
start. The lower bound comes from iteration from zero. For the upper bound we propagate the
initial error along the fixed closed loop, using completion of the square.

## References

* B. D. O. Anderson and J. B. Moore, *Optimal Filtering* (1979), §4.4, pp. 77–82,
  for the dual filter equation.
-/

public section

open Filter Topology
open scoped Matrix ComplexOrder

namespace Matrix

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]
  {A P S Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}

/-- A mixed closed-loop expression: the left gain `F` can be chosen independently.
Setting it to the optimal gain gives the usual discrete Lyapunov identity. -/
theorem riccatiMap_eq_mixed_closedLoop (hM : IsUnit (R + Bᵀ * P * B)) (F : Matrix m n ℝ) :
    let K := lqrGain A B R P
    riccatiMap Aᵀ Bᵀ Q R P = (A + B * F)ᵀ * P * (A + B * K) + Fᵀ * R * K + Q := by
  intro K
  have hz : Bᵀ * P * (A + B * K) + R * K = 0 := by
    have h : (R + Bᵀ * P * B) * K = -(Bᵀ * P * A) := mul_lqrGain hM
    rw [Matrix.add_mul, Matrix.mul_assoc (Bᵀ * P)] at h
    rw [Matrix.mul_add, add_assoc, add_comm (Bᵀ * P * (B * K)), h, add_neg_cancel]
  have he := congrArg (fun M : Matrix m n ℝ => Fᵀ * M) hz
  rw [Matrix.mul_add, Matrix.mul_zero] at he
  rw [riccatiMap_transpose_eq, transpose_add, transpose_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc Fᵀ Bᵀ, Matrix.mul_assoc Fᵀ, Matrix.mul_assoc Fᵀ R,
    add_assoc (Aᵀ * P * (A + B * K)), he, add_zero, Matrix.mul_add, Matrix.mul_assoc (Aᵀ * P)]

/-- The difference of two Riccati steps is the original difference multiplied on
opposite sides by the two closed-loop matrices. No definiteness assumption is needed. -/
theorem riccatiMap_sub_eq_closedLoop (hS : S.IsSymm) (hR : R.IsSymm)
    (hP' : IsUnit (R + Bᵀ * P * B)) (hS' : IsUnit (R + Bᵀ * S * B)) :
    riccatiMap Aᵀ Bᵀ Q R P - riccatiMap Aᵀ Bᵀ Q R S =
      (A + B * lqrGain A B R S)ᵀ * (P - S) * (A + B * lqrGain A B R P) := by
  have h := congrArg Matrix.transpose
    (riccatiMap_eq_mixed_closedLoop (A := A) (Q := (0 : Matrix n n ℝ)) hS' (lqrGain A B R P))
  have hs : (riccatiMap Aᵀ Bᵀ 0 R S).IsSymm := hS.riccatiMap (by simp [IsSymm]) hR _ _
  simp only [hs.eq, transpose_add, transpose_mul, transpose_transpose,
    hS.eq, hR.eq, add_zero, Matrix.mul_assoc] at h
  have hs' : riccatiMap Aᵀ Bᵀ Q R S = riccatiMap Aᵀ Bᵀ 0 R S + Q := by
    rw [riccatiMap_transpose_eq, riccatiMap_transpose_eq, add_zero]
  rw [hs', h, riccatiMap_eq_mixed_closedLoop hP' (lqrGain A B R S)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, transpose_add, transpose_mul,
    Matrix.add_mul, Matrix.mul_add]
  abel

variable [DecidableEq n]

/-- Stabilizing solutions of the discrete algebraic Riccati equation are unique,
even for indefinite cost weights, provided the two gain inverses exist. -/
theorem eq_of_stabilizing_riccatiMap (hS : S.IsSymm) (hR : R.IsSymm)
    (hP' : IsUnit (R + Bᵀ * P * B)) (hS' : IsUnit (R + Bᵀ * S * B))
    (hp : riccatiMap Aᵀ Bᵀ Q R P = P) (hs : riccatiMap Aᵀ Bᵀ Q R S = S)
    (hl : IsTopologicallyNilpotent (A + B * lqrGain A B R P))
    (hr : IsTopologicallyNilpotent (A + B * lqrGain A B R S)) :
    P = S := by
  let L := A + B * lqrGain A B R P
  let D := A + B * lqrGain A B R S
  have he := riccatiMap_sub_eq_closedLoop (A := A) (Q := Q) hS hR hP' hS'
  rw [hp, hs] at he
  have hi (j : ℕ) : (D ^ j)ᵀ * (P - S) * L ^ j = P - S := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' D, pow_succ' L, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc (Dᵀ * _)]
      rw [show Dᵀ * (P - S) * L = P - S from he.symm, ← Matrix.mul_assoc, ih]
  unfold IsTopologicallyNilpotent at hl hr
  have ht : Tendsto (fun j : ℕ => (D ^ j)ᵀ * (P - S) * L ^ j) atTop (𝓝 0) := by
    simpa [D, L] using
      ((continuous_id.matrix_transpose.tendsto _ |>.comp hr).mul_const (P - S)).mul hl
  simp_rw [hi] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

variable [Fintype p] {C : Matrix p n ℝ}

omit [DecidableEq m] [DecidableEq n] in
private theorem vanishing_of_stein {D X : Matrix n n ℂ} {H : Matrix m m ℂ}
    {K : Matrix m n ℂ} {E : Matrix p n ℂ} {v : n → ℂ} {μ : ℂ}
    (hX : X.PosSemidef) (hH : H.PosDef)
    (he : X = Dᴴ * X * D + Kᴴ * H * K + Eᴴ * E)
    (hv : D *ᵥ v = μ • v) (hm : 1 ≤ ‖μ‖) : K *ᵥ v = 0 ∧ E *ᵥ v = 0 := by
  have h := congrArg (fun M : Matrix n n ℂ => star v ⬝ᵥ M *ᵥ v) he
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    star_dotProduct_conjTranspose_mul_mul_mulVec, star_dotProduct_conjTranspose_mul_mul_mulVec,
    star_dotProduct_conjTranspose_mul_mulVec, hv, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at h
  have hle : star v ⬝ᵥ X *ᵥ v ≤ ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ X *ᵥ v) :=
    le_mul_of_one_le_left (hX.dotProduct_mulVec_nonneg v)
      (by exact_mod_cast one_le_pow₀ hm)
  have hk := hH.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ v)
  have hc := dotProduct_star_self_nonneg (E *ᵥ v)
  constructor
  · by_contra hn
    exact (hle.trans_lt ((lt_add_of_pos_right _ (hH.dotProduct_mulVec_pos hn)).trans_le
      (le_add_of_nonneg_right hc))).ne h
  · by_contra hn
    exact ((hle.trans (le_add_of_nonneg_right hk)).trans_lt
      (lt_add_of_pos_right _ (dotProduct_star_self_pos_iff.mpr hn))).ne h

omit [DecidableEq n] in
private theorem gain_isUnit (hP : P.PosSemidef) (hR : R.PosDef) (B : Matrix n m ℝ) :
    IsUnit (R + Bᵀ * P * B) := by
  simpa [innovationCov_def, add_comm] using (hP.posDef_innovationCov hR Bᵀ).isUnit

omit [DecidableEq n] [DecidableEq m] in
private theorem complex_stein {D : Matrix n n ℝ} {K : Matrix m n ℝ}
    (he : P = Dᵀ * P * D + Kᵀ * R * K + Cᵀ * C) :
    P.map Complex.ofReal =
      (D.map Complex.ofReal)ᴴ * P.map Complex.ofReal * D.map Complex.ofReal +
      (K.map Complex.ofReal)ᴴ * R.map Complex.ofReal * K.map Complex.ofReal +
      (C.map Complex.ofReal)ᴴ * C.map Complex.ofReal := by
  have hc := congrArg (fun M : Matrix n n ℝ => M.map Complex.ofReal) he
  simpa only [Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul, transpose_map,
    conjTranspose_map_ofReal] using hc

omit [DecidableEq m] in
private theorem observer_spectrum {K : Matrix m n ℝ} {F : Matrix p n ℝ}
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (h : (A + B * K).map Complex.ofReal *ᵥ v = μ • v)
    (hk : K.map Complex.ofReal *ᵥ v = 0) (hz : C.map Complex.ofReal *ᵥ v = 0) :
    μ ∈ spectrum ℂ ((Aᵀ + Cᵀ * F).map Complex.ofReal) := by
  rw [← spectrum_transpose, ← transpose_map, transpose_add, transpose_mul, transpose_transpose,
    transpose_transpose]
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
  simp only [Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul, add_mulVec,
    ← mulVec_mulVec, hk, hz, mulVec_zero, add_zero] at h ⊢
  exact h

/-- If a stable observer exists, the gain of any positive semidefinite solution
of the discrete regulator equation is stabilizing. The observer is given by its
dual feedback gain `F`, with the spectral condition on `Aᵀ + Cᵀ F`. -/
theorem norm_lt_one_of_mem_spectrum_add_mul_lqrGain (hP : P.PosSemidef) (hR : R.PosDef)
    (hd : ∃ F : Matrix p n ℝ, ∀ μ ∈ spectrum ℂ ((Aᵀ + Cᵀ * F).map Complex.ofReal), ‖μ‖ < 1)
    (hp : riccatiMap Aᵀ Bᵀ (Cᵀ * C) R P = P) :
    ∀ μ ∈ spectrum ℂ ((A + B * lqrGain A B R P).map Complex.ofReal), ‖μ‖ < 1 := by
  obtain ⟨F, hf⟩ := hd
  let K := lqrGain A B R P
  have he : P = (A + B * K)ᵀ * P * (A + B * K) + Kᵀ * R * K + Cᵀ * C :=
    hp.symm.trans (riccatiMap_eq_mixed_closedLoop (gain_isUnit hP hR B) K)
  intro μ hμ
  by_contra! hm
  obtain ⟨v, hv, h⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨hk, hz⟩ := vanishing_of_stein hP.map_ofReal hR.map_ofReal (complex_stein he) h hm
  exact hm.not_gt (hf μ (observer_spectrum hv h hk hz))

private theorem powers_of_stable_gain {D : Matrix n n ℝ}
    (hd : ∀ μ ∈ spectrum ℂ (D.map Complex.ofReal), ‖μ‖ < 1) :
    IsTopologicallyNilpotent D := by
  classical
  rw [isTopologicallyNilpotent_iff_spectralRadius_map_lt_one, spectralRadius_eq_of_unital]
  let s := (D.map Complex.ofReal).finite_spectrum.toFinset
  have hs : (s : Set ℂ) = spectrum ℂ (D.map Complex.ofReal) := Set.Finite.coe_toFinset _
  rw [← hs] at hd ⊢
  simp only [Finset.mem_coe] at hd ⊢
  rw [← Finset.sup_eq_iSup, Finset.sup_lt_iff (by simp)]
  simpa only [← ofReal_norm, ENNReal.ofReal_lt_one] using hd

/-- Under detectability there is at most one positive semidefinite solution.
The argument only uses the two given solutions, not convergence of value iteration. -/
theorem eq_of_posSemidef_riccatiMap (hP : P.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef)
    (hd : ∃ F : Matrix p n ℝ, ∀ μ ∈ spectrum ℂ ((Aᵀ + Cᵀ * F).map Complex.ofReal), ‖μ‖ < 1)
    (hp : riccatiMap Aᵀ Bᵀ (Cᵀ * C) R P = P)
    (hs : riccatiMap Aᵀ Bᵀ (Cᵀ * C) R S = S) : P = S :=
  eq_of_stabilizing_riccatiMap hS.isHermitian.isSymm hR.isHermitian.isSymm
    (gain_isUnit hP hR B) (gain_isUnit hS hR B) hp hs
    (powers_of_stable_gain (norm_lt_one_of_mem_spectrum_add_mul_lqrGain hP hR hd hp))
    (powers_of_stable_gain (norm_lt_one_of_mem_spectrum_add_mul_lqrGain hS hR hd hs))

omit [DecidableEq n] in
private theorem policy_bound (hS : S.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef)
    (hp : riccatiMap Aᵀ Bᵀ Q R P = P) (x : n → ℝ) :
    let L := A + B * lqrGain A B R P
    x ⬝ᵥ riccatiMap Aᵀ Bᵀ Q R S *ᵥ x - x ⬝ᵥ P *ᵥ x ≤
      (L *ᵥ x) ⬝ᵥ S *ᵥ (L *ᵥ x) - (L *ᵥ x) ⬝ᵥ P *ᵥ (L *ᵥ x) := by
  let K := lqrGain A B R P
  have he := dotProduct_mulVec_add_eq_riccatiMap_add (A := A) (Q := Q)
    hP.isHermitian.isSymm hR.isHermitian.isSymm (gain_isUnit hP hR B) x (K *ᵥ x)
  have hf := dotProduct_mulVec_add_eq_riccatiMap_add (A := A) (Q := Q)
    hS.isHermitian.isSymm hR.isHermitian.isSymm (gain_isUnit hS hR B) x (K *ᵥ x)
  have hM : (R + Bᵀ * S * B).PosDef := by
    simpa [innovationCov_def, add_comm] using hS.posDef_innovationCov hR Bᵀ
  have hz := hM.posSemidef.dotProduct_mulVec_nonneg ((K - lqrGain A B R S) *ᵥ x)
  rw [star_trivial, sub_mulVec] at hz
  rw [hp, show K = lqrGain A B R P from rfl, sub_self, zero_dotProduct, add_zero] at he
  simp only [add_mulVec, ← mulVec_mulVec]
  unfold K at hf hz
  linarith only [he, hf, hz]

/-- An explicit bound for every finite iterate from `S` relative to a fixed point `P`.
The error in each quadratic form is bounded above by the initial error along the
fixed closed loop. The two weights need not be comparable. -/
theorem riccatiMap_iterate_sub_le_closedLoop (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hS : S.PosSemidef) (hp : riccatiMap Aᵀ Bᵀ Q R P = P)
    (j : ℕ) (x : n → ℝ) :
    let y := (A + B * lqrGain A B R P) ^ j *ᵥ x
    x ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] S *ᵥ x - x ⬝ᵥ P *ᵥ x ≤
      y ⬝ᵥ S *ᵥ y - y ⬝ᵥ P *ᵥ y := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply', pow_succ, ← mulVec_mulVec]
    exact (policy_bound (hS.riccatiMap_iterate hQ hR.posSemidef Aᵀ Bᵀ j) hP hR hp x).trans
      (ih _)

omit [DecidableEq n] in
private theorem quadratic_limits {V : ℕ → Matrix n n ℝ} (hv : ∀ j, (V j).IsSymm)
    (h : ∀ x : n → ℝ, ∃ c, Tendsto (fun j => x ⬝ᵥ V j *ᵥ x) atTop (𝓝 c)) :
    ∃ D, Tendsto V atTop (𝓝 D) := by
  classical
  choose c hc using h
  let e (i : n) : n → ℝ := Pi.single i 1
  refine ⟨Matrix.of fun i j => (c (e i + e j) - (c (e i) + c (e j))) / 2,
    tendsto_iff_tendsto_apply.mpr fun i j => ?_⟩
  refine (((hc (e i + e j)).sub ((hc (e i)).add (hc (e j)))).div_const 2).congr'
    (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [(hv k).add_dotProduct_mulVec_add, add_sub_cancel_left]
  simp only [e, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  ring

omit [DecidableEq n] in
private theorem zero_limit_of_fixed (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hp : riccatiMap Aᵀ Bᵀ Q R P = P) :
    ∃ D, Tendsto (fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0) atTop (𝓝 D) := by
  apply quadratic_limits (fun j =>
    (PosSemidef.zero.riccatiMap_iterate hQ hR.posSemidef Aᵀ Bᵀ j).isHermitian.isSymm)
  intro x
  have hm : Monotone (fun j => x ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] 0 *ᵥ x) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have hj := riccatiMap_iterate_zero_succ_sub_posSemidef (A := Aᵀ) (C := Bᵀ) hQ hR j
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
      hj.dotProduct_mulVec_nonneg x
  refine ⟨_, tendsto_atTop_ciSup hm ⟨x ⬝ᵥ P *ᵥ x, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  have hj := riccatiMap_iterate_sub_posSemidef (A := Aᵀ) (C := Bᵀ) hQ hR PosSemidef.zero
    (P' := P) (by simpa using hP) j
  rw [Function.iterate_fixed hp] at hj
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    hj.dotProduct_mulVec_nonneg x

private theorem squeeze_quadratic (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hS : S.PosSemidef) (hp : riccatiMap Aᵀ Bᵀ Q R P = P)
    (hl : IsTopologicallyNilpotent (A + B * lqrGain A B R P))
    (hz : Tendsto (fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0) atTop (𝓝 P))
    (x : n → ℝ) :
    Tendsto (fun j => x ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] S *ᵥ x) atTop (𝓝 (x ⬝ᵥ P *ᵥ x)) := by
  let y := fun j : ℕ => (A + B * lqrGain A B R P) ^ j *ᵥ x
  have hy : Tendsto y atTop (𝓝 0) := by
    unfold IsTopologicallyNilpotent at hl
    simpa only [zero_mulVec] using tendsto_iff_forall_tendsto_mulVec.mp hl x
  have hf : Continuous fun M : Matrix n n ℝ => x ⬝ᵥ M *ᵥ x := by
    simp only [mulVec, dotProduct]
    fun_prop
  have hg : Continuous fun v : n → ℝ => v ⬝ᵥ S *ᵥ v - v ⬝ᵥ P *ᵥ v + x ⬝ᵥ P *ᵥ x := by
    simp only [mulVec, dotProduct]
    fun_prop
  have hu : Tendsto (fun j => y j ⬝ᵥ S *ᵥ y j - y j ⬝ᵥ P *ᵥ y j + x ⬝ᵥ P *ᵥ x)
      atTop (𝓝 (x ⬝ᵥ P *ᵥ x)) := by
    simpa [Function.comp_def] using (hg.tendsto _).comp hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((hf.tendsto P).comp hz) hu ?_ ?_
  · intro j
    change x ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] 0 *ᵥ x ≤
      x ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] S *ᵥ x
    have hj := riccatiMap_iterate_sub_posSemidef (A := Aᵀ) (C := Bᵀ) hQ hR PosSemidef.zero
      (P' := S) (by simpa using hS) j
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
      hj.dotProduct_mulVec_nonneg x
  · exact fun j => sub_le_iff_le_add.mp
      (riccatiMap_iterate_sub_le_closedLoop hQ hR hP hS hp j x)

/-- **Convergence from every positive semidefinite start.** Given a positive semidefinite
solution and a stable observer, the Riccati iterates tend to that solution. No separate
stabilizing feedback witness is necessary. -/
theorem tendsto_riccatiMap_iterate_of_detectable (hP : P.PosSemidef) (hS : S.PosSemidef)
    (hR : R.PosDef)
    (hd : ∃ F : Matrix p n ℝ, ∀ μ ∈ spectrum ℂ ((Aᵀ + Cᵀ * F).map Complex.ofReal), ‖μ‖ < 1)
    (hp : riccatiMap Aᵀ Bᵀ (Cᵀ * C) R P = P) :
    Tendsto (fun j => (riccatiMap Aᵀ Bᵀ (Cᵀ * C) R)^[j] S) atTop (𝓝 P) := by
  have hQ : (Cᵀ * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  obtain ⟨D, hd₀⟩ := zero_limit_of_fixed hQ hR hP hp
  obtain ⟨hD, hfix, _⟩ := dare_of_tendsto hQ hR hd₀
  obtain rfl := eq_of_posSemidef_riccatiMap hD hP hR hd hfix hp
  have hl := powers_of_stable_gain (norm_lt_one_of_mem_spectrum_add_mul_lqrGain hP hR hd hp)
  let V := fun j => (riccatiMap Aᵀ Bᵀ (Cᵀ * C) R)^[j] S
  have hv (j) : (V j).PosSemidef := hS.riccatiMap_iterate hQ hR.posSemidef Aᵀ Bᵀ j
  obtain ⟨X, hx⟩ := quadratic_limits (V := V) (fun j => (hv j).isHermitian.isSymm)
    (fun x => ⟨_, squeeze_quadratic hQ hR hP hS hp hl hd₀ x⟩)
  have hX : X.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto hx
    (Eventually.of_forall hv)
  have ht : Tendsto (fun j => V (j + 1)) atTop (𝓝 (riccatiMap Aᵀ Bᵀ (Cᵀ * C) R X)) := by
    simp only [V, Function.iterate_succ_apply']
    exact (continuousAt_riccatiMap (hX.posDef_innovationCov hR Bᵀ).isUnit).tendsto.comp hx
  have he := tendsto_nhds_unique ht ((tendsto_add_atTop_iff_nat 1).mpr hx)
  rwa [eq_of_posSemidef_riccatiMap hX hP hR hd he hp] at hx

end Matrix
