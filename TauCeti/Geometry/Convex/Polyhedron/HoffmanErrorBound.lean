/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import TauCeti.Analysis.Convex.Polyhedron.LinearProgram

/-!
# Hoffman's error bound for systems of linear inequalities

Let `A` be a real `m × n` matrix. **Hoffman's error bound**
(`TauCeti.exists_infDist_le_mul_norm_posPart`) states that there exists a single constant `L ≥ 0`,
depending only on `A`, such that for every right-hand side `b : m → ℝ` and every `x : n → ℝ`,
`Metric.infDist x {x' | A.mulVec x' ≤ b} ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖`.
Whenever the solution set is nonempty, a feasible witness `u` satisfies the same bound
(`TauCeti.exists_mem_mulVec_le_norm_sub_le`).

More generally, the same bound holds in any real seminormed space `E` for any finite family of
linear functionals `a : m → Module.Dual ℝ E`
(`TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_dual`,
`TauCeti.exists_infDist_le_mul_norm_posPart_dual`, and
`TauCeti.exists_infEDist_le_mul_norm_posPart_dual`), for any residual norm induced by an injective
linear map `f : (m → ℝ) →ₗ[ℝ] F` (`TauCeti.exists_infDist_le_mul_norm_apply_posPart_dual`), and for
mixed systems of linear inequalities and equations
(`TauCeti.exists_infDist_le_mul_norm_posPart_eq_dual` and
`TauCeti.exists_infDist_le_mul_norm_posPart_mulVec_eq`). As a consequence, the polyhedral
solution-set map `b ↦ {x | ∀ i, a i x ≤ b i}` is globally Lipschitz in the extended and real
Hausdorff metrics (`TauCeti.exists_hausdorffEDist_le_mul_norm_sub_dual`,
`TauCeti.exists_hausdorffDist_le_mul_norm_sub_dual`, and
`TauCeti.exists_hausdorffDist_mulVec_le_le`).

The homogeneous case for a polyhedral cone and arbitrary test functionals over a linearly ordered
field is proved in `TauCeti.Geometry.Convex.Cone.ErrorBound` and is not duplicated here.

## Proof outline

The finite-dimensional matrix bound follows Dontchev and Rockafellar (Lemma 3C.4):

1. For each subset `I : Finset m` of rows, `TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le`
   gives a constant `M I ≥ 0` bounding the coefficients of any nonnegative combination of rows in
   `I` by `M I` times the norm of the combination. Summing `I.card * M I` over all `I` yields a
   constant `L ≥ 0` depending only on `A`.
2. For any feasible `b` and any `x : n → ℝ`, let `u` be the Euclidean nearest point of
   `S(b) = {z | A.mulVec z ≤ b}` to `x`. The variational inequality says that `(x - u) ⬝ᵥ ·` is
   maximized on `S(b)` at `u`, so `Matrix.exists_nonneg_vecMul_eq_of_isMaxOn` writes `x - u` as a
   nonnegative combination of the rows active at `u`.
3. Rewriting that combination with coefficients bounded by `M I * ‖x - u‖` and pairing `x - u` with
   itself gives `‖x - u‖ ^ 2 ≤ (x - u) ⬝ᵥ (x - u) ≤ L * ‖x - u‖ * ‖(A *ᵥ x - b)₊‖`.
4. For an arbitrary real seminormed space `E` and finite `a : m → Module.Dual ℝ E`, factoring
   through a basis of the finite-dimensional quotient `E ⧸ ker (LinearMap.pi a)` reduces the bound
   to the matrix case without assuming finite-dimensionality, completeness, or continuity of `a`.

## Main declarations

* `TauCeti.exists_mem_mulVec_le_norm_sub_le`: Hoffman's error bound for real matrix inequality
  systems (feasible witness form).
* `TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_dual`,
  `TauCeti.exists_infDist_le_mul_norm_posPart_dual`, and
  `TauCeti.exists_infEDist_le_mul_norm_posPart_dual`: Hoffman's error bound in an arbitrary real
  seminormed space for finitely many linear functionals.
* `TauCeti.exists_infDist_le_mul_norm_apply_posPart_dual`: Hoffman's error bound with an arbitrary
  residual norm induced by an injective linear map.
* `TauCeti.exists_infDist_le_mul_norm_posPart_eq_dual` and
  `TauCeti.exists_infDist_le_mul_norm_posPart_mulVec_eq`: Hoffman's error bound for mixed systems
  of linear inequalities and equations.
* `TauCeti.exists_infDist_le_mul_norm_posPart_sub_dual` and
  `TauCeti.exists_infDist_le_mul_norm_posPart_sub_of_mulVec_le`: one-sided Lipschitz stability of
  polyhedral solution sets.
* `TauCeti.exists_hausdorffEDist_le_mul_norm_sub_dual`,
  `TauCeti.exists_hausdorffDist_le_mul_norm_sub_dual`, and
  `TauCeti.exists_hausdorffDist_mulVec_le_le`: global Hausdorff Lipschitz stability of polyhedral
  solution sets.
* `TauCeti.exists_infDist_le_mul_norm_posPart`: Hoffman's error bound for real matrix inequality
  systems `A *ᵥ x ≤ b`.

## References

* A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards 49 (1952), 263–265.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, 2nd ed.,
  Springer, 2014, Lemma 3C.4.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Finite-dimensional matrix witness bound -/

section MatrixCore

open scoped InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Pairing step for Hoffman's bound: if `x - u` is a nonnegative combination of rows of `A` with
`b i ≤ (A *ᵥ u) i` whose coefficient sum is at most `L * ‖x - u‖`, then
`‖x - u‖ ≤ L * ‖(A *ᵥ x - b)₊‖`. -/
private theorem norm_sub_le_of_active_nonneg_sum_eq {A : Matrix m n ℝ} {b : m → ℝ} {x u : n → ℝ}
    {I : Finset m} {w : I → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hI : ∀ i : I, b i.val ≤ A.mulVec u i.val) (hw : 0 ≤ w)
    (hrep : ∑ i : I, w i • A i.val = x - u) (hsumw : ∑ i : I, w i ≤ L * ‖x - u‖) :
    ‖x - u‖ ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  rcases (norm_nonneg (x - u)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hL0 (norm_nonneg _)
  · set r : ℝ := ‖fun i ↦ max (A.mulVec x i - b i) 0‖
    have hnorm_le : ‖x - u‖ ≤ ‖WithLp.toLp 2 (x - u)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
        PiLp.norm_apply_le (WithLp.toLp 2 (x - u)) j
    have hdot_ge : ‖x - u‖ * ‖x - u‖ ≤ (x - u) ⬝ᵥ (x - u) := by
      have hsq : ‖WithLp.toLp 2 (x - u)‖ * ‖WithLp.toLp 2 (x - u)‖ = (x - u) ⬝ᵥ (x - u) := by
        rw [← real_inner_self_eq_norm_mul_norm, PiLp.inner_apply]
        simp [dotProduct, sq]
      exact hsq ▸ mul_self_le_mul_self (norm_nonneg _) hnorm_le
    have hdot_le : (x - u) ⬝ᵥ (x - u) ≤ (∑ i : I, w i) * r := by
      calc (x - u) ⬝ᵥ (x - u)
          = (∑ i : I, w i • A i.val) ⬝ᵥ (x - u) := by rw [hrep]
        _ = ∑ i : I, w i * (A.mulVec x i.val - A.mulVec u i.val) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]
            rfl
        _ ≤ ∑ i : I, w i * r := Finset.sum_le_sum fun i _ ↦ by
            have hle : A.mulVec x i.val - A.mulVec u i.val ≤ r :=
              (sub_le_sub_left (hI i) _).trans <| (le_max_left _ _).trans <|
                (le_abs_self _).trans
                  (norm_le_pi_norm (fun j ↦ max (A.mulVec x j - b j) 0) i.val)
            exact mul_le_mul_of_nonneg_left hle (hw i)
        _ = (∑ i : I, w i) * r := by rw [Finset.sum_mul]
    have hmul : ‖x - u‖ * ‖x - u‖ ≤ (L * r) * ‖x - u‖ := by
      calc ‖x - u‖ * ‖x - u‖ ≤ (∑ i : I, w i) * r := hdot_ge.trans hdot_le
        _ ≤ (L * ‖x - u‖) * r := mul_le_mul_of_nonneg_right hsumw (norm_nonneg _)
        _ = (L * r) * ‖x - u‖ := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- **Hoffman's error bound for real matrix inequality systems (witness form).** For a real
`m × n` matrix `A`, there is a constant `L ≥ 0` independent of `b` such that whenever
`{x | A.mulVec x ≤ b}` is nonempty, every `x : n → ℝ` has a feasible point `u` with
`‖x - u‖ ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖`. -/
theorem exists_mem_mulVec_le_norm_sub_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : n → ℝ | A.mulVec x ≤ b}.Nonempty → ∀ x : n → ℝ,
      ∃ u ∈ {x' : n → ℝ | A.mulVec x' ≤ b},
        ‖x - u‖ ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  classical
  choose M hM0 hM using fun I : Finset m ↦
    exists_forall_exists_nonneg_sum_smul_eq_and_le (fun i : I ↦ A i.val)
  let L : ℝ := ∑ I : Finset m, (I.card : ℝ) * M I
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun I _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 I)
  refine ⟨L, hL0, fun b ⟨x₀, hx₀⟩ x ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ n) := {z | A.mulVec z.ofLp ≤ b}
  have hcl : IsClosed S :=
    isClosed_le (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)) continuous_const
  have hcv : Convex ℝ S :=
    (Matrix.setOf_mulVec_le_eq_polyhedron A b ▸ convex_polyhedron).linear_preimage
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  obtain ⟨uE, huE, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨WithLp.toLp 2 x₀, hx₀⟩ hcl.isComplete hcv (WithLp.toLp 2 x)
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hcv huE).mp hmin
  let u : n → ℝ := uE.ofLp
  have hmax : IsMaxOn ((x - u) ⬝ᵥ ·) {z : n → ℝ | A.mulVec z ≤ b} u := fun z hz ↦ by
    have h := hvar (WithLp.toLp 2 z) hz
    rw [show ⟪WithLp.toLp 2 x - uE, WithLp.toLp 2 z - uE⟫_ℝ = (x - u) ⬝ᵥ (z - u) by
      simp [PiLp.inner_apply, dotProduct, mul_comm, u], dotProduct_sub, sub_nonpos] at h
    exact h
  obtain ⟨y, hy0, hyact, hyA⟩ := Matrix.exists_nonneg_vecMul_eq_of_isMaxOn huE hmax
  let I : Finset m := Finset.univ.filter fun i ↦ A.mulVec u i = b i
  have hysum : ∑ i : I, y i.val • A i.val = x - u := by
    rw [← hyA]; ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    rw [Finset.sum_coe_sort I (fun i ↦ y i * A i j)]
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    have hyi : y i = 0 :=
      by_contra fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyact i hne⟩)
    simp [hyi]
  obtain ⟨w, hw0, hwsum, hwle⟩ := hM I (fun i : I ↦ y i.val) (fun i ↦ hy0 i.val)
  rw [hysum] at hwsum hwle
  have hsumw : ∑ i : I, w i ≤ L * ‖x - u‖ := by
    have hI : (I.card : ℝ) * M I ≤ L := Finset.single_le_sum
      (fun J _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 J)) (Finset.mem_univ I)
    calc ∑ i : I, w i ≤ ∑ _i : I, M I * ‖x - u‖ := Finset.sum_le_sum fun i _ ↦ hwle i
      _ = (I.card : ℝ) * M I * ‖x - u‖ := by simp [mul_assoc]
      _ ≤ L * ‖x - u‖ := mul_le_mul_of_nonneg_right hI (norm_nonneg _)
  exact ⟨u, huE, norm_sub_le_of_active_nonneg_sum_eq hL0
    (fun i ↦ (Finset.mem_filter.mp i.prop).right.ge) hw0 hwsum hsumw⟩

end MatrixCore

/-! ### General real seminormed spaces -/

section SeminormedSpace

variable {m E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hoffman's error bound in an arbitrary real seminormed space (witness form).** For any finite
family of linear functionals `a : m → Module.Dual ℝ E`, there is a constant `L ≥ 0` independent of
`b` such that whenever `{x | ∀ i, a i x ≤ b i}` is nonempty, every `x : E` has a feasible point `u`
with `‖x - u‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖`. Neither finite-dimensionality, completeness,
nor continuity of the functionals is required. -/
theorem exists_mem_norm_sub_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      ∃ u ∈ {x' : E | ∀ i, a i x' ≤ b i},
        ‖x - u‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  let Φ : E →ₗ[ℝ] (m → ℝ) := LinearMap.pi a
  let K : Submodule ℝ E := LinearMap.ker Φ
  have : FiniteDimensional ℝ (E ⧸ K) := Module.Finite.equiv Φ.quotKerEquivRange.symm
  let B := Module.finBasis ℝ (E ⧸ K)
  choose v hv using fun j ↦ Submodule.Quotient.mk_surjective K (B j)
  let coord (x : E) : Fin (Module.finrank ℝ (E ⧸ K)) → ℝ := B.repr (K.mkQ x)
  let A : Matrix m (Fin (Module.finrank ℝ (E ⧸ K))) ℝ := Matrix.of fun i j ↦ a i (v j)
  have hA (x : E) (i : m) : A.mulVec (coord x) i = a i x := by
    have hmem : x - ∑ j, coord x j • v j ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      simp_rw [map_smul, Submodule.mkQ_apply, hv]
      exact sub_eq_zero.mpr (B.sum_repr (K.mkQ x)).symm
    have hker : a i (x - ∑ j, coord x j • v j) = 0 := congrFun hmem i
    rw [map_sub, map_sum, sub_eq_zero] at hker
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hker.symm
  obtain ⟨L₀, hL₀, hMat⟩ := exists_mem_mulVec_le_norm_sub_le A
  let M : ℝ := ∑ j, ‖v j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M * L₀, mul_nonneg hM hL₀, fun b ⟨x₀, hx₀⟩ x ↦ ?_⟩
  obtain ⟨y', hy', hdist⟩ := hMat b ⟨coord x₀, fun i ↦ (hA x₀ i).symm ▸ hx₀ i⟩ (coord x)
  let u : E := x - ∑ j, (coord x j - y' j) • v j
  refine ⟨u, fun i ↦ ?_, ?_⟩
  · suffices a i u = A.mulVec y' i from this ▸ hy' i
    have h1 : a i u = a i x - ∑ j, (coord x j - y' j) * a i (v j) := by simp [u]
    rw [h1, ← hA x i]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hnorm : ‖x - u‖ ≤ M * ‖coord x - y'‖ := by
      rw [show x - u = ∑ j, (coord x j - y' j) • v j by simp [u]]
      calc ‖∑ j, (coord x j - y' j) • v j‖
          ≤ ∑ j, ‖(coord x j - y' j) • v j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖coord x - y'‖ * ‖v j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (coord x - y') j) (norm_nonneg _)
        _ = M * ‖coord x - y'‖ := by rw [← Finset.mul_sum, mul_comm]
    have hres : (fun i ↦ max (A.mulVec (coord x) i - b i) 0) = fun i ↦ max (a i x - b i) 0 :=
      funext fun i ↦ congrArg (fun t ↦ max (t - b i) 0) (hA x i)
    rw [hres] at hdist
    calc ‖x - u‖ ≤ M * ‖coord x - y'‖ := hnorm
      _ ≤ M * (L₀ * ‖fun i ↦ max (a i x - b i) 0‖) := mul_le_mul_of_nonneg_left hdist hM
      _ = M * L₀ * ‖fun i ↦ max (a i x - b i) 0‖ := by ring

/-- **Hoffman's error bound in an arbitrary real seminormed space (`Metric.infDist` form).**
When `{x' | ∀ i, a i x' ≤ b i}` is empty, the bound still holds trivially because
`Metric.infDist x ∅ = 0`. -/
theorem exists_infDist_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (x : E),
      Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b x ↦ ?_⟩
  rcases ({x' : E | ∀ i, a i x' ≤ b i}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Metric.infDist_empty]
    exact mul_nonneg hL0 (norm_nonneg _)
  · obtain ⟨u, hu, hdist⟩ := hL b hne x
    exact (Metric.infDist_le_dist_of_mem hu).trans (by rwa [dist_eq_norm])

/-- **Hoffman's error bound in an arbitrary real seminormed space (`Metric.infEDist` form).** -/
theorem exists_infEDist_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      Metric.infEDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        ENNReal.ofReal (L * ‖fun i ↦ max (a i x - b i) 0‖) := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hL b hne x
  calc Metric.infEDist x {x' : E | ∀ i, a i x' ≤ b i}
      ≤ edist x u := Metric.infEDist_le_edist_of_mem hu
    _ = ENNReal.ofReal ‖x - u‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (L * ‖fun i ↦ max (a i x - b i) 0‖) := ENNReal.ofReal_le_ofReal hdist

/-- **Hoffman's error bound with an arbitrary norm on the residual space.** Any injective linear
map `f : (m → ℝ) →ₗ[ℝ] F` into a real normed space `F` gives an error bound measured by `‖f ·‖`. -/
theorem exists_infDist_le_mul_norm_apply_posPart_dual [Finite m] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (m → ℝ) →ₗ[ℝ] F) (hf : Function.Injective f)
    (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (x : E),
      Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        L * ‖f (fun i ↦ max (a i x - b i) 0)‖ := by
  have := Fintype.ofFinite m
  obtain ⟨L₀, hL₀, hL⟩ := exists_infDist_le_mul_norm_posPart_dual a
  obtain ⟨K, -, hK⟩ := f.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨L₀ * (K : ℝ), mul_nonneg hL₀ K.coe_nonneg, fun b x ↦ ?_⟩
  have hnorm : ‖fun i ↦ max (a i x - b i) 0‖ ≤ (K : ℝ) * ‖f (fun i ↦ max (a i x - b i) 0)‖ := by
    simpa [dist_zero_right] using hK.le_mul_dist (fun i ↦ max (a i x - b i) 0) 0
  calc Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i}
      ≤ L₀ * ‖fun i ↦ max (a i x - b i) 0‖ := hL b x
    _ ≤ L₀ * ((K : ℝ) * ‖f (fun i ↦ max (a i x - b i) 0)‖) :=
        mul_le_mul_of_nonneg_left hnorm hL₀
    _ = L₀ * (K : ℝ) * ‖f (fun i ↦ max (a i x - b i) 0)‖ := by ring

/-- Positive-part norm bound for stacking inequality residuals `u - b` with split equality
residuals `±(v - c)`. -/
private theorem norm_posPart_sumElim_le {p : Type*} [Fintype m] [Fintype p]
    (u b : m → ℝ) (v c : p → ℝ) :
    ‖fun k : m ⊕ p ⊕ p ↦
        max (Sum.elim u (Sum.elim v (-v)) k - Sum.elim b (Sum.elim c (-c)) k) 0‖ ≤
      max ‖fun i ↦ max (u i - b i) 0‖ ‖v - c‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases k with i | l | l
  · simp only [Sum.elim_inl]
    have hi : max (u i - b i) 0 ≤ ‖fun i' ↦ max (u i' - b i') 0‖ := by
      have h0 := norm_le_pi_norm (fun i' ↦ max (u i' - b i') 0) i
      rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at h0
    exact hi.trans (le_max_left _ _)
  · simp only [Sum.elim_inr, Sum.elim_inl]
    exact (max_le ((le_abs_self _).trans (norm_le_pi_norm (v - c) l))
      (norm_nonneg _)).trans (le_max_right _ _)
  · simp only [Sum.elim_inr, Pi.neg_apply]
    refine (max_le ?_ (norm_nonneg _)).trans (le_max_right _ _)
    calc -v l - -c l = -(v l - c l) := by ring
      _ ≤ |v l - c l| := neg_le_abs _
      _ ≤ ‖v - c‖ := norm_le_pi_norm (v - c) l

/-- **Hoffman's error bound for mixed systems of linear inequalities and equations** in an
arbitrary real seminormed space. -/
theorem exists_infDist_le_mul_norm_posPart_eq_dual [Fintype m] {p : Type*} [Fintype p]
    (a : m → Module.Dual ℝ E) (g : p → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (c : p → ℝ) (x : E),
      Metric.infDist x {x' : E | (∀ i, a i x' ≤ b i) ∧ (∀ j, g j x' = c j)} ≤
        L * max ‖fun i ↦ max (a i x - b i) 0‖ ‖fun j ↦ g j x - c j‖ := by
  let h : m ⊕ p ⊕ p → Module.Dual ℝ E := Sum.elim a (Sum.elim g (-g))
  obtain ⟨L, hL0, hL⟩ := exists_infDist_le_mul_norm_posPart_dual h
  refine ⟨L, hL0, fun b c x ↦ ?_⟩
  let rhs : m ⊕ p ⊕ p → ℝ := Sum.elim b (Sum.elim c (-c))
  have hset : {x' : E | ∀ k, h k x' ≤ rhs k} =
      {x' : E | (∀ i, a i x' ≤ b i) ∧ (∀ j, g j x' = c j)} := by
    ext x'
    simp only [Set.mem_ofPred_eq, Sum.forall, h, rhs, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, LinearMap.neg_apply, neg_le_neg_iff]
    exact ⟨fun ⟨ha, hg1, hg2⟩ ↦ ⟨ha, fun j ↦ le_antisymm (hg1 j) (hg2 j)⟩,
      fun ⟨ha, hg⟩ ↦ ⟨ha, fun j ↦ (hg j).le, fun j ↦ (hg j).ge⟩⟩
  rw [← hset]
  have hres : (fun k ↦ max (h k x - rhs k) 0) =
      fun k ↦ max (Sum.elim (fun i ↦ a i x) (Sum.elim (fun j ↦ g j x) (-(fun j ↦ g j x))) k -
        rhs k) 0 := by
    ext k
    rcases k with i | j | j <;> simp [h]
  have hx := hL rhs x
  rw [hres] at hx
  exact hx.trans
    (mul_le_mul_of_nonneg_left (norm_posPart_sumElim_le (fun i ↦ a i x) b (fun j ↦ g j x) c) hL0)

/-- **One-sided Lipschitz stability of polyhedral solution sets** in an arbitrary real seminormed
space: any solution `x₁` of `∀ i, a i x₁ ≤ b₁ i` lies within `L * ‖(b₁ - b₂)₊‖` of
`{x' | ∀ i, a i x' ≤ b₂ i}`. -/
theorem exists_infDist_le_mul_norm_posPart_sub_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b₁ b₂ : m → ℝ) (x₁ : E), (∀ i, a i x₁ ≤ b₁ i) →
      Metric.infDist x₁ {x' : E | ∀ i, a i x' ≤ b₂ i} ≤
        L * ‖fun i ↦ max (b₁ i - b₂ i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_infDist_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b₁ b₂ x₁ hx₁ ↦ (hL b₂ x₁).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hL0
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  calc max (a i x₁ - b₂ i) 0
      ≤ max (b₁ i - b₂ i) 0 := max_le_max_right 0 (sub_le_sub_right (hx₁ i) (b₂ i))
    _ = ‖max (b₁ i - b₂ i) 0‖ := (abs_of_nonneg (le_max_right _ _)).symm
    _ ≤ ‖fun j ↦ max (b₁ j - b₂ j) 0‖ := norm_le_pi_norm (fun j ↦ max (b₁ j - b₂ j) 0) i

/-- **Global extended Hausdorff Lipschitz stability for linear inequality systems** in any real
seminormed space: on the domain of feasibility, the solution-set map `b ↦ {x | ∀ i, a i x ≤ b i}`
is globally Lipschitz with respect to `Metric.hausdorffEDist`. -/
theorem exists_hausdorffEDist_le_mul_norm_sub_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ,
      {x : E | ∀ i, a i x ≤ b₁ i}.Nonempty → {x : E | ∀ i, a i x ≤ b₂ i}.Nonempty →
      Metric.hausdorffEDist {x : E | ∀ i, a i x ≤ b₁ i} {x : E | ∀ i, a i x ≤ b₂ i} ≤
        ENNReal.ofReal (L * ‖b₁ - b₂‖) := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b₁ b₂ h₁ h₂ ↦ ?_⟩
  have hdir : ∀ (c₁ c₂ : m → ℝ), {x : E | ∀ i, a i x ≤ c₂ i}.Nonempty →
      ∀ x₁ ∈ {x : E | ∀ i, a i x ≤ c₁ i},
      ∃ x₂ ∈ {x : E | ∀ i, a i x ≤ c₂ i}, edist x₁ x₂ ≤ ENNReal.ofReal (L * ‖c₁ - c₂‖) := by
    intro c₁ c₂ hc₂ x₁ hx₁
    obtain ⟨x₂, hx₂, hdist⟩ := hL c₂ hc₂ x₁
    have hres : ‖fun i ↦ max (a i x₁ - c₂ i) 0‖ ≤ ‖c₁ - c₂‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (norm_nonneg _)
      calc a i x₁ - c₂ i ≤ c₁ i - c₂ i := sub_le_sub_right (hx₁ i) (c₂ i)
        _ ≤ |c₁ i - c₂ i| := le_abs_self _
        _ ≤ ‖c₁ - c₂‖ := norm_le_pi_norm (c₁ - c₂) i
    refine ⟨x₂, hx₂, ?_⟩
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hdist.trans (mul_le_mul_of_nonneg_left hres hL0))
  refine Metric.hausdorffEDist_le_of_mem_edist (hdir b₁ b₂ h₂) fun x₂ hx₂ ↦ ?_
  obtain ⟨x₁, hx₁, hd⟩ := hdir b₂ b₁ h₁ x₂ hx₂
  exact ⟨x₁, hx₁, by rwa [norm_sub_rev] at hd⟩

/-- **Global Hausdorff Lipschitz stability for linear inequality systems** in any real seminormed
space. When either solution set is empty, the bound holds trivially because
`Metric.hausdorffDist s ∅ = 0`. -/
theorem exists_hausdorffDist_le_mul_norm_sub_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ,
      Metric.hausdorffDist {x : E | ∀ i, a i x ≤ b₁ i} {x : E | ∀ i, a i x ≤ b₂ i} ≤
        L * ‖b₁ - b₂‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_hausdorffEDist_le_mul_norm_sub_dual a
  refine ⟨L, hL0, fun b₁ b₂ ↦ ?_⟩
  rcases ({x : E | ∀ i, a i x ≤ b₁ i}).eq_empty_or_nonempty with h₁ | h₁
  · rw [h₁, Metric.hausdorffDist_comm, Metric.hausdorffDist_empty]
    exact mul_nonneg hL0 (norm_nonneg _)
  rcases ({x : E | ∀ i, a i x ≤ b₂ i}).eq_empty_or_nonempty with h₂ | h₂
  · rw [h₂, Metric.hausdorffDist_empty]
    exact mul_nonneg hL0 (norm_nonneg _)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL0 (norm_nonneg _)) (hL b₁ b₂ h₁ h₂)

end SeminormedSpace

/-! ### Matrix systems, mixed systems, and polyhedral stability -/

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Hoffman's error bound.** For a real `m × n` matrix `A`, there is a constant `L ≥ 0`
independent of `b` such that for every `b : m → ℝ` and every `x : n → ℝ`,
`Metric.infDist x {x' | A.mulVec x' ≤ b} ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖`.
When `{x' | A.mulVec x' ≤ b}` is empty, the bound holds trivially because `Metric.infDist x ∅ = 0`;
for the witness form requiring feasibility, see `TauCeti.exists_mem_mulVec_le_norm_sub_le`. -/
theorem exists_infDist_le_mul_norm_posPart (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (x : n → ℝ),
      Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b} ≤
        L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Pi.le_def] using
    exists_infDist_le_mul_norm_posPart_dual (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)

/-- **Hoffman's error bound for mixed systems of linear inequalities and equations.** For real
matrices `A : Matrix m n ℝ` and `B : Matrix p n ℝ`, there is a constant `L ≥ 0` independent of `b`
and `c` bounding the distance to `{x' | A.mulVec x' ≤ b ∧ B.mulVec x' = c}` by `L` times the
maximum of the inequality violation `‖(A *ᵥ x - b)₊‖` and the equality residual `‖B *ᵥ x - c‖`. -/
theorem exists_infDist_le_mul_norm_posPart_mulVec_eq {p : Type*} [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (c : p → ℝ) (x : n → ℝ),
      Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b ∧ B.mulVec x' = c} ≤
        L * max ‖fun i ↦ max (A.mulVec x i - b i) 0‖ ‖B.mulVec x - c‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_infDist_le_mul_norm_posPart_eq_dual
    (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin) (fun j ↦ LinearMap.proj j ∘ₗ B.mulVecLin)
  refine ⟨L, hL0, fun b c x ↦ ?_⟩
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Pi.le_def,
    ← funext_iff, ← Pi.sub_def] using hL b c x

/-- **One-sided Lipschitz stability of polyhedral solution sets.** Any solution `x₁` of
`A *ᵥ x₁ ≤ b₁` lies within `L * ‖(b₁ - b₂)₊‖` of `{x' | A *ᵥ x' ≤ b₂}`. -/
theorem exists_infDist_le_mul_norm_posPart_sub_of_mulVec_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b₁ b₂ : m → ℝ) (x₁ : n → ℝ), A.mulVec x₁ ≤ b₁ →
      Metric.infDist x₁ {x' : n → ℝ | A.mulVec x' ≤ b₂} ≤
        L * ‖fun i ↦ max (b₁ i - b₂ i) 0‖ := by
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Pi.le_def] using
    exists_infDist_le_mul_norm_posPart_sub_dual (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)

/-- **Global Hausdorff Lipschitz stability of the polyhedral solution-set map**
`b ↦ {x : n → ℝ | A.mulVec x ≤ b}`. -/
theorem exists_hausdorffDist_mulVec_le_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ,
      Metric.hausdorffDist {x : n → ℝ | A.mulVec x ≤ b₁} {x : n → ℝ | A.mulVec x ≤ b₂} ≤
        L * ‖b₁ - b₂‖ := by
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Pi.le_def] using
    exists_hausdorffDist_le_mul_norm_sub_dual (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)

end Matrix

/-! ### Sharpness checks and negative controls -/

section Examples

/-- The constant `L = 1` is sharp for `A = (1, -1)ᵀ`: even restricted to feasible right-hand sides,
no `L < 1` satisfies Hoffman's error bound. -/
example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]
    ∀ L : ℝ, (∀ b : Fin 2 → ℝ, {x : Fin 1 → ℝ | A.mulVec x ≤ b}.Nonempty →
      ∀ x : Fin 1 → ℝ, Metric.infDist x {x' : Fin 1 → ℝ | A.mulVec x' ≤ b} ≤
        L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖) → 1 ≤ L := by
  intro A L hL
  have hset : {x' : Fin 1 → ℝ | A.mulVec x' ≤ 0} = {0} := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Pi.le_def, Fin.forall_fin_two,
      funext_iff, Fin.forall_fin_one, Pi.zero_apply, A, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, neg_nonpos]
    exact ⟨fun ⟨h0, h1⟩ ↦ le_antisymm h0 h1, fun h ↦ ⟨h.le, h.ge⟩⟩
  have h := hL 0 ⟨0, by rw [hset]; exact Set.mem_singleton 0⟩ ![1]
  rw [hset, Metric.infDist_singleton, dist_zero_right] at h
  have hx1 : ‖(![1] : Fin 1 → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i; simp
    · simpa using norm_le_pi_norm (![1] : Fin 1 → ℝ) (0 : Fin 1)
  have hres : ‖fun i ↦ max (A.mulVec ![1] i - (0 : Fin 2 → ℝ) i) 0‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    · simpa [A, Matrix.mulVec, dotProduct] using
        norm_le_pi_norm (fun i ↦ max (A.mulVec ![1] i - (0 : Fin 2 → ℝ) i) 0) (0 : Fin 2)
  rw [hx1, hres] at h
  linarith

/-- Nonlinearity negative control: `{x : ℝ | x ^ 2 ≤ 0} = {0}` admits no linear error bound
`Metric.infDist x {0} ≤ L * max (x ^ 2) 0`. -/
example : ¬ ∃ L : ℝ, ∀ x : ℝ,
    Metric.infDist x {x' : ℝ | x' ^ 2 ≤ 0} ≤ L * max (x ^ 2) 0 := by
  rintro ⟨L, hL⟩
  have hset : {x' : ℝ | x' ^ 2 ≤ 0} = ({0} : Set ℝ) := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x')), fun h ↦ by simp [h]⟩
  set M : ℝ := max L 0 + 1
  have hM : 0 < M := by positivity
  have hLM : L < M := lt_of_le_of_lt (le_max_left L 0) (lt_add_one _)
  set x : ℝ := M⁻¹
  have hx : 0 < x := inv_pos.mpr hM
  have h := hL x
  rw [hset, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx,
    max_eq_left (sq_nonneg x)] at h
  have hstrict : L * x ^ 2 < M * x ^ 2 := mul_lt_mul_of_pos_right hLM (sq_pos_of_pos hx)
  have hMx : M * x ^ 2 = x := by simp only [x, sq]; field_simp [hM.ne']
  linarith

/-- Nonemptiness hypothesis sharpness: without assuming the solution set is nonempty, the extended
distance `Metric.infEDist` can be `⊤` while the violation residual is finite. -/
example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]
    ¬ ∃ L : ℝ, ∀ (b : Fin 2 → ℝ) (x : Fin 1 → ℝ),
      Metric.infEDist x {x' : Fin 1 → ℝ | A.mulVec x' ≤ b} ≤
        ENNReal.ofReal (L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖) := by
  intro A
  rintro ⟨L, hL⟩
  have hempty : {x' : Fin 1 → ℝ | A.mulVec x' ≤ ![-1, -1]} = ∅ := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Pi.le_def, Fin.forall_fin_two,
      A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, neg_mul]
    rintro ⟨h0, h1⟩
    linarith
  have h := hL ![-1, -1] 0
  rw [hempty, Metric.infEDist_empty] at h
  exact ENNReal.ofReal_ne_top (top_unique h)

/-- Finiteness of the constraint index set is necessary: the countable family
`a k x = (k + 1)⁻¹ * x` on `ℝ` admits no uniform Hoffman constant `L`. -/
example :
    ¬ ∃ L : ℝ, ∀ b : ℕ → ℝ, {x : ℝ | ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ * x ≤ b k}.Nonempty →
      ∀ x : ℝ, Metric.infDist x {x' : ℝ | ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ * x' ≤ b k} ≤
        L * ⨆ k : ℕ, max (((k : ℝ) + 1)⁻¹ * x - b k) 0 := by
  rintro ⟨L, hL⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max L 0)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let b : ℕ → ℝ := fun j ↦ if j = k then 0 else 1
  let S : Set ℝ := {x' : ℝ | ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ * x' ≤ b j}
  have hne : S.Nonempty := ⟨0, fun j ↦ by simp [b]; split <;> norm_num⟩
  have hdist : 1 ≤ Metric.infDist (1 : ℝ) S := by
    refine (Metric.le_infDist hne).mpr fun x' hx' ↦ ?_
    have hkx : ((k : ℝ) + 1)⁻¹ * x' ≤ 0 := by simpa [b] using hx' k
    have hx'0 : x' ≤ 0 := nonpos_of_mul_nonpos_right hkx (inv_pos.mpr hkpos)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hterm : ∀ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0 ≤ ((k : ℝ) + 1)⁻¹ := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [b, ite_true, mul_one, sub_zero]
      exact max_le le_rfl (inv_nonneg.mpr hkpos.le)
    · simp only [b, ite_false, hjk, mul_one]
      have hj1 : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact max_le (by linarith [inv_nonneg.mpr hkpos.le]) (inv_nonneg.mpr hkpos.le)
  have hsup_le : (⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0) ≤ ((k : ℝ) + 1)⁻¹ :=
    ciSup_le hterm
  have hsup_nonneg : 0 ≤ ⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0 :=
    le_ciSup_of_le ⟨((k : ℝ) + 1)⁻¹, by rintro _ ⟨j, rfl⟩; exact hterm j⟩ k (le_max_right _ _)
  have h := hL b hne 1
  have h1 : L * (⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0) ≤ max L 0 * ((k : ℝ) + 1)⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_max_left L 0) hsup_nonneg).trans
      (mul_le_mul_of_nonneg_left hsup_le (le_max_right L 0))
  have h2 : max L 0 * ((k : ℝ) + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hkpos]
    linarith
  linarith

end Examples

end TauCeti
