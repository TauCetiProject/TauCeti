/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Neuromanifold.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Geometry.Neuromanifold.Neurovariety
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite

/-!
# The squaring network with widths `(2, 1, 1)` and its quadric

The bias-free monomial MLP with widths `(2, 1, 1)` and hidden activation `t ↦ t²`,
`MLPSpec.binarySquare`, has a hidden row `u = (u₀, u₁)` and an output weight `v`, and realizes
`x ↦ v (u₀ x₀ + u₁ x₁)²`. Its coefficients in the basis `(x₀², x₀ x₁, x₁²)` of binary
quadratic forms are `binarySquareCoefficients (u, v) = (v u₀², 2 v u₀ u₁, v u₁²)`, and the
evaluation `binaryQuadraticEvaluation K` sending `(a, b, c)` to `x ↦ a x₀² + b x₀ x₁ + c x₁²` is
linear and injective. So these coefficients are a faithful presentation of the network
(`MLPSpec.realizeWeights_binarySquare`), and any other faithful linear presentation has an
algebraic image exactly when this one does (`isAlgebraicImage_iff_isAlgebraicImage_of_injective`).

Over a field in which `2 ≠ 0` the coefficient image is the quadric `b² = 4ac`, the vanishing of
Mathlib's discriminant `discrim a b c` (`range_binarySquareCoefficients`): these are the binary
quadratic forms of rank at most one. The quadric is a zero locus, so it is the neurovariety and
the image is algebraic (`isAlgebraicImage_binarySquareCoefficients`). The functions realized by
the network are the evaluations of the quadric
(`MLPSpec.realizedFunctions_realizeWeights_binarySquare`).

Over `ℝ`, fixing the output weight `v = 1` gives the coefficient map `u ↦ (u₀², 2 u₀ u₁, u₁²)`,
whose image is the half-cone `{b² = 4ac, a ≥ 0, c ≥ 0}`
(`range_binarySquareCoefficients_mk_one`). It has the same neurovariety, the whole quadric
(`neurovariety_binarySquareCoefficients_mk_one`), so it is not algebraic
(`not_isAlgebraicImage_binarySquareCoefficients_mk_one`). As for the scalar model `x ↦ w² x`
(`not_isAlgebraicImage_const_sq`), the closure forgets a sign condition: here it adds the forms
`v (u · x)²` with `v < 0`, which the full network realizes. The density argument rescales the
hidden row: replacing `u` by `s u` has the same effect on the coefficients as replacing `v` by
`s² v` (`binarySquareCoefficients_smul`), so the half-cone is the image of the half-space `v ≥ 0`,
which is Zariski dense.

The networks are the monomial networks of Finkel–Rodriguez–Wu–Yahl, *Activation degree thresholds
and expressiveness of polynomial neural networks*,
[arXiv:2408.04569v4](https://arxiv.org/abs/2408.04569v4), Definition 1, and the neurovariety
follows their closure convention, §1.1, equations (3)–(4). This example is not taken from that
paper.
-/

public section

open MvPolynomial

namespace TauCeti.Neuromanifold

variable {K : Type*}

section Evaluation

variable (K) [CommSemiring K]

/-- The evaluation of coefficients `(a, b, c)` as the binary quadratic form
`x ↦ a x₀² + b x₀ x₁ + c x₁²`, with values in a one-dimensional output space. -/
def binaryQuadraticEvaluation : (Fin 3 → K) →ₗ[K] (Fin 2 → K) → Fin 1 → K where
  toFun z x _ := z 0 * x 0 ^ 2 + z 1 * (x 0 * x 1) + z 2 * x 1 ^ 2
  map_add' z z' := by
    funext x i
    simp only [Pi.add_apply]
    ring
  map_smul' t z := by
    funext x i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The binary quadratic evaluation of `(a, b, c)` at `x` is `a x₀² + b x₀ x₁ + c x₁²`. -/
@[simp] theorem binaryQuadraticEvaluation_apply (z : Fin 3 → K) (x : Fin 2 → K) (i : Fin 1) :
    binaryQuadraticEvaluation K z x i = z 0 * x 0 ^ 2 + z 1 * (x 0 * x 1) + z 2 * x 1 ^ 2 :=
  (rfl)

variable {K}

/-- The binary quadratic evaluation is faithful: the values at `(1, 0)`, `(0, 1)` and `(1, 1)`
recover the three coefficients. -/
theorem binaryQuadraticEvaluation_injective {K : Type*} [CommRing K] :
    Function.Injective (binaryQuadraticEvaluation K) := by
  intro z z' h
  have h₀ := congrFun (congrFun h ![1, 0]) 0
  have h₂ := congrFun (congrFun h ![0, 1]) 0
  have h₁ := congrFun (congrFun h ![1, 1]) 0
  simp only [binaryQuadraticEvaluation_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, zero_pow two_ne_zero, mul_one, mul_zero, add_zero,
    zero_add] at h₀ h₁ h₂
  funext i
  fin_cases i
  · exact h₀
  · simpa [h₀, h₂] using h₁
  · exact h₂

end Evaluation

section Coefficients

variable [CommSemiring K]

/-- The coefficients `(v u₀², 2 v u₀ u₁, v u₁²)` of the binary quadratic form
`v (u₀ x₀ + u₁ x₁)²`, as a function of the row `u` and the scalar `v`. -/
def binarySquareCoefficients (p : (Fin 2 → K) × K) : Fin 3 → K :=
  ![p.2 * p.1 0 ^ 2, 2 * p.2 * (p.1 0 * p.1 1), p.2 * p.1 1 ^ 2]

/-- The coefficient of `x₀²` in `v (u₀ x₀ + u₁ x₁)²`. -/
@[simp] theorem binarySquareCoefficients_apply_zero (u : Fin 2 → K) (v : K) :
    binarySquareCoefficients (u, v) 0 = v * u 0 ^ 2 := (rfl)

/-- The coefficient of `x₀ x₁` in `v (u₀ x₀ + u₁ x₁)²`. -/
@[simp] theorem binarySquareCoefficients_apply_one (u : Fin 2 → K) (v : K) :
    binarySquareCoefficients (u, v) 1 = 2 * v * (u 0 * u 1) := (rfl)

/-- The coefficient of `x₁²` in `v (u₀ x₀ + u₁ x₁)²`. -/
@[simp] theorem binarySquareCoefficients_apply_two (u : Fin 2 → K) (v : K) :
    binarySquareCoefficients (u, v) 2 = v * u 1 ^ 2 := (rfl)

/-- The coefficients evaluate to the binary quadratic form `x ↦ v (u₀ x₀ + u₁ x₁)²`. -/
theorem binaryQuadraticEvaluation_binarySquareCoefficients (u : Fin 2 → K) (v : K) :
    binaryQuadraticEvaluation K (binarySquareCoefficients (u, v)) =
      fun x _ => v * (u 0 * x 0 + u 1 * x 1) ^ 2 := by
  funext x i
  simp only [binaryQuadraticEvaluation_apply, binarySquareCoefficients_apply_zero,
    binarySquareCoefficients_apply_one, binarySquareCoefficients_apply_two]
  ring

/-- Scaling the row `u` by `s` has the same effect on the coefficients as scaling `v` by `s²`. -/
theorem binarySquareCoefficients_smul (s : K) (u : Fin 2 → K) (v : K) :
    binarySquareCoefficients (s • u, v) = binarySquareCoefficients (u, s ^ 2 * v) := by
  funext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, binarySquareCoefficients_apply_zero,
      binarySquareCoefficients_apply_one, binarySquareCoefficients_apply_two, Pi.smul_apply,
      smul_eq_mul] <;> ring

/-- The coefficients of a binary square have vanishing discriminant. -/
theorem discrim_binarySquareCoefficients {K : Type*} [CommRing K] (u : Fin 2 → K) (v : K) :
    discrim (binarySquareCoefficients (u, v) 0) (binarySquareCoefficients (u, v) 1)
      (binarySquareCoefficients (u, v) 2) = 0 := by
  simp only [discrim, binarySquareCoefficients_apply_zero, binarySquareCoefficients_apply_one,
    binarySquareCoefficients_apply_two]
  ring

end Coefficients

section Quadric

variable [Field K] [NeZero (2 : K)]

/-- Over a field in which `2 ≠ 0`, the coefficient image of the binary squares `v (u · x)²` is the
quadric `b² = 4ac`, the binary quadratic forms of zero discriminant. -/
theorem range_binarySquareCoefficients :
    Set.range (binarySquareCoefficients : (Fin 2 → K) × K → Fin 3 → K) =
      {z | discrim (z 0) (z 1) (z 2) = 0} := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact discrim_binarySquareCoefficients u v
  have hz' : z 1 ^ 2 = 4 * z 0 * z 2 := sub_eq_zero.mp hz
  by_cases ha : z 0 = 0
  · -- Then `b = 0`, and `(0, 0, c)` is the square of `x₁` scaled by `c`.
    have hb : z 1 = 0 := by simpa [ha] using hz'
    refine ⟨(![0, 1], z 2), funext fun i => ?_⟩
    fin_cases i <;> simp [ha, hb]
  · -- Otherwise `a x₀² + b x₀ x₁ + c x₁² = a (x₀ + (b / 2a) x₁)²`.
    refine ⟨(![1, z 1 / (2 * z 0)], z 0), funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp
      field_simp
    · simp
      field_simp
      linear_combination hz'

/-- The binary squares form a Zariski closed set of coefficients: their image is algebraic. -/
theorem isAlgebraicImage_binarySquareCoefficients :
    IsAlgebraicImage (binarySquareCoefficients : (Fin 2 → K) × K → Fin 3 → K) := by
  rw [isAlgebraicImage_iff_exists_zeroLocus, range_binarySquareCoefficients]
  refine ⟨Ideal.span {discrim (X 0) (X 1) (X 2)}, ?_⟩
  rw [zeroLocus_span]
  ext z
  simp [discrim]

/-- The neurovariety of the binary squares is the quadric `b² = 4ac`. -/
theorem neurovariety_binarySquareCoefficients :
    neurovariety (binarySquareCoefficients : (Fin 2 → K) × K → Fin 3 → K) =
      {z | discrim (z 0) (z 1) (z 2) = 0} := by
  rw [isAlgebraicImage_iff.mp isAlgebraicImage_binarySquareCoefficients,
    range_binarySquareCoefficients]

end Quadric

namespace MLPSpec

section Network

variable [Monoid K]

/-- The bias-free squaring network: the MLP specification with widths `(2, 1, 1)` whose hidden
layer applies `t ↦ t²`. It is `MLPSpec.monomial ![2, 1, 1] ![2]`; the width field is explicit so
that dependent parameter and input types reduce. -/
abbrev binarySquare : MLPSpec K 2 :=
  let widths := ![2, 1, 1]
  { monomial widths ![2] with width := widths }

/-- The squaring network is the monomial specification with widths `(2, 1, 1)` and exponent
`2`. -/
theorem binarySquare_eq_monomial : (binarySquare : MLPSpec K 2) = monomial ![2, 1, 1] ![2] := by
  apply MLPSpec.ext
  · exact (monomial_width ![2, 1, 1] ![2]).symm
  · rfl

variable (K) in
/-- The weights of the squaring network: a `1 × 2` matrix, read as the row `u`, and a `1 × 1`
matrix, read as the scalar `v`. -/
def binarySquareWeightsEquiv : (binarySquare : MLPSpec K 2).Weights ≃ (Fin 2 → K) × K :=
  (piFinTwoEquiv _).trans <| Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 2 → K))
    ((Equiv.funUnique (Fin 1) (Fin 1 → K)).trans (Equiv.funUnique (Fin 1) K))

/-- The weight equivalence reads the hidden row and the output weight off the two matrices. -/
@[simp] theorem binarySquareWeightsEquiv_apply (w : (binarySquare : MLPSpec K 2).Weights) :
    binarySquareWeightsEquiv K w = (w 0 (0 : Fin 1), w 1 (0 : Fin 1) (0 : Fin 1)) := (rfl)

/-- The inverse of the weight equivalence puts the row `u` in every row of the hidden weight
matrix. -/
@[simp] theorem binarySquareWeightsEquiv_symm_apply_zero (u : Fin 2 → K) (v : K)
    (i : Fin ((binarySquare : MLPSpec K 2).width 1))
    (j : Fin ((binarySquare : MLPSpec K 2).width 0)) :
    (binarySquareWeightsEquiv K).symm (u, v) 0 i j = u j := (rfl)

/-- The inverse of the weight equivalence puts the scalar `v` in the output weight matrix. -/
@[simp] theorem binarySquareWeightsEquiv_symm_apply_one (u : Fin 2 → K) (v : K)
    (i : Fin ((binarySquare : MLPSpec K 2).width 2))
    (k : Fin ((binarySquare : MLPSpec K 2).width 1)) :
    (binarySquareWeightsEquiv K).symm (u, v) 1 i k = v := (rfl)

end Network

section Realization

variable [CommSemiring K]

/-- The squaring network realizes the binary quadratic form with coefficients
`(v u₀², 2 v u₀ u₁, v u₁²)`, where `u` is its hidden row and `v` its output weight. -/
theorem realizeWeights_binarySquare (w : (binarySquare : MLPSpec K 2).Weights) :
    (binarySquare : MLPSpec K 2).realizeWeights w =
      binaryQuadraticEvaluation K (binarySquareCoefficients (binarySquareWeightsEquiv K w)) := by
  funext x
  have h : (binarySquare : MLPSpec K 2).evalPrefix (binarySquare.zeroBias w) x
      (Fin.last 1).castSucc = fun j => ((w 0).mulVec x j) ^ 2 := by
    refine (evalPrefix_succ _ _ x 0).trans (funext fun j => ?_)
    simp [layerActivation_of_lt]
  obtain ⟨⟨u, v⟩, rfl⟩ := (binarySquareWeightsEquiv K).symm.surjective w
  rw [realizeWeights_succ, h, Equiv.apply_symm_apply,
    binaryQuadraticEvaluation_binarySquareCoefficients]
  -- The widths `![2, 1, 1]` reduce only by unfolding `Matrix.vecCons`, which `simp` does not do,
  -- so `change` re-types the two weight matrices with their literal sizes to expand the sums.
  change Matrix.mulVec (Matrix.of fun _ _ : Fin 1 => v)
    (fun _ : Fin 1 => (Matrix.mulVec (Matrix.of fun (_ : Fin 1) (j : Fin 2) => u j) x 0) ^ 2) = _
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Realization

section Quadric

variable [Field K] [NeZero (2 : K)]

/-- Over a field in which `2 ≠ 0`, the squaring network realizes exactly the binary quadratic
forms with zero discriminant. -/
theorem realizedFunctions_realizeWeights_binarySquare :
    realizedFunctions (binarySquare : MLPSpec K 2).realizeWeights =
      binaryQuadraticEvaluation K '' {z | discrim (z 0) (z 1) (z 2) = 0} := by
  refine (realizedFunctions_eq_image_range
    (c := binarySquareCoefficients ∘ binarySquareWeightsEquiv K)
    fun w => (realizeWeights_binarySquare w).symm).trans ?_
  rw [Set.range_comp, (binarySquareWeightsEquiv K).range_eq_univ, Set.image_univ,
    range_binarySquareCoefficients]

end Quadric

end MLPSpec

section Real

/-- Over `ℝ`, the coefficients of `v (u · x)²` with `v ≥ 0` are those of the square `(√v u · x)²`.
This rescaling is what makes the half-space `v ≥ 0` map into the half-cone. -/
theorem binarySquareCoefficients_mem_range_mk_one {v : ℝ} (hv : 0 ≤ v) (u : Fin 2 → ℝ) :
    binarySquareCoefficients (u, v) ∈
      Set.range (fun u : Fin 2 → ℝ => binarySquareCoefficients (u, 1)) :=
  ⟨√v • u, by simp only [binarySquareCoefficients_smul, Real.sq_sqrt hv, mul_one]⟩

/-- Over `ℝ`, the coefficients of the squares `(u · x)²`, with output weight fixed to `1`, form the
half-cone `{b² = 4ac, a ≥ 0, c ≥ 0}`. -/
theorem range_binarySquareCoefficients_mk_one :
    Set.range (fun u : Fin 2 → ℝ => binarySquareCoefficients (u, 1)) =
      {z | discrim (z 0) (z 1) (z 2) = 0 ∧ 0 ≤ z 0 ∧ 0 ≤ z 2} := by
  ext z
  refine ⟨?_, fun ⟨hz, h₀, h₂⟩ => ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨discrim_binarySquareCoefficients u 1, by simp [sq_nonneg], by simp [sq_nonneg]⟩
  -- The quadric point `z` is `binarySquareCoefficients (u, v)`; then `v ≥ 0` or `z = 0`.
  obtain ⟨⟨u, v⟩, rfl⟩ : z ∈ Set.range binarySquareCoefficients := by
    rwa [range_binarySquareCoefficients]
  rcases le_or_gt 0 v with hv | hv
  · exact binarySquareCoefficients_mem_range_mk_one hv u
  · -- A negative `v` forces `u = 0`, since `v u₀² ≥ 0` and `v u₁² ≥ 0`.
    simp only [binarySquareCoefficients_apply_zero, binarySquareCoefficients_apply_two] at h₀ h₂
    have hu₀ : u 0 = 0 := by
      simpa [hv.ne] using le_antisymm (mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg _)) h₀
    have hu₁ : u 1 = 0 := by
      simpa [hv.ne] using le_antisymm (mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg _)) h₂
    refine ⟨0, funext fun i => ?_⟩
    fin_cases i <;> simp [hu₀, hu₁]

/-- Over `ℝ`, the coefficients of the squares `(u · x)²` have the whole quadric `b² = 4ac` as
neurovariety: the half-cone they fill is Zariski dense in it. -/
theorem neurovariety_binarySquareCoefficients_mk_one :
    neurovariety (fun u : Fin 2 → ℝ => binarySquareCoefficients (u, 1)) =
      {z | discrim (z 0) (z 1) (z 2) = 0} := by
  refine subset_antisymm ?_ ?_
  · -- The half-cone lies in the quadric, which is Zariski closed.
    rw [← neurovariety_binarySquareCoefficients (K := ℝ), neurovariety_def, neurovariety_def]
    exact (zariskiClosure ℝ).monotone (Set.range_subset_iff.2 fun u => ⟨(u, 1), rfl⟩)
  -- The quadric is the image of `ℝ³` under the polynomial map `(u₀, u₁, v) ↦ (v u₀², 2 v u₀ u₁,
  -- v u₁²)`. This map sends the Zariski dense half-space `v ≥ 0` into the half-cone.
  set P : Fin 3 → MvPolynomial (Fin 3) ℝ := binarySquareCoefficients (![X 0, X 1], X 2)
  have hP (y : Fin 3 → ℝ) :
      (fun t => aeval y (P t)) = binarySquareCoefficients (![y 0, y 1], y 2) := by
    funext t
    fin_cases t <;> simp [P]
  set B : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.univ, Set.univ, Set.Ici 0]
  have hB : zariskiClosure ℝ B = Set.univ := zariskiClosure_pi_eq_univ fun i => by
    fin_cases i <;> simp [Set.infinite_univ, Set.Ici_infinite]
  have hBS : (fun y t => aeval y (P t)) '' B ⊆
      Set.range (fun u : Fin 2 → ℝ => binarySquareCoefficients (u, 1)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy₂ : 0 ≤ y 2 := by simpa [B] using hy 2 (Set.mem_univ _)
    simp only [hP]
    exact binarySquareCoefficients_mem_range_mk_one hy₂ _
  rw [← range_binarySquareCoefficients, neurovariety_def]
  rintro _ ⟨⟨u, v⟩, rfl⟩
  refine (zariskiClosure ℝ).monotone hBS
    (image_zariskiClosure_subset_zariskiClosure_image P B ?_)
  rw [hB]
  exact ⟨![u 0, u 1, v], Set.mem_univ _, by
    beta_reduce; rw [hP]; simp [show ![u 0, u 1] = u from FinVec.etaExpand_eq u]⟩

/-- Over `ℝ`, the coefficient image of the squares `(u · x)²` is not algebraic: its neurovariety
contains `(-1, 0, 0)`, the coefficients of `-x₀²`. -/
theorem not_isAlgebraicImage_binarySquareCoefficients_mk_one :
    ¬IsAlgebraicImage (fun u : Fin 2 → ℝ => binarySquareCoefficients (u, 1)) := by
  rw [isAlgebraicImage_iff, neurovariety_binarySquareCoefficients_mk_one,
    range_binarySquareCoefficients_mk_one]
  intro h
  have : (![-1, 0, 0] : Fin 3 → ℝ) ∈ {z : Fin 3 → ℝ | discrim (z 0) (z 1) (z 2) = 0} := by
    simp [discrim]
  rw [h] at this
  norm_num at this

end Real

end TauCeti.Neuromanifold
