/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Level-2 Hölder rough paths

A level-2 rough path over `ℝ^d` is a path `X : ℝ → ℝ^d` together with a second-level process
`XX : ℝ → ℝ → ℝ^d ⊗ ℝ^d` that plays the role of the iterated integral `∫_s^t (X_r - X_s) ⊗ dX_r`.
The second level lives in `RoughPath.Ten2 d`, the Euclidean space over `Fin d × Fin d`, whose norm
is the Hilbert–Schmidt norm; `RoughPath.outer x y` is the tensor with coordinates `x i * y j`
(the matrix `Matrix.vecMulVec x y`, as a Euclidean vector).

## Main definitions

* `TauCeti.RoughPath.Vec`, `TauCeti.RoughPath.Ten2`: `ℝ^d` and `ℝ^d ⊗ ℝ^d` as Euclidean spaces.
* `TauCeti.RoughPath.outer`, `TauCeti.RoughPath.transpose2`: the tensor product of two vectors
  and the transpose of a second-level tensor.
* `TauCeti.RoughPath.contract2 B A`: the contraction `∑ᵢⱼ Aᵢⱼ B eᵢ eⱼ` of a bilinear map with a
  second-level tensor; `TauCeti.RoughPath.contract2_outer`: it is `B x y` on `x ⊗ y`.
* `TauCeti.IsHolderRoughPath α T X XX`: `(X, XX)` is an `α`-Hölder rough path on `[0, T]`:
  Chen's relation `XX s t = XX s u + XX u t + (X u - X s) ⊗ (X t - X u)` and the Hölder bounds
  `‖X t - X s‖ ≤ C |t - s| ^ α`, `‖XX s t‖ ≤ C |t - s| ^ (2α)`.
* `TauCeti.IsWeaklyGeometric T X XX`: `XX s t + (XX s t)ᵀ = (X t - X s) ⊗ (X t - X s)`.
* `TauCeti.roughPathDist α T`: the inhomogeneous `α`-Hölder rough path distance, in `ℝ≥0∞`.
* `TauCeti.canonicalLift X`: the iterated integral `∫_s^t (X r - X s) ⊗ X' r dr`.
* `TauCeti.IsGeometric α T X XX`: an `α`-Hölder rough path that is a limit of canonical lifts of
  `C¹` paths in `roughPathDist α T`.

## Main results

* `TauCeti.canonicalLift_add_adjacent`, `TauCeti.canonicalLift_add_transpose2`: Chen's relation
  and the weak geometricity identity hold for the canonical lift of a `C¹` path at all times.
* `TauCeti.isHolderRoughPath_canonicalLift`: the canonical lift of a `C¹` path is a weakly
  geometric `α`-Hölder rough path on `[0, T]` for every `α ≤ 1`.
* `TauCeti.exists_norm_le_of_norm_sub_le_mul_rpow`, `TauCeti.abs_sub_rpow_add_le`: a function with
  a Hölder bound on `[0, T]` is bounded there, and on `[0, T]` a higher power of `|t - s|` is
  dominated by a lower one.
* `TauCeti.IsGeometric.isWeaklyGeometric`: geometric rough paths are weakly geometric.

The converse for `1/3 < α < β ≤ 1/2`, that a weakly geometric `β`-Hölder rough path is a
geometric `α`-Hölder rough path (Friz–Hairer, Proposition 2.8), needs the geodesic approximation
in the step-2 nilpotent group and is not proved here.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 2.1
  and (2.1)–(2.2), p. 16 (Hölder rough paths), Definition 2.4, p. 18 (the distance), (2.6) and
  §2.2, p. 20 (weakly geometric and geometric rough paths).
-/

public section

noncomputable section

open Filter Set Topology intervalIntegral
open scoped ENNReal

namespace TauCeti

namespace RoughPath

/-- The coordinate space `ℝ^d`, with the Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Second-level tensors over `ℝ^d`, with the Hilbert–Schmidt norm. -/
abbrev Ten2 (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-- The tensor product `x ⊗ y` of two vectors, with coordinates `x i * y j`. -/
def outer (x y : Vec d) : Ten2 d := WithLp.toLp 2 fun ij ↦ x ij.1 * y ij.2

/-- The transpose of a second-level tensor. -/
def transpose2 (A : Ten2 d) : Ten2 d := WithLp.toLp 2 fun ij ↦ A (ij.2, ij.1)

@[simp]
theorem outer_apply (x y : Vec d) (ij : Fin d × Fin d) : outer x y ij = x ij.1 * y ij.2 :=
  (rfl)

@[simp]
theorem transpose2_apply (A : Ten2 d) (ij : Fin d × Fin d) : transpose2 A ij = A (ij.2, ij.1) :=
  (rfl)

theorem outer_add_left (x x' y : Vec d) : outer (x + x') y = outer x y + outer x' y := by
  ext ij
  simp [add_mul]

theorem outer_add_right (x y y' : Vec d) : outer x (y + y') = outer x y + outer x y' := by
  ext ij
  simp [mul_add]

@[simp]
theorem outer_smul_left (c : ℝ) (x y : Vec d) : outer (c • x) y = c • outer x y := by
  ext ij
  simp [mul_assoc]

@[simp]
theorem outer_smul_right (c : ℝ) (x y : Vec d) : outer x (c • y) = c • outer x y := by
  ext ij
  simp [mul_left_comm]

@[simp]
theorem outer_neg_left (x y : Vec d) : outer (-x) y = -outer x y := by
  ext ij
  simp

@[simp]
theorem outer_neg_right (x y : Vec d) : outer x (-y) = -outer x y := by
  ext ij
  simp

theorem outer_sub_left (x x' y : Vec d) : outer (x - x') y = outer x y - outer x' y := by
  ext ij
  simp [sub_mul]

theorem outer_sub_right (x y y' : Vec d) : outer x (y - y') = outer x y - outer x y' := by
  ext ij
  simp [mul_sub]

@[simp]
theorem outer_zero_left (y : Vec d) : outer 0 y = 0 := by
  ext ij
  simp

@[simp]
theorem outer_zero_right (x : Vec d) : outer x 0 = 0 := by
  ext ij
  simp

@[simp]
theorem transpose2_outer (x y : Vec d) : transpose2 (outer x y) = outer y x := by
  ext ij
  simp [mul_comm]

/-- `transpose2` is the linear isometry equivalence of `Ten2 d` that reindexes coordinates along
`Equiv.prodComm`. -/
theorem transpose2_eq (A : Ten2 d) :
    transpose2 A = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (Fin d) (Fin d)) A :=
  (rfl)

@[simp]
theorem transpose2_zero : transpose2 (0 : Ten2 d) = 0 := by
  rw [transpose2_eq, map_zero]

@[simp]
theorem transpose2_add (A B : Ten2 d) : transpose2 (A + B) = transpose2 A + transpose2 B := by
  simp only [transpose2_eq, map_add]

@[simp]
theorem transpose2_neg (A : Ten2 d) : transpose2 (-A) = -transpose2 A := by
  simp only [transpose2_eq, map_neg]

@[simp]
theorem transpose2_sub (A B : Ten2 d) : transpose2 (A - B) = transpose2 A - transpose2 B := by
  simp only [transpose2_eq, map_sub]

@[simp]
theorem transpose2_smul (c : ℝ) (A : Ten2 d) : transpose2 (c • A) = c • transpose2 A := by
  simp only [transpose2_eq, map_smul]

@[simp]
theorem transpose2_transpose2 (A : Ten2 d) : transpose2 (transpose2 A) = A := by
  ext ij
  simp

/-- The Hilbert–Schmidt norm of `x ⊗ y` is `‖x‖ ‖y‖`. -/
theorem norm_outer (x y : Vec d) : ‖outer x y‖ = ‖x‖ * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp [mul_pow]

/-- `outer` as a continuous bilinear map. -/
def outerCLM : Vec d →L[ℝ] Vec d →L[ℝ] Ten2 d :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ outer outer_add_left outer_smul_left outer_add_right
    outer_smul_right) 1 fun x y ↦ by simp [norm_outer]

@[simp]
theorem outerCLM_apply (x y : Vec d) : outerCLM x y = outer x y := (rfl)

theorem continuous_outer : Continuous fun p : Vec d × Vec d ↦ outer p.1 p.2 :=
  outerCLM.continuous₂

theorem continuous_transpose2 : Continuous (transpose2 : Ten2 d → Ten2 d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (Fin d) (Fin d))).continuous.congr
    fun A ↦ (transpose2_eq A).symm

/-! ### Contraction of a bilinear map with a tensor -/

section Contract2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The contraction `∑ᵢⱼ Aᵢⱼ B eᵢ eⱼ` of a bilinear map `B` with a second-level tensor `A`. -/
def contract2 (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) : W :=
  ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem contract2_def (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B A =
      ∑ i, ∑ j, A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  (rfl)

@[simp]
theorem contract2_add_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B + B') A = contract2 B A + contract2 B' A := by
  simp [contract2_def, Finset.sum_add_distrib]

@[simp]
theorem contract2_sub_left (B B' : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (B - B') A = contract2 B A - contract2 B' A := by
  simp [contract2_def, smul_sub, Finset.sum_sub_distrib]

@[simp]
theorem contract2_neg_left (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (-B) A = -contract2 B A := by
  simp [contract2_def, Finset.sum_neg_distrib]

@[simp]
theorem contract2_smul_left (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 (c • B) A = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, smul_comm c]

@[simp]
theorem contract2_zero_left (A : Ten2 d) :
    contract2 (0 : Vec d →L[ℝ] Vec d →L[ℝ] W) A = 0 := by
  simp [contract2_def]

@[simp]
theorem contract2_add_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A A' : Ten2 d) :
    contract2 B (A + A') = contract2 B A + contract2 B A' := by
  simp [contract2_def, add_smul, Finset.sum_add_distrib]

@[simp]
theorem contract2_sub_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A A' : Ten2 d) :
    contract2 B (A - A') = contract2 B A - contract2 B A' := by
  simp [contract2_def, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem contract2_neg_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (-A) = -contract2 B A := by
  simp [contract2_def, neg_smul, Finset.sum_neg_distrib]

@[simp]
theorem contract2_smul_right (c : ℝ) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (c • A) = c • contract2 B A := by
  simp [contract2_def, Finset.smul_sum, mul_smul]

@[simp]
theorem contract2_zero_right (B : Vec d →L[ℝ] Vec d →L[ℝ] W) : contract2 B 0 = 0 := by
  simp [contract2_def]

/-- On a tensor product of two vectors the contraction is the value of the bilinear map. -/
@[simp]
theorem contract2_outer (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (x y : Vec d) :
    contract2 B (outer x y) = B x y := by
  have key (f : Vec d →L[ℝ] W) (z : Vec d) : f z = ∑ i, z i • f (EuclideanSpace.single i 1) := by
    have hz : ∑ i, z i • EuclideanSpace.single i (1 : ℝ) = z := by
      simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
    conv_lhs => rw [← hz]
    simp only [map_sum, map_smul]
  rw [← B.flip_apply x y, key (B.flip y) x, contract2_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.flip_apply, key (B (EuclideanSpace.single i 1)) y, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [outer_apply, mul_smul]

/-- The contraction is bounded: `‖contract2 B A‖ ≤ d ‖B‖ ‖A‖`. -/
theorem norm_contract2_le (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    ‖contract2 B A‖ ≤ d * ‖B‖ * ‖A‖ := by
  have hsum : ∑ p, |A p| ≤ d * ‖A‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
    simpa [sq_abs, sq (d : ℝ)] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p ↦ |A p|)
  rw [contract2_def, ← Fintype.sum_prod_type'
    (f := fun i j ↦ A (i, j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))]
  calc ‖∑ p : Fin d × Fin d, A (p.1, p.2) •
        B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)‖
      ≤ ∑ p : Fin d × Fin d, |A p| * ‖B‖ := norm_sum_le_of_le _ fun p _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        simpa using B.le_opNorm₂ (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
    _ ≤ d * ‖B‖ * ‖A‖ := by
        rw [← Finset.sum_mul, mul_right_comm]
        gcongr

end Contract2

end RoughPath

open RoughPath

variable {d : ℕ}

/-! ### Hölder bounds on `[0, T]` -/

/-- A function with a Hölder bound `‖f t - f s‖ ≤ C |t - s| ^ α`, `α ≥ 0`, on `[0, T]` is bounded
there, by `‖f 0‖ + |C| |T| ^ α`. -/
theorem exists_norm_le_of_norm_sub_le_mul_rpow {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {α T C : ℝ} (hα : 0 ≤ α)
    (hf : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * |t - s| ^ α) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M := by
  refine ⟨‖f 0‖ + |C| * |T| ^ α, by positivity, fun s hs ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsT : |s - 0| ≤ |T| := by
    rw [sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans (le_abs_self T)
  calc ‖f s‖ ≤ ‖f 0‖ + ‖f s - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖f 0‖ + |C| * |s - 0| ^ α := by
        gcongr
        exact (hf 0 h0 s hs).trans (by gcongr; exact le_abs_self C)
    _ ≤ ‖f 0‖ + |C| * |T| ^ α := by gcongr

/-- For times `s, t ∈ [0, T]` and `β, γ ≥ 0`, `|t - s| ^ (β + γ) ≤ |T| ^ β |t - s| ^ γ`: a higher
power of the distance is at most a constant times a lower one. -/
theorem abs_sub_rpow_add_le {T β γ s t : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : |t - s| ^ (β + γ) ≤ |T| ^ β * |t - s| ^ γ := by
  have h : |t - s| ≤ |T| := (by simpa using abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2 :
    |t - s| ≤ T).trans (le_abs_self T)
  rw [Real.rpow_add_of_nonneg (abs_nonneg _) hβ hγ]
  gcongr


/-- `(X, XX)` is an `α`-Hölder rough path on `[0, T]`: Chen's relation for all triples of times,
`‖X t - X s‖ ≤ C |t - s| ^ α` and `‖XX s t‖ ≤ C |t - s| ^ (2α)`. -/
structure IsHolderRoughPath (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop where
  /-- Chen's relation. -/
  chen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)
  /-- The `α`-Hölder bound of the path. -/
  holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α
  /-- The `2α`-Hölder bound of the second level. -/
  holder₂ : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ C * |t - s| ^ (2 * α)

/-- Weak geometricity: the symmetric part of `XX s t` is `½ (X t - X s) ⊗ (X t - X s)`. -/
def IsWeaklyGeometric (T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s)

theorem isWeaklyGeometric_iff {T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} :
    IsWeaklyGeometric T X XX ↔ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s) :=
  Iff.rfl

/-- The inhomogeneous `α`-Hölder rough path distance on `[0, T]`, in `ℝ≥0∞`:
`sup ‖ΔX - ΔY‖ / (t - s) ^ α + sup ‖XX - YY‖ / (t - s) ^ (2α)` over `0 ≤ s < t ≤ T`. -/
def roughPathDist (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) : ℝ≥0∞ :=
  (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
    ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α))

theorem roughPathDist_def (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Y YY =
      (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
        ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) :=
  (rfl)

@[simp]
theorem roughPathDist_self (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX X XX = 0 := by
  simp [roughPathDist]

theorem roughPathDist_comm (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Y YY = roughPathDist α T Y YY X XX := by
  simp only [roughPathDist]
  congr 1 <;> refine iSup_congr fun s ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_ <;>
    rw [eNorm_sub_rev]

/-- The path term of `roughPathDist` at a pair of times `0 ≤ s < t ≤ T` is at most the
distance. -/
theorem enorm_sub_div_le_roughPathDist {α T : ℝ} (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤
      roughPathDist α T X XX Y YY :=
  le_add_right (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- The second-level term of `roughPathDist` at a pair of times `0 ≤ s < t ≤ T` is at most the
distance. -/
theorem enorm_sub_div_le_roughPathDist₂ {α T : ℝ} (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) ≤ roughPathDist α T X XX Y YY :=
  le_add_left (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- `roughPathDist α T X XX Y YY ≤ a + b` when every path term is at most `a` and every
second-level term is at most `b`. -/
theorem roughPathDist_le {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {Y : ℝ → Vec d}
    {YY : ℝ → ℝ → Ten2 d} {a b : ℝ≥0∞}
    (ha : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤ a)
    (hb : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) ≤ b) :
    roughPathDist α T X XX Y YY ≤ a + b :=
  add_le_add (iSup₂_le fun s t ↦ iSup_le fun h ↦ ha s t h.1 h.2.1 h.2.2)
    (iSup₂_le fun s t ↦ iSup_le fun h ↦ hb s t h.1 h.2.1 h.2.2)

/-- The triangle inequality for `roughPathDist`. -/
theorem roughPathDist_triangle (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) (Z : ℝ → Vec d) (ZZ : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Z ZZ ≤ roughPathDist α T X XX Y YY + roughPathDist α T Y YY Z ZZ := by
  -- each term of the distance satisfies the triangle inequality
  have key {E : Type} [SeminormedAddCommGroup E] (a b c : E) (r : ℝ≥0∞) :
      ‖a - c‖ₑ / r ≤ ‖a - b‖ₑ / r + ‖b - c‖ₑ / r := by
    rw [ENNReal.div_add_div_same]
    gcongr
    simpa only [eDist_eq_eNorm_sub] using edist_triangle a b c
  simp only [roughPathDist]
  rw [add_add_add_comm]
  refine add_le_add (iSup₂_le fun s t ↦ iSup_le fun h ↦ (key _ (Y t - Y s) _ _).trans ?_)
    (iSup₂_le fun s t ↦ iSup_le fun h ↦ (key _ (YY s t) _ _).trans ?_) <;>
  exact add_le_add (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))
    (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))

/-- The canonical lift `∫_s^t (X r - X s) ⊗ X' r dr` of a `C¹` path. -/
def canonicalLift (X : ℝ → Vec d) (s t : ℝ) : Ten2 d :=
  ∫ r in s..t, outer (X r - X s) (deriv X r)

theorem canonicalLift_def (X : ℝ → Vec d) (s t : ℝ) :
    canonicalLift X s t = ∫ r in s..t, outer (X r - X s) (deriv X r) :=
  (rfl)

@[simp]
theorem canonicalLift_self (X : ℝ → Vec d) (s : ℝ) : canonicalLift X s s = 0 :=
  integral_same

/-- A geometric `α`-Hölder rough path: an `α`-Hölder rough path that is a limit of canonical lifts
of `C¹` paths in the `α`-Hölder rough path distance. -/
def IsGeometric (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop :=
  IsHolderRoughPath α T X XX ∧ ∃ Xn : ℕ → ℝ → Vec d, (∀ n, ContDiff ℝ 1 (Xn n)) ∧
    Tendsto (fun n ↦ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX) atTop (𝓝 0)

theorem isGeometric_iff {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} :
    IsGeometric α T X XX ↔ IsHolderRoughPath α T X XX ∧ ∃ Xn : ℕ → ℝ → Vec d,
      (∀ n, ContDiff ℝ 1 (Xn n)) ∧
        Tendsto (fun n ↦ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX) atTop (𝓝 0) :=
  Iff.rfl

/-- A geometric rough path is a rough path. -/
theorem IsGeometric.isHolderRoughPath {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : IsGeometric α T X XX) : IsHolderRoughPath α T X XX :=
  (isGeometric_iff.1 h).1

/-- A geometric rough path is a limit of canonical lifts of `C¹` paths. -/
theorem IsGeometric.exists_tendsto {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : IsGeometric α T X XX) : ∃ Xn : ℕ → ℝ → Vec d, (∀ n, ContDiff ℝ 1 (Xn n)) ∧
      Tendsto (fun n ↦ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX) atTop (𝓝 0) :=
  (isGeometric_iff.1 h).2

section CanonicalLift

variable {X : ℝ → Vec d}

private theorem continuous_outer_sub_deriv (hX : ContDiff ℝ 1 X) (s : ℝ) :
    Continuous fun r ↦ outer (X r - X s) (deriv X r) :=
  continuous_outer.comp ((hX.continuous.sub continuous_const).prodMk
    (hX.continuous_deriv le_rfl))

/-- **Chen's relation** for the canonical lift of a `C¹` path, at all times. -/
theorem canonicalLift_add_adjacent (hX : ContDiff ℝ 1 X) (s u t : ℝ) :
    canonicalLift X s t =
      canonicalLift X s u + canonicalLift X u t + outer (X u - X s) (X t - X u) := by
  have hi (a : ℝ) (b c : ℝ) : IntervalIntegrable (fun r ↦ outer (X r - X a) (deriv X r))
      MeasureTheory.volume b c := (continuous_outer_sub_deriv hX a).intervalIntegrable _ _
  have hd : IntervalIntegrable (deriv X) MeasureTheory.volume u t :=
    (hX.continuous_deriv le_rfl).intervalIntegrable _ _
  have hd' : IntervalIntegrable (fun r ↦ outerCLM (X u - X s) (deriv X r))
      MeasureTheory.volume u t :=
    ((outerCLM (X u - X s)).continuous.comp (hX.continuous_deriv le_rfl)).intervalIntegrable _ _
  have hdiff : canonicalLift X u t + outer (X u - X s) (X t - X u) =
      ∫ r in u..t, outer (X r - X s) (deriv X r) := by
    rw [← integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (hX.differentiable one_ne_zero r).hasDerivAt) hd, ← outerCLM_apply,
      ← (outerCLM (X u - X s)).intervalIntegral_comp_comm hd, canonicalLift,
      ← integral_add (hi u u t) hd']
    congr 1
    funext r
    rw [outerCLM_apply, ← outer_add_left, sub_add_sub_cancel]
  rw [add_assoc, hdiff, canonicalLift, canonicalLift, integral_add_adjacent_intervals (hi s s u)
    (hi s u t)]

/-- **Weak geometricity** of the canonical lift of a `C¹` path, at all times: by the product rule,
`XX s t + (XX s t)ᵀ = ∫_s^t d((X r - X s) ⊗ (X r - X s))`. -/
theorem canonicalLift_add_transpose2 (hX : ContDiff ℝ 1 X) (s t : ℝ) :
    canonicalLift X s t + transpose2 (canonicalLift X s t) = outer (X t - X s) (X t - X s) := by
  have hc := continuous_outer_sub_deriv hX s
  have hderiv (r : ℝ) : HasDerivAt (fun r ↦ outerCLM (X r - X s) (X r - X s))
      (outerCLM (X r - X s) (deriv X r) + outerCLM (deriv X r) (X r - X s)) r := by
    have h := ((hX.differentiable one_ne_zero r).hasDerivAt).sub_const (X s)
    exact outerCLM.hasDerivAt_of_bilinear (fun _ ↦ h) fun _ ↦ h
  have hint : IntervalIntegrable (fun r ↦ outerCLM (X r - X s) (deriv X r) +
      outerCLM (deriv X r) (X r - X s)) MeasureTheory.volume s t := by
    refine (hc.add ?_).intervalIntegrable _ _
    exact continuous_transpose2.comp hc |>.congr fun r ↦ transpose2_outer _ _
  have h := integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r) hint
  simp only [outerCLM_apply, sub_self, outer_zero_left, sub_zero] at h
  -- `transpose2` is a linear isometry, so it commutes with the integral.
  have hT := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodComm (Fin d) (Fin d))).toLinearIsometry.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) (a := s) (b := t) fun r ↦ outer (X r - X s) (deriv X r)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, ← transpose2_eq, transpose2_outer] at hT
  rw [← h, integral_add (hc.intervalIntegrable _ _), canonicalLift, ← hT]
  · exact (continuous_transpose2.comp hc |>.congr fun r ↦ transpose2_outer _ _).intervalIntegrable
      _ _

/-- **Canonical lifts.** The canonical lift of a `C¹` path is a weakly geometric `α`-Hölder rough
path on `[0, T]`, for every `α ≤ 1`. -/
theorem isHolderRoughPath_canonicalLift {α T : ℝ} (hα1 : α ≤ 1) (hX : ContDiff ℝ 1 X) :
    IsHolderRoughPath α T X (canonicalLift X) ∧ IsWeaklyGeometric T X (canonicalLift X) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hX.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T)
  have hM0 : ∀ s ∈ Icc 0 T, 0 ≤ M := fun s hs ↦ (norm_nonneg _).trans (hM s hs)
  -- The mean value bound `‖X t - X s‖ ≤ M |t - s|` on `[0, T]`.
  have hmv : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ M * |t - s| := fun s hs t ht ↦
    (convex_Icc 0 T).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ hX.differentiable one_ne_zero r) hM hs ht
  have hpow : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ γ β : ℝ, β ≤ γ → 0 < γ →
      |t - s| ^ γ ≤ T ^ (γ - β) * |t - s| ^ β := fun s hs t ht γ β hβ hγ ↦
    Real.rpow_le_rpow_sub_mul_rpow_of_le (abs_nonneg _)
      (by simpa using abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2) hβ hγ
  refine ⟨⟨fun s _ u _ t _ ↦ canonicalLift_add_adjacent hX s u t,
    ⟨M * T ^ (1 - α), fun s hs t ht ↦ ?_⟩, ⟨M * M * T ^ (2 - 2 * α), fun s hs t ht ↦ ?_⟩⟩,
    fun s _ t _ ↦ canonicalLift_add_transpose2 hX s t⟩
  · calc ‖X t - X s‖ ≤ M * |t - s| ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hmv s hs t ht
      _ ≤ M * (T ^ (1 - α) * |t - s| ^ α) := by
        gcongr
        · exact hM0 s hs
        · exact hpow s hs t ht 1 α hα1 one_pos
      _ = _ := by ring
  · have hint : ‖canonicalLift X s t‖ ≤ M * |t - s| * M * |t - s| := by
      refine norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      have hr' : r ∈ Icc 0 T := Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr)
      rw [norm_outer]
      refine mul_le_mul ((hmv s hs r hr').trans (mul_le_mul_of_nonneg_left
        (abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hr)) (hM0 s hs))) (hM r hr')
        (norm_nonneg _) (mul_nonneg (hM0 s hs) (abs_nonneg _))
    calc ‖canonicalLift X s t‖ ≤ M * M * |t - s| ^ (2 : ℝ) := by
          rw [Real.rpow_two]; nlinarith [hint]
      _ ≤ M * M * (T ^ (2 - 2 * α) * |t - s| ^ (2 * α)) := by
        gcongr
        · exact mul_nonneg (hM0 s hs) (hM0 s hs)
        · exact hpow s hs t ht 2 (2 * α) (by linarith) two_pos
      _ = _ := by ring

end CanonicalLift

/-- If `roughPathDist α T (Xn n) (XXn n) X XX → 0`, the increments of `Xn n` and the values of
`XXn n` converge at every pair of times `0 ≤ s < t ≤ T`. -/
theorem tendsto_of_tendsto_roughPathDist {α T : ℝ} {Xn : ℕ → ℝ → Vec d}
    {XXn : ℕ → ℝ → ℝ → Ten2 d} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : Tendsto (fun n ↦ roughPathDist α T (Xn n) (XXn n) X XX) atTop (𝓝 0)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    Tendsto (fun n ↦ Xn n t - Xn n s) atTop (𝓝 (X t - X s)) ∧
      Tendsto (fun n ↦ XXn n s t) atTop (𝓝 (XX s t)) := by
  -- Each term `a n / c` of the distance is at most the distance, so `a n ≤ dist n * c → 0`.
  have key (a : ℕ → ℝ≥0∞) (c : ℝ) (hc : 0 < c)
      (ha : ∀ n, a n / ENNReal.ofReal c ≤ roughPathDist α T (Xn n) (XXn n) X XX) :
      Tendsto a atTop (𝓝 0) := by
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const h (Or.inr ENNReal.ofReal_ne_top)) (fun _ ↦ zero_le)
      fun n ↦ (ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top).1 (ha n)
  constructor
  · rw [tendsto_iff_edist_tendsto_0]
    simp only [eDist_eq_eNorm_sub]
    exact key _ _ (Real.rpow_pos_of_pos (sub_pos.2 hst) α) fun n ↦
      enorm_sub_div_le_roughPathDist _ _ _ _ hs hst ht
  · rw [tendsto_iff_edist_tendsto_0]
    simp only [eDist_eq_eNorm_sub]
    exact key _ _ (Real.rpow_pos_of_pos (sub_pos.2 hst) (2 * α)) fun n ↦
      enorm_sub_div_le_roughPathDist₂ _ _ _ _ hs hst ht

/-- **Geometric rough paths are weakly geometric.** The weak geometricity identity of the
canonical lifts passes to the limit at `s < t`; at `s = t` and `s > t` it follows from Chen's
relation. -/
theorem IsGeometric.isWeaklyGeometric {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : IsGeometric α T X XX) : IsWeaklyGeometric T X XX := by
  have hX := h.isHolderRoughPath
  obtain ⟨Xn, hXn, hlim⟩ := h.exists_tendsto
  -- The identity at `s < t`, by passing to the limit.
  have hlt : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
      XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s) := by
    intro s hs t ht hst
    obtain ⟨h₁, h₂⟩ := tendsto_of_tendsto_roughPathDist hlim hs.1 hst ht.2
    refine tendsto_nhds_unique ((h₂.add (continuous_transpose2.tendsto _ |>.comp h₂)).congr
      fun n ↦ canonicalLift_add_transpose2 (hXn n) s t) ?_
    exact continuous_outer.tendsto _ |>.comp (h₁.prodMk_nhds h₁)
  -- Chen's relation at `s = u = t` gives `XX s s = 0`.
  have hdiag : ∀ s ∈ Icc 0 T, XX s s = 0 := fun s hs ↦ by
    simpa [sub_self] using hX.chen s hs s hs s hs
  refine isWeaklyGeometric_iff.2 fun s hs t ht ↦ ?_
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hlt s hs t ht hst
  · ext ij
    simp [hdiag s hs]
  · -- Chen's relation at `(s, t, s)` expresses `XX s t` through `XX t s`.
    have hchen := hX.chen s hs t ht s hs
    have hts' := hlt t ht s hs hts
    rw [hdiag s hs] at hchen
    ext ⟨i, j⟩
    have h₁ := congrArg (· (i, j)) hchen
    have h₂ := congrArg (· (j, i)) hchen
    have h₃ := congrArg (· (i, j)) hts'
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, outer_apply,
      transpose2_apply] at h₁ h₂ h₃ ⊢
    linear_combination -h₁ - h₂ - h₃

end TauCeti
