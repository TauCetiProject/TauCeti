/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.InnerProductSpace
import TauCeti.Analysis.Normed.Module.TypeCotype.OperatorMatrix
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Matrix
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Mask constants of Schatten classes

Let `E` and `F` be infinite-dimensional Hilbert spaces and let `S_p = S_p(E, F)` be the Schatten
class of exponent `1 ≤ p ≤ ∞`, where `S_∞` is the class of compact operators.

* The full mask constant `α` of `S_p` at moment two is finite exactly for `p = 2`
  (`TauCeti.TypeCotype.maskConst_schattenClass_full_lt_top_iff`).
* The triangular truncation constant `Δ` of `S_p` is infinite at both endpoints `p = 1` and `p = ∞`
  (`TauCeti.TypeCotype.maskConst_schattenClass_lower_eq_top`). For `1 < p < ∞` it is finite at
  every positive finite moment, for every σ-finite law invariant under the scalars of norm one; this
  is proved in `TauCeti.Analysis.Normed.Module.TypeCotype.Mask.Schatten.Triangular`.

For `p = 2` the class is an inner product space in its own norm, and there `α ≤ 1`. For `p ≠ 2` the
obstruction is finite-dimensional. On matrices of order `N`, the all-ones matrix has rank one and
gauge `N`, while a Hadamard matrix has gauge `N ^ (1 / 2 + 1 / p)`. Each of the two is an entrywise
multiple of the other by scalars of absolute value one, and multiplication by unimodular diagonal
matrices preserves the gauge. Hence `N ^ |1 / p - 1 / 2| ≤ α`
(`TauCeti.TypeCotype.rpow_abs_le_maskConst_schattenClass_full`), and Sylvester's matrices of order
`N = 2 ^ k` make the left side unbounded. For `Δ` the obstruction is the logarithmic growth of
triangular truncation on the finite sections of the discrete Hilbert transform.

Both lower bounds pass to `S_p(E, F)` because the mask constants of Schatten classes increase along
isometric embeddings of the Hilbert spaces
(`TauCeti.TypeCotype.maskConst_schattenClass_le_of_linearIsometry`). Conversely, finite arrays in
`S_p(E, F)` are limits of arrays of operators between Euclidean spaces, so an upper bound for these
that is uniform in the dimension holds for all Hilbert spaces
(`TauCeti.TypeCotype.maskConst_schattenClass_le_of_forall_euclideanSpace`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.5.6, pp. 135–136, and 7.5.10–7.5.14, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure Filter Matrix
open scoped ENNReal Topology

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure 𝕜} {M : Mask} {s : ℝ≥0∞}
  {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

/-- Mask constants of Schatten classes increase along isometric embeddings `W : E → E'` and
`U : F → F'` of the Hilbert spaces, since `X ↦ U X W†` embeds `S_p(E, F)` isometrically into
`S_p(E', F')`. This holds for every coefficient law and every moment. -/
theorem maskConst_schattenClass_le_of_linearIsometry (W : E →ₗᵢ[𝕜] E') (U : F →ₗᵢ[𝕜] F') :
    maskConst (SchattenClass 𝕜 p E F) M ν s ≤ maskConst (SchattenClass 𝕜 p E' F') M ν s := by
  have hf (X : SchattenClass 𝕜 p E F) : ‖(U.schattenClassMap W).toLinearMap X‖ = ‖X‖ :=
    (U.schattenClassMap W).norm_map X
  simpa using maskConst_le_of_distortion (M := M) (ν := ν) (s := s)
    (U.schattenClassMap (p := p) W).toLinearMap (b := 1) (D := 1) one_pos
    (fun X ↦ by rw [hf]; simp) (fun X ↦ by rw [hf]; simp)

/-- For a finite measure with a finite scalar moment of order `s`, a bound for a mask constant at
the moment `s` of the Schatten classes of operators on Euclidean spaces, uniform in the dimension,
holds for the Schatten class of any two Hilbert spaces. -/
theorem maskConst_schattenClass_le_of_forall_euclideanSpace [IsFiniteMeasure ν] (hν : MemLp id s ν)
    {C : ℝ≥0∞} (h : ∀ n : ℕ, maskConst
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))) M ν s ≤ C) :
    maskConst (SchattenClass 𝕜 p E F) M ν s ≤ C := by
  -- Embed operators between Euclidean spaces of different dimensions into a square class.
  have hrect (m n : ℕ) : maskConst
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin m)) (EuclideanSpace 𝕜 (Fin n))) M ν s ≤ C :=
    (maskConst_schattenClass_le_of_linearIsometry
      (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (le_max_left m n)))
      (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (le_max_right m n)))).trans (h _)
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  refine maskConst_le_of_forall fun k X a ha ↦ ?_
  -- The arrays that satisfy the bound form a closed set.
  have hcont : Continuous fun X : Fin k × Fin k → SchattenClass 𝕜 p E F ↦ doubleNorm ν s X :=
    hν.continuous_doubleNorm
  have hclosed : IsClosed {X : Fin k × Fin k → SchattenClass 𝕜 p E F |
      doubleNorm ν s (a • X) ≤ C * doubleNorm ν s X} :=
    isClosed_le (hcont.comp (continuous_const_smul a))
      ((ENNReal.continuous_const_mul hC).comp hcont)
  refine hclosed.closure_subset_iff.2 ?_ (SchattenClass.dense_setOf_exists_schattenClassMap p X)
  rintro _ ⟨m, n, V, W, Y, rfl⟩
  have hsmul : (a • fun ij ↦ V.schattenClassMap W (Y ij)) =
      fun ij ↦ V.schattenClassMap W ((a • Y) ij) := by
    funext ij
    rw [Pi.smul_apply', Pi.smul_apply', map_smul]
  rw [Set.mem_ofPred_eq, hsmul, LinearIsometry.doubleNorm_comp, LinearIsometry.doubleNorm_comp]
  exact (ENNReal.div_le_iff_le_mul (.inr hC) (.inl (hν.doubleNorm_ne_top Y))).1
    ((div_le_maskConst Y ha).trans (hrect m n))

variable [IsProbabilityMeasure ν]

/-- **Hadamard matrices obstruct full masks.** If there is a Hadamard matrix of order `n ≠ 0`, then
for a sign-symmetric unimodular probability law and a nonzero moment the full mask constant of the
Schatten class `S_p` on `ℓ²_n` is at least `n ^ |1 / p - 1 / 2|`, where `1 / p` is zero for
`p = ∞`. -/
theorem rpow_abs_le_maskConst_schattenClass_full [ν.IsNegInvariant] {n : ℕ} [NeZero n]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHadamard) :
    (n : ℝ≥0∞) ^ |1 / p.toReal - 1 / 2| ≤ maskConst
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))) .full ν s := by
  have hA1 (i j : Fin n) : ‖A i j‖ = 1 := RCLike.mem_unitary_iff_norm_eq_one.1 (hA.apply_mem i j)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne n]
  have hnt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hAe : ‖A.toSchattenClass p‖ₑ = (n : ℝ≥0∞) ^ (1 / 2 + 1 / p.toReal) := by
    rw [enorm_toSchattenClass, hA.schattenGauge_toEuclideanCLM p, Fintype.card_fin]
  have hJe : ‖(vecMulVec (1 : Fin n → 𝕜) 1).toSchattenClass p‖ₑ = n := by
    have h1 : ‖WithLp.toLp 2 (1 : Fin n → 𝕜)‖ₑ = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      rw [← ofReal_norm, EuclideanSpace.norm_eq]
      simp [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg]
    rw [enorm_toSchattenClass, schattenGauge_toEuclideanCLM_vecMulVec, h1,
      ← ENNReal.rpow_add _ _ hn0 hnt]
    norm_num
  -- Each of the two matrices is an entrywise unimodular multiple of the other.
  have hAJ := enorm_map_of_mul_le_maskConst_mul hν hs (toSchattenClass p)
    (fun _ _ ↦ norm_toSchattenClass_diagonal_mul_mul_diagonal p) (M := .full)
    (a := fun ij ↦ A ij.1 ij.2) (Mask.allowed_full_iff.2 fun ij ↦ (hA1 _ _).le) (vecMulVec 1 1)
  have hJA := enorm_map_of_mul_le_maskConst_mul hν hs (toSchattenClass p)
    (fun _ _ ↦ norm_toSchattenClass_diagonal_mul_mul_diagonal p) (M := .full)
    (a := fun ij ↦ (A ij.1 ij.2)⁻¹) (Mask.allowed_full_iff.2 fun ij ↦ by simp [hA1]) A
  have h₁ : (of fun i j ↦ A i j * vecMulVec 1 1 i j) = A := by ext; simp [vecMulVec_apply]
  have h₂ : (of fun i j ↦ (A i j)⁻¹ * A i j) = vecMulVec 1 1 := by
    ext i j
    simp [vecMulVec_apply, inv_mul_cancel₀ (norm_ne_zero_iff.1 ((hA1 i j).trans_ne one_ne_zero))]
  simp only [h₁, hAe, hJe] at hAJ
  simp only [h₂, hAe, hJe] at hJA
  rcases abs_cases (1 / p.toReal - 1 / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [show 1 / p.toReal - 1 / 2 = 1 / 2 + 1 / p.toReal - 1 by ring, ENNReal.rpow_sub _ _ hn0 hnt,
      ENNReal.rpow_one]
    exact ENNReal.div_le_of_le_mul hAJ
  · rw [show -(1 / p.toReal - 1 / 2) = 1 - (1 / 2 + 1 / p.toReal) by ring,
      ENNReal.rpow_sub _ _ hn0 hnt, ENNReal.rpow_one]
    exact ENNReal.div_le_of_le_mul hJA

/-- For a sign-symmetric unimodular probability law and a nonzero moment, the full mask constant
of the Schatten class `S_p` between infinite-dimensional Hilbert spaces is infinite for every
`p ≠ 2`, including `p = 1` and the compact operators `p = ∞`. -/
theorem maskConst_schattenClass_full_eq_top [ν.IsNegInvariant] (hE : ¬FiniteDimensional 𝕜 E)
    (hF : ¬FiniteDimensional 𝕜 F) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) (hp : p ≠ 2) :
    maskConst (SchattenClass 𝕜 p E F) .full ν s = ∞ := by
  have h0 : 0 < |1 / p.toReal - 1 / 2| := by
    refine abs_pos.2 (sub_ne_zero.2 fun h ↦ hp ?_)
    rw [one_div, one_div, _root_.inv_inj] at h
    rw [← ENNReal.ofReal_toReal (a := p) (fun hp ↦ by simp [hp] at h), h]
    simp
  have ht : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ≥0∞) ^ |1 / p.toReal - 1 / 2|) atTop (𝓝 ∞) :=
    (ENNReal.tendsto_rpow_at_top h0).comp
      (ENNReal.tendsto_nat_nhds_top.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  refine top_le_iff.1 (le_of_tendsto' ht fun k ↦ ?_)
  obtain ⟨W⟩ := nonempty_linearIsometry_of_not_finiteDimensional
    (E := EuclideanSpace 𝕜 (Fin (2 ^ k))) hE
  obtain ⟨U⟩ := nonempty_linearIsometry_of_not_finiteDimensional
    (E := EuclideanSpace 𝕜 (Fin (2 ^ k))) hF
  obtain ⟨A, hA⟩ := exists_isHadamard_two_pow 𝕜 k
  exact (rpow_abs_le_maskConst_schattenClass_full hν hs hA).trans
    (maskConst_schattenClass_le_of_linearIsometry W U)

/-- For a centered probability law with finite second moment, both mask constants of the Schatten
class `S₂` at moment two are at most one: the class is an inner product space in its own norm. -/
theorem maskConst_schattenClass_two_le_one (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    maskConst (SchattenClass 𝕜 2 E F) M ν 2 ≤ 1 :=
  let _ := InnerProductSpace.ofNorm 𝕜
    (InnerProductSpaceable.parallelogram_identity (E := SchattenClass 𝕜 2 E F))
  maskConst_two_le_one hν h0

/-- **Full masks on Schatten classes.** For a unit probability law, the full mask constant at
moment two of the Schatten class `S_p` between infinite-dimensional Hilbert spaces, `1 ≤ p ≤ ∞`, is
finite exactly for `p = 2`. -/
theorem maskConst_schattenClass_full_lt_top_iff (hE : ¬FiniteDimensional 𝕜 E)
    (hF : ¬FiniteDimensional 𝕜 F) (hν : IsUnitLaw ν) :
    maskConst (SchattenClass 𝕜 p E F) .full ν 2 < ∞ ↔ p = 2 := by
  have := hν.symmetricLaw.isNegInvariant
  refine ⟨fun h ↦ by_contra fun hp ↦ h.ne
    (maskConst_schattenClass_full_eq_top hE hF hν.ae_norm_eq_one two_ne_zero hp), ?_⟩
  rintro rfl
  exact (maskConst_schattenClass_two_le_one (hν.memLp_id 2) hν.integral_id).trans_lt
    ENNReal.one_lt_top

/-- **Triangular truncation fails at the endpoints of the Schatten scale.** For a sign-symmetric
unimodular probability law and a nonzero moment, the triangular truncation constant of the
trace-class operators and of the compact operators between infinite-dimensional Hilbert spaces is
infinite. -/
theorem maskConst_schattenClass_lower_eq_top [ν.IsNegInvariant] (hE : ¬FiniteDimensional 𝕜 E)
    (hF : ¬FiniteDimensional 𝕜 F) (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) (hp : p = 1 ∨ p = ∞) :
    maskConst (SchattenClass 𝕜 p E F) .lower ν s = ∞ := by
  refine top_le_iff.1 (le_of_tendsto' tendsto_ofReal_log_sub_one_div_pi_atTop fun n ↦ ?_)
  obtain ⟨W⟩ := nonempty_linearIsometry_of_not_finiteDimensional
    (E := EuclideanSpace 𝕜 (Fin n)) hE
  obtain ⟨U⟩ := nonempty_linearIsometry_of_not_finiteDimensional
    (E := EuclideanSpace 𝕜 (Fin n)) hF
  refine le_trans ?_ (maskConst_schattenClass_le_of_linearIsometry W U)
  rcases hp with rfl | rfl
  · exact ofReal_log_sub_one_div_pi_le_maskConst_schattenClass_one_lower hν hs n
  refine (ofReal_log_sub_one_div_pi_le_maskConst_continuousLinearMap_lower
    (𝕜 := 𝕜) hν hs n).trans ?_
  -- In finite dimensions every operator is compact, with the same norm in the class `S_∞`.
  let f : (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) →ₗ[𝕜]
      SchattenClass 𝕜 ∞ (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)) :=
    LinearMap.id.liftOperatorGaugeCarrier fun X ↦
      mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional ∞ X
  have hf (X : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) : ‖f X‖ = ‖X‖ := by
    rw [norm_schattenClass_top, LinearMap.toContinuousLinearMap_liftOperatorGaugeCarrier,
      LinearMap.id_apply]
  simpa using maskConst_le_of_distortion (M := .lower) (ν := ν) (s := s) f (b := 1) (D := 1)
    one_pos (fun X ↦ by simp [hf]) (fun X ↦ by simp [hf])

end TauCeti.TypeCotype
