/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.RandomSums.Norm.Index
public import TauCeti.Probability.RandomSums.Norm.Map
public import TauCeti.Probability.RandomSums.Norm.Orthogonal
public import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Basic.Real.ConjExponents
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Finite first-order projection constants

Let `ν` be a coefficient law on `𝕜 = ℝ` or `ℂ` and `p'` the conjugate exponent of `p`. For a
finite tuple `x` in a normed space `E`, the dual coefficient test
`TauCeti.TypeCotype.dualTest ν p' J x` is the supremum of `‖∑ i, J (y i) (x i)‖ₑ` over the
tuples `y` whose random norm at moment `p'` is at most one. Here `J` maps a space `F` into the
dual of `E`; the identity of the dual gives the test against the whole dual, and the embedding
of a norming subspace gives the restricted test.

* `TauCeti.TypeCotype.projectionAt E ν p n` is the best constant `K` in
  `lawNorm ν p x ≤ K * dualTest ν p' id x` for tuples of length `n`, as a supremum of ratios.
* `TauCeti.TypeCotype.kConst E ν p` is the supremum of these constants over all lengths.
* `TauCeti.TypeCotype.KConvex E ν` asks for a finite constant at some `1 < p < ∞`.

In the reference, these constants are identified with the norms of the projections
`F ↦ ∑ aᵢ E(conj aᵢ F)` onto the first chaos in `Lᵖ(E)`, for independent coefficients `aᵢ` of
law `ν`; K-convexity is uniform boundedness of these projections. That identification is not
made here: this file develops the finite tests themselves and the comparisons that need no
Bochner space.

## Main results

* `TauCeti.TypeCotype.projectionAt_le_iff`: the finite-tuple test for a finite positive bound.
* `TauCeti.TypeCotype.dualTest_le_lawNorm`: for a conjugation-invariant centred law with second
  absolute moment one, Hölder's inequality and orthogonality of the coefficients bound the dual
  test by the random norm. Hence the constants are at least one on a nonzero space
  (`TauCeti.TypeCotype.one_le_projectionAt`).
* `TauCeti.TypeCotype.projectionAt_monotone`: zero padding and contraction make the constants
  increase with the length, for a sign-symmetric probability law.
* `TauCeti.TypeCotype.projectionAt_le_mul_mul_of_lawNorm_le`: comparisons of random moments on
  `E` and on its dual change the exponent of the projection constant at the cost of the product
  of the two comparison factors.
* `TauCeti.TypeCotype.projectionAt_two_eq_one`: on a nonzero inner product space the constant
  at exponent two is one at every positive length, so every inner product space is K-convex
  (`TauCeti.TypeCotype.kConvex_of_innerProductSpace`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4.a, pp. 109–113.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexConjugate

namespace TauCeti.TypeCotype

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Fintype ι] {ν : Measure 𝕜} {p q r C : ℝ≥0∞} {n : ℕ}

/-! ### The dual coefficient test -/

/-- The dual coefficient test of a finite tuple `x` in `E`: the supremum of
`‖∑ i, J (y i) (x i)‖ₑ` over the tuples `y` in `F` whose random norm with coefficient law `ν` at
moment `q` is at most one. For `J` the identity of the dual this tests `x` against the whole dual
of `E`; for the embedding of a norming subspace it is the restricted test. -/
def dualTest (ν : Measure 𝕜) (q : ℝ≥0∞) (J : F →ₗ[𝕜] StrongDual 𝕜 E) (x : ι → E) : ℝ≥0∞ :=
  ⨆ (y : ι → F) (_ : lawNorm ν q y ≤ 1), ‖∑ i, J (y i) (x i)‖ₑ

/-- The supremum formula for the dual coefficient test. -/
theorem dualTest_def (J : F →ₗ[𝕜] StrongDual 𝕜 E) (x : ι → E) :
    dualTest ν q J x = ⨆ (y : ι → F) (_ : lawNorm ν q y ≤ 1), ‖∑ i, J (y i) (x i)‖ₑ := (rfl)

/-- The dual coefficient test is bounded by `C` exactly when every admissible dual tuple pairs
with `x` to at most `C`. -/
theorem dualTest_le_iff {J : F →ₗ[𝕜] StrongDual 𝕜 E} {x : ι → E} :
    dualTest ν q J x ≤ C ↔ ∀ y : ι → F, lawNorm ν q y ≤ 1 → ‖∑ i, J (y i) (x i)‖ₑ ≤ C := by
  simp only [dualTest_def, iSup_le_iff]

/-- Every dual tuple of random norm at most one pairs with `x` to at most its dual test. -/
theorem enorm_sum_apply_le_dualTest (J : F →ₗ[𝕜] StrongDual 𝕜 E) (x : ι → E) {y : ι → F}
    (hy : lawNorm ν q y ≤ 1) : ‖∑ i, J (y i) (x i)‖ₑ ≤ dualTest ν q J x :=
  dualTest_le_iff.mp le_rfl y hy

/-- A dual tuple of random norm at most a finite positive `C` pairs with `x` to at most `C`
times its dual test. -/
theorem enorm_sum_apply_le_mul_dualTest (J : F →ₗ[𝕜] StrongDual 𝕜 E) (x : ι → E) {y : ι → F}
    (hC₀ : C ≠ 0) (hC : C ≠ ∞) (hy : lawNorm ν q y ≤ C) :
    ‖∑ i, J (y i) (x i)‖ₑ ≤ C * dualTest ν q J x := by
  set c : 𝕜 := (((C.toReal)⁻¹ : ℝ) : 𝕜)
  have hc : ‖c‖ₑ = C⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hC₀ hC), ENNReal.ofReal_toReal hC]
  have hcy : lawNorm ν q (c • y) ≤ 1 := by
    rw [lawNorm_smul, hc]
    calc
      C⁻¹ * lawNorm ν q y ≤ C⁻¹ * C := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel hC₀ hC
  have h := enorm_sum_apply_le_dualTest J x hcy
  have hsum : ∑ i, J ((c • y) i) (x i) = c • ∑ i, J (y i) (x i) := by
    simp [Finset.mul_sum]
  rw [hsum, eNorm_smul, hc] at h
  calc
    ‖∑ i, J (y i) (x i)‖ₑ = C * (C⁻¹ * ‖∑ i, J (y i) (x i)‖ₑ) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hC₀ hC, one_mul]
    _ ≤ C * dualTest ν q J x := by gcongr

/-- The zero tuple has dual test zero. -/
@[simp]
theorem dualTest_zero (J : F →ₗ[𝕜] StrongDual 𝕜 E) : dualTest ν q J (0 : ι → E) = 0 := by
  simp [dualTest_def]

/-- Testing against a contractive image in the dual gives at most the test against the whole
dual. In particular this holds for the restricted test of an isometric norming subspace. -/
theorem dualTest_le_dualTest_id {J : F →ₗ[𝕜] StrongDual 𝕜 E} (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    (x : ι → E) :
    dualTest ν q J x ≤ dualTest ν q (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x := by
  refine dualTest_le_iff.mpr fun y hy ↦ ?_
  have hJy : lawNorm ν q (fun i ↦ J (y i)) ≤ 1 := by
    have h := J.lawNorm_comp_le (ν := ν) (s := q) (C := 1) (fun v ↦ by simpa using hJ v) y
    rw [ENNReal.ofReal_one, one_mul] at h
    exact h.trans hy
  simpa using enorm_sum_apply_le_dualTest LinearMap.id x hJy

/-- Inserting zero vectors along an injection does not change the dual test, for a probability
coefficient law invariant under negation and `1 ≤ q`. Restricting a dual tuple to the original
coordinates cannot increase its random norm. -/
theorem dualTest_extend_zero [IsProbabilityMeasure ν] [ν.IsNegInvariant] (hq : 1 ≤ q)
    {κ : Type*} [Fintype κ] (J : F →ₗ[𝕜] StrongDual 𝕜 E) (e : ι ↪ κ) (x : ι → E) :
    dualTest ν q J (Function.extend e x 0) = dualTest ν q J x := by
  classical
  have hsum (y : κ → F) :
      ∑ j, J (y j) (Function.extend e x 0 j) = ∑ i, J (y (e i)) (x i) := by
    refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_) fun i ↦ ?_).symm
    · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, map_zero]
    · rw [e.injective.extend_apply]
  apply le_antisymm
  · refine dualTest_le_iff.mpr fun y hy ↦ ?_
    have hrestrict : Function.extend e (y ∘ e) 0 = (range e).indicator y := by
      funext j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        simp [e.injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ hj, indicator_of_notMem hj, Pi.zero_apply]
    have hle : lawNorm ν q (y ∘ e) ≤ 1 := by
      rw [← lawNorm_extend_zero e, hrestrict]
      exact (lawNorm_indicator_le hq _ y).trans hy
    rw [hsum]
    exact enorm_sum_apply_le_dualTest J x hle
  · refine dualTest_le_iff.mpr fun y hy ↦ ?_
    have h := enorm_sum_apply_le_dualTest J (Function.extend e x 0)
      (y := Function.extend e y 0) (by rwa [lawNorm_extend_zero (ν := ν) (s := q)])
    simpa only [hsum, e.injective.extend_apply] using h

/-- A nonzero scalar moment is forced by second absolute moment one. -/
private theorem eLpNorm_id_ne_zero (hp : p ≠ 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    eLpNorm id p ν ≠ 0 := by
  intro h
  rw [eLpNorm_eq_zero_iff hp] at h
  have h0 : ∫ z, ‖z‖ ^ 2 ∂ν = ∫ _ : 𝕜, (0 : ℝ) ∂ν :=
    integral_congr_ae (h.mono fun z hz ↦ by simp [show z = 0 from hz])
  simp [h0] at hsecond

/-- **Hölder's inequality for the dual test.** For a conjugation-invariant centred coefficient
law with second absolute moment one and finite moments at the conjugate exponents `p` and `q`,
the dual test at `q` is at most the random norm at `p`. -/
theorem dualTest_le_lawNorm [IsProbabilityMeasure ν] [p.HolderConjugate q]
    (hconj : ν.map star = ν) (hpν : MemLp id p ν) (hqν : MemLp id q ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (x : ι → E) :
    dualTest ν q (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x ≤ lawNorm ν p x := by
  refine dualTest_le_iff.mpr fun y hy ↦ ?_
  calc
    ‖∑ i, LinearMap.id (R := 𝕜) (y i) (x i)‖ₑ ≤ lawNorm (ν.map star) q y * lawNorm ν p x :=
      hpν.enorm_sum_apply_le_lawNorm_mul hqν hmean hsecond y x
    _ ≤ 1 * lawNorm ν p x := by rw [hconj]; gcongr
    _ = lawNorm ν p x := one_mul _

/-! ### The finite projection constants -/

variable (E) in
/-- The best constant `K` in `lawNorm ν p x ≤ K * dualTest ν p' id x` for tuples `x` of length
`n` in `E`, where `p'` is the conjugate exponent of `p` and the dual test runs over the whole
dual. It is the supremum of the ratios, so it may be infinite. -/
def projectionAt (ν : Measure 𝕜) (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : Fin n → E,
    lawNorm ν p x / dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x

variable (E) in
/-- The projection constant, uniform over the length of the finite tuple. -/
def kConst (ν : Measure 𝕜) (p : ℝ≥0∞) : ℝ≥0∞ := ⨆ n, projectionAt E ν p n

variable (E) in
/-- `E` is *K-convex* for the coefficient law `ν` when its uniform projection constant is
finite at some exponent strictly between one and infinity. -/
def KConvex (ν : Measure 𝕜) : Prop := ∃ p ∈ Ioo (1 : ℝ≥0∞) ∞, kConst E ν p < ∞

/-- The ratio formula for the fixed-length projection constant. -/
theorem projectionAt_def : projectionAt E ν p n = ⨆ x : Fin n → E,
    lawNorm ν p x / dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x :=
  (rfl)

/-- The uniform projection constant is the supremum of the fixed-length constants. -/
theorem kConst_def : kConst E ν p = ⨆ n, projectionAt E ν p n := (rfl)

/-- K-convexity is finiteness of the uniform projection constant at some `1 < p < ∞`. -/
theorem kConvex_iff : KConvex E ν ↔ ∃ p ∈ Ioo (1 : ℝ≥0∞) ∞, kConst E ν p < ∞ := Iff.rfl

/-- Each finite tuple's ratio bounds the fixed-length projection constant from below. -/
theorem div_le_projectionAt (x : Fin n → E) :
    lawNorm ν p x / dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x ≤
      projectionAt E ν p n :=
  le_iSup (fun y : Fin n → E ↦ lawNorm ν p y /
    dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) y) x

/-- Every length contributes a lower bound to the uniform projection constant. -/
theorem projectionAt_le_kConst (n : ℕ) : projectionAt E ν p n ≤ kConst E ν p := le_iSup _ n

/-- There is no contribution at length zero. -/
@[simp]
theorem projectionAt_zero : projectionAt E ν p 0 = 0 := by
  simp [projectionAt_def, lawNorm_of_isEmpty]

/-- All fixed-length projection constants vanish on the zero space. -/
@[simp]
theorem projectionAt_of_subsingleton [Subsingleton E] : projectionAt E ν p n = 0 := by
  have hx (x : Fin n → E) : x = 0 := Subsingleton.elim _ _
  simp [projectionAt_def, hx]

/-- The uniform projection constant of the zero space is zero. -/
@[simp]
theorem kConst_of_subsingleton [Subsingleton E] : kConst E ν p = 0 := by simp [kConst_def]

/-- The fixed-length projection constant is at most a finite positive `C` exactly when every
finite tuple passes the test with multiplier `C`. -/
theorem projectionAt_le_iff (hC₀ : C ≠ 0) (hC : C ≠ ∞) : projectionAt E ν p n ≤ C ↔
    ∀ x : Fin n → E, lawNorm ν p x ≤
      C * dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x := by
  rw [projectionAt_def, iSup_le_iff]
  exact forall_congr' fun _ ↦ ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inr hC₀)

/-- The uniform projection constant is at most a finite positive `C` exactly when every finite
tuple passes the test with multiplier `C`. -/
theorem kConst_le_iff (hC₀ : C ≠ 0) (hC : C ≠ ∞) : kConst E ν p ≤ C ↔
    ∀ (n : ℕ) (x : Fin n → E), lawNorm ν p x ≤
      C * dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x := by
  simp only [kConst_def, iSup_le_iff, projectionAt_le_iff hC₀ hC]

/-- A finite positive fixed-length projection constant is an admissible multiplier. -/
theorem lawNorm_le_projectionAt_mul (h₀ : projectionAt E ν p n ≠ 0)
    (h : projectionAt E ν p n ≠ ∞) (x : Fin n → E) :
    lawNorm ν p x ≤ projectionAt E ν p n *
      dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x :=
  (projectionAt_le_iff h₀ h).mp le_rfl x

/-- A finite positive uniform projection constant is an admissible multiplier. -/
theorem lawNorm_le_kConst_mul (h₀ : kConst E ν p ≠ 0) (h : kConst E ν p ≠ ∞)
    (x : Fin n → E) :
    lawNorm ν p x ≤ kConst E ν p *
      dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x :=
  (kConst_le_iff h₀ h).mp le_rfl n x

/-- Zero padding makes the fixed-length projection constants increase with the length, for a
probability coefficient law invariant under negation. -/
theorem projectionAt_monotone [IsProbabilityMeasure ν] [ν.IsNegInvariant] :
    Monotone (projectionAt E ν p) := by
  intro m n hmn
  rw [projectionAt_def]
  refine iSup_le fun x ↦ ?_
  have h := div_le_projectionAt (E := E) (ν := ν) (p := p)
    (Function.extend (Fin.castLEEmb hmn) x 0)
  rwa [lawNorm_extend_zero, dualTest_extend_zero (ENNReal.one_le_conjExponent p)] at h

/-- For a conjugation-invariant centred coefficient law with second absolute moment one and
finite moments at `p ≥ 1` and its conjugate exponent, the projection constant of a nonzero space
is at least one at every positive length. -/
theorem one_le_projectionAt [Nontrivial E] [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    (hconj : ν.map star = ν) (hpν : MemLp id p ν) (hqν : MemLp id p.conjExponent ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hn : n ≠ 0) :
    1 ≤ projectionAt E ν p n := by
  classical
  have : p.HolderConjugate p.conjExponent := .conjExponent hp
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set x : Fin n → E := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ v
  have hL₀ : lawNorm ν p x ≠ 0 := by
    rw [lawNorm_single]
    exact mul_ne_zero (eLpNorm_id_ne_zero (zero_lt_one.trans_le hp).ne' hsecond)
      (by simpa using hv)
  calc
    1 = lawNorm ν p x / lawNorm ν p x := (ENNReal.div_self hL₀ (hpν.lawNorm_ne_top x)).symm
    _ ≤ lawNorm ν p x /
        dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x :=
      ENNReal.div_le_div_left (dualTest_le_lawNorm hconj hpν hqν hmean hsecond x) _
    _ ≤ projectionAt E ν p n := div_le_projectionAt x

/-- Under the hypotheses of `TauCeti.TypeCotype.one_le_projectionAt`, the uniform projection
constant of a nonzero space is at least one. -/
theorem one_le_kConst [Nontrivial E] [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    (hconj : ν.map star = ν) (hpν : MemLp id p ν) (hqν : MemLp id p.conjExponent ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) : 1 ≤ kConst E ν p :=
  (one_le_projectionAt hp hconj hpν hqν hmean hsecond one_ne_zero).trans
    (projectionAt_le_kConst 1)

/-! ### Changing the exponent -/

/-- **Changing the exponent.** If the random norms at `p` are at most `A` times those at `r` on
`E`, and on the dual those at the conjugate exponent of `p` are at most a finite positive `B`
times those at the conjugate exponent of `r`, then the projection constant at `p` is at most
`A * B` times the one at `r`. -/
theorem projectionAt_le_mul_mul_of_lawNorm_le {A B : ℝ≥0∞} (hB₀ : B ≠ 0) (hB : B ≠ ∞)
    (hA : ∀ x : Fin n → E, lawNorm ν p x ≤ A * lawNorm ν r x)
    (hB' : ∀ y : Fin n → StrongDual 𝕜 E,
      lawNorm ν p.conjExponent y ≤ B * lawNorm ν r.conjExponent y) :
    projectionAt E ν p n ≤ A * B * projectionAt E ν r n := by
  rw [projectionAt_def]
  refine iSup_le fun x ↦ ?_
  set Dp := dualTest ν p.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x
  set Dr := dualTest ν r.conjExponent (LinearMap.id : StrongDual 𝕜 E →ₗ[𝕜] _) x
  -- A dual tuple in the unit ball at `r'` lies in the ball of radius `B` at `p'`.
  have hD : Dr ≤ Dp * B := by
    rw [mul_comm]
    refine dualTest_le_iff.mpr fun y hy ↦ enorm_sum_apply_le_mul_dualTest _ x hB₀ hB ?_
    calc
      lawNorm ν p.conjExponent y ≤ B * lawNorm ν r.conjExponent y := hB' y
      _ ≤ B * 1 := by gcongr
      _ = B := mul_one B
  calc
    lawNorm ν p x / Dp ≤ A * lawNorm ν r x / (Dr / B) :=
      ENNReal.div_le_div (hA x) (ENNReal.div_le_of_le_mul hD)
    _ = A * B * (lawNorm ν r x / Dr) := by
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl hB) (Or.inl hB₀), div_eq_mul_inv,
        div_eq_mul_inv]
      ring
    _ ≤ A * B * projectionAt E ν r n := by gcongr; exact div_le_projectionAt x

/-- Uniform comparisons of random moments on `E` and on its dual change the exponent of the
uniform projection constant at the cost of the product of the two comparison factors. -/
theorem kConst_le_mul_mul_of_lawNorm_le {A B : ℝ≥0∞} (hB₀ : B ≠ 0) (hB : B ≠ ∞)
    (hA : ∀ (n : ℕ) (x : Fin n → E), lawNorm ν p x ≤ A * lawNorm ν r x)
    (hB' : ∀ (n : ℕ) (y : Fin n → StrongDual 𝕜 E),
      lawNorm ν p.conjExponent y ≤ B * lawNorm ν r.conjExponent y) :
    kConst E ν p ≤ A * B * kConst E ν r := by
  rw [kConst_def]
  exact iSup_le fun n ↦ (projectionAt_le_mul_mul_of_lawNorm_le hB₀ hB (hA n) (hB' n)).trans
    (by gcongr; exact projectionAt_le_kConst n)

/-! ### Inner product spaces -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem conjExponent_two : (2 : ℝ≥0∞).conjExponent = 2 := by
  rw [ENNReal.conjExponent, ENNReal.sub_eq_of_eq_add_rev ENNReal.one_ne_top
    one_add_one_eq_two.symm, inv_one, one_add_one_eq_two]

/-- On an inner product space, for a conjugation-invariant centred law with second absolute
moment one, the projection constant at exponent two is at most one at every length. The Riesz
representatives of the vectors realize the random norm in the dual test. -/
theorem projectionAt_two_le_one [IsProbabilityMeasure ν] (hconj : ν.map star = ν)
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (n : ℕ) :
    projectionAt H ν 2 n ≤ 1 := by
  refine (projectionAt_le_iff one_ne_zero ENNReal.one_ne_top).mpr fun x ↦ ?_
  rw [one_mul, conjExponent_two]
  have hξ : eLpNorm id 2 ν = 1 := by
    rw [h2.eLpNorm_two_eq_ofReal_sqrt_integral]
    simp [hsecond]
  have hL : lawNorm ν 2 x = ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
    rw [lawNorm_two_eq h2 hmean, hξ, one_mul]
  set L := lawNorm ν 2 x
  -- The Riesz representatives `y` of the vectors have the same random norm and pair to `L²`.
  set y : Fin n → StrongDual 𝕜 H := fun i ↦ InnerProductSpace.toDualMap 𝕜 H (x i)
  have hy : lawNorm ν 2 y = L := by rw [lawNorm_toDualMap, hconj]
  have hpair : ‖∑ i, LinearMap.id (R := 𝕜) (y i) (x i)‖ₑ = L * L := by
    have hsum : ∑ i, LinearMap.id (R := 𝕜) (y i) (x i) =
        ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : 𝕜) := by
      simp [y, PiLp.norm_sq_eq_of_L2, inner_self_eq_norm_sq_to_K]
    rw [hsum, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity), sq,
      ENNReal.ofReal_mul (norm_nonneg _), hL]
  rcases eq_or_ne L 0 with hL₀ | hL₀
  · simp [hL₀]
  have hLt : L ≠ ∞ := h2.lawNorm_ne_top x
  have h := enorm_sum_apply_le_mul_dualTest LinearMap.id x hL₀ hLt hy.le
  rw [hpair] at h
  exact (ENNReal.mul_le_mul_iff_right hL₀ hLt).mp h

/-- On a nonzero inner product space, for a conjugation-invariant centred law with second
absolute moment one, the projection constant at exponent two equals one at every positive
length. -/
theorem projectionAt_two_eq_one [Nontrivial H] [IsProbabilityMeasure ν] (hconj : ν.map star = ν)
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hn : n ≠ 0) : projectionAt H ν 2 n = 1 :=
  (projectionAt_two_le_one hconj h2 hmean hsecond n).antisymm
    (one_le_projectionAt one_le_two hconj h2 (by rwa [conjExponent_two]) hmean hsecond hn)

/-- On an inner product space the uniform projection constant at exponent two is at most one,
under the hypotheses of `TauCeti.TypeCotype.projectionAt_two_le_one`. -/
theorem kConst_two_le_one [IsProbabilityMeasure ν] (hconj : ν.map star = ν)
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    kConst H ν 2 ≤ 1 :=
  iSup_le (projectionAt_two_le_one hconj h2 hmean hsecond)

/-- On a nonzero inner product space the uniform projection constant at exponent two is one,
under the hypotheses of `TauCeti.TypeCotype.projectionAt_two_eq_one`. -/
theorem kConst_two_eq_one [Nontrivial H] [IsProbabilityMeasure ν] (hconj : ν.map star = ν)
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    kConst H ν 2 = 1 :=
  (kConst_two_le_one hconj h2 hmean hsecond).antisymm
    (one_le_kConst one_le_two hconj h2 (by rwa [conjExponent_two]) hmean hsecond)

/-- Every inner product space is K-convex for a conjugation-invariant centred law with second
absolute moment one. -/
theorem kConvex_of_innerProductSpace [IsProbabilityMeasure ν] (hconj : ν.map star = ν)
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    KConvex H ν :=
  ⟨2, ⟨ENNReal.one_lt_two, ENNReal.ofNat_lt_top⟩,
    (kConst_two_le_one hconj h2 hmean hsecond).trans_lt ENNReal.one_lt_top⟩

/-- Every inner product space is K-convex for the unit law, real signs over `ℝ` and uniform
phases over `ℂ`. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.kConvex [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) : KConvex H ν :=
  kConvex_of_innerProductSpace hν.map_star (hν.memLp_id 2) hν.integral_id hν.integral_norm_sq

end InnerProductSpace

end TauCeti.TypeCotype
