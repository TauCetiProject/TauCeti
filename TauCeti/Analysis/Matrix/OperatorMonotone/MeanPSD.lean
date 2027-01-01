/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.OperatorMonotone.HalfLine
import TauCeti.Analysis.Matrix.OperatorPerspective
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Operator means of positive semidefinite matrices

Let `f` be operator monotone and nonnegative on `(0, ∞)`. The operator mean `TauCeti.opMean f A B`
is then jointly monotone in positive definite matrices `A` and `B`. Hence, for positive semidefinite
`A` and `B`, the means `opMean f (A + ε • 1) (B + ε • 1)` decrease as `ε > 0` decreases to `0`,
and they converge to `TauCeti.opMeanPSD f A B`. The limit is monotone in both arguments, jointly
superadditive and concave, and satisfies Ando's inequality for positive linear maps.
For `A` outside the positive semidefinite cone the regularizations eventually vanish, so they
still converge, with limit zero.

If moreover `f` is continuous on `[0, ∞)`, the limit is `opMean f A B` whenever `A` is positive
definite. Continuity at `0` is needed: for `f 0 = 0` and `f x = 1` for `x > 0`, the `1 × 1` matrices
`A = 1` and `B = 0` have `opMean f A B = 0` and `opMeanPSD f A B = 1`. For singular `A` the two can
differ also for continuous `f`: for the identity function `opMean f 0 B = 0`, but
`opMeanPSD f 0 B = B`.

## Main definitions

* `TauCeti.IsMeanFunction f`: `f` is continuous, nonnegative and operator monotone on `[0, ∞)`, and
  `f 1 = 1`. These are the representing functions of the Kubo–Ando means.

## Main results

* `TauCeti.IsOperatorMonotoneOn.opMean_le_opMean`: joint monotonicity of `opMean f` on positive
  definite matrices.
* `ContinuousOn.matrix_opMean`: for `f` continuous on `[0, ∞)`, `opMean f A B` is jointly continuous
  in positive definite `A` and positive semidefinite `B`.
* `TauCeti.IsOperatorMonotoneOn.tendsto_opMean_add_smul_one`: the regularized means converge to
  `opMeanPSD f A B`.
* `Matrix.PosDef.opMeanPSD_eq_opMean`: `opMeanPSD f A B = opMean f A B` for `A` positive definite
  and `f` continuous on `[0, ∞)`.
* `TauCeti.IsMeanFunction.tendsto_opMean_add_smul_one`: both facts for a representing function.
* `TauCeti.IsOperatorMonotoneOn.opMeanPSD_nonneg` and
  `TauCeti.IsOperatorMonotoneOn.opMeanPSD_le_opMeanPSD`: positivity and joint monotonicity.
* `TauCeti.IsOperatorMonotoneOn.sum_smul_opMeanPSD_le`: joint concavity for finite sums with
  nonnegative weights, with the special cases
  `TauCeti.IsOperatorMonotoneOn.opMeanPSD_add_opMeanPSD_le` (superadditivity) and
  `TauCeti.IsOperatorMonotoneOn.opMeanPSD_jointly_concave`.
* `TauCeti.IsOperatorMonotoneOn.map_opMeanPSD_le`: **Ando's inequality**
  `Φ (opMeanPSD f A B) ≤ opMeanPSD f (Φ A) (Φ B)` for a positive linear map `Φ`.

## References

* F. Kubo, T. Ando, *Means of positive linear operators*, Math. Ann. **246** (1980), 205–224.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 37.1, p. 379, Corollary 37.2, p. 380, and
  Proposition 37.5, pp. 381–382.
-/

public section

open CFC Filter Matrix Ring Set Topology
open scoped ComplexOrder MatrixOrder

/-! ### Continuity of the operator mean -/

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {f : ℝ → ℝ}

/-- For `f` continuous on `[0, ∞)`, the operator mean `opMean f A B` is jointly continuous in
positive definite `A` and positive semidefinite `B`. -/
theorem _root_.ContinuousOn.matrix_opMean (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ TauCeti.opMean f p.1 p.2)
      ({A | A.PosDef} ×ˢ {B | B.PosSemidef}) := by
  -- Replace `f` by the continuous function `x ↦ f (max 0 x)`, which agrees with it on `[0, ∞)`.
  have hg : Continuous fun x ↦ f (max 0 x) :=
    hf.comp_continuous (by fun_prop) fun x ↦ le_max_left 0 x
  have hsqrt : ContinuousOn (sqrt : Matrix n n 𝕜 → Matrix n n 𝕜) {A | A.PosDef} := by
    -- Mathlib's continuity of the square root needs a norm; the `ℓ²` operator norm induces the
    -- entrywise topology.
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    exact CFC.continuousOn_sqrt.mono fun _ hA ↦ hA.posSemidef.nonneg
  have hfst : MapsTo Prod.fst ({A | A.PosDef} ×ˢ {B | B.PosSemidef} :
      Set (Matrix n n 𝕜 × Matrix n n 𝕜)) {A | A.PosDef} := fun p hp ↦ hp.1
  have hs := hsqrt.comp continuousOn_fst hfst
  have hi := continuousOn_inv_sqrt_posDef.comp continuousOn_fst hfst
  have hX : ContinuousOn (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
      (sqrt p.1)⁻¹ * p.2 * (sqrt p.1)⁻¹) ({A | A.PosDef} ×ˢ {B | B.PosSemidef}) :=
    (hi.mul continuousOn_snd).mul hi
  have hXh : MapsTo (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ (sqrt p.1)⁻¹ * p.2 * (sqrt p.1)⁻¹)
      ({A | A.PosDef} ×ˢ {B | B.PosSemidef}) {X | X.IsHermitian} :=
    fun p hp ↦ Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt p.1 hp.2.isHermitian
  refine ((hs.mul ((TauCeti.continuousOn_matrix_cfc hg).comp hX hXh)).mul hs).congr fun p hp ↦ ?_
  have hfg : EqOn f (fun x ↦ f (max 0 x)) (Ici 0) := fun x hx ↦ by
    simp only [max_eq_right (mem_Ici.1 hx)]
  rw [TauCeti.opMean_congr_nonneg hfg hp.2.nonneg, TauCeti.opMean_eq_sqrt_mul_mul,
    ← nonsing_inv_eq_ringInverse]
  simp only [Pi.mul_apply, Function.comp_apply]

/-- For `f` continuous on `[0, ∞)`, `A` positive definite and `B` positive semidefinite, the
regularized operator mean `opMeanPSD f A B` is the operator mean `opMean f A B`. -/
theorem PosDef.opMeanPSD_eq_opMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef)
    (hf : ContinuousOn f (Ici 0)) : TauCeti.opMeanPSD f A B = TauCeti.opMean f A B := by
  have hlim : Tendsto (fun ε : ℝ ↦ (A + ε • 1, B + ε • 1)) (𝓝[>] 0)
      (𝓝[{A | A.PosDef} ×ˢ {B | B.PosSemidef}] (A, B)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun ε : ℝ ↦ (A + ε • 1, B + ε • 1) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ⟨(TauCeti.isStrictlyPositive_add_smul_one hA.posSemidef.nonneg hε).posDef,
        (TauCeti.isStrictlyPositive_add_smul_one hB.nonneg hε).posDef.posSemidef⟩
  exact Filter.Tendsto.opMeanPSD_eq <|
    (hf.matrix_opMean (A, B) ⟨hA, hB⟩).tendsto.comp hlim

end Matrix

namespace TauCeti

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {f : ℝ → ℝ}
  {A A' B B' : Matrix n n ℂ}

/-! ### Representing functions -/

/-- A representing function of an operator mean: continuous, nonnegative and operator monotone on
`[0, ∞)`, with `f 1 = 1`. -/
def IsMeanFunction (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ f t) ∧ IsOperatorMonotoneOn f (Ici 0) ∧ f 1 = 1

/-- Unfolding `TauCeti.IsMeanFunction`. -/
theorem isMeanFunction_iff : IsMeanFunction f ↔
    ContinuousOn f (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ f t) ∧ IsOperatorMonotoneOn f (Ici 0) ∧ f 1 = 1 :=
  Iff.rfl

namespace IsMeanFunction

/-- A representing function is continuous on `[0, ∞)`. -/
theorem continuousOn (hf : IsMeanFunction f) : ContinuousOn f (Ici 0) :=
  (isMeanFunction_iff.1 hf).1

/-- A representing function is nonnegative on `[0, ∞)`. -/
theorem nonneg (hf : IsMeanFunction f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  (isMeanFunction_iff.1 hf).2.1 t ht

/-- A representing function is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotoneOn (hf : IsMeanFunction f) : IsOperatorMonotoneOn f (Ici 0) :=
  (isMeanFunction_iff.1 hf).2.2.1

/-- A representing function takes the value `1` at `1`. -/
theorem apply_one (hf : IsMeanFunction f) : f 1 = 1 :=
  (isMeanFunction_iff.1 hf).2.2.2

end IsMeanFunction

/-- The constant function `1` is a representing function; its mean is the left argument. -/
@[simp]
theorem isMeanFunction_one : IsMeanFunction fun _ ↦ 1 :=
  isMeanFunction_iff.2 ⟨continuousOn_const, fun _ _ ↦ zero_le_one, isOperatorMonotoneOn_const 1 _,
    rfl⟩

/-- The identity is a representing function; its mean is the right argument. -/
@[simp]
theorem isMeanFunction_id : IsMeanFunction fun x ↦ x :=
  isMeanFunction_iff.2 ⟨continuousOn_id, fun _ ht ↦ ht, isOperatorMonotoneOn_id _, rfl⟩

/-! ### Joint monotonicity and the regularized limit -/

/-- **Joint monotonicity of operator means.** For `f` operator monotone and nonnegative on `(0, ∞)`,
the operator mean `opMean f A B` is monotone in positive definite `A` and `B`. -/
theorem IsOperatorMonotoneOn.opMean_le_opMean (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hA : A.PosDef) (hB : B.PosDef) (hAA' : A ≤ A') (hBB' : B ≤ B') :
    opMean f A B ≤ opMean f A' B' := by
  -- For `0 < δ < 1`, concavity at `A' = (1 - δ) A + (δ A + (A' - A))` and the same decomposition of
  -- `B'` gives `(1 - δ) opMean f A B ≤ opMean f A' B'`, since the other term is nonnegative.
  have key : ∀ δ ∈ Ioo (0 : ℝ) 1, (1 - δ) • opMean f A B ≤ opMean f A' B' := fun δ hδ ↦ by
    have hpd {X Y : Matrix n n ℂ} (hX : X.PosDef) (hXY : X ≤ Y) : (δ • X + (Y - X)).PosDef :=
      (hX.smul hδ.1).add_posSemidef (le_iff.1 hXY)
    have hsum (X Y : Matrix n n ℂ) : (1 - δ) • X + (δ • X + (Y - X)) = Y := by module
    have h := (hf.isOperatorConcaveOn (IsUpperSet.Ioi 0)).sum_smul_opMean_le (θ := ![1 - δ, 1])
      (Fin.forall_fin_two.2 ⟨sub_nonneg.2 hδ.2.le, zero_le_one⟩)
      (C := ![B, δ • B + (B' - B)]) (D := ![A, δ • A + (A' - A)])
      (Fin.forall_fin_two.2 ⟨hB, hpd hB hBB'⟩) (Fin.forall_fin_two.2 ⟨hA, hpd hA hAA'⟩)
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, one_smul, hsum] at h
    exact (le_add_of_nonneg_right (opMean_nonneg_of_isStrictlyPositive hf0
      (hpd hA hAA').isStrictlyPositive (hpd hB hBB').isStrictlyPositive)).trans h
  have hlim : Tendsto (fun δ : ℝ ↦ (1 - δ) • opMean f A B) (𝓝[>] 0) (𝓝 (opMean f A B)) := by
    have h : Continuous fun δ : ℝ ↦ (1 - δ) • opMean f A B := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) key)

/-- **The regularized limit.** For `f` operator monotone and nonnegative on `(0, ∞)` and `B`
positive semidefinite, `opMean f (A + ε • 1) (B + ε • 1)` converges to `opMeanPSD f A B` as `ε > 0`
tends to `0`. (If `A` is not positive semidefinite, the limit is the junk value `0`.) -/
theorem IsOperatorMonotoneOn.tendsto_opMean_add_smul_one (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ opMean f (A + ε • 1) (B + ε • 1)) (𝓝[>] 0) (𝓝 (opMeanPSD f A B)) := by
  rw [opMeanPSD_def]
  by_cases hA : 0 ≤ A
  swap
  · exact tendsto_nhds_limUnder ⟨0, tendsto_opMean_add_smul_one_of_not_nonneg f hA B⟩
  have hpd {X : Matrix n n ℂ} (hX : 0 ≤ X) (ε : Ioi (0 : ℝ)) : (X + (ε : ℝ) • 1).PosDef :=
    (isStrictlyPositive_add_smul_one hX ε.property).posDef
  have hstep (X : Matrix n n ℂ) {ε δ : ℝ} (h : ε ≤ δ) : X + ε • 1 ≤ X + δ • 1 :=
    add_le_add le_rfl (smul_le_smul_of_nonneg_right h zero_le_one)
  have hmono : Monotone fun ε : Ioi (0 : ℝ) ↦ opMean f (A + (ε : ℝ) • 1) (B + (ε : ℝ) • 1) :=
    fun ε δ h ↦ hf.opMean_le_opMean hf0 (hpd hA ε) (hpd hB.nonneg ε) (hstep A h) (hstep B h)
  -- The means for `ε ≤ 1` lie in a compact order interval; apply the convergence of monotone
  -- families in a compact set to the order duals.
  obtain ⟨x, -, -, hx⟩ := hmono.dual.exists_tendsto_of_isCompact
    (isCompact_Icc (a := OrderDual.toDual (opMean f (A + (1 : ℝ) • 1) (B + (1 : ℝ) • 1)))
      (b := OrderDual.toDual 0)) <|
    (eventually_ge_atTop (OrderDual.toDual (⟨1, one_pos⟩ : Ioi (0 : ℝ)))).mono fun ε hε ↦
      ⟨hmono hε, opMean_nonneg_of_isStrictlyPositive hf0 (hpd hA _).isStrictlyPositive
        (hpd hB.nonneg _).isStrictlyPositive⟩
  have hx' : Tendsto (fun ε : Ioi (0 : ℝ) ↦ opMean f (A + (ε : ℝ) • 1) (B + (ε : ℝ) • 1)) atBot
      (𝓝 (OrderDual.ofDual x)) := hx
  exact tendsto_nhds_limUnder ⟨OrderDual.ofDual x, (tendsto_comp_coe_Ioi_atBot
    (f := fun ε : ℝ ↦ opMean f (A + ε • 1) (B + ε • 1))).1 hx'⟩

/-- For a representing function `f` and positive semidefinite `B`, the regularized means
`opMean f (A + ε • 1) (B + ε • 1)` converge to `opMeanPSD f A B` as `ε > 0` tends to `0`, and the
limit is `opMean f A B` when `A` is positive definite. -/
theorem IsMeanFunction.tendsto_opMean_add_smul_one (hf : IsMeanFunction f) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ opMean f (A + ε • 1) (B + ε • 1)) (𝓝[>] 0) (𝓝 (opMeanPSD f A B)) ∧
      (A.PosDef → opMeanPSD f A B = opMean f A B) :=
  ⟨(hf.isOperatorMonotoneOn.mono Ioi_subset_Ici_self).tendsto_opMean_add_smul_one
    (fun _ hx ↦ hf.nonneg hx.le) hB, fun hA ↦ hA.opMeanPSD_eq_opMean hB hf.continuousOn⟩

/-! ### Properties of the regularized mean -/

/-- For `f` operator monotone and nonnegative on `(0, ∞)` and `B` positive semidefinite, the
regularized operator mean `opMeanPSD f A B` is positive semidefinite. -/
theorem IsOperatorMonotoneOn.opMeanPSD_nonneg (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hB : B.PosSemidef) : 0 ≤ opMeanPSD f A B := by
  by_cases hA : 0 ≤ A
  · refine ge_of_tendsto (hf.tendsto_opMean_add_smul_one hf0 hB) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact opMean_nonneg_of_isStrictlyPositive hf0 (isStrictlyPositive_add_smul_one hA hε)
      (isStrictlyPositive_add_smul_one hB.nonneg hε)
  · rw [opMeanPSD_of_not_nonneg f hA]

/-- **Joint monotonicity of the regularized mean.** For `f` operator monotone and nonnegative on
`(0, ∞)`, the regularized operator mean `opMeanPSD f A B` is monotone in `A` and in positive
semidefinite `B`. -/
theorem IsOperatorMonotoneOn.opMeanPSD_le_opMeanPSD (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hB : B.PosSemidef) (hAA' : A ≤ A') (hBB' : B ≤ B') :
    opMeanPSD f A B ≤ opMeanPSD f A' B' := by
  have hB' : B'.PosSemidef := (hB.nonneg.trans hBB').posSemidef
  by_cases hA : 0 ≤ A
  · refine le_of_tendsto_of_tendsto (hf.tendsto_opMean_add_smul_one hf0 hB)
      (hf.tendsto_opMean_add_smul_one hf0 hB') ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hf.opMean_le_opMean hf0 (isStrictlyPositive_add_smul_one hA hε).posDef
      (isStrictlyPositive_add_smul_one hB.nonneg hε).posDef (add_le_add hAA' le_rfl)
      (add_le_add hBB' le_rfl)
  · rw [opMeanPSD_of_not_nonneg f hA]
    exact hf.opMeanPSD_nonneg hf0 hB'

/-- **Joint concavity of the regularized mean**, for finite sums. For `f` operator monotone and
nonnegative on `(0, ∞)`, positive semidefinite `C j` and `D j` and weights `θ j ≥ 0`,
`∑ θ j • opMeanPSD f (D j) (C j) ≤ opMeanPSD f (∑ θ j • D j) (∑ θ j • C j)`. -/
theorem IsOperatorMonotoneOn.sum_smul_opMeanPSD_le (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) {J : Type*} [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    {C D : J → Matrix n n ℂ} (hC : ∀ j, (C j).PosSemidef) (hD : ∀ j, (D j).PosSemidef) :
    ∑ j, θ j • opMeanPSD f (D j) (C j) ≤ opMeanPSD f (∑ j, θ j • D j) (∑ j, θ j • C j) := by
  have hCs := posSemidef_sum Finset.univ fun j _ ↦ (hC j).smul (hθ j)
  rcases (Finset.sum_nonneg fun j _ ↦ hθ j).eq_or_lt with hs | hs
  · -- If every weight vanishes, the left side is `0`.
    have h0 (j : J) : θ j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hθ j).1 hs.symm j (Finset.mem_univ j)
    simp [h0]
  have hsum (X : J → Matrix n n ℂ) (ε : ℝ) :
      ∑ j, θ j • (X j + ε • 1) = ∑ j, θ j • X j + ((∑ j, θ j) * ε) • 1 := by
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul]
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun j _ ↦ (hf.tendsto_opMean_add_smul_one hf0 (hC j)).const_smul (θ j))
    -- The regularization of the sums is by `(∑ θ j) * ε`, which decreases to `0` with `ε`.
    ((hf.tendsto_opMean_add_smul_one hf0 hCs).comp (tendsto_const_mul_nhdsGT_zero hs)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [hsum, Function.comp_apply] using
    (hf.isOperatorConcaveOn (IsUpperSet.Ioi 0)).sum_smul_opMean_le hθ
      (fun j ↦ (isStrictlyPositive_add_smul_one (hC j).nonneg hε).posDef)
      (fun j ↦ (isStrictlyPositive_add_smul_one (hD j).nonneg hε).posDef)

/-- **Superadditivity of the regularized mean.** For `f` operator monotone and nonnegative on
`(0, ∞)` and positive semidefinite `A`, `A'`, `B`, `B'`,
`opMeanPSD f A B + opMeanPSD f A' B' ≤ opMeanPSD f (A + A') (B + B')`. -/
theorem IsOperatorMonotoneOn.opMeanPSD_add_opMeanPSD_le (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hA : A.PosSemidef) (hA' : A'.PosSemidef) (hB : B.PosSemidef)
    (hB' : B'.PosSemidef) :
    opMeanPSD f A B + opMeanPSD f A' B' ≤ opMeanPSD f (A + A') (B + B') := by
  simpa [Fin.sum_univ_two] using hf.sum_smul_opMeanPSD_le hf0 (θ := fun _ : Fin 2 ↦ 1)
    (fun _ ↦ zero_le_one) (C := ![B, B']) (D := ![A, A']) (Fin.forall_fin_two.2 ⟨hB, hB'⟩)
    (Fin.forall_fin_two.2 ⟨hA, hA'⟩)

/-- **Joint concavity of the regularized mean.** For `f` operator monotone and nonnegative on
`(0, ∞)`, the regularized operator mean is jointly concave in positive semidefinite arguments. -/
theorem IsOperatorMonotoneOn.opMeanPSD_jointly_concave (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (hA : A.PosSemidef) (hA' : A'.PosSemidef) (hB : B.PosSemidef)
    (hB' : B'.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • opMeanPSD f A B + t • opMeanPSD f A' B' ≤
      opMeanPSD f ((1 - t) • A + t • A') ((1 - t) • B + t • B') := by
  simpa [Fin.sum_univ_two] using hf.sum_smul_opMeanPSD_le hf0 (θ := ![1 - t, t])
    (Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩) (C := ![B, B']) (D := ![A, A'])
    (Fin.forall_fin_two.2 ⟨hB, hB'⟩) (Fin.forall_fin_two.2 ⟨hA, hA'⟩)

/-! ### Ando's inequality -/

/-- Ando's inequality for positive definite `A` and `B`, where the arguments `Φ A` and `Φ B` on the
right, which may be singular, are shifted by `η > 0`. -/
private theorem IsOperatorMonotoneOn.map_opMean_le_opMean_add_smul_one
    (hf : IsOperatorMonotoneOn f (Ioi 0)) (hf0 : ∀ x, 0 < x → 0 ≤ f x)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    (hA : A.PosDef) (hB : B.PosDef) {η : ℝ} (hη : 0 < η) :
    Φ (opMean f A B) ≤ opMean f (Φ A + η • 1) (Φ B + η • 1) := by
  have hM : (opMean f A B).PosSemidef :=
    (opMean_nonneg_of_isStrictlyPositive hf0 hA.isStrictlyPositive hB.isStrictlyPositive).posSemidef
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim (opMean f A B) 0, map_zero]
    exact opMean_nonneg_of_isStrictlyPositive hf0
      (isStrictlyPositive_add_smul_one (hΦ A hA.posSemidef).nonneg hη)
      (isStrictlyPositive_add_smul_one (hΦ B hB.posSemidef).nonneg hη)
  -- `Ψ X = Φ X + c * tr X` with `c > 0` maps positive definite matrices to such matrices.
  have htA : 0 < ‖A.trace‖ := norm_pos_iff.2 hA.trace_pos.ne'
  set c : ℝ := η / (‖A.trace‖ + ‖B.trace‖)
  have hc : 0 < c := by positivity
  have hcs : c * ‖A.trace‖ + c * ‖B.trace‖ = η := by
    rw [← mul_add]
    exact div_mul_cancel₀ η (by positivity)
  let Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ := Φ + (c : ℂ) • (traceLinearMap n ℂ ℂ).smulRight 1
  have hΨ {X : Matrix n n ℂ} (hX : X.PosSemidef) : Ψ X = Φ X + (c * ‖X.trace‖) • 1 := by
    have h : X.trace = (‖X.trace‖ : ℂ) := Complex.eq_coe_norm_of_nonneg hX.trace_nonneg
    simp only [Ψ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      traceLinearMap_apply, mul_smul, Complex.coe_smul]
    rw [h, Complex.coe_smul, Complex.norm_real, norm_norm]
  have hshift (X : Matrix n n ℂ) : (0 : Matrix m m ℂ) ≤ (c * ‖X.trace‖) • 1 :=
    smul_nonneg (by positivity) zero_le_one
  have hle (X : Matrix n n ℂ) (h : c * ‖X.trace‖ ≤ η) :
      Φ X + (c * ‖X.trace‖) • 1 ≤ Φ X + η • 1 :=
    add_le_add le_rfl (smul_le_smul_of_nonneg_right h zero_le_one)
  have hpd {X : Matrix n n ℂ} (hX : X.PosDef) : (Ψ X).PosDef := by
    have hX0 : 0 < ‖X.trace‖ := norm_pos_iff.2 hX.trace_pos.ne'
    rw [hΨ hX.posSemidef]
    exact (isStrictlyPositive_add_smul_one (hΦ X hX.posSemidef).nonneg (by positivity)).posDef
  calc Φ (opMean f A B) ≤ Ψ (opMean f A B) := by
        rw [hΨ hM]
        exact le_add_of_nonneg_right (hshift _)
    _ ≤ opMean f (Ψ A) (Ψ B) :=
        (hf.isOperatorConcaveOn (IsUpperSet.Ioi 0)).map_opMean_le Ψ (fun X hX ↦ by
          rw [hΨ hX]
          exact ((hΦ X hX).nonneg.trans (le_add_of_nonneg_right (hshift X))).posSemidef)
          hA hB (hpd hA)
    _ ≤ opMean f (Φ A + η • 1) (Φ B + η • 1) := by
        refine hf.opMean_le_opMean hf0 (hpd hA) (hpd hB) ?_ ?_
        · rw [hΨ hA.posSemidef]
          exact hle A (by linarith [mul_nonneg hc.le (norm_nonneg B.trace)])
        · rw [hΨ hB.posSemidef]
          exact hle B (by linarith [mul_nonneg hc.le (norm_nonneg A.trace)])

/-- **Ando's inequality.** For `f` operator monotone and nonnegative on `(0, ∞)`, a positive linear
map `Φ` and positive semidefinite `B`,
`Φ (opMeanPSD f A B) ≤ opMeanPSD f (Φ A) (Φ B)`. -/
theorem IsOperatorMonotoneOn.map_opMeanPSD_le (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hf0 : ∀ x, 0 < x → 0 ≤ f x) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef) (hB : B.PosSemidef) :
    Φ (opMeanPSD f A B) ≤ opMeanPSD f (Φ A) (Φ B) := by
  by_cases hA : 0 ≤ A
  swap
  · rw [opMeanPSD_of_not_nonneg f hA, map_zero]
    exact hf.opMeanPSD_nonneg hf0 (hΦ B hB)
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 ≤ r ∧ Φ 1 ≤ r • 1 := by
    open scoped Matrix.Norms.L2Operator in
    exact ⟨‖Φ 1‖, norm_nonneg _, (hΦ 1 .one).isHermitian.le_smul_one_of_l2_opNorm_le le_rfl⟩
  have hr0 : 0 < r + 1 := by positivity
  refine le_of_tendsto_of_tendsto
    ((Φ.continuous_of_finiteDimensional.tendsto _).comp (hf.tendsto_opMean_add_smul_one hf0 hB))
    ((hf.tendsto_opMean_add_smul_one hf0 (hΦ B hB)).comp (tendsto_const_mul_nhdsGT_zero hr0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  -- `Φ (X + ε) + ε ≤ Φ X + (r + 1) ε`, so the claim follows from the positive definite case.
  have hle (X : Matrix n n ℂ) : Φ (X + ε • 1) + ε • 1 ≤ Φ X + ((r + 1) * ε) • 1 := by
    have h : ε • Φ 1 ≤ ε • r • 1 := smul_le_smul_of_nonneg_left hr1 hε.le
    calc Φ (X + ε • 1) + ε • 1 = Φ X + ε • Φ 1 + ε • 1 := by
          rw [map_add, LinearMap.map_smul_of_tower]
      _ ≤ Φ X + ε • r • 1 + ε • 1 := by gcongr
      _ = Φ X + ((r + 1) * ε) • 1 := by module
  have hpd {X : Matrix n n ℂ} (hX : 0 ≤ X) : (X + ε • 1).PosDef :=
    (isStrictlyPositive_add_smul_one hX hε).posDef
  have hpd' {X : Matrix n n ℂ} (hX : 0 ≤ X) : (Φ (X + ε • 1) + ε • 1).PosDef :=
    (isStrictlyPositive_add_smul_one (hΦ _ (hpd hX).posSemidef).nonneg hε).posDef
  exact (hf.map_opMean_le_opMean_add_smul_one hf0 Φ hΦ (hpd hA) (hpd hB.nonneg) hε).trans
    (hf.opMean_le_opMean hf0 (hpd' hA) (hpd' hB.nonneg) (hle A) (hle B))

end TauCeti
