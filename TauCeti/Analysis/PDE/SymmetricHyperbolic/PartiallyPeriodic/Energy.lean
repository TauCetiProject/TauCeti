/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.PartiallyPeriodic.Basic
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Weighted
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Friedrichs energy identity in partially periodic Sobolev spaces

Let `L = A⁰ ∂ₜ + Σⱼ Aʲ ∂ⱼ + B` be a linear symmetric hyperbolic operator with bounded `Λ`-periodic
coefficients on `[t₁, t₂] × ℝⁿ`, and let `W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)`. The energy
`E(t) = ∫_F ⟪A⁰(t) W(t), W(t)⟫` over a fundamental domain `F` of `Λ` satisfies

    E' = ∫_F ⟪K W, W⟫ + 2 ∫_F ⟪L W, W⟫,   K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ.

The domain `F` need not be bounded, and `W` need not be `C¹` nor vanish outside a bounded set: there
is no boundary term because the partial derivatives are skew-symmetric in `L²_Λ`. Neither side
depends on the choice of `F`, and multiplying `L` by a constant multiplies both sides by it.

## Main definition

* `LinearSystem.sobolevEnergy S t w`: the energy `∫_F ⟪A⁰(t) w, w⟫` of `w ∈ L²_Λ`.

## Main results

* `LinearSystem.HasBoundedPeriodicCoeffs.hasDerivAt_setIntegral_dotProduct_A0`: **the Friedrichs
  energy identity**.
* `LinearSystem.HasBoundedPeriodicCoeffs.sobolevEnergy_sub_eq_integral`: its integrated form.
* `LinearSystem.HasBoundedPeriodicCoeffs.exists_abs_dotProduct_energyMatrix_le`: the quadratic form
  of the energy matrix is bounded.
* `LinearSystem.HasBoundedPeriodicCoeffs.weight_const`, `LinearSystem.sobolevEnergy_weight_const`,
  `LinearSystem.sobolevSource_weight_const`: multiplying `L` by a constant `c` keeps the conditions
  on the coefficients and multiplies the energy and `L W` by `c`. It also multiplies `K` by `c`, see
  `LinearSystem.energyMatrix_weight_const`.

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954), pp. 345–392.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Springer (1984), Chapter 2, §2.1.
-/

public section

open Filter Function Matrix MeasureTheory Set
open TauCeti.PartiallyPeriodicSobolev
open scoped InnerProductSpace Topology

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : LinearSystem n N} {F : Set (EuclideanSpace ℝ (Fin n))} {t₁ t₂ s t : ℝ}

/-! ### Bounds for the energy matrix -/

namespace LinearSystem.HasBoundedPeriodicCoeffs

/-- The entries of the energy matrix are multipliers of `L²_Λ` at every interior time. -/
theorem isMultiplier_energyMatrix (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Ioo t₁ t₂)
    (a b : Fin N) : IsMultiplier Λ fun x ↦ S.energyMatrix t x a b := by
  have ht' := Ioo_subset_Icc_self ht
  simp only [energyMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    transpose_apply]
  exact (((hS.isMultiplier_matDt_A0 ht a b).add
    (.sum fun j _ ↦ hS.isMultiplier_matDx_A j ht a b)).sub (hS.isMultiplier_B ht' a b)).sub
      (hS.isMultiplier_B ht' b a)

/-- The quadratic form of the energy matrix is bounded on the slab. -/
theorem exists_abs_dotProduct_energyMatrix_le (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) :
    ∃ κ, 0 ≤ κ ∧ ∀ t ∈ Ioo t₁ t₂, ∀ x, ∀ ξ : Fin N → ℝ,
      |ξ ⬝ᵥ (S.energyMatrix t x *ᵥ ξ)| ≤ κ * (ξ ⬝ᵥ ξ) := by
  obtain ⟨m₀, h₀⟩ := hS.exists_bound_matDt_A0
  choose m h using hS.exists_bound_matDx_A
  obtain ⟨β, hβ⟩ := hS.exists_bound_B
  have hm (j : Fin n) : m j ≤ ∑ i, |m i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |m i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_univ j))
  refine ⟨N * (N * (|m₀| + n * ∑ i, |m i| + 2 * |β|)), by positivity, fun t ht x ξ ↦ ?_⟩
  exact abs_dotProduct_energyMatrix_le (fun a b ↦ (h₀ t ht x a b).trans (le_abs_self _))
    (fun j a b ↦ (h j t ht x a b).trans (hm j))
    (fun a b ↦ (hβ t (Ioo_subset_Icc_self ht) x a b).trans (le_abs_self _)) ξ

end LinearSystem.HasBoundedPeriodicCoeffs

variable [DiscreteTopology Λ] {W : ℝ → sobolevSpaceVec Λ 1 N}

/-! ### The energy -/

/-- The energy `⟪w, A⁰(t) w⟫` of an element `w` of `L²_Λ` at time `t`. It is the integral of
`⟪w, A⁰(t) w⟫` over a fundamental domain, see
`LinearSystem.HasBoundedPeriodicCoeffs.sobolevEnergy_eq_setIntegral`. -/
noncomputable def LinearSystem.sobolevEnergy (S : LinearSystem n N) (t : ℝ)
    (w : sobolevSpaceVec Λ 0 N) : ℝ :=
  ⟪w, mulVecL (S.A0 t) w⟫_ℝ

/-- The defining formula of the energy. -/
theorem LinearSystem.sobolevEnergy_def (S : LinearSystem n N) (t : ℝ) (w : sobolevSpaceVec Λ 0 N) :
    S.sobolevEnergy t w = ⟪w, mulVecL (S.A0 t) w⟫_ℝ :=
  (rfl)

namespace LinearSystem.HasBoundedPeriodicCoeffs

/-- The energy is the integral of `⟪w, A⁰ w⟫` over any fundamental domain. -/
theorem sobolevEnergy_eq_setIntegral (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (hF : IsAddFundamentalDomain Λ F volume) (ht : t ∈ Icc t₁ t₂) (w : sobolevSpaceVec Λ 0 N) :
    S.sobolevEnergy t w = ∫ x in F, toField w x ⬝ᵥ (S.A0 t x *ᵥ toField w x) := by
  rw [sobolevEnergy_def]
  exact inner_mulVecL_eq_setIntegral hF (hS.isMultiplier_A0 ht) w w

/-- The energy bounds the squared `L²` norm if `A⁰ ≥ lowerBound` at the time `t`. -/
theorem mul_norm_sq_le_sobolevEnergy (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) {lowerBound : ℝ}
    (ht : t ∈ Icc t₁ t₂)
    (h : ∀ x, ∀ ξ : Fin N → ℝ, lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))
    (w : sobolevSpaceVec Λ 0 N) : lowerBound * ‖w‖ ^ 2 ≤ S.sobolevEnergy t w := by
  rw [sobolevEnergy_def]
  exact le_inner_mulVecL_self (hS.isMultiplier_A0 ht) (.of_forall h) w

/-- The energy is bounded by the squared `L²` norm if `A⁰ ≤ upperBound`. -/
theorem sobolevEnergy_le_mul_norm_sq (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) {upperBound : ℝ}
    (ht : t ∈ Icc t₁ t₂)
    (h : ∀ x, ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (S.A0 t x *ᵥ ξ) ≤ upperBound * (ξ ⬝ᵥ ξ))
    (w : sobolevSpaceVec Λ 0 N) : S.sobolevEnergy t w ≤ upperBound * ‖w‖ ^ 2 := by
  rw [sobolevEnergy_def]
  exact inner_mulVecL_self_le (hS.isMultiplier_A0 ht) (.of_forall h) w

/-- The energy of a curve that is continuous in `L²_Λ` is continuous. -/
theorem continuousOn_sobolevEnergy (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    {w : ℝ → sobolevSpaceVec Λ 0 N} (hw : ContinuousOn w (Icc t₁ t₂)) :
    ContinuousOn (fun t ↦ S.sobolevEnergy t (w t)) (Icc t₁ t₂) := by
  simp only [sobolevEnergy_def]
  exact hw.inner (hS.continuousOn_mulVecL_A0 hw)

/-! ### The energy identity -/

/-- The quadratic form of the energy matrix on `L²_Λ`, split into the contributions of the
coefficients. -/
private theorem inner_mulVecL_energyMatrix (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (ht : t ∈ Ioo t₁ t₂) (w : sobolevSpaceVec Λ 0 N) :
    ⟪w, mulVecL (S.energyMatrix t) w⟫_ℝ = ⟪w, mulVecL (matDt S.A0 t) w⟫_ℝ +
      ∑ j, ⟪w, mulVecL (matDx (S.A j) j t) w⟫_ℝ - 2 * ⟪w, mulVecL (S.B t) w⟫_ℝ := by
  have ht' := Ioo_subset_Icc_self ht
  have hx := fun j (_ : j ∈ Finset.univ) ↦ hS.isMultiplier_matDx_A j ht
  have hxs (a b : Fin N) : IsMultiplier Λ fun x ↦ (∑ j, matDx (S.A j) j t x) a b := by
    simpa only [Matrix.sum_apply] using .sum fun j hj ↦ hx j hj a b
  have hsum (a b : Fin N) :
      IsMultiplier Λ fun x ↦ (matDt S.A0 t x + ∑ j, matDx (S.A j) j t x) a b := by
    simpa only [Matrix.add_apply] using (hS.isMultiplier_matDt_A0 ht a b).add (hxs a b)
  have hB := hS.isMultiplier_B ht'
  have hK : S.energyMatrix t = fun x ↦
      matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x - (S.B t x)ᵀ :=
    funext (S.energyMatrix_def t)
  have hBt : ⟪w, mulVecL (fun x ↦ (S.B t x)ᵀ) w⟫_ℝ = ⟪w, mulVecL (S.B t) w⟫_ℝ := by
    rw [← inner_mulVecL_left_eq_right_transpose, real_inner_comm]
  rw [hK, mulVecL_sub (M := fun x ↦ matDt S.A0 t x + ∑ j, matDx (S.A j) j t x - S.B t x)
      (M' := fun x ↦ (S.B t x)ᵀ)
      (fun a b ↦ by simpa only [Matrix.sub_apply] using (hsum a b).sub (hB a b))
      (fun a b ↦ by simpa only [transpose_apply] using hB b a),
    mulVecL_sub hsum hB,
    mulVecL_add (hS.isMultiplier_matDt_A0 ht) hxs, mulVecL_sum hx]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.sum_apply, inner_sub_right, inner_add_right,
    inner_sum, hBt]
  ring

/-- Integration by parts in the energy: `2 ⟪w, Aʲ ∂ⱼw⟫ = -⟪w, (∂ⱼAʲ) w⟫` for symmetric `Aʲ`. -/
private theorem two_mul_inner_mulVecL_weakDerivVec (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (ht : t ∈ Ioo t₁ t₂) (j : Fin n) (hsym : ∀ x, (S.A j t x).IsSymm) (w : sobolevSpaceVec Λ 1 N) :
    2 * ⟪inclusionVec N zero_le_one w, mulVecL (S.A j t) (weakDerivVec N j w)⟫_ℝ =
      -⟪inclusionVec N zero_le_one w,
        mulVecL (matDx (S.A j) j t) (inclusionVec N zero_le_one w)⟫_ℝ := by
  have h := inner_mulVecL_weakDerivVec_add j (hS.isMultiplier_A j (Ioo_subset_Icc_self ht))
    (hS.contDiff_A_entry j ht)
    (fun a b ↦ by simpa only [matDx_apply] using hS.isMultiplier_matDx_A j ht a b) w w
  have hsym' : (fun x ↦ (S.A j t x)ᵀ) = S.A j t := funext fun x ↦ (hsym x).eq
  have hDx : (fun x ↦ of fun a b ↦ fderiv ℝ (fun y ↦ S.A j t y a b) x
      (EuclideanSpace.single j 1)) = matDx (S.A j) j t :=
    funext fun x ↦ by ext a b; rw [matDx_apply, of_apply]
  rw [hDx, inner_mulVecL_left_eq_right_transpose (S.A j t) (inclusionVec N zero_le_one w), hsym',
    real_inner_comm (inclusionVec N zero_le_one w), real_inner_comm (inclusionVec N zero_le_one w)]
    at h
  rw [two_mul, h]

/-- **The Friedrichs energy identity**, in the inner product of `L²_Λ`: at an interior time where
the principal coefficients are symmetric, the energy of a curve
`W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` has derivative `⟪W, K W⟫ + 2 ⟪W, L W⟫`, `K` being
`S.energyMatrix`. -/
theorem hasDerivAt_sobolevEnergy (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (hW : IsSobolevCurve t₁ t₂ W) (ht : t ∈ Ioo t₁ t₂) (hsym₀ : ∀ x, (S.A0 t x).IsSymm)
    (hsym : ∀ j x, (S.A j t x).IsSymm) :
    HasDerivAt (fun s ↦ S.sobolevEnergy s (inclusionVec N zero_le_one (W s)))
      (⟪inclusionVec N zero_le_one (W t),
          mulVecL (S.energyMatrix t) (inclusionVec N zero_le_one (W t))⟫_ℝ +
        2 * ⟪inclusionVec N zero_le_one (W t), S.sobolevSource t₁ t₂ W t⟫_ℝ) t := by
  obtain ⟨D, hD⟩ := hS.exists_bound_matDt_A0
  have hW' := hW.hasDerivAt ht
  have hA := hasDerivAt_mulVecL (Q' := matDt S.A0) (Ioo_mem_nhds ht.1 ht.2)
    (fun a b ↦ eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ hS.isMultiplier_A0 hr a b)
    (fun a b ↦ .of_forall fun x r hr ↦ hS.hasDerivAt_A0 hr x a b)
    (fun a b ↦ .of_forall fun x r hr ↦ hD r hr x a b) hW'
  simp only [sobolevEnergy_def]
  refine (hW'.inner ℝ hA).congr_deriv ?_
  have hsymm : ⟪sobolevTimeDeriv t₁ t₂ W t,
      mulVecL (S.A0 t) (inclusionVec N zero_le_one (W t))⟫_ℝ =
      ⟪inclusionVec N zero_le_one (W t), mulVecL (S.A0 t) (sobolevTimeDeriv t₁ t₂ W t)⟫_ℝ := by
    rw [real_inner_comm, inner_mulVecL_left_eq_right_transpose,
      show (fun x ↦ (S.A0 t x)ᵀ) = S.A0 t from funext fun x ↦ (hsym₀ x).eq]
  rw [hsymm, hS.inner_mulVecL_energyMatrix ht, sobolevSource_def, sobolevApply_def]
  simp only [inner_add_right, inner_sum, mul_add, Finset.mul_sum,
    fun j ↦ hS.two_mul_inner_mulVecL_weakDerivVec ht j (hsym j) (W t), Finset.sum_neg_distrib]
  ring

/-- **The Friedrichs energy identity** over a fundamental domain `F` of the periods: for
`W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)`, at an interior time where the principal coefficients
are symmetric, `d/dt ∫_F ⟪W, A⁰ W⟫ = ∫_F ⟪W, K W⟫ + 2 ∫_F ⟪W, L W⟫` with
`K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ − B − Bᵀ`. -/
theorem hasDerivAt_setIntegral_dotProduct_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (hF : IsAddFundamentalDomain Λ F volume) (hW : IsSobolevCurve t₁ t₂ W) (ht : t ∈ Ioo t₁ t₂)
    (hsym₀ : ∀ x, (S.A0 t x).IsSymm) (hsym : ∀ j x, (S.A j t x).IsSymm) :
    HasDerivAt (fun s ↦ ∫ x in F, toField (W s) x ⬝ᵥ (S.A0 s x *ᵥ toField (W s) x))
      ((∫ x in F, toField (W t) x ⬝ᵥ (S.energyMatrix t x *ᵥ toField (W t) x)) +
        2 * ∫ x in F, toField (W t) x ⬝ᵥ toField (S.sobolevSource t₁ t₂ W t) x) t := by
  have h := hS.hasDerivAt_sobolevEnergy hW ht hsym₀ hsym
  rw [inner_mulVecL_eq_setIntegral hF (hS.isMultiplier_energyMatrix ht),
    inner_eq_setIntegral_dotProduct hF, toField_inclusionVec] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [hS.sobolevEnergy_eq_setIntegral hF hs, toField_inclusionVec]

/-- **The integrated energy identity**: `E(t) - E(s) = ∫ₛᵗ (⟪W, K W⟫ + 2 ⟪W, L W⟫)` for all
`s, t ∈ [t₁, t₂]`, in the inner product of `L²_Λ`. -/
theorem sobolevEnergy_sub_eq_integral (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    (hW : IsSobolevCurve t₁ t₂ W) (hsym₀ : ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A0 t x).IsSymm)
    (hsym : ∀ j, ∀ t ∈ Ioo t₁ t₂, ∀ x, (S.A j t x).IsSymm) (hs : s ∈ Icc t₁ t₂)
    (ht : t ∈ Icc t₁ t₂) :
    S.sobolevEnergy t (inclusionVec N zero_le_one (W t)) -
        S.sobolevEnergy s (inclusionVec N zero_le_one (W s)) =
      ∫ r in s..t, (⟪inclusionVec N zero_le_one (W r),
          mulVecL (S.energyMatrix r) (inclusionVec N zero_le_one (W r))⟫_ℝ +
        2 * ⟪inclusionVec N zero_le_one (W r), S.sobolevSource t₁ t₂ W r⟫_ℝ) := by
  wlog hst : s ≤ t generalizing s t
  · rw [intervalIntegral.integral_symm, ← this ht hs (le_of_not_ge hst), neg_sub]
  have hI := Icc_subset_Icc hs.1 ht.2
  have hO := Ioo_subset_Ioo hs.1 ht.2
  have hE (r : ℝ) (hr : r ∈ Ioo s t) := hS.hasDerivAt_sobolevEnergy hW (hO hr)
    (hsym₀ r (hO hr)) fun j ↦ hsym j r (hO hr)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((hS.continuousOn_sobolevEnergy hW.contDiffOn.continuousOn).mono hI) hE ?_).symm
  -- The integrand is a derivative, hence measurable, and it is bounded.
  obtain ⟨κ, -, hκ⟩ := hS.exists_abs_dotProduct_energyMatrix_le
  have hbd : ContinuousOn (fun r ↦ κ * ‖inclusionVec N zero_le_one (W r)‖ ^ 2 +
      2 * (‖inclusionVec N zero_le_one (W r)‖ * ‖S.sobolevSource t₁ t₂ W r‖)) (Icc s t) :=
    ((continuousOn_const.mul (hW.contDiffOn.continuousOn.norm.pow 2)).add (continuousOn_const.mul
      (hW.contDiffOn.continuousOn.norm.mul (hS.continuousOn_sobolevSource hW).norm))).mono hI
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
  refine (hbd.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
    ((stronglyMeasurable_deriv fun r ↦ S.sobolevEnergy r
      (inclusionVec N zero_le_one (W r))).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ (hE r hr).deriv))
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  refine (abs_add_le _ _).trans (add_le_add
    (abs_inner_mulVecL_self_le (hS.isMultiplier_energyMatrix (hO hr))
      (.of_forall (hκ r (hO hr))) _) ?_)
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two

end LinearSystem.HasBoundedPeriodicCoeffs

/-! ### Scaling -/

omit [DiscreteTopology Λ] in
/-- Multiplying a linear system by a constant keeps the conditions on its coefficients. -/
theorem LinearSystem.HasBoundedPeriodicCoeffs.weight_const
    (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (c : ℝ) :
    (S.weight fun _ _ ↦ c).HasBoundedPeriodicCoeffs Λ t₁ t₂ := by
  have h₀ : (S.weight fun _ _ ↦ c).A0 = fun t x ↦ c • S.A0 t x :=
    funext₂ fun t x ↦ S.weight_A0 _ t x
  have h (j : Fin n) : (S.weight fun _ _ ↦ c).A j = fun t x ↦ c • S.A j t x :=
    funext₂ fun t x ↦ S.weight_A _ t x j
  have hB : (S.weight fun _ _ ↦ c).B = fun t x ↦ c • S.B t x :=
    funext₂ fun t x ↦ S.weight_B _ t x
  have hbd {M : Matrix (Fin N) (Fin N) ℝ} {C : ℝ} (hM : ∀ a b, |M a b| ≤ C) (a b : Fin N) :
      |(c • M) a b| ≤ |c| * C := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM a b) (abs_nonneg c)
  constructor <;> simp only [h₀, h, hB, matDt_const_smul, matDx_const_smul]
  · exact fun t ht ℓ hℓ ↦ (hS.periodic_A0 t ht ℓ hℓ).comp (c • ·)
  · exact fun j t ht ℓ hℓ ↦ (hS.periodic_A j t ht ℓ hℓ).comp (c • ·)
  · exact fun t ht ℓ hℓ ↦ (hS.periodic_B t ht ℓ hℓ).comp (c • ·)
  · exact hS.contDiffOn_A0.const_smul c
  · exact fun j ↦ (hS.continuousOn_A j).const_smul c
  · exact fun j t ht ↦ (hS.contDiff_A j t ht).const_smul c
  · exact hS.continuousOn_B.const_smul c
  · exact hS.exists_bound_A0.imp' (|c| * ·) fun _ h t ht x ↦ hbd (h t ht x)
  · exact fun j ↦ (hS.exists_bound_A j).imp' (|c| * ·) fun _ h t ht x ↦ hbd (h t ht x)
  · exact hS.exists_bound_B.imp' (|c| * ·) fun _ h t ht x ↦ hbd (h t ht x)
  · exact hS.exists_bound_matDt_A0.imp' (|c| * ·) fun _ h t ht x ↦ hbd (h t ht x)
  · exact fun j ↦ (hS.exists_bound_matDx_A j).imp' (|c| * ·) fun _ h t ht x ↦ hbd (h t ht x)

/-- Multiplying a linear system by the constant `c` multiplies its energy by `c`. -/
@[simp]
theorem LinearSystem.sobolevEnergy_weight_const (S : LinearSystem n N) (c t : ℝ)
    (w : sobolevSpaceVec Λ 0 N) :
    (S.weight fun _ _ ↦ c).sobolevEnergy t w = c * S.sobolevEnergy t w := by
  have h : (S.weight fun _ _ ↦ c).A0 t = fun x ↦ c • S.A0 t x := funext fun x ↦ S.weight_A0 _ t x
  rw [sobolevEnergy_def, sobolevEnergy_def, h, mulVecL_const_smul, _root_.smul_apply,
    real_inner_smul_right]

/-- Multiplying a linear system by the constant `c` multiplies `L W` by `c`. -/
@[simp]
theorem LinearSystem.sobolevSource_weight_const (S : LinearSystem n N) (c t₁ t₂ : ℝ)
    (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    (S.weight fun _ _ ↦ c).sobolevSource t₁ t₂ W t = c • S.sobolevSource t₁ t₂ W t := by
  have h₀ : (S.weight fun _ _ ↦ c).A0 t = fun x ↦ c • S.A0 t x := funext fun x ↦ S.weight_A0 _ t x
  have h (j : Fin n) : (S.weight fun _ _ ↦ c).A j t = fun x ↦ c • S.A j t x :=
    funext fun x ↦ S.weight_A _ t x j
  have hB : (S.weight fun _ _ ↦ c).B t = fun x ↦ c • S.B t x := funext fun x ↦ S.weight_B _ t x
  simp only [sobolevSource_def, sobolevApply_def, h₀, h, hB, mulVecL_const_smul, _root_.smul_apply,
    smul_add, Finset.smul_sum]

end TauCeti.SymmetricHyperbolic
