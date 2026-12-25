/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.TotallyRealBoundary.Holder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Localized `C^{1,α}` estimates up to a totally real boundary

Let `D` be the open unit disc, `E` a finite-dimensional complex normed space, `Λ` a maximal totally
real subspace of `E` and `0 < α < 1`. A disc `u ∈ C^{1,α}(D, E)` with boundary values in `Λ` is
determined by its Cauchy–Riemann derivative and its value at `1`, with an a priori estimate
(`TauCeti.IsMaximalTotallyReal.exists_norm_le_mul_norm_conjWirtingerDerivL_add`). This file
localizes the estimate, and then bends the boundary condition: near a point of a totally real
submanifold `R` of `E`, a map `v` with boundary values in `R` that solves

`v_s + i v_t = g`,  `z = s + i t`,

on a convex relatively open part `T ∩ D` of the disc has a derivative with Hölder constant `C m` on
a smaller part, if `v` stays within `m` of a point of `R`, `m` bounds `Dv` and, up to a constant,
`g` and its Hölder constant, and `m` is small
(`TauCeti.IsMaximalTotallyReal.exists_holderOnWith_fderiv_of_straightening`). In other words, a
bound on the first derivative of a solution gives equicontinuity of the first derivative, up to the
boundary. This is the elliptic input of rescaling arguments for holomorphic discs: the limit of
rescaled discs with `‖Dv‖ ≥ c` at a point still has a nonzero derivative there.

**The linear estimate.** Let `y` have boundary values in `Λ` and solve `y_s + i y_t = g + a (Dy)`
on `T ∩ D`, for a coefficient `a` of small norm. Let `χ` be a cutoff supported in `T`. Then
`W = χ y` belongs to `C^{1,α}(D, E)` and has boundary values in `Λ`, and
`W_s + i W_t = χ g + a (DW) + (terms in y and Dχ)`. The a priori estimate bounds `‖W‖` by the norm
of the right-hand side, in which `‖W‖` appears with the small factor `‖a‖`, and is absorbed. This
is where it matters that `‖W‖` is finite, so that `Dy` is assumed to be Hölder, without a bound.

**The change of coordinates.** Let `Φ` be a diffeomorphism near `0` with derivative the identity at
`0` that carries `Λ` to `R`. Then `y = Φ⁻¹ ∘ v` has boundary values in `Λ`, and since
`Dv = DΦ(y) ∘ Dy` is close to `Dy`, it solves an equation of the previous form, whose coefficient
is small because `DΦ(y)` is close to the identity.

## Main results

* `TauCeti.IsMaximalTotallyReal.exists_norm_le_mul_norm_conjWirtingerDerivL_add`: the a priori
  estimate on the whole disc.
* `TauCeti.IsMaximalTotallyReal.exists_holderOnWith_fderiv`: the localized estimate with boundary
  values in `Λ`.
* `TauCeti.IsMaximalTotallyReal.exists_holderOnWith_fderiv_of_straightening`: the localized
  estimate with boundary values in a set straightened by a change of coordinates.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Appendix B.4 (estimates up to a totally real boundary) and Appendix C
  (the boundary value problem on the disc).
-/

public section

noncomputable section

open Complex Filter Metric Set
open scoped ContDiff NNReal Topology

namespace TauCeti

open CkHolderSpaceOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ≥0}

section Cutoff

variable {χ : ℂ → ℝ} {T : Set ℂ} {y : ℂ → E} {X : ℝ≥0}

/-- A cutoff supported in `T` extends the product rule for `χ • y` from `T` to the whole disc. -/
private theorem hasFDerivAt_smul_of_tsupport_subset (hχ : ContDiff ℝ 1 χ) (hT : IsOpen T)
    (hχT : tsupport χ ⊆ T) (hy : ContDiffOn ℝ 1 y (T ∩ ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (fun x ↦ χ x • y x) (χ z • fderiv ℝ y z + (fderiv ℝ χ z).smulRight (y z)) z := by
  by_cases hzT : z ∈ T
  · exact (hχ.differentiable one_ne_zero z).hasFDerivAt.smul ((hy.contDiffAt
      ((hT.inter isOpen_ball).mem_nhds ⟨hzT, hz⟩)).differentiableAt one_ne_zero).hasFDerivAt
  · have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hzT (hχT h)
    rw [h0.fderiv_eq, h0.eq_of_nhds]
    simpa using (hasFDerivAt_const (0 : E) z).congr_of_eventuallyEq
      (h0.mono fun x hx ↦ by simp [hx])

/-- The bounds on a cutoff `χ` supported in `T` that enter the estimates below. -/
private structure IsHolderCutoff (α : ℝ≥0) (χ : ℂ → ℝ) (T : Set ℂ) (X : ℝ≥0) : Prop where
  isOpen : IsOpen T
  contDiff : ContDiff ℝ 1 χ
  tsupport_subset : tsupport χ ⊆ T
  norm_le : ∀ z, ‖χ z‖ ≤ X
  norm_fderiv_le : ∀ z, ‖fderiv ℝ χ z‖ ≤ X
  holderWith : HolderWith X α fun z : unitBallOpens ℂ ↦ χ z
  holderWith_fderiv : HolderWith X α fun z : unitBallOpens ℂ ↦ fderiv ℝ χ z

private theorem IsHolderCutoff.eq_zero (hχ : IsHolderCutoff α χ T X) {z : ℂ} (hz : z ∉ T) :
    χ z = 0 ∧ fderiv ℝ χ z = 0 := by
  have h0 : χ =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hχ.tsupport_subset h)
  exact ⟨h0.eq_of_nhds, by simp [h0.fderiv_eq]⟩

/-- The set of points of the open disc lying in `T`, as a subset of the disc. -/
private abbrev discPart (T : Set ℂ) : Set (unitBallOpens ℂ) := {z | (z : ℂ) ∈ T}

variable {m Ky Kd : ℝ≥0}

/-- The Hölder bound and the bound of the zero-order term `dχ ⊗ y` of the derivative of `χ • y`. -/
private theorem holderWith_smulRight (hχ : IsHolderCutoff α χ T X)
    (hyb : ∀ z ∈ discPart T, ‖y z‖ ≤ m)
    (hyH : HolderOnWith Ky α (fun z : unitBallOpens ℂ ↦ y z) (discPart T)) :
    HolderWith (m * X + X * Ky) α
        (fun z : unitBallOpens ℂ ↦ (fderiv ℝ χ z).smulRight (y z)) ∧
      ∀ z : unitBallOpens ℂ, ‖(fderiv ℝ χ z).smulRight (y z)‖ ≤ X * m := by
  constructor
  · have h := (StrongDual.smulRightL ℝ ℂ E).flip.holderWith_comp₂_of_eq_zero hyH
      hχ.holderWith_fderiv hyb (fun z _ ↦ hχ.norm_fderiv_le z) fun z hz ↦ (hχ.eq_zero hz).2
    refine h.mono (mul_le_of_le_one_left zero_le ?_)
    rw [ContinuousLinearMap.opNNNorm_flip]
    exact ContinuousLinearMap.norm_smulRightL_le
  · intro z
    by_cases hz : (z : ℂ) ∈ T
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hχ.norm_fderiv_le z) (hyb z hz) (norm_nonneg _) X.coe_nonneg
    · rw [(hχ.eq_zero hz).2]
      simp only [ContinuousLinearMap.zero_smulRight, norm_zero]
      positivity

/-- The product of a cutoff supported in `T` with a function given on the part of the disc in `T`,
with bounded and Hölder derivative there, is an element of `C^{1,α}(D, E)`. -/
private theorem exists_eq_smul (hχ : IsHolderCutoff α χ T X)
    (hy : ContDiffOn ℝ 1 y (T ∩ ball 0 1)) (hyb : ∀ z ∈ discPart T, ‖y z‖ ≤ m)
    (hyH : HolderOnWith Ky α (fun z : unitBallOpens ℂ ↦ y z) (discPart T))
    (hyd : ∀ z ∈ discPart T, ‖fderiv ℝ y z‖ ≤ m)
    (hydH : HolderOnWith Kd α (fun z : unitBallOpens ℂ ↦ fderiv ℝ y z) (discPart T)) :
    ∃ W : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E, (∀ z, W z = χ z • y z) ∧
      ∀ z : unitBallOpens ℂ,
        fderiv ℝ W.extend z = χ z • fderiv ℝ y z + (fderiv ℝ χ z).smulRight (y z) := by
  have hD (z : unitBallOpens ℂ) := (hasFDerivAt_smul_of_tsupport_subset hχ.contDiff hχ.isOpen
    hχ.tsupport_subset hy (mem_unitBallOpens_iff_mem_ball.1 z.property)).fderiv
  obtain ⟨hSH, hSb⟩ := holderWith_smulRight hχ hyb hyH
  have hPH := HolderWith.smul_of_eq_zero hχ.holderWith hydH (fun z ↦ hχ.norm_le z) hyd
    fun z hz ↦ (hχ.eq_zero hz).1
  have hPb (z : unitBallOpens ℂ) : ‖χ z • fderiv ℝ y z‖ ≤ X * m := by
    by_cases hz : (z : ℂ) ∈ T
    · rw [norm_smul]
      exact mul_le_mul (hχ.norm_le z) (hyd z hz) (norm_nonneg _) X.coe_nonneg
    · rw [(hχ.eq_zero hz).1, zero_smul, norm_zero]
      positivity
  let W : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E := ofContDiffOn (fun x ↦ χ x • y x)
    (by
      rw [coe_unitBallOpens]
      exact_mod_cast contDiffOn_smul_of_tsupport_subset hχ.contDiff.contDiffOn
        (hy.mono (inter_comm _ _).subset) hχ.isOpen hχ.tsupport_subset)
    (fun i hi ↦ by
      interval_cases i
      · refine ⟨X * m, fun z ↦ ?_⟩
        rw [_root_.norm_iteratedFDeriv_zero]
        by_cases hz : (z : ℂ) ∈ T
        · rw [norm_smul]
          exact mul_le_mul (hχ.norm_le z) (hyb z hz) (norm_nonneg _) X.coe_nonneg
        · rw [(hχ.eq_zero hz).1, zero_smul, norm_zero]
          positivity
      · refine ⟨X * m + X * m, fun z ↦ ?_⟩
        rw [_root_.norm_iteratedFDeriv_one, hD]
        exact (norm_add_le _ _).trans (add_le_add (hPb z) (hSb z)))
    (by
      have h : HolderOnWith (X * Kd + m * X + (m * X + X * Ky)) α
          (iteratedFDeriv ℝ 1 fun x ↦ χ x • y x) (unitBallOpens ℂ) := by
        rw [holderOnWith_iteratedFDeriv_one_iff]
        refine HolderWith.restrict_iff.1 ?_
        have h := hPH.add hSH
        refine (congrArg (HolderWith _ α) (funext fun z ↦ ?_)).mp h
        simp [hD z]
      exact h.holderWith.memHolder)
  have hW (z : unitBallOpens ℂ) : W z = χ z • y z := ofContDiffOn_apply _ _ _ _ z
  refine ⟨W, hW, fun z ↦ ?_⟩
  rw [← hD z]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(unitBallOpens ℂ).isOpen.mem_nhds z.property] with x hx
  rw [extend_apply_of_mem _ hx, hW]

end Cutoff

/-- The operator `A ↦ A 1 + i A i` on real-linear maps `ℂ → E`: the Cauchy–Riemann operator
`u_s + i u_t` in terms of the derivative. -/
private def crL : (ℂ →L[ℝ] E) →L[ℝ] E :=
  ContinuousLinearMap.apply ℝ E 1 + (I • ContinuousLinearMap.id ℝ E) ∘L
    ContinuousLinearMap.apply ℝ E I

private theorem crL_apply (A : ℂ →L[ℝ] E) : crL A = A 1 + I • A I := (rfl)

private theorem norm_crL_apply_le (A : ℂ →L[ℝ] E) : ‖crL A‖ ≤ 2 * ‖A‖ := by
  have h1 := A.le_opNorm 1
  have h2 := A.le_opNorm I
  rw [norm_one, mul_one] at h1
  rw [norm_I, mul_one] at h2
  rw [crL_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul]
  linarith

/-- **The a priori estimate.** The norm of an element of `X_Λ` is controlled by its
Cauchy–Riemann derivative and its value at `1`. -/
theorem IsMaximalTotallyReal.exists_norm_le_mul_norm_conjWirtingerDerivL_add [CompleteSpace E]
    {Λ : Submodule ℝ E}
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) Λ)
    [FiniteDimensional ℂ E] (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ u ∈ totallyRealBoundarySubspace Λ α,
      ‖u‖ ≤ C * (‖conjWirtingerDerivL α (unitBallOpens ℂ) E u‖ + ‖u.closureExtend 1‖) := by
  let e := hΛ.totallyRealBoundaryEvalEquiv hα0 hα1
  refine ⟨‖e.symm.toContinuousLinearMap‖₊ + 1, by positivity, fun u hu ↦ ?_⟩
  have h := e.symm.toContinuousLinearMap.le_opNorm (e ⟨u, hu⟩)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  have h1 : ‖e ⟨u, hu⟩‖ ≤
      ‖conjWirtingerDerivL α (unitBallOpens ℂ) E u‖ + ‖u.closureExtend 1‖ := by
    refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · rw [IsMaximalTotallyReal.totallyRealBoundaryEvalEquiv_apply_fst]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [← Submodule.norm_coe, IsMaximalTotallyReal.coe_totallyRealBoundaryEvalEquiv_apply_snd]
      exact le_add_of_nonneg_left (norm_nonneg _)
  refine h.trans (mul_le_mul ?_ h1 (norm_nonneg _) (by positivity))
  push_cast
  linarith

section Estimate

variable {χ : ℂ → ℝ} {T : Set ℂ} {y g : ℂ → E} {a : ℂ → (ℂ →L[ℝ] E) →L[ℝ] E}
  {X m ε M : ℝ≥0} {W : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E}

/-- On an element of `C^{1,α}`, the derivative has Hölder constant at most the norm. -/
private theorem holderWith_fderiv_extend (W : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) :
    HolderWith ‖W‖₊ α fun z : unitBallOpens ℂ ↦ fderiv ℝ W.extend z :=
  (holderOnWith_iteratedFDeriv_one_iff.1 (W.holderOnWith_iteratedFDeriv_extend.mono_const
    (show _ ≤ ‖W‖₊ from W.nnHolderNorm_iteratedFDeriv_le))).holderWith

/-- Applying a family of continuous linear maps, bounded and Hölder on `s`, to a Hölder function
that vanishes off `s`. -/
private theorem holderWith_clm_apply_of_eq_zero {Z F G : Type*} [PseudoMetricSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Kf Kg Mf Mg : ℝ≥0} {f : Z → F →L[ℝ] G} {h : Z → F} {s : Set Z} (hf : HolderOnWith Kf α f s)
    (hh : HolderWith Kg α h) (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hhb : ∀ x ∈ s, ‖h x‖ ≤ Mg)
    (hh0 : ∀ x ∉ s, h x = 0) :
    HolderWith (Mf * Kg + Mg * Kf) α fun x ↦ f x (h x) :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).holderWith_comp₂_of_eq_zero hf hh hfb hhb hh0).mono
    (mul_le_of_le_one_left zero_le ContinuousLinearMap.norm_id_le)

/-- The Cauchy–Riemann operator of `W = χ • y`, if `y_s + i y_t = g + a (Dy)` where `χ` does not
vanish. -/
private theorem two_smul_conjWirtingerDerivL_apply_of_eq_smul (hχ : IsHolderCutoff α χ T X)
    (hW : ∀ z : unitBallOpens ℂ,
      fderiv ℝ W.extend z = χ z • fderiv ℝ y z + (fderiv ℝ χ z).smulRight (y z))
    (heq : ∀ z ∈ discPart T, fderiv ℝ y z 1 + I • fderiv ℝ y z I = g z + a z (fderiv ℝ y z))
    (z : unitBallOpens ℂ) :
    ((2 : ℝ) • conjWirtingerDerivL α (unitBallOpens ℂ) E W) z =
      χ z • g z + a z (χ z • fderiv ℝ y z) + crL ((fderiv ℝ χ z).smulRight (y z)) := by
  rw [HolderSpace.smul_apply, conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_extend,
    conjWirtingerDeriv_apply_one_eq_of_fderiv_one_add_I_smul_fderiv_I_eq rfl, ← crL_apply, hW,
    ← Complex.coe_smul, smul_smul, ofReal_ofNat, mul_inv_cancel₀ two_ne_zero, one_smul, map_add]
  congr 1
  by_cases hz : (z : ℂ) ∈ T
  · rw [map_smul, crL_apply, heq z hz, smul_add, ← map_smul]
  · rw [(hχ.eq_zero hz).1]
    simp

/-- Multiplication by a cutoff supported in `T` extends a bound on `T` to the whole disc. -/
private theorem norm_smul_le_of_isHolderCutoff (hχ : IsHolderCutoff α χ T X) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} (hf : ∀ z ∈ discPart T, ‖f z‖ ≤ m)
    (z : unitBallOpens ℂ) : ‖χ z • f z‖ ≤ X * m := by
  by_cases hz : (z : ℂ) ∈ T
  · rw [norm_smul]
    exact mul_le_mul (hχ.norm_le z) (hf z hz) (norm_nonneg _) X.coe_nonneg
  · rw [(hχ.eq_zero hz).1, zero_smul, norm_zero]
    positivity

/-- If `y_s + i y_t = g + a (Dy)` on the part of the disc in `T`, with a coefficient `a` of norm at
most `ε`, then the Cauchy–Riemann derivative of `W = χ • y` is bounded by `ε ‖W‖`, up to terms that
only involve the bound `m` on `y`, `Dy` and `g`: the derivative of `y` enters through
`χ • Dy = DW - dχ ⊗ y`. -/
private theorem norm_conjWirtingerDerivL_le_of_eq_smul (hχ : IsHolderCutoff α χ T X)
    (hyb : ∀ z ∈ discPart T, ‖y z‖ ≤ m)
    (hyH : HolderOnWith (3 * m) α (fun z : unitBallOpens ℂ ↦ y z) (discPart T))
    (hyd : ∀ z ∈ discPart T, ‖fderiv ℝ y z‖ ≤ m)
    (hW : ∀ z : unitBallOpens ℂ,
      fderiv ℝ W.extend z = χ z • fderiv ℝ y z + (fderiv ℝ χ z).smulRight (y z))
    (hab : ∀ z ∈ discPart T, ‖a z‖ ≤ ε)
    (haH : HolderOnWith M α (fun z : unitBallOpens ℂ ↦ a z) (discPart T))
    (hgb : ∀ z ∈ discPart T, ‖g z‖ ≤ m)
    (hgH : HolderOnWith m α (fun z : unitBallOpens ℂ ↦ g z) (discPart T))
    (heq : ∀ z ∈ discPart T, fderiv ℝ y z 1 + I • fderiv ℝ y z I = g z + a z (fderiv ℝ y z)) :
    ‖conjWirtingerDerivL α (unitBallOpens ℂ) E W‖ ≤ ε * ‖W‖ + X * (13 + 5 * ε + M) * m := by
  obtain ⟨hSH, hSb⟩ := holderWith_smulRight hχ hyb hyH
  set S : unitBallOpens ℂ → ℂ →L[ℝ] E := fun z ↦ (fderiv ℝ χ z).smulRight (y z)
  set P : unitBallOpens ℂ → ℂ →L[ℝ] E := fun z ↦ χ z • fderiv ℝ y z
  have hP0 (z : unitBallOpens ℂ) (hz : z ∉ discPart T) : P z = 0 := by
    simp [P, (hχ.eq_zero hz).1]
  have hPb (z : unitBallOpens ℂ) : ‖P z‖ ≤ (X * m : ℝ≥0) := by
    exact_mod_cast norm_smul_le_of_isHolderCutoff hχ hyd z
  have hPH : HolderWith (‖W‖₊ + (m * X + X * (3 * m))) α P := by
    have h := holderOnWith_univ.1
      (((holderWith_fderiv_extend W).holderOnWith univ).sub (hSH.holderOnWith univ))
    refine (congrArg (HolderWith _ α) (funext fun z ↦ ?_)).mp h
    simp [hW z, S, P]
  -- The three contributions to `W_s + i W_t`.
  have hgχ := HolderWith.smul_of_eq_zero hχ.holderWith hgH (fun z ↦ hχ.norm_le z) hgb
    fun z hz ↦ (hχ.eq_zero hz).1
  have haP := holderWith_clm_apply_of_eq_zero haH hPH hab (fun z _ ↦ hPb z) hP0
  have hS := (crL (E := E)).holderWith_comp hSH
  have hR (z : unitBallOpens ℂ) : ((2 : ℝ) • conjWirtingerDerivL α (unitBallOpens ℂ) E W) z =
      χ z • g z + a z (P z) + crL (S z) :=
    two_smul_conjWirtingerDerivL_apply_of_eq_smul hχ hW heq z
  have hcr : ‖crL (E := E)‖₊ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_crL_apply_le
  have hK := (hgχ.add haP).add (hS.mono (mul_le_mul_left hcr _))
  have hb (z : unitBallOpens ℂ) :
      ‖χ z • g z + a z (P z) + crL (S z)‖ ≤ X * m + ε * (X * m) + 2 * (X * m) := by
    refine norm_add₃_le.trans (add_le_add_three ?_ ?_ ?_)
    · exact norm_smul_le_of_isHolderCutoff hχ hgb z
    · by_cases hz : (z : ℂ) ∈ T
      · exact (a z).le_of_opNorm_le_of_le (hab z hz) (by simpa using hPb z)
      · rw [hP0 z hz, map_zero, norm_zero]
        positivity
    · exact (norm_crL_apply_le _).trans (by gcongr; exact hSb z)
  have h := HolderSpace.norm_le_of_norm_le_of_holderWith
    (f := (2 : ℝ) • conjWirtingerDerivL α (unitBallOpens ℂ) E W)
    (M := X * m + ε * (X * m) + 2 * (X * m)) (by positivity)
    (fun z ↦ by rw [hR]; exact hb z) ((congrArg (HolderWith _ α) (funext hR)).mpr hK)
  rw [norm_smul, Real.norm_two] at h
  push_cast [coe_nnNorm] at h
  have : (0 : ℝ) ≤ X * m * ε := by positivity
  have : (0 : ℝ) ≤ ε * ‖W‖ := by positivity
  have : (0 : ℝ) ≤ X * m * M := by positivity
  have : (0 : ℝ) ≤ X * m := by positivity
  nlinarith [norm_nonneg (conjWirtingerDerivL α (unitBallOpens ℂ) E W)]

/-- The boundary values of `W = χ • y` lie in `Λ` if those of `y` in `T` do, and are bounded like
`y` itself. -/
private theorem closureExtend_mem_and_norm_le_of_eq_smul [CompleteSpace E] {Λ : Submodule ℝ E}
    (hχ : IsHolderCutoff α χ T X) (hyb : ∀ z ∈ discPart T, ‖y z‖ ≤ m)
    (hW : ∀ z : unitBallOpens ℂ, W z = χ z • y z)
    (hyΛ : ∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ Λ, Tendsto y (𝓝[ball 0 1] w) (𝓝 l)) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : W.closureExtend w ∈ Λ ∧ ‖W.closureExtend w‖ ≤ X * m := by
  have hwc : w ∈ closure (unitBallOpens ℂ : Set ℂ) :=
    closure_unitBallOpens ℂ ▸ sphere_subset_closedBall hw
  have : (𝓝[(unitBallOpens ℂ : Set ℂ)] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwc
  have hlim : Tendsto (fun z ↦ χ z • y z) (𝓝[(unitBallOpens ℂ : Set ℂ)] w)
      (𝓝 (W.closureExtend w)) :=
    (tendsto_closureExtend (convex_unitBallOpens ℂ) W hwc).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz; rw [extend_apply_of_mem _ hz, hW])
  refine ⟨?_, le_of_tendsto hlim.norm ?_⟩
  · by_cases hwT : w ∈ T
    · obtain ⟨l, hl, hyl⟩ := hyΛ w ⟨hwT, hw⟩
      rw [← coe_unitBallOpens] at hyl
      rw [tendsto_nhds_unique hlim ((hχ.contDiff.continuous.tendsto w).mono_left
        nhdsWithin_le_nhds |>.smul hyl)]
      exact Λ.smul_mem _ hl
    · have h0 : χ =ᶠ[𝓝 w] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hwT (hχ.tsupport_subset h)
      rw [tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : E)) |>.congr'
        (by filter_upwards [nhdsWithin_le_nhds h0] with z hz; simp [hz]))]
      exact Λ.zero_mem
  · filter_upwards [self_mem_nhdsWithin] with z hz
    by_cases hzT : z ∈ T
    · rw [norm_smul]
      exact mul_le_mul (hχ.norm_le z) (hyb ⟨z, hz⟩ hzT) (norm_nonneg _) X.coe_nonneg
    · rw [(hχ.eq_zero hzT).1, zero_smul, norm_zero]
      positivity

/-- A `C²` function with compact support has all the bounds in `IsHolderCutoff`. -/
private theorem exists_isHolderCutoff (hα1 : α ≤ 1) (hT : IsOpen T) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) (hχT : tsupport χ ⊆ T) :
    ∃ X, IsHolderCutoff α χ T X := by
  have hd : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hc1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨C₀, h₀⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨C₁, h₁⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hd.continuous
  obtain ⟨L₀, hL₀⟩ := hc1.lipschitzWith_of_hasCompactSupport hχc one_ne_zero
  obtain ⟨L₁, hL₁⟩ := hd.lipschitzWith_of_hasCompactSupport (hχc.fderiv (𝕜 := ℝ)) one_ne_zero
  have h₀' (z : ℂ) : ‖χ z‖ ≤ C₀.toNNReal := (h₀ z).trans (Real.le_coe_toNNReal _)
  have h₁' (z : ℂ) : ‖fderiv ℝ χ z‖ ≤ C₁.toNNReal := (h₁ z).trans (Real.le_coe_toNNReal _)
  have H₀ := (hL₀.lipschitzOnWith (s := (unitBallOpens ℂ : Set ℂ))).holderOnWith_of_norm_le
    (fun z _ ↦ h₀' z) hα1
  have H₁ := (hL₁.lipschitzOnWith (s := (unitBallOpens ℂ : Set ℂ))).holderOnWith_of_norm_le
    (fun z _ ↦ h₁' z) hα1
  refine ⟨(L₀ + 2 * C₀.toNNReal) + (L₁ + 2 * C₁.toNNReal), hT, hc1, hχT, fun z ↦ (h₀' z).trans ?_,
    fun z ↦ (h₁' z).trans ?_, H₀.holderWith.mono le_self_add, H₁.holderWith.mono le_add_self⟩ <;>
  · push_cast
    have := L₀.coe_nonneg
    have := L₁.coe_nonneg
    have := C₀.toNNReal.coe_nonneg
    have := C₁.toNNReal.coe_nonneg
    linarith

/-- **The localized `C^{1,α}` estimate up to a totally real boundary.** Let `Λ` be a maximal totally
real subspace of `E`. There is `ε > 0` with the following property. Let `S` be a compact subset of
an open convex set `T`, and let `y` be a map on `T ∩ D` with boundary values on `T ∩ ∂D` in `Λ` that
solves

`y_s + i y_t = g + a (Dy)`

there, for a coefficient `a` of norm at most `ε`. If `y`, `Dy` and `g`, together with the Hölder
constant of `g`, are bounded by `m` on `T ∩ D`, then `Dy` has Hölder constant at most `C m` on
`S ∩ D`. The constant `C` depends only on `Λ`, `S`, `T` and a Hölder constant `M` of `a`. That `Dy`
is Hölder on `T ∩ D` is a hypothesis, but its Hölder constant there does not enter the estimate. -/
theorem IsMaximalTotallyReal.exists_holderOnWith_fderiv [FiniteDimensional ℂ E]
    [CompleteSpace E] {Λ : Submodule ℝ E}
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) Λ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ ⦃S T : Set ℂ⦄, IsCompact S → IsOpen T → Convex ℝ T → S ⊆ T →
      ∀ M : ℝ≥0, ∃ C : ℝ≥0,
      ∀ ⦃m : ℝ≥0⦄ ⦃y g : ℂ → E⦄ ⦃a : ℂ → (ℂ →L[ℝ] E) →L[ℝ] E⦄,
        ContDiffOn ℝ 1 y (T ∩ ball 0 1) → (∃ K, HolderOnWith K α (fderiv ℝ y) (T ∩ ball 0 1)) →
        (∀ z ∈ T ∩ ball 0 1, ‖y z‖ ≤ m ∧ ‖fderiv ℝ y z‖ ≤ m ∧ ‖g z‖ ≤ m ∧ ‖a z‖ ≤ ε) →
        HolderOnWith M α a (T ∩ ball 0 1) → HolderOnWith m α g (T ∩ ball 0 1) →
        (∀ z ∈ T ∩ ball 0 1,
          fderiv ℝ y z 1 + I • fderiv ℝ y z I = g z + a z (fderiv ℝ y z)) →
        (∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ Λ, Tendsto y (𝓝[ball 0 1] w) (𝓝 l)) →
        HolderOnWith (C * m) α (fderiv ℝ y) (S ∩ ball 0 1) := by
  obtain ⟨C, hC, hest⟩ := hΛ.exists_norm_le_mul_norm_conjWirtingerDerivL_add hα0 hα1
  refine ⟨(2 * C)⁻¹, by positivity, fun S T hS hT hTc hST M ↦ ?_⟩
  obtain ⟨χ, hχ, -, hχ1, hχc, hχT⟩ := hS.exists_contDiff_cutoff_eventuallyEq_one hT hST
  obtain ⟨X, hX⟩ := exists_isHolderCutoff hα1.le hT
    (hχ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hχc hχT
  refine ⟨2 * C * (X * (14 + 5 * (2 * C)⁻¹ + M)), ?_⟩
  rintro m y g a hy ⟨K, hK⟩ hb haH hgH heq hyΛ
  have hsub {z : unitBallOpens ℂ} (hz : z ∈ discPart T) : (z : ℂ) ∈ T ∩ ball 0 1 :=
    ⟨hz, mem_unitBallOpens_iff_mem_ball.1 z.property⟩
  have hyL : LipschitzOnWith m y (T ∩ ball 0 1) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun z hz ↦ (hy.contDiffAt ((hT.inter isOpen_ball).mem_nhds hz)).differentiableAt
        one_ne_zero) (fun z hz ↦ (hb z hz).2.1) (hTc.inter (convex_ball 0 1))
  have hyH : HolderOnWith (3 * m) α y (T ∩ ball 0 1) :=
    (hyL.holderOnWith_of_norm_le (fun z hz ↦ (hb z hz).1) hα1.le).mono_const
      (le_of_eq (by ring))
  -- Restrict the Hölder bounds to the subtype of points of the disc.
  have hr {G : Type _} [PseudoEMetricSpace G] {f : ℂ → G} {A : ℝ≥0}
      (hf : HolderOnWith A α f (T ∩ ball 0 1)) :
      HolderOnWith A α (fun z : unitBallOpens ℂ ↦ f z) (discPart T) :=
    fun z hz w hw ↦ hf z (hsub hz) w (hsub hw)
  obtain ⟨W, hW, hWd⟩ := exists_eq_smul hX hy (fun z hz ↦ (hb z (hsub hz)).1) (hr hyH)
    (fun z hz ↦ (hb z (hsub hz)).2.1) (hr hK)
  have hbd {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :=
    closureExtend_mem_and_norm_le_of_eq_smul hX (fun z hz ↦ (hb z (hsub hz)).1) hW hyΛ hw
  have h1 := norm_conjWirtingerDerivL_le_of_eq_smul hX (fun z hz ↦ (hb z (hsub hz)).1) (hr hyH)
    (fun z hz ↦ (hb z (hsub hz)).2.1) hWd (fun z hz ↦ (hb z (hsub hz)).2.2.2) (hr haH)
    (fun z hz ↦ (hb z (hsub hz)).2.2.1) (hr hgH) fun z hz ↦ heq z (hsub hz)
  have h2 := (hest W (mem_totallyRealBoundarySubspace_iff.2 fun w hw ↦ (hbd hw).1)).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 (hbd (by simp : (1 : ℂ) ∈ sphere 0 1)).2)
      C.coe_nonneg)
  have hC' : (C : ℝ) * (((2 * C)⁻¹ : ℝ≥0) * ‖W‖) = ‖W‖ / 2 := by
    push_cast
    field_simp
  have hWn : ‖W‖₊ ≤ 2 * C * (X * (14 + 5 * (2 * C)⁻¹ + M)) * m := by
    rw [← NNReal.coe_le_coe]
    push_cast at h2 hC' ⊢
    linear_combination 2 * h2 + 2 * hC'
  -- `W` agrees with `y` near `S ∩ D`.
  have hyW : EqOn (fderiv ℝ y) (fderiv ℝ W.extend) (S ∩ ball 0 1) := fun z hz ↦ by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hχ1 z hz.1, isOpen_ball.mem_nhds hz.2] with x hx hxD
    rw [extend_apply_of_mem _ (mem_unitBallOpens_iff_mem_ball.2 hxD), hW, hx, one_smul]
  refine HolderOnWith.congr (f := fderiv ℝ W.extend) (fun z hz w hw ↦ ?_) hyW.symm
  exact ((holderWith_fderiv_extend W).mono hWn)
    ⟨z, mem_unitBallOpens_iff_mem_ball.2 hz.2⟩ ⟨w, mem_unitBallOpens_iff_mem_ball.2 hw.2⟩

end Estimate

/-! ### Straightened boundary conditions -/

section Straightening

/-- The coefficient that a change of coordinates with derivative `B` contributes to the
Cauchy–Riemann operator. -/
private def straighteningCoeff (B : E →L[ℝ] E) : (ℂ →L[ℝ] E) →L[ℝ] E :=
  crL ∘L ContinuousLinearMap.compL ℝ ℂ E E (.id ℝ E - B)

private theorem straighteningCoeff_apply (B : E →L[ℝ] E) (A : ℂ →L[ℝ] E) :
    straighteningCoeff B A = crL A - crL (B ∘L A) := by
  simp [straighteningCoeff]

private theorem norm_straighteningCoeff_sub_le (B B' : E →L[ℝ] E) :
    ‖straighteningCoeff B - straighteningCoeff B'‖ ≤ 2 * ‖B - B'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A ↦ ?_
  rw [sub_apply, straighteningCoeff_apply, straighteningCoeff_apply, sub_sub_sub_cancel_left,
    ← map_sub, ← ContinuousLinearMap.sub_comp, norm_sub_rev B B']
  refine (norm_crL_apply_le _).trans ?_
  rw [mul_assoc]
  gcongr
  exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem norm_straighteningCoeff_le (B : E →L[ℝ] E) :
    ‖straighteningCoeff B‖ ≤ 2 * ‖B - .id ℝ E‖ := by
  have h : straighteningCoeff (.id ℝ E) = 0 := by
    ext A
    simp [straighteningCoeff_apply]
  simpa [h] using norm_straighteningCoeff_sub_le B (.id ℝ E)

/-- Near a point where `f` is of class `C²`, it is differentiable with Lipschitz derivative. -/
private theorem exists_eventually_lipschitzOnWith_fderiv {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith L (fderiv ℝ f) t ∧ ∀ z ∈ t, ContDiffAt ℝ 1 f z := by
  obtain ⟨L, t, ht, hL⟩ :=
    ContDiffAt.exists_lipschitzOnWith (hf.fderiv_right (m := 1) (by norm_num))
  have h1 := (hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  exact ⟨L, t ∩ {z | ContDiffAt ℝ 1 f z}, inter_mem ht h1, hL.mono inter_subset_left,
    fun z hz ↦ hz.2⟩

/-- On the ball of radius `r` around `Φ 0`, the change of coordinates `Φ`, with inverse `Ψ`, carries
`Λ` onto `R`, has derivative `ε`-close to the identity, and has all the bounds of a `C²` map with
constant `L`. -/
private structure IsStraightening (Φ Ψ : E → E) (R Λ : Set E) (r ε : ℝ) (L : ℝ≥0) : Prop where
  right_inv : ∀ x ∈ ball (Φ 0) r, Φ (Ψ x) = x
  mem : ∀ x ∈ ball (Φ 0) r, x ∈ R → Ψ x ∈ Λ
  contDiffAt : ∀ x ∈ ball (Φ 0) r, ContDiffAt ℝ 1 Ψ x
  differentiableAt : ∀ x ∈ ball (Φ 0) r, DifferentiableAt ℝ Φ (Ψ x)
  norm_fderiv_le : ∀ x ∈ ball (Φ 0) r, ‖fderiv ℝ Ψ x‖ ≤ L
  norm_fderiv_sub_le : ∀ x ∈ ball (Φ 0) r, ‖fderiv ℝ Φ (Ψ x) - .id ℝ E‖ ≤ ε
  lipschitzOnWith_fderiv : LipschitzOnWith L (fderiv ℝ Ψ) (ball (Φ 0) r)
  dist_fderiv_le : ∀ x ∈ ball (Φ 0) r, ∀ x' ∈ ball (Φ 0) r,
    dist (fderiv ℝ Φ (Ψ x)) (fderiv ℝ Φ (Ψ x')) ≤ L * dist (Ψ x) (Ψ x')

private theorem exists_isStraightening {Φ Ψ : E → E} {R Λ : Set E}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦD : HasFDerivAt Φ (.id ℝ E) 0) (hΨ : ContDiffAt ℝ 2 Ψ (Φ 0))
    (hΨ0 : Ψ (Φ 0) = 0) (hΦΨ : ∀ᶠ x in 𝓝 (Φ 0), Φ (Ψ x) = x)
    (hR : ∀ᶠ x in 𝓝 (Φ 0), x ∈ R → Ψ x ∈ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ L : ℝ≥0, IsStraightening Φ Ψ R Λ r ε L := by
  obtain ⟨L₁, t₁, ht₁, hL₁, hd₁⟩ := exists_eventually_lipschitzOnWith_fderiv hΦ
  obtain ⟨L₂, t₂, ht₂, hL₂, hd₂⟩ := exists_eventually_lipschitzOnWith_fderiv hΨ
  have hΨt : Tendsto Ψ (𝓝 (Φ 0)) (𝓝 0) := by simpa [hΨ0] using hΨ.continuousAt.tendsto
  have hcΨ : ContinuousAt (fderiv ℝ Ψ) (Φ 0) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hcΦ : Tendsto (fun x ↦ fderiv ℝ Φ (Ψ x)) (𝓝 (Φ 0)) (𝓝 (.id ℝ E)) := by
    have h := (hΦ.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto
    rw [hΦD.fderiv] at h
    exact h.comp hΨt
  have h₁ := hcΨ.norm.eventually_le_const
    (show ‖fderiv ℝ Ψ (Φ 0)‖ < ‖fderiv ℝ Ψ (Φ 0)‖₊ + 1 by simp)
  have h₂ : ∀ᶠ x in 𝓝 (Φ 0), ‖fderiv ℝ Φ (Ψ x) - .id ℝ E‖ ≤ ε :=
    (hcΦ.eventually (closedBall_mem_nhds _ hε)).mono fun x hx ↦ by
      rwa [← dist_eq_norm]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hΦΨ.and (hR.and (h₁.and (h₂.and
      ((show ∀ᶠ x in 𝓝 (Φ 0), x ∈ t₂ from ht₂).and (hΨt.eventually_mem ht₁))))))
  have hle : L₁ ≤ L₁ + L₂ + (‖fderiv ℝ Ψ (Φ 0)‖₊ + 1) := le_self_add.trans le_self_add
  have hle' : L₂ ≤ L₁ + L₂ + (‖fderiv ℝ Ψ (Φ 0)‖₊ + 1) := le_add_self.trans le_self_add
  have ht {x : E} (hx : x ∈ ball (Φ 0) r) := (h x hx).2.2.2.2
  exact ⟨r, hr, L₁ + L₂ + (‖fderiv ℝ Ψ (Φ 0)‖₊ + 1), fun x hx ↦ (h x hx).1,
    fun x hx ↦ (h x hx).2.1, fun x hx ↦ hd₂ x (ht hx).1,
    fun x hx ↦ (hd₁ _ (ht hx).2).differentiableAt one_ne_zero,
    fun x hx ↦ (h x hx).2.2.1.trans (by exact_mod_cast le_add_self),
    fun x hx ↦ (h x hx).2.2.2.1, (hL₂.mono fun x hx ↦ (ht hx).1).weaken hle',
    fun x hx x' hx' ↦ (hL₁.weaken hle).dist_le_mul _ (ht hx).2 _ (ht hx').2⟩

/-- The chain rule for `y = Ψ ∘ v - c`, where `Φ` is a left inverse of `Ψ` along `v`: the
derivatives of `y` and `v` determine each other. -/
private theorem fderiv_straighten {Φ Ψ : E → E} {v : ℂ → E} {c : E} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hΨ : DifferentiableAt ℝ Ψ (v z))
    (hΦ : DifferentiableAt ℝ Φ (Ψ (v z))) (h : ∀ᶠ w in 𝓝 z, Φ (Ψ (v w)) = v w) :
    fderiv ℝ (fun w ↦ Ψ (v w) - c) z = fderiv ℝ Ψ (v z) ∘L fderiv ℝ v z ∧
      fderiv ℝ v z = fderiv ℝ Φ (Ψ (v z)) ∘L fderiv ℝ (fun w ↦ Ψ (v w) - c) z := by
  have h1 : fderiv ℝ (fun w ↦ Ψ (v w) - c) z = fderiv ℝ Ψ (v z) ∘L fderiv ℝ v z := by
    rw [fderiv_sub_const]
    exact fderiv_comp z hΨ hv
  refine ⟨h1, ?_⟩
  rw [fderiv_sub_const]
  have h2 : fderiv ℝ (fun w ↦ Φ (Ψ (v w))) z =
      fderiv ℝ Φ (Ψ (v z)) ∘L fderiv ℝ (fun w ↦ Ψ (v w)) z :=
    fderiv_comp z (g := Φ) (f := fun w ↦ Ψ (v w)) hΦ (hΨ.comp z hv)
  rw [← h2]
  exact Filter.EventuallyEq.fderiv_eq (h.mono fun w hw ↦ hw.symm)

/-- The equation `v_s + i v_t = g` in the coordinate `y = Ψ ∘ v - c`: the change of coordinates
contributes the coefficient `straighteningCoeff`. -/
private theorem fderiv_one_add_I_smul_fderiv_I_eq_of_comp {A A' : ℂ →L[ℝ] E} {B : E →L[ℝ] E}
    {b : E} (h : A 1 + I • A I = b) (hA : A = B ∘L A') :
    A' 1 + I • A' I = b + straighteningCoeff B A' := by
  rw [straighteningCoeff_apply, ← hA, ← h, ← crL_apply, ← crL_apply]
  abel

/-- Composition of families of continuous linear maps that are bounded and Hölder on `s`. -/
private theorem holderOnWith_clm_comp {Z F G H : Type*} [PseudoMetricSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Kf Kg Mf Mg : ℝ≥0} {f : Z → G →L[ℝ] H} {g : Z → F →L[ℝ] G} {s : Set Z}
    (hf : HolderOnWith Kf α f s) (hg : HolderOnWith Kg α g s) (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf)
    (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (Mf * Kg + Mg * Kf) α (fun x ↦ f x ∘L g x) s :=
  ((ContinuousLinearMap.compL ℝ F G H).holderOnWith_comp₂ hf hg hfb hgb).mono_const
    (mul_le_of_le_one_left zero_le (ContinuousLinearMap.norm_compL_le ℝ F G H))

/-- A map continuous at `l` transports the boundary value `l ∈ R` of `v` to one in `Λ`. -/
private theorem exists_tendsto_straighten {Ψ : E → E} {R : Set E} {Λ : Submodule ℝ E} {v : ℂ → E}
    {v₀ l : E} {m : ℝ} {F : Filter ℂ} [F.NeBot] (hl : l ∈ R) (hvl : Tendsto v F (𝓝 l))
    (hd : ∀ᶠ z in F, dist (v z) v₀ ≤ m) (hv₀ : Ψ v₀ ∈ Λ)
    (hΨ : ∀ x, dist x v₀ ≤ m → ContinuousAt Ψ x ∧ (x ∈ R → Ψ x ∈ Λ)) :
    ∃ l' ∈ Λ, Tendsto (fun z ↦ Ψ (v z) - Ψ v₀) F (𝓝 l') := by
  obtain ⟨hc, hΛ⟩ := hΨ l (le_of_tendsto (hvl.dist tendsto_const_nhds) hd)
  exact ⟨Ψ l - Ψ v₀, Λ.sub_mem (hΛ hl) hv₀, (hc.tendsto.comp hvl).sub_const _⟩

namespace IsStraightening

variable {Φ Ψ : E → E} {R Λ : Set E} {r ε : ℝ} {L m : ℝ≥0} {U : Set ℂ} {v : ℂ → E} {v₀ : E}

private theorem lipschitzOnWith (h : IsStraightening Φ Ψ R Λ r ε L) :
    LipschitzOnWith L Ψ (ball (Φ 0) r) :=
  Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x hx ↦ (h.contDiffAt x hx).differentiableAt one_ne_zero)
    (fun x hx ↦ h.norm_fderiv_le x hx) (convex_ball _ _)

/-- The coordinates `y = Ψ ∘ v - Ψ v₀` of a map `v` on a convex open set: `y` and `Dy` are bounded
by `L m`, and `Dv = B ∘ Dy` with `B` Lipschitz. -/
private theorem comp_bounds (h : IsStraightening Φ Ψ R Λ r ε L) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hm : m ≤ 1) (hv : ContDiffOn ℝ 1 v U) (hv₀ : v₀ ∈ ball (Φ 0) r)
    (hvU : MapsTo v U (ball (Φ 0) r)) (hd : ∀ z ∈ U, dist (v z) v₀ ≤ m)
    (hvm : ∀ z ∈ U, ‖fderiv ℝ v z‖ ≤ m) :
    ContDiffOn ℝ 1 (fun w ↦ Ψ (v w) - Ψ v₀) U ∧
      LipschitzOnWith (L * L) (fun z ↦ fderiv ℝ Φ (Ψ (v z))) U ∧
      ∀ z ∈ U, ‖Ψ (v z) - Ψ v₀‖ ≤ L * m ∧
        ‖fderiv ℝ (fun w ↦ Ψ (v w) - Ψ v₀) z‖ ≤ L * m ∧
        fderiv ℝ (fun w ↦ Ψ (v w) - Ψ v₀) z = fderiv ℝ Ψ (v z) ∘L fderiv ℝ v z ∧
        fderiv ℝ v z =
          fderiv ℝ Φ (Ψ (v z)) ∘L fderiv ℝ (fun w ↦ Ψ (v w) - Ψ v₀) z := by
  have hvd {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hvL : LipschitzOnWith m v U :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z hz ↦ hvd hz) hvm hUc
  refine ⟨fun z hz ↦ (((h.contDiffAt _ (hvU hz)).comp z (hv.contDiffAt (hU.mem_nhds hz))).sub
      contDiffAt_const).contDiffWithinAt, ?_, fun z hz ↦ ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦
      (h.dist_fderiv_le _ (hvU hz) _ (hvU hw)).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    gcongr
    refine ((h.lipschitzOnWith.comp hvL hvU).dist_le_mul z hz w hw).trans ?_
    gcongr
    exact mul_le_of_le_one_right zero_le hm
  · obtain ⟨h1, h2⟩ := fderiv_straighten (c := Ψ v₀) (hvd hz)
      ((h.contDiffAt _ (hvU hz)).differentiableAt one_ne_zero) (h.differentiableAt _ (hvU hz))
      (by filter_upwards [hU.mem_nhds hz] with w hw using h.right_inv _ (hvU hw))
    refine ⟨?_, ?_, h1, h2⟩
    · rw [← dist_eq_norm]
      refine (h.lipschitzOnWith.dist_le_mul _ (hvU hz) _ hv₀).trans ?_
      gcongr
      exact hd z hz
    · rw [h1]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      · exact h.norm_fderiv_le _ (hvU hz)
      · exact hvm z hz

/-- In the coordinates `y = Ψ ∘ v - Ψ v₀` the derivative is still Hölder. -/
private theorem exists_holderOnWith_fderiv_comp (h : IsStraightening Φ Ψ R Λ r ε L)
    (hα1 : α ≤ 1) (hvL : LipschitzOnWith m v U) (hvU : MapsTo v U (ball (Φ 0) r))
    (hvm : ∀ z ∈ U, ‖fderiv ℝ v z‖ ≤ m) (hvH : ∃ K, HolderOnWith K α (fderiv ℝ v) U)
    (hy : ∀ z ∈ U, fderiv ℝ (fun w ↦ Ψ (v w) - Ψ v₀) z = fderiv ℝ Ψ (v z) ∘L fderiv ℝ v z) :
    ∃ K, HolderOnWith K α (fderiv ℝ fun w ↦ Ψ (v w) - Ψ v₀) U := by
  obtain ⟨K, hK⟩ := hvH
  have h1 := LipschitzOnWith.holderOnWith_of_norm_le (h.lipschitzOnWith_fderiv.comp hvL hvU)
    (fun z hz ↦ h.norm_fderiv_le _ (hvU hz)) hα1
  exact ⟨_, (holderOnWith_clm_comp h1 hK (fun z hz ↦ h.norm_fderiv_le _ (hvU hz)) hvm).congr
    fun z hz ↦ (hy z hz).symm⟩

/-- In the coordinates `y = Ψ ∘ v - Ψ v₀` the boundary values lie in `Λ`. -/
private theorem exists_tendsto_comp {Λ : Submodule ℝ E} (h : IsStraightening Φ Ψ R Λ r ε L)
    {T : Set ℂ} (hT : IsOpen T) (hball : ∀ {x : E}, dist x v₀ ≤ m → x ∈ ball (Φ 0) r)
    (hv₀ : v₀ ∈ R) (hd : ∀ z ∈ T ∩ ball 0 1, dist (v z) v₀ ≤ m) {w : ℂ}
    (hw : w ∈ T ∩ sphere 0 1) (hbd : ∃ l ∈ R, Tendsto v (𝓝[ball 0 1] w) (𝓝 l)) :
    ∃ l ∈ Λ, Tendsto (fun z ↦ Ψ (v z) - Ψ v₀) (𝓝[ball 0 1] w) (𝓝 l) := by
  obtain ⟨l, hl, hvl⟩ := hbd
  have : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_ball (0 : ℂ) one_ne_zero ▸ sphere_subset_closedBall hw.2)
  refine exists_tendsto_straighten hl hvl ?_ (h.mem _ (hball (by simp)) hv₀) fun x hx ↦
    ⟨(h.contDiffAt x (hball hx)).continuousAt, h.mem x (hball hx)⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hT.mem_nhds hw.1)] with z hz hzT
    using hd z ⟨hzT, hz⟩

end IsStraightening

/-- A Lipschitz family `B` of operators close to the identity is bounded, and it is Hölder together
with the coefficient that it contributes to the Cauchy–Riemann operator. -/
private theorem holderOnWith_straighteningCoeff {B : ℂ → E →L[ℝ] E} {U : Set ℂ} {K ε : ℝ≥0}
    (hα1 : α ≤ 1) (hB : LipschitzOnWith K B U) (hBn : ∀ z ∈ U, ‖B z - .id ℝ E‖ ≤ ε / 2) :
    (∀ z ∈ U, ‖B z‖ ≤ (1 + ε : ℝ≥0)) ∧ HolderOnWith (K + 2 * (1 + ε)) α B U ∧
      HolderOnWith (2 * K + 2 * ε) α (fun z ↦ straighteningCoeff (B z)) U := by
  have hB1 (z : ℂ) (hz : z ∈ U) : ‖B z‖ ≤ (1 + ε : ℝ≥0) := by
    have h1 := (norm_le_norm_add_norm_sub' (B z) (.id ℝ E)).trans
      (add_le_add ContinuousLinearMap.norm_id_le (hBn z hz))
    push_cast
    linarith [ε.coe_nonneg]
  refine ⟨hB1, LipschitzOnWith.holderOnWith_of_norm_le hB hB1 hα1, ?_⟩
  refine LipschitzOnWith.holderOnWith_of_norm_le (LipschitzOnWith.of_dist_le_mul
    fun z hz w hw ↦ ?_) (fun z hz ↦ (norm_straighteningCoeff_le _).trans
      (by linarith [hBn z hz])) hα1
  have h1 := hB.dist_le_mul z hz w hw
  rw [dist_eq_norm] at h1 ⊢
  refine (norm_straighteningCoeff_sub_le _ _).trans ?_
  push_cast at h1 ⊢
  linarith

/-- **The localized `C^{1,α}` estimate for maps with boundary on a curved totally real set.** Let
`Φ` be a `C²` change of coordinates of `E` near `0`, with derivative the identity at `0` and inverse
`Ψ`, that carries a maximal totally real subspace `Λ` onto a set `R` near `Φ 0`. There is `ρ > 0`
with the following property. Let `S` be a compact subset of an open convex set `T`, and let `v` be a
map on `T ∩ D` with boundary values on `T ∩ ∂D` in `R` that solves `v_s + i v_t = g` there. If `v`
stays within `m ≤ ρ` of a point of `R` that is `ρ`-close to `Φ 0`, `Dv` is bounded by `m`, and `g`
and its Hölder constant are bounded by `M m`, then `Dv` has Hölder constant at most `C m` on
`S ∩ D`, with `C` depending only on `M`, `S`, `T` and the change of coordinates. -/
theorem IsMaximalTotallyReal.exists_holderOnWith_fderiv_of_straightening [FiniteDimensional ℂ E]
    [CompleteSpace E] {Λ : Submodule ℝ E}
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) Λ)
    (hα0 : 0 < α) (hα1 : α < 1) {Φ Ψ : E → E} {R : Set E}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦD : HasFDerivAt Φ (.id ℝ E) 0) (hΨ : ContDiffAt ℝ 2 Ψ (Φ 0))
    (hΨ0 : Ψ (Φ 0) = 0) (hΦΨ : ∀ᶠ x in 𝓝 (Φ 0), Φ (Ψ x) = x)
    (hR : ∀ᶠ x in 𝓝 (Φ 0), x ∈ R → Ψ x ∈ Λ) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ ⦃S T : Set ℂ⦄, IsCompact S → IsOpen T → Convex ℝ T → S ⊆ T →
      ∀ M : ℝ≥0, ∃ C : ℝ≥0,
      ∀ ⦃m : ℝ≥0⦄ ⦃v g : ℂ → E⦄ ⦃v₀ : E⦄, m ≤ ρ → v₀ ∈ R → dist v₀ (Φ 0) ≤ ρ →
        ContDiffOn ℝ 1 v (T ∩ ball 0 1) → (∃ K, HolderOnWith K α (fderiv ℝ v) (T ∩ ball 0 1)) →
        (∀ z ∈ T ∩ ball 0 1, dist (v z) v₀ ≤ m ∧ ‖fderiv ℝ v z‖ ≤ m ∧ ‖g z‖ ≤ M * m) →
        HolderOnWith (M * m) α g (T ∩ ball 0 1) →
        (∀ z ∈ T ∩ ball 0 1, fderiv ℝ v z 1 + I • fderiv ℝ v z I = g z) →
        (∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ R, Tendsto v (𝓝[ball 0 1] w) (𝓝 l)) →
        HolderOnWith (C * m) α (fderiv ℝ v) (S ∩ ball 0 1) := by
  obtain ⟨ε, hε, hest⟩ := hΛ.exists_holderOnWith_fderiv hα0 hα1
  obtain ⟨r, hr, L, hL⟩ := exists_isStraightening (Λ := (Λ : Set E)) hΦ hΦD hΨ hΨ0 hΦΨ hR
    (show (0 : ℝ) < ε / 2 by positivity)
  refine ⟨min 1 (r / 3).toNNReal, by positivity, fun S T hS hT hTc hST M ↦ ?_⟩
  obtain ⟨C, hC⟩ := hest hS hT hTc hST (2 * (L * L) + 2 * ε)
  refine ⟨(1 + ε) * (C * (L + M)) + L * (L * L + 2 * (1 + ε)), ?_⟩
  intro m v g v₀ hm hv₀ hv₀p hv hvH hb hgH heq hbd
  have hm1 : m ≤ 1 := hm.trans (min_le_left _ _)
  have hρ : ((min 1 (r / 3).toNNReal : ℝ≥0) : ℝ) ≤ r / 3 := by
    rw [NNReal.coe_min, Real.coe_toNNReal _ (by positivity)]
    exact min_le_right _ _
  have hball {x : E} (hx : dist x v₀ ≤ m) : x ∈ ball (Φ 0) r :=
    mem_ball.2 ((dist_triangle _ v₀ _).trans_lt
      (by linarith [(NNReal.coe_le_coe.2 hm).trans hρ]))
  have hvU : MapsTo v (T ∩ ball 0 1) (ball (Φ 0) r) := fun z hz ↦ hball (hb z hz).1
  have hvL : LipschitzOnWith m v (T ∩ ball 0 1) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun z hz ↦ (hv.contDiffAt ((hT.inter isOpen_ball).mem_nhds hz)).differentiableAt
        one_ne_zero) (fun z hz ↦ (hb z hz).2.1) (hTc.inter (convex_ball 0 1))
  obtain ⟨hyC, hBL, hy⟩ := hL.comp_bounds (hT.inter isOpen_ball) (hTc.inter (convex_ball 0 1))
    hm1 hv (hball (by simp)) hvU (fun z hz ↦ (hb z hz).1) fun z hz ↦ (hb z hz).2.1
  set y : ℂ → E := fun w ↦ Ψ (v w) - Ψ v₀
  set B : ℂ → E →L[ℝ] E := fun z ↦ fderiv ℝ Φ (Ψ (v z))
  have hBn (z : ℂ) (hz : z ∈ T ∩ ball 0 1) : ‖B z - .id ℝ E‖ ≤ ε / 2 :=
    hL.norm_fderiv_sub_le _ (hvU hz)
  obtain ⟨hB1, hBH, haH⟩ := holderOnWith_straighteningCoeff hα1.le hBL hBn
  have hdy := hC (m := (L + M) * m) (y := y) (g := g) (a := fun z ↦ straighteningCoeff (B z)) hyC
    (hL.exists_holderOnWith_fderiv_comp hα1.le hvL hvU (fun z hz ↦ (hb z hz).2.1) hvH
      fun z hz ↦ (hy z hz).2.2.1) ?_ haH (hgH.mono_const (by gcongr; exact le_add_self))
    (fun z hz ↦ fderiv_one_add_I_smul_fderiv_I_eq_of_comp (heq z hz) (hy z hz).2.2.2)
    fun w hw ↦ hL.exists_tendsto_comp hT hball hv₀ (fun z hz ↦ (hb z hz).1) hw (hbd w hw)
  · -- `Dv = B ∘ Dy` on `S ∩ D`.
    have hsub : S ∩ ball 0 1 ⊆ T ∩ ball 0 1 := inter_subset_inter_left _ hST
    refine ((holderOnWith_clm_comp (hBH.mono hsub) hdy (fun z hz ↦ hB1 z (hsub hz))
      fun z hz ↦ (by exact_mod_cast (hy z (hsub hz)).2.1 : _ ≤ ((L * m : ℝ≥0) : ℝ))).congr
      fun z hz ↦ ((hy z (hsub hz)).2.2.2).symm).mono_const (le_of_eq (by ring))
  · refine fun z hz ↦ ⟨(hy z hz).1.trans ?_, (hy z hz).2.1.trans ?_, (hb z hz).2.2.trans ?_,
      (norm_straighteningCoeff_le _).trans (by linarith [hBn z hz])⟩ <;>
    · push_cast
      gcongr
      simp

end Straightening

end TauCeti
