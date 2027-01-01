/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Constant

/-!
# Persistence of rigid Floer strips

Let `(V, ω)` be a finite-dimensional symplectic vector space and `F₀`, `F₁` two subspaces of `V`,
such as two linear Lagrangians. A Floer strip `w₀` whose linearized operator
`D₀ : W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ` is an isomorphism is regular of index `0`, and is called rigid
here. This file shows that such a strip persists, as exactly one strip, when the Floer data
`(J, K_s, K_t)` are perturbed.

Examples are the constant strip at a transverse intersection point, for the data without Hamiltonian
perturbation described below, and the regular strips of index `0` which a continuation map counts,
for data depending on `s`. The strips counted by the Floer differential are not of this kind: their
data do not depend on `s`, so along such a strip `w`, which does depend on `s`, the linearized
operator has the nonzero element `∂s w` in its kernel. They have index `1` and are counted modulo
translation in `s`.

**Perturbing the data.** Let `2 < p < ∞`, and let `M₀` be a coefficient field on jets whose
first-order operator is an isomorphism `W^{1,p}_F → Lᵖ`, such as that of `D₀`. There are `δ > 0` and
`r > 0` with the following property for all Floer data `(J, K_s, K_t)` and maps `w` which satisfy
fixed bounds on `∂t w` and on the derivatives of the data in the target point. If the coefficients
of the linearized operator along `w` are within `δ` of `M₀`, and the defect
`F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w))` has `Lᵖ` norm at most `δ`, then exactly one
`ξ ∈ W^{1,p}_F` with `‖ξ‖ ≤ r` makes `w + ξ` a weak solution of the Floer equation, and
`‖ξ‖ ≤ A ‖F(w)‖`
(`TauCeti.SymplecticForm.`
`exists_pos_forall_exists_forall_ae_floer_add_continuousValueIccExtend_iff_eq`). The constants do
not depend on the data, so there is one strip near `w₀` for all small perturbations at once.
The proof is the Newton iteration
(`TauCeti.SymplecticForm.`
`exists_mem_range_forall_ae_floer_add_continuousValueIccExtend_iff_eq`) with the inverse of the
linearized operator along `w` in place of a right inverse, so that the uniqueness holds among all
small `ξ`.

**Transverse intersection points.** Let `L₀` and `L₁` be transverse Lagrangian subspaces. The
constant strip at a point `x` is a strip with boundary on `x + L₀` and `x + L₁`. If there is no
Hamiltonian perturbation and `J(·, x)` is a single almost complex structure `J₀` with
`ω(v, J₀ w) = ⟪v, w⟫`, its linearized operator is the isomorphism `∂s + J₀ ∂t`
(`TauCeti.SymplecticForm.isInvertible_floerStripSobolevOperator_const`). Fix bounds `K`, `M`, `N`
on the derivatives in the target point of `J` and of the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` (`K` bounds that of `J`, and the two are `M`- and `N`-Lipschitz). There
are `δ`, `r > 0`, depending only on `K`, `M`, `N`, such that for almost complex structures within
`δ` of `J₀` at `x` and Hamiltonian perturbations for which `∂_y G(z, x)` has norm at most `δ` for
almost every `z` and `G(·, x)` has `Lᵖ` norm at most `δ` on the strip, there is exactly one Floer
strip `x + ξ` with `‖ξ‖ ≤ r`
(`TauCeti.SymplecticForm.exists_pos_forall_exists_forall_ae_floer_const_iff_eq`). Without a
Hamiltonian perturbation, and with `J(·, x) = J₀`, it is the constant strip: no other
pseudoholomorphic strip with the same boundary conditions is close to `x` in `W^{1,p}`
(`TauCeti.SymplecticForm.exists_pos_forall_ae_cauchyRiemann_const_iff_eq_zero`).

The solutions have boundary values in `w(s, 0) + F₀` and `w(s, 1) + F₁`
(`TauCeti.StripSobolev.continuousValueIccExtend_apply_zero_mem`,
`TauCeti.StripSobolev.continuousValueIccExtend_apply_one_mem`). If `w` and `J` are of class `C^ℓ`
and `K_s`, `K_t` of class `C^(ℓ+1)` on the open strip, a solution `u = w + ξ` with
`J(z, u z)² = -1` almost everywhere is of class `C^ℓ` on the open strip
(`TauCeti.SymplecticForm.contDiffOn_add_continuousValueIccExtend_of_ae_floer`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  513–547.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.5 and Appendix A.3.
* D. Auroux, *A beginner's introduction to Fukaya categories*, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure W1p continuousValueIccExtend cauchyRiemannJetCoeff)

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : Submodule ℝ V}

/-- **A rigid Floer strip persists under small perturbations of the data, as exactly one strip.**
Let `2 < p < ∞`, let `F₀` and `F₁` be subspaces of `V`, and let `M₀` be a measurable coefficient
field on jets whose first-order operator `W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)` is an
isomorphism, such as that of the linearized Floer operator along a regular strip of index `0`. Given
bounds `B`, `K`, `M`, `N`, there are `A`, `δ`, `r > 0` such that the following holds for all Floer
data `(J, K_s, K_t)` and all maps `w` of the strip. Let `J` be `C¹` and bounded and `K_s`, `K_t` be
`C²`, let the derivatives in the target point of `J` and of the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` be bounded, the first by `K`, and `M`- and `N`-Lipschitz, and let
`∂t w` be bounded by `B`. If the coefficient field of the linearized Floer operator along `w` is
within `δ` of `M₀` almost everywhere, and the defect `F(w)` is in `Lᵖ` of norm at most `δ`, then
some `ξ ∈ W^{1,p}_F` with `‖ξ‖ ≤ A ‖F(w)‖` and `‖ξ‖ ≤ r` makes `w + ξ` a weak solution of the Floer
equation, and it is the only `η ∈ W^{1,p}_F` with `‖η‖ ≤ r` that does. -/
theorem exists_pos_forall_exists_forall_ae_floer_add_continuousValueIccExtend_iff_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {M₀ : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM₀m : AEStronglyMeasurable M₀ stripMeasure)
    (hM₀ : ((jetOperator p stripMeasure M₀).comp (W1p F₀ F₁ p).subtypeL).IsInvertible)
    (B : ℝ) (K M N : ℝ≥0) :
    ∃ A > 0, ∃ δ > 0, ∃ r > 0, ∀ {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
      {w : ℝ × ℝ → V} {C : ℝ} {L : ℝ≥0}, ContDiff ℝ 1 (Function.uncurry J) →
      ContDiff ℝ 2 (Function.uncurry Ks) → ContDiff ℝ 2 (Function.uncurry Kt) →
      AEStronglyMeasurable w stripMeasure → (∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) →
      (∀ z y, ‖J z y‖ ≤ C) → (∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) →
      (∀ z, LipschitzWith M (fderiv ℝ (J z))) →
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L) →
      (∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z))) →
      (∀ᵐ z ∂stripMeasure, ‖ω.floerJetCoeff J Ks Kt w z - M₀ z‖ ≤ δ) →
      MemLp (ω.floerOperator J Ks Kt w) p stripMeasure →
      (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ≤ δ →
      ∃ ξ : W1p F₀ F₁ p,
        ‖ξ‖ ≤ A * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ∧
        ‖ξ‖ ≤ r ∧ ∀ η : W1p F₀ F₁ p, ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ks z) (w z + continuousValueIccExtend F₀ F₁ p η z) +
              J z (w z + continuousValueIccExtend F₀ F₁ p η z)
                (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Kt z)
                    (w z + continuousValueIccExtend F₀ F₁ p η z)) = 0) ↔ η = ξ) := by
  -- `a` bounds the inverses of the linearized operators, and `Λ` is the constant of the iteration.
  set D₀ := (jetOperator p stripMeasure M₀).comp (W1p F₀ F₁ p).subtypeL
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ‖D₀.inverse‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * |B| + N) := ⟨_, rfl⟩
  have hinv : 0 ≤ ‖D₀.inverse‖ := ContinuousLinearMap.opNorm_nonneg _
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 ≤ Λ := hΛ ▸ mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / (a * Λ + 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hr1 : a * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  refine ⟨2 * a, by positivity, min (1 / (2 * a)) (r / (2 * a)), by positivity, r, hr0, ?_⟩
  intro J Ks Kt w C L hJ hKs hKt hw hwB hJC hJ'K hJ'M hG'L hG'N hδ hF hFδ
  have hB : |B| = B := abs_of_nonneg ((norm_nonneg _).trans (hwB 0))
  rw [hB] at hΛ
  -- The linearized operator along `w` is a small perturbation of `D₀`, hence invertible.
  obtain ⟨hJd, hGd, ⟨hJc, -, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  have hM := ω.memLp_top_floerJetCoeff (μ := stripMeasure) hJc hJ'c hG'c hw hJC hJ'K hG'L
    (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2) (.of_forall hwB)
  have hP : MemLp (ω.floerJetCoeff J Ks Kt w - M₀) ∞ stripMeasure :=
    memLp_top_of_bound (hM.aestronglyMeasurable.sub hM₀m) _ hδ
  obtain ⟨hDw, hQa⟩ := isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le
    (by simpa only [sub_sub_cancel] using hM.sub hP) hP hM₀ (ε := 1 / (2 * a)) (by positivity)
    (hδ.mono fun z hz ↦ hz.trans (min_le_left _ _)) (by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith)
  rw [add_sub_cancel, ← floerStripSobolevOperator_def] at hDw hQa
  replace hQa := hQa.trans (show 2 * ‖D₀.inverse‖ ≤ a by linarith)
  -- The defect is small enough for the Newton iteration, whose range condition is vacuous.
  have hc : 2 * a * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ≤ r := by
    have h := hFδ.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at h
  obtain ⟨ξ, -, hξ, hξη⟩ := exists_mem_range_forall_ae_floer_add_continuousValueIccExtend_iff_eq
    hp hpt hJ hKs hKt hw hwB hJC hJ'K hJ'M hG'L hG'N hDw.self_comp_inverse hQa hF le_rfl
    (by
      rw [← hΛ]
      calc 2 * a ^ 2 * Λ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal
          = a * Λ * (2 * a * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal) := by
            ring
        _ ≤ a * Λ * r := by gcongr
        _ < 1 := hr1) (r := r) (by rwa [← hΛ])
  refine ⟨ξ, hξ, hξ.trans hc, fun η hη ↦ ?_⟩
  rw [← ae_floer_add_iff]
  exact hξη η ⟨_, DFunLike.congr_fun hDw.inverse_comp_self η⟩ hη

end General

/-! ### Strips near a transverse intersection point -/

section Constant

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Exactly one Floer strip near a transverse intersection point.** Let `2 < p < ∞`, let `L₀` and
`L₁` be transverse Lagrangian subspaces, and let `J₀` be the almost complex structure with
`ω(v, J₀ w) = ⟪v, w⟫`. Given bounds `K`, `M`, `N`, there are `A`, `δ`, `r > 0` such that the
following holds for all Floer data `(J, K_s, K_t)` and all points `x`. Let `J` be `C¹` and bounded
and `K_s`, `K_t` be `C²`, and let the derivatives in the target point of `J` and of the zeroth-order
term `G = -X_{K_s} - J X_{K_t}` be bounded, the first by `K`, and `M`- and `N`-Lipschitz. If, at
almost every point of the strip, `J` is within `δ` of `J₀` at `x` and the derivative of `G` at `x`
has norm at most `δ`, and if `z ↦ G(z, x)` is in `Lᵖ` of norm at most `δ`, then some
`ξ ∈ W^{1,p}_L(ℝ × [0, 1], V)` with `‖ξ‖ ≤ A ‖G(·, x)‖` and `‖ξ‖ ≤ r` makes `x + ξ` a weak solution
of the Floer equation, and it is the only `η ∈ W^{1,p}_L` with `‖η‖ ≤ r` that does. -/
theorem exists_pos_forall_exists_forall_ae_floer_const_iff_eq (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) (hp : 2 < p)
    (hpt : p ≠ ∞) (K M N : ℝ≥0) :
    ∃ A > 0, ∃ δ > 0, ∃ r > 0, ∀ {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {x : V}
      {C : ℝ} {L : ℝ≥0}, ContDiff ℝ 1 (Function.uncurry J) →
      ContDiff ℝ 2 (Function.uncurry Ks) → ContDiff ℝ 2 (Function.uncurry Kt) →
      (∀ z y, ‖J z y‖ ≤ C) → (∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) →
      (∀ z, LipschitzWith M (fderiv ℝ (J z))) →
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L) →
      (∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z))) →
      (∀ᵐ z ∂stripMeasure, ‖J z x - J₀.toLinearMap.toContinuousLinearMap‖ ≤ δ) →
      (∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) x‖ ≤ δ) →
      MemLp (fun z ↦ ω.floerZerothOrder J Ks Kt z x) p stripMeasure →
      (eLpNorm (fun z ↦ ω.floerZerothOrder J Ks Kt z x) p stripMeasure).toReal ≤ δ →
      ∃ ξ : W1p L₀ L₁ p,
        ‖ξ‖ ≤ A * (eLpNorm (fun z ↦ ω.floerZerothOrder J Ks Kt z x) p stripMeasure).toReal ∧
        ‖ξ‖ ≤ r ∧ ∀ η : W1p L₀ L₁ p, ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ks z) (x + continuousValueIccExtend L₀ L₁ p η z) +
              J z (x + continuousValueIccExtend L₀ L₁ p η z)
                (((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Kt z)
                    (x + continuousValueIccExtend L₀ L₁ p η z)) = 0) ↔ η = ξ) := by
  obtain ⟨A, hA, δ, hδ, r, hr, h⟩ :=
    ω.exists_pos_forall_exists_forall_ae_floer_add_continuousValueIccExtend_iff_eq hp hpt
      (M₀ := fun _ ↦ cauchyRiemannJetCoeff J₀) aestronglyMeasurable_const
      (StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL hg hL₀ hL₁ hL
        hp.le hpt) 0 K M N
  refine ⟨A, hA, δ / 2, half_pos hδ, r, hr, ?_⟩
  intro J Ks Kt x C L hJ hKs hKt hJC hJ'K hJ'M hG'L hG'N hJx hGx hF hFδ
  obtain ⟨hJd, hGd, -, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  -- The defect of the constant strip is the zeroth-order term at `x`.
  have hF' : ω.floerOperator J Ks Kt (fun _ ↦ x) = fun z ↦ ω.floerZerothOrder J Ks Kt z x := by
    ext1 z
    simp [floerOperator_eq_add_floerZerothOrder]
  have hCR : cauchyRiemannJetCoeff J₀ =
      firstOrderJetCoeff J₀.toLinearMap.toContinuousLinearMap 0 :=
    ContinuousLinearMap.ext fun v ↦ by simp
  have hcoeff : ∀ᵐ z ∂stripMeasure,
      ‖ω.floerJetCoeff J Ks Kt (fun _ ↦ x) z - cauchyRiemannJetCoeff J₀‖ ≤ δ := by
    filter_upwards [hJx, hGx] with z h₁ h₂
    rw [ω.floerJetCoeff_eq_firstOrderJetCoeff (hJd z x) (hGd z x) (hX z _).1 (hX z _).2, hCR]
    refine (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans ?_
    have h₀ : (fderiv ℝ (J z) x).flip (fderiv ℝ (fun _ : ℝ × ℝ ↦ x) z (0, 1)) = 0 := by simp
    rw [h₀, zero_add, sub_zero]
    linarith
  simpa only [hF', fderiv_const_apply, zero_apply, zero_add] using
    h (w := fun _ ↦ x) hJ hKs hKt aestronglyMeasurable_const (fun z ↦ by simp) hJC hJ'K hJ'M hG'L
      hG'N hcoeff (hF' ▸ hF) (by rw [hF']; linarith)

/-- **Pseudoholomorphic strips near a transverse intersection point are constant.** Let
`2 < p < ∞`, let `L₀` and `L₁` be transverse Lagrangian subspaces, and let `J₀` be the almost
complex structure with `ω(v, J₀ w) = ⟪v, w⟫`. Given bounds `K` and `M`, there is `r > 0` such that
for all bounded `C¹` families `J` whose derivative in the target point is bounded by `K` and
`M`-Lipschitz, and all points `x` with `J(z, x) = J₀` for almost every `z` in the strip, the
constant strip is the only weak solution `x + η` of `∂s u + J(z, u) ∂t u = 0` with
`η ∈ W^{1,p}_L(ℝ × [0, 1], V)` and `‖η‖ ≤ r`. -/
theorem exists_pos_forall_ae_cauchyRiemann_const_iff_eq_zero (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) (hp : 2 < p)
    (hpt : p ≠ ∞) (K M : ℝ≥0) :
    ∃ r > 0, ∀ {J : ℝ × ℝ → V → V →L[ℝ] V} {x : V} {C : ℝ},
      ContDiff ℝ 1 (Function.uncurry J) → (∀ z y, ‖J z y‖ ≤ C) →
      (∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) → (∀ z, LipschitzWith M (fderiv ℝ (J z))) →
      (∀ᵐ z ∂stripMeasure, J z x = J₀.toLinearMap.toContinuousLinearMap) →
      ∀ η : W1p L₀ L₁ p, ‖η‖ ≤ r →
        ((∀ᵐ z ∂stripMeasure, ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (x + continuousValueIccExtend L₀ L₁ p η z)
            ((η : Lp (V × V × V) p stripMeasure) z).2.2 = 0) ↔ η = 0) := by
  obtain ⟨A, -, δ, hδ, r, hr, h⟩ :=
    exists_pos_forall_exists_forall_ae_floer_const_iff_eq hg hL₀ hL₁ hL hp hpt K M 0
  refine ⟨r, hr, fun {J x C} hJ hJC hJ'K hJ'M hJx η hη ↦ ?_⟩
  have hX : ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) = 0 := ω.hamiltonianVectorField_const 0
  have hG (z : ℝ × ℝ) : ω.floerZerothOrder J (fun _ _ ↦ 0) (fun _ _ ↦ 0) z = fun _ ↦ 0 := by
    ext1 y
    simp [floerZerothOrder_def, hX]
  obtain ⟨ξ, hξ, -, hξη⟩ := h (x := x) (L := 0) (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hJ
    contDiff_const contDiff_const hJC hJ'K hJ'M (fun z y ↦ by simp [hG]) (fun z ↦ by simp [hG])
    (hJx.mono fun z hz ↦ by rw [hz, sub_self, norm_zero]; exact hδ.le)
    (.of_forall fun z ↦ by simpa [hG] using hδ.le) (by simp only [hG]; exact MemLp.zero')
    (by simpa [hG] using hδ.le)
  -- The defect of the constant strip vanishes, so the solution is `0`.
  have hξ0 : ξ = 0 := by simpa [hG] using hξ
  simpa only [hX, Pi.zero_apply, sub_zero, hξ0] using hξη η hη

end Constant

end TauCeti.SymplecticForm
