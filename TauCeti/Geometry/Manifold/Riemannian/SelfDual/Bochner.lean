/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.SkewEndomorphism
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Kato
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SkewEndomorphism
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# The Laplacian of the norm of the anti-self-dual part of a closed two-form

Let `F` be a closed two-form on an oriented Riemannian four-manifold, with anti-self-dual part `F⁻`.
This file bounds `-Δ |F⁻|` from above by the pairing of `d d* F` with `F⁻` and a curvature term,
where `Δ = div grad`. In gauge theory `d*F` is prescribed by the field equations, and the inequality
then controls the size of `F⁻` by the maximum principle.

* **Kato's inequality.** For a smooth two-form `φ` on a Riemannian manifold of any dimension and
  `ε > 0`, `-⟨∇*∇φ, φ⟩ / √(|φ|² + ε) ≤ Δ √(|φ|² + ε)`, also at the zeros of `φ`. The bundle of
  two-forms carries the operator norm, so this is read off the inequality for the skew endomorphism
  `K` with `φ(u, w) = ⟪K u, w⟫` in the Hilbert–Schmidt norm, `|K|² = 2 |φ|²`.
* **Anti-self-duality is preserved.** The rough Laplacian commutes with the Hodge star, so
  `∇*∇(F⁻) = (∇*∇F)⁻` and `⟨∇*∇F⁻, F⁻⟩ = ⟨∇*∇F, F⁻⟩`.
* **The Weitzenböck formula.** For closed `F`, `d d* F` and `∇*∇F` differ by a contraction of `F`
  with the Riemann curvature. If `|R(u, w) z| ≤ C |u| |w| |z|`, this term has norm at most
  `16 √6 C |F|`.

Together, `-Δ √(|F⁻|² + ε) ≤ ⟨d d* F, F⁻⟩ / √(|F⁻|² + ε) + 16 √6 C |F|`. Only the anti-self-dual
part of `d d* F` enters the first term. The regularization by `ε` makes the inequality hold at the
zeros of `F⁻`, where `|F⁻|` need not be differentiable. The corresponding statement for `F⁺` follows
by reversing the orientation.

## Main results

* `TauCeti.SmoothForm.neg_alternatingFormInner_roughLaplacian_div_sqrt_le`: Kato's inequality.
* `TauCeti.SmoothForm.roughLaplacian_antiSelfDualPart`: `∇*∇(F⁻) = (∇*∇F)⁻`.
* `TauCeti.SmoothForm.abs_alternatingFormInner_roughLaplacian_antiSelfDualPart_sub_le`: the bound on
  `⟨∇*∇F⁻, F⁻⟩ - ⟨d d* F, F⁻⟩`.
* `TauCeti.SmoothForm.neg_laplaceBeltrami_sqrt_antiSelfDualPart_le`: the bound on
  `-Δ √(|F⁻|² + ε)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* P. Petersen, *Riemannian Geometry*, 3rd ed., Chapter 9.
-/

public section

noncomputable section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇ᵀ" => CovariantDerivative.leviCivitaConnection I M
local notation "∇²" => CovariantDerivative.continuousAlternatingMap (Fin 2)
  (CovariantDerivative.leviCivitaConnection I M) (CovariantDerivative.trivial ℝ)

/-- **Regularized Kato inequality for two-forms.** For a smooth two-form `φ` on a Riemannian
manifold and `ε > 0`, `-⟨∇*∇φ, φ⟩ / √(|φ|² + ε) ≤ Δ √(|φ|² + ε)` at every point, including the
zeros of `φ`. Here `∇*∇` is the rough Laplacian of the Levi-Civita connection on two-forms and
`Δ = div grad`. -/
theorem neg_alternatingFormInner_roughLaplacian_div_sqrt_le (φ : SmoothForm I M ℝ 2) {ε : ℝ}
    (hε : 0 < ε) (x : M) :
    -alternatingFormInner (TangentSpace I x) 2 ((∇²).roughLaplacian ∇ᵀ φ.val x) (φ.val x) /
        √(alternatingFormInner (TangentSpace I x) 2 (φ.val x) (φ.val x) + ε) ≤
      Manifold.laplaceBeltrami I
        (fun y ↦ √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε)) x := by
  have hmet := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  let K := SmoothTwoForm.innerOperator (I := I) φ
  have hK (y : M) (u w : TangentSpace I y) : φ.val y ![u, w] = ⟪K y u, w⟫ := by
    rw [SmoothTwoForm.inner_innerOperator_apply, SmoothBundleForm.eval₂_apply]
  have hφ := φ.isSmoothForm.contMDiff
  -- In terms of the skew endomorphism `K`, both `|K|²` and `⟪∇*∇K, K⟫` are twice those of `φ`.
  have hN (y : M) := ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    (hK y) (hK y)
  have hL := ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    (φ := (∇²).roughLaplacian ∇ᵀ φ.val x)
    (fun u w ↦ hmet.roughLaplacian_continuousAlternatingMap_apply_eq_inner ∇ᵀ hK hφ
      K.contMDiff x u w) (hK x)
  have hkato := hmet.neg_hilbertSchmidtInner_roughLaplacian_div_sqrt_le K.contMDiff
    (mul_pos two_pos hε) x
  have hpos (y : M) : 0 < alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε := by
    linarith [alternatingFormInner_self_nonneg (φ.val y)]
  have hq : ContMDiff I 𝓘(ℝ) 2 fun y ↦
      alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) :=
    (φ.isSmoothForm.contMDiff_alternatingFormInner φ.isSmoothForm).of_le (by simp)
  have hr : ContMDiff I 𝓘(ℝ) 2 fun y ↦
      √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε) :=
    (show ContMDiff I 𝓘(ℝ) 2 fun y ↦
      alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε by
        simpa only [Pi.add_def] using hq.add (contMDiff_const (c := ε))).sqrt fun y ↦ (hpos y).ne'
  have hfun : (fun y ↦ √((K y).hilbertSchmidtInner (K y) + 2 * ε)) =
      √2 • fun y ↦ √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε) := by
    funext y
    rw [hN, ← mul_add, Real.sqrt_mul zero_le_two, Pi.smul_apply, smul_eq_mul]
  rw [hfun, Manifold.laplaceBeltrami_smul I _ hr, hL, hN, ← mul_add,
    Real.sqrt_mul zero_le_two] at hkato
  refine le_of_mul_le_mul_left (hkato.trans' (le_of_eq ?_)) (Real.sqrt_pos.2 two_pos)
  field_simp
  rw [Real.sq_sqrt zero_le_two, mul_comm]

/-- **The rough Laplacian preserves anti-self-duality**: `∇*∇(F⁻) = (∇*∇F)⁻` for the
Levi-Civita connection. -/
theorem roughLaplacian_antiSelfDualPart (o : Manifold.Orientation I M (Fin (2 + 2)))
    (F : SmoothForm I M ℝ 2) (x : M) :
    (∇²).roughLaplacian ∇ᵀ (antiSelfDualPart o F).val x =
      antiSelfDualProjCLM o x ((∇²).roughLaplacian ∇ᵀ F.val x) := by
  have hF := F.isSmoothForm.contMDiff
  have hS := (hodgeStar o rfl F).isSmoothForm.contMDiff
  have h : (antiSelfDualPart o F).val =
      (2⁻¹ : ℝ) • (F.val - (hodgeStar o (rfl : 2 + 2 = 2 + 2) F).val) := by
    rw [coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply, coe_hodgeStar]
  rw [h, roughLaplacian_const_smul, roughLaplacian_sub _ _ hF hS, roughLaplacian_hodgeStar,
    antiSelfDualProjCLM_apply]

/-- **The Weitzenböck formula paired with the anti-self-dual part.** For a closed two-form `F` on an
oriented Riemannian four-manifold whose Riemann curvature satisfies `|R(u, w) z| ≤ C |u| |w| |z|`
at `x`, `|⟨∇*∇F⁻, F⁻⟩ - ⟨d d* F, F⁻⟩| ≤ 16 √6 C |F| |F⁻|` at `x`. -/
theorem abs_alternatingFormInner_roughLaplacian_antiSelfDualPart_sub_le
    (o : Manifold.Orientation I M (Fin (2 + 2))) (F : SmoothForm I M ℝ 2)
    (hd : mextDerivₗ I 2 F = 0) (x : M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ u w z : TangentSpace I x, ‖(∇ᵀ).curvatureTensor x u w z‖ ≤ C * ‖u‖ * ‖w‖ * ‖z‖) :
    |alternatingFormInner (TangentSpace I x) 2
        ((∇²).roughLaplacian ∇ᵀ (antiSelfDualPart o F).val x) ((antiSelfDualPart o F).val x) -
      alternatingFormInner (TangentSpace I x) 2
        ((mextDerivₗ I 1 (codifferential o rfl F)).val x) ((antiSelfDualPart o F).val x)| ≤
      16 * √6 * C * √(alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)) *
        √(alternatingFormInner (TangentSpace I x) 2 ((antiSelfDualPart o F).val x)
          ((antiSelfDualPart o F).val x)) := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (o.fact_finrank_tangentSpace x).out
  have hval : antiSelfDualProjCLM o x ((antiSelfDualPart o F).val x) =
      (antiSelfDualPart o F).val x := by
    rw [coe_antiSelfDualPart, ← RoughForm.antiSelfDualPart_eq_antiSelfDualProjCLM,
      RoughForm.antiSelfDualPart_antiSelfDualPart o even_two]
  set G := (antiSelfDualPart o F).val x
  set N := √(alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hF (a c : TangentSpace I x) : |F.val x ![a, c]| ≤ N * ‖a‖ * ‖c‖ := by
    refine ((F.val x).le_opNorm ![a, c]).trans ?_
    rw [Fin.prod_univ_two, ← mul_assoc]
    gcongr
    · exact (F.val x).norm_le_sqrt_alternatingFormInner_self
    all_goals simp
  have hW : √(alternatingFormInner (TangentSpace I x) 2
      ((∇²).roughLaplacian ∇ᵀ F.val x - (mextDerivₗ I 1 (codifferential o rfl F)).val x)
      ((∇²).roughLaplacian ∇ᵀ F.val x - (mextDerivₗ I 1 (codifferential o rfl F)).val x)) ≤
        16 * √6 * C * N := by
    refine (ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le
      (B := 16 * C * N) (mul_nonneg (by positivity) hN) fun u w ↦ ?_).trans_eq ?_
    · rw [_root_.sub_apply, mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub o rfl F hd x
          (stdOrthonormalBasis ℝ (TangentSpace I x)), sub_sub_cancel]
      refine (abs_sum_apply_curvatureTensor_le F x _ hR hF u w).trans_eq ?_
      rw [Fintype.card_fin, hdim]
      ring
    · rw [hdim, show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat]
      ring
  rw [roughLaplacian_antiSelfDualPart, alternatingFormInner_antiSelfDualProjCLM_left o even_two,
    hval, ← LinearMap.sub_apply, ← map_sub]
  exact (ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt _ _).trans (by gcongr)

/-- **The Laplacian of the norm of the anti-self-dual part of a closed two-form.** On an oriented
Riemannian four-manifold let `F` be a closed two-form, and suppose that the Riemann curvature
satisfies `|R(u, w) z| ≤ C |u| |w| |z|` at `x`. Then for every `ε > 0`, at `x`,
`-Δ √(|F⁻|² + ε) ≤ ⟨d d* F, F⁻⟩ / √(|F⁻|² + ε) + 16 √6 C |F|`. -/
theorem neg_laplaceBeltrami_sqrt_antiSelfDualPart_le
    (o : Manifold.Orientation I M (Fin (2 + 2))) (F : SmoothForm I M ℝ 2)
    (hd : mextDerivₗ I 2 F = 0) {ε : ℝ} (hε : 0 < ε) (x : M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ u w z : TangentSpace I x, ‖(∇ᵀ).curvatureTensor x u w z‖ ≤ C * ‖u‖ * ‖w‖ * ‖z‖) :
    -Manifold.laplaceBeltrami I (fun y ↦ √(alternatingFormInner (TangentSpace I y) 2
        ((antiSelfDualPart o F).val y) ((antiSelfDualPart o F).val y) + ε)) x ≤
      alternatingFormInner (TangentSpace I x) 2
          ((mextDerivₗ I 1 (codifferential o rfl F)).val x) ((antiSelfDualPart o F).val x) /
        √(alternatingFormInner (TangentSpace I x) 2
          ((antiSelfDualPart o F).val x) ((antiSelfDualPart o F).val x) + ε) +
      16 * √6 * C * √(alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)) := by
  have hkato := neg_alternatingFormInner_roughLaplacian_div_sqrt_le (antiSelfDualPart o F) hε x
  have hW := (abs_le.1
    (abs_alternatingFormInner_roughLaplacian_antiSelfDualPart_sub_le o F hd x hC hR)).2
  set G := (antiSelfDualPart o F).val x
  have hle : √(alternatingFormInner (TangentSpace I x) 2 G G) ≤
      √(alternatingFormInner (TangentSpace I x) 2 G G + ε) := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < √(alternatingFormInner (TangentSpace I x) 2 G G + ε) :=
    Real.sqrt_pos.2 (by linarith [alternatingFormInner_self_nonneg G])
  rw [neg_div] at hkato
  refine (neg_le_of_neg_le hkato).trans ?_
  rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  have : 16 * √6 * C * √(alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)) *
      √(alternatingFormInner (TangentSpace I x) 2 G G) ≤
      16 * √6 * C * √(alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)) *
        √(alternatingFormInner (TangentSpace I x) 2 G G + ε) := by gcongr
  linarith

end TauCeti.SmoothForm
