/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.InterValued
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Bilinear complex interpolation

Let `(X₀, X₁)`, `(Y₀, Y₁)` and `(Z₀, Z₁)` be Banach couples and `0 ≤ θ ≤ 1`. Calderón's bilinear
interpolation theorem (Bergh–Löfström, Theorem 4.4.1) says that a bounded bilinear map
`T : (X₀ ∩ X₁) × (Y₀ ∩ Y₁) → Z₀ ∩ Z₁` of the intersections with the two endpoint bounds

`‖T x y‖_{Z₀} ≤ M₀ ‖x‖_{X₀} ‖y‖_{Y₀}`, `‖T x y‖_{Z₁} ≤ M₁ ‖x‖_{X₁} ‖y‖_{Y₁}`

extends to a bounded bilinear map `[X₀, X₁]_θ × [Y₀, Y₁]_θ → [Z₀, Z₁]_θ` of norm at most
`M₀ ^ (1 - θ) * M₁ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_bilin_of_forall_inter`).

The typical application is to pointwise products. Pointwise multiplication is bounded
`H^{k,p} × H^{k,p} → H^{k,p}` on the Bessel-potential spaces of integer order `k` with `k p > n`;
interpolating two such endpoints `(k₀, p₀)` and `(k₁, p₁)` through the identification
`[H^{k₀,p₀}, H^{k₁,p₁}]_θ = H^{s,p}` gives the product on the spaces `H^{s,p}` of fractional order
in between.

## Main results

* `TauCeti.CompatibleCouple.ComplexMethodSpace.exists_bilin_of_forall_inter`: **Calderón's bilinear
  interpolation theorem.**

## The argument

The key estimate is `‖T x y‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖x‖_θ * ‖y‖_θ` on the intersections. At
`θ = 0` and `θ = 1` it is an endpoint bound, since there the `θ` norm of an element of the
intersection is its `X₀` or `X₁` norm. For `0 < θ < 1`, by
`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_inter_of_norm_ofInter_lt`, `x` and `y` are the
values at `θ` of bounded holomorphic functions `Φ` and `Χ` on the strip, with values in the
intersections and boundary values of norm less than `r > ‖x‖_θ` and `s > ‖y‖_θ`. Then
`z ↦ T (Φ z) (Χ z)` is an admissible function of `(Z₀, Z₁)`, and on the boundary line `re z = j`
its norm in `Z_j` is at most `M_j r s`. After multiplication by the scalar function
`TauCeti.Complex.HadamardThreeLines.scaleFactor M₀ M₁`, of modulus `M_j⁻¹` on the line `re z = j`,
both boundary bounds become `r s`, and the value at `θ` gives the estimate. Since the intersection
is dense in each complex interpolation space
(`TauCeti.CompatibleCouple.ComplexMethodSpace.denseRange_ofInter`), the estimate extends `T` one
variable at a time.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190 (multilinear interpolation).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 4.4.1.
-/

public noncomputable section

open Bornology Complex Complex.HadamardThreeLines Filter Set Topology
open TauCeti.Complex.HadamardThreeLines
open scoped BoundedContinuousFunction

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V Y₀ Y₁ W Z₀ Z₁ U : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℂ Z₁]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U] [T1Space U]
  {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}
  {E : CompatibleCouple ℂ Z₀ Z₁ U}

namespace ComplexMethodSpace

/-- **The strip function of a product.** Let `T` be a bilinear map of the intersections with
endpoint bounds `M₀, M₁ > 0`, and let `Φ` and `Χ` be bounded holomorphic functions on the strip
with values in the intersections, whose boundary values have norm at most `r` and `s`. Then
`z ↦ scaleFactor M₀ M₁ z • T (Φ z) (Χ z)` is a bounded-boundary strip function of `(Z₀, Z₁)` whose
traces have norm at most `r * s`. -/
private theorem exists_isBoundedStripFunction_scaleFactor_smul_apply
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    {Φ : ℂ → C.inter} {Χ : ℂ → D.inter} (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hΧ : DiffContOnCl ℂ Χ (verticalStrip 0 1)) (hΦb : IsBounded (Φ '' verticalClosedStrip 0 1))
    (hΧb : IsBounded (Χ '' verticalClosedStrip 0 1)) {r s : ℝ}
    (hΦ₀ : ∀ t : ℝ, ‖C.interFst (Φ (t * I))‖ ≤ r)
    (hΦ₁ : ∀ t : ℝ, ‖C.interSnd (Φ (1 + t * I))‖ ≤ r)
    (hΧ₀ : ∀ t : ℝ, ‖D.interFst (Χ (t * I))‖ ≤ s)
    (hΧ₁ : ∀ t : ℝ, ‖D.interSnd (Χ (1 + t * I))‖ ≤ s) :
    ∃ g : (ℝ →ᵇ Z₀) × (ℝ →ᵇ Z₁), E.IsBoundedStripFunction
      (fun z ↦ scaleFactor M₀ M₁ z • E.fstToSum (E.interFst (T (Φ z) (Χ z)))) g ∧
        ‖g‖ ≤ r * s := by
  set σ := scaleFactor M₀ M₁
  have hσ := differentiable_scaleFactor M₀ M₁
  have hr : 0 ≤ r := (norm_nonneg _).trans (hΦ₀ 0)
  have hs : 0 ≤ s := (norm_nonneg _).trans (hΧ₀ 0)
  -- the product `P z = T (Φ z) (Χ z)`, holomorphic on the strip with values in the intersection
  set P : ℂ → E.inter := fun z ↦ T (Φ z) (Χ z)
  have hP : DiffContOnCl ℂ P (verticalStrip 0 1) := by
    refine ⟨?_, ?_⟩
    · exact (T.differentiable.comp_differentiableOn hΦ.differentiableOn).clm_apply
        hΧ.differentiableOn
    · exact (T.continuous.comp_continuousOn hΦ.continuousOn).clm_apply hΧ.continuousOn
  have hPc : ContinuousOn P (verticalClosedStrip 0 1) :=
    closure_verticalStrip zero_lt_one ▸ hP.continuousOn
  have hc₀ : Continuous fun t : ℝ ↦ σ (t * I) • E.interFst (P (t * I)) :=
    (hσ.continuous.comp (by fun_prop)).smul
      (E.interFst.continuous.comp (hPc.comp_continuous (by fun_prop) fun t ↦ by simp))
  have hc₁ : Continuous fun t : ℝ ↦ σ (1 + t * I) • E.interSnd (P (1 + t * I)) :=
    (hσ.continuous.comp (by fun_prop)).smul
      (E.interSnd.continuous.comp (hPc.comp_continuous (by fun_prop) fun t ↦ by simp))
  have hb₀ (t : ℝ) : ‖σ (t * I) • E.interFst (P (t * I))‖ ≤ r * s := by
    rw [norm_smul, norm_scaleFactor_mul_I hM₀, inv_mul_le_iff₀ hM₀]
    exact (h₀ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hΦ₀ t) (hΧ₀ t) (norm_nonneg _) hr) hM₀.le)
  have hb₁ (t : ℝ) : ‖σ (1 + t * I) • E.interSnd (P (1 + t * I))‖ ≤ r * s := by
    rw [norm_smul, norm_scaleFactor_one_add_mul_I hM₁, inv_mul_le_iff₀ hM₁]
    exact (h₁ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hΦ₁ t) (hΧ₁ t) (norm_nonneg _) hr) hM₁.le)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hΦb
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.1 hΧb
  have hPM : ∀ z ∈ verticalClosedStrip 0 1, ‖E.fstToSum (E.interFst (P z))‖ ≤ M₀ * (M * N) :=
    fun z hz ↦ ((E.norm_fstToSum_le _).trans (h₀ _ _)).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul ((C.norm_interFst_le _).trans (hM _ (mem_image_of_mem _ hz)))
        ((D.norm_interFst_le _).trans (hN _ (mem_image_of_mem _ hz))) (norm_nonneg _)
        ((norm_nonneg _).trans (hM _ (mem_image_of_mem _ hz)))) hM₀.le
  refine ⟨(.ofNormedAddCommGroup _ hc₀ _ hb₀, .ofNormedAddCommGroup _ hc₁ _ hb₁),
    ⟨hσ.diffContOnCl.smul ((E.fstToSum ∘L E.interFst).differentiable.comp_diffContOnCl hP),
      isBounded_iff_forall_norm_le.2 ⟨Real.exp (|Real.log M₀| + |Real.log M₁|) * (M₀ * (M * N)),
        ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩,
    norm_prod_le_iff.2
      ⟨BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₀ (mul_nonneg hr hs) hb₀,
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₁ (mul_nonneg hr hs) hb₁⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul]
    exact mul_le_mul (norm_scaleFactor_le hz) (hPM z hz) (norm_nonneg _) (by positivity)
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul]
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul, E.fstToSum_interFst]

variable [ContinuousAdd V] [T1Space V] [ContinuousAdd W] [T1Space W]
  [CompleteSpace X₀] [CompleteSpace X₁] [CompleteSpace Y₀] [CompleteSpace Y₁]

/-- The estimate `‖T x y‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖x‖_θ * ‖y‖_θ` for `0 < θ < 1` and strictly
positive bounds. -/
private theorem norm_ofInter_apply_le_of_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    (x : C.inter) (y : D.inter) :
    ‖ofInter θ (T x y)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * (‖ofInter θ x‖ * ‖ofInter θ y‖) := by
  have hθI : θ ∈ Icc 0 1 := Ioo_subset_Icc_self hθ
  set K := M₀ ^ (1 - θ) * M₁ ^ θ
  -- the estimate with `‖x‖_θ + ε` and `‖y‖_θ + ε`, from the strip function of a product
  have key (ε : ℝ) (hε : 0 < ε) :
      ‖ofInter θ (T x y)‖ ≤ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε)) := by
    obtain ⟨Φ, hΦ, hΦb, hΦθ, hΦ₀, hΦ₁⟩ :=
      exists_inter_of_norm_ofInter_lt hθ (lt_add_of_pos_right ‖ofInter θ x‖ hε)
    obtain ⟨Χ, hΧ, hΧb, hΧθ, hΧ₀, hΧ₁⟩ :=
      exists_inter_of_norm_ofInter_lt hθ (lt_add_of_pos_right ‖ofInter θ y‖ hε)
    obtain ⟨g, hg, hgn⟩ := exists_isBoundedStripFunction_scaleFactor_smul_apply T hM₀ hM₁ h₀ h₁
      hΦ hΧ hΦb hΧb (fun t ↦ (hΦ₀ t).le) (fun t ↦ (hΦ₁ t).le) (fun t ↦ (hΧ₀ t).le)
      (fun t ↦ (hΧ₁ t).le)
    have hn := norm_le_of_isBoundedStripFunction hθI hg
      (u := scaleFactor M₀ M₁ θ • ofInter θ (T x y)) (by simp [toSum_ofInter hθI, hΦθ, hΧθ])
    rw [norm_smul] at hn
    calc ‖ofInter θ (T x y)‖
        = K * (‖scaleFactor M₀ M₁ θ‖ * ‖ofInter θ (T x y)‖) := by
          rw [← mul_assoc, mul_comm K, norm_scaleFactor_mul_rpow hM₀ hM₁ θ, one_mul]
      _ ≤ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε)) :=
          mul_le_mul_of_nonneg_left (hn.trans hgn) (by positivity)
  have hlim : Tendsto (fun ε : ℝ ↦ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε))) (𝓝[>] 0)
      (𝓝 (K * (‖ofInter θ x‖ * ‖ofInter θ y‖))) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦
      K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε))).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- The estimate `‖T x y‖_θ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖x‖_θ * ‖y‖_θ` on the intersections. -/
private theorem norm_ofInter_apply_le {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    (x : C.inter) (y : D.inter) :
    ‖ofInter θ (T x y)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * (‖ofInter θ x‖ * ‖ofInter θ y‖) := by
  -- at the endpoints the `θ` norm on the intersection is the `X₀` or `X₁` norm
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · simpa using h₀ x y
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · simpa using h₁ x y
  -- in between, the bounds `M₀ + ε` and `M₁ + ε` are strictly positive for `ε > 0`
  exact le_rpow_mul_rpow_mul_of_forall_pos hθ fun ε hε ↦
    norm_ofInter_apply_le_of_pos ⟨hθ₀, hθ₁⟩ T (by linarith) (by linarith)
      (fun x y ↦ (h₀ x y).trans (by gcongr; linarith))
      (fun x y ↦ (h₁ x y).trans (by gcongr; linarith)) x y

variable [CompleteSpace Z₀] [CompleteSpace Z₁]

/-- **Calderón's bilinear interpolation theorem** (Bergh–Löfström, Theorem 4.4.1). Let
`(X₀, X₁)`, `(Y₀, Y₁)` and `(Z₀, Z₁)` be Banach couples and `0 ≤ θ ≤ 1`. Let
`T : (X₀ ∩ X₁) × (Y₀ ∩ Y₁) → Z₀ ∩ Z₁` be a bounded bilinear map with

`‖T x y‖_{Z₀} ≤ M₀ ‖x‖_{X₀} ‖y‖_{Y₀}` and `‖T x y‖_{Z₁} ≤ M₁ ‖x‖_{X₁} ‖y‖_{Y₁}`.

Then `T` extends to a bounded bilinear map `[X₀, X₁]_θ × [Y₀, Y₁]_θ → [Z₀, Z₁]_θ` of norm at most
`M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem exists_bilin_of_forall_inter {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖)) :
    ∃ T' : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ,
      ‖T'‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ ∧
        ∀ x y, T' (ofInter θ x) (ofInter θ y) = ofInter θ (T x y) := by
  set K := M₀ ^ (1 - θ) * M₁ ^ θ
  have hK : 0 ≤ K := by positivity
  have hb (x : C.inter) (y : D.inter) :
      ‖(ofInter θ ∘L T x) y‖ ≤ K * ‖ofInter θ x‖ * ‖ofInter θ y‖ := by
    rw [mul_assoc]; exact norm_ofInter_apply_le hθ T hM₀ hM₁ h₀ h₁ x y
  -- for fixed `x`, extend `y ↦ T x y` from the dense subspace `Y₀ ∩ Y₁` of `[Y₀, Y₁]_θ`
  set A : C.inter → D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ := fun x ↦
    (ofInter θ ∘L T x).toLinearMap.extendOfNorm (ofInter θ).toLinearMap
  have hA (x : C.inter) (y : D.inter) : A x (ofInter θ y) = ofInter θ (T x y) :=
    LinearMap.extendOfNorm_eq (denseRange_ofInter (C := D) θ) ⟨_, hb x⟩ y
  have hAn (x : C.inter) : ‖A x‖ ≤ K * ‖ofInter θ x‖ :=
    LinearMap.opNorm_extendOfNorm_le (denseRange_ofInter (C := D) θ) (by positivity) (hb x)
  -- then extend `x ↦ A x` from the dense subspace `X₀ ∩ X₁` of `[X₀, X₁]_θ`
  set A' : C.inter →ₗ[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ :=
    { toFun := A
      map_add' x x' := ext_ofInter (C := D) fun y ↦ by simp only [add_apply, hA, map_add]
      map_smul' c x := ext_ofInter (C := D) fun y ↦ by
        simp only [smul_apply, hA, map_smul, RingHom.id_apply] }
  refine ⟨A'.extendOfNorm (ofInter θ).toLinearMap,
    LinearMap.opNorm_extendOfNorm_le (denseRange_ofInter (C := C) θ) hK hAn, fun x y ↦ ?_⟩
  have hA' : A'.extendOfNorm (ofInter θ).toLinearMap (ofInter θ x) = A x :=
    LinearMap.extendOfNorm_eq (denseRange_ofInter (C := C) θ) ⟨K, hAn⟩ x
  rw [hA', hA]

end ComplexMethodSpace

end TauCeti.CompatibleCouple
