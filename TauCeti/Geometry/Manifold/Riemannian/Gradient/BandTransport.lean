/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlowDerivative
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ScalarLift
public import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.MFDeriv.Slice

/-!
# Quantitative transport across a compact band of regular levels

The gradient scaled to unit descent speed transports the levels in a compact regular band.
A lower Hessian bound along the levels and a positive lower gradient bound control the
differential of the transport.
The same exponential factor controls the length of a curve differentiable on an open
parameter interval whose image there lies in the top level of the band.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geometry & Topology 12 (2008), §46.
* <https://github.com/frenzymath/lean-eval-submissions>
* <https://github.com/frenzymath/PoincareConjecture>
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A compact set where the gradient is nonzero has a neighbourhood on which the lift of `-1`
agrees with a smooth complete field. -/
private theorem exists_complete_eq_gradientLift_neg_one {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {K : Set M} (hK : IsCompact K)
    (hgrad : ∀ x ∈ K, 0 < ‖mgradient I f x‖) :
    ∃ (X : (y : M) → TangentSpace I y) (W : Set M),
      ContMDiff I I.tangent ∞ (T% X) ∧ IsCompleteVectorField X ∧ IsOpen W ∧ K ⊆ W ∧
      ∀ y ∈ W, X y = gradientLift I f (-1 : ℝ) y ∧ IsRegularPoint I 𝓘(ℝ) f y := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let V := (fun y ↦ ‖mgradient I f y‖) ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := isOpen_Ioi.preimage (continuous_norm_mgradient (hf.of_le (by simp)))
  have hregular (y : M) (hy : y ∈ V) : IsRegularPoint I 𝓘(ℝ) f y :=
    isRegularPoint_iff_mvfderiv_ne_zero.2
      (mgradient_eq_zero_iff.not.1 (norm_ne_zero_iff.1 (ne_of_gt hy)))
  let Z : (y : M) → TangentSpace I y := fun y ↦ gradientLift I f (-1 : ℝ) y
  have hfield : ContMDiffOn I I.tangent ∞ (T% Z) V := fun y hy ↦
    (contMDiffAt_gradientLift hf (hregular y hy) _).contMDiffWithinAt
  obtain ⟨X, hX, hc, hEq, _, _⟩ := hK.exists_isCompleteVectorField_eventuallyEq
    (n := ⊤) le_top hV hfield hgrad
  obtain ⟨W, hW, hKW, hWX⟩ := mem_nhdsSet_iff_exists.1 (hEq.and (hV.mem_nhdsSet.2 hgrad))
  exact ⟨X, W, hX, hc, hW, hKW, fun y hy ↦ ⟨(hWX hy).1, hregular y (hWX hy).2⟩⟩

omit [T2Space M] [BoundarylessManifold I M] in
/-- The lower Hessian and gradient bounds give an upper bound for the diagonal covariant
pairing of the descent field. -/
private theorem inner_leviCivitaConnection_le_of_eventuallyEq_gradientLift_neg_one
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {X : (y : M) → TangentSpace I y}
    {x : M} (hX : MDiffAt (T% X) x) (hreg : IsRegularPoint I 𝓘(ℝ) f x)
    (heq : ∀ᶠ y in 𝓝 x, X y = gradientLift I f (-1 : ℝ) y)
    {l C : ℝ} (hl : 0 < l) (hC : 0 ≤ C) (hgrad : l ≤ ‖mgradient I f x‖)
    (v : TangentSpace I x) (hv : mvfderiv I f x v = 0)
    (hhess : -C * ‖v‖ ^ 2 ≤ hessian I f x v v) :
    ⟪leviCivitaConnection I M X x v, v⟫_ℝ ≤ (C / l ^ 2) * ‖v‖ ^ 2 := by
  have hG := norm_ne_zero_iff.1 (ne_of_gt (hl.trans_le hgrad))
  have hlift := (contMDiffAt_gradientLift hf hreg (-1 : ℝ)).mdifferentiableAt (by simp)
  have heq' := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hX hlift Filter.univ_mem heq
  rw [heq', inner_leviCivitaConnection_gradientLift_real (hf.contMDiffAt.of_le (by simp))
    hG _ v v hv, neg_one_mul]
  calc
    _ ≤ (‖mgradient I f x‖ ^ 2)⁻¹ * (C * ‖v‖ ^ 2) := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (C / ‖mgradient I f x‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (C / l ^ 2) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC (sq_pos_of_pos hl) (by gcongr)) (sq_nonneg _)

/-- The time difference of two levels maps the first level into the second whenever the flow
preserves the band and decreases the level at unit speed. -/
private theorem mapsTo_level_of_band_descent {N : Type*} {f : N → ℝ} {U : Set N} {a b c d : ℝ}
    {ψ : ℝ → N → N}
    (hmove : ∀ x ∈ U ∩ f ⁻¹' Icc a b, ∀ t : ℝ, f x - t ∈ Icc a b →
      ψ t x ∈ U ∩ f ⁻¹' Icc a b ∧ f (ψ t x) = f x - t)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    MapsTo (ψ (c - d)) (U ∩ f ⁻¹' {c}) (U ∩ f ⁻¹' {d}) := by
  intro x hx
  have hxc : f x = c := mem_singleton_iff.1 hx.2
  have hvalue : f x - (c - d) = d := by rw [hxc, sub_sub_cancel]
  have hxK : x ∈ f ⁻¹' Icc a b := by simpa only [mem_preimage, hxc] using hc
  obtain ⟨hmem, hdesc⟩ := hmove x ⟨hx.1, hxK⟩ (c - d) (hvalue.symm ▸ hd)
  exact ⟨hmem.1, mem_singleton_iff.2 (hdesc.trans hvalue)⟩

/-- A smooth flow moves points within a compact regular band at unit descent speed whenever
the shifted level stays in the band. It identifies the top level with the bottom level.
Its differential on level tangents enlarges norms by at most
`exp ((C / l²) * (b - a))` when the gradient norm is at least `l > 0` and the Hessian is at
least `-C` times the metric on level tangents. -/
theorem exists_flow_bijOn_level_norm_mfderiv_le_exp {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {U : Set M} (hU : IsOpen U) {l C a b : ℝ}
    (hl : 0 < l) (hC : 0 ≤ C) (hab : a ≤ b)
    (hK : IsCompact (U ∩ f ⁻¹' Icc a b))
    (hgrad : ∀ x ∈ U ∩ f ⁻¹' Icc a b, l ≤ ‖mgradient I f x‖)
    (hhess : ∀ x ∈ U ∩ f ⁻¹' Icc a b, ∀ v : TangentSpace I x, mvfderiv I f x v = 0 →
      -C * ‖v‖ ^ 2 ≤ hessian I f x v v) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x ∈ U ∩ f ⁻¹' Icc a b, ∀ t : ℝ, f x - t ∈ Icc a b →
        ψ t x ∈ U ∩ f ⁻¹' Icc a b ∧ f (ψ t x) = f x - t) ∧
      BijOn (ψ (b - a)) (U ∩ f ⁻¹' {b}) (U ∩ f ⁻¹' {a}) ∧
      ∀ x ∈ U ∩ f ⁻¹' {b}, ∀ v : TangentSpace I x, mvfderiv I f x v = 0 →
        ‖mfderiv I I (ψ (b - a)) x v‖ ≤ Real.exp ((C / l ^ 2) * (b - a)) * ‖v‖ := by
  obtain ⟨X, W, hX, hc, hW, hKW, hWX⟩ := exists_complete_eq_gradientLift_neg_one hf hK
    (fun x hx ↦ hl.trans_le (hgrad x hx))
  have hXW (y : M) (hy : y ∈ W) : mvfderiv I f y (X y) = -1 := by
    rw [(hWX y hy).1]
    exact mvfderiv_gradientLift (hWX y hy).2 _
  let hX1 : ContMDiff I I.tangent 1 (T% X) := hX.of_le (by simp)
  let hX2 : ContMDiff I I.tangent 2 (T% X) := hX.of_le (by simp)
  let ψ := globalFlow X hX1 hc
  have hmove {x : M} (hx : x ∈ U ∩ f ⁻¹' Icc a b) {t : ℝ} (ht : f x - t ∈ Icc a b) :=
    globalFlow_mem_and_apply_eq_sub hX1 hc hU hW hK.isClosed hKW hXW hx ht
  have hdesc (x : M) (hx : x ∈ U ∩ f ⁻¹' Icc a b) (t : ℝ) (ht : f x - t ∈ Icc a b) :=
    hmove hx ht t right_mem_uIcc
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hreverse : MapsTo (ψ (-(b - a))) (U ∩ f ⁻¹' {a}) (U ∩ f ⁻¹' {b}) := by
    rw [neg_sub]
    exact mapsTo_level_of_band_descent hdesc ha hb
  have hbij : BijOn (ψ (b - a)) (U ∩ f ⁻¹' {b}) (U ∩ f ⁻¹' {a}) :=
    (ψ.toHomeomorph (b - a)).toEquiv.bijOn' (mapsTo_level_of_band_descent hdesc hb ha) hreverse
  refine ⟨ψ, contMDiff_globalFlow_uncurry hc (n := ⊤) le_top hX, hdesc, hbij, ?_⟩
  intro x hx v hv
  have hxb : f x = b := mem_singleton_iff.1 hx.2
  have hxK : x ∈ U ∩ f ⁻¹' Icc a b :=
    ⟨hx.1, by simpa only [mem_preimage, hxb] using hb⟩
  have hvalue : f x - (b - a) = a := by rw [hxb, sub_sub_cancel]
  have htraj (s : ℝ) (hs : s ∈ Icc 0 (b - a)) : ψ s x ∈ U ∩ f ⁻¹' Icc a b :=
    (hmove hxK (hvalue.symm ▸ ha) s (Icc_subset_uIcc hs)).1
  apply norm_mfderiv_globalFlow_le_exp hX2 hc (sub_nonneg.mpr hab)
  intro s hs
  let u := mfderiv I I (ψ s) x v
  have hk := htraj s (Ico_subset_Icc_self hs)
  have hψs := (contMDiff_globalFlow_apply hc (n := 2) (by simp) hX2 s).mdifferentiable
    (by simp) x
  have hlevel : (f ∘ ψ s) =ᶠ[𝓝 x] fun y ↦ f y - s :=
    eventually_apply_globalFlow_eq_sub hX1 hc hW hXW (fun r hr ↦ hKW (htraj r (by
      rw [uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans hs.2.le⟩)))
  have hu : mvfderiv I f (ψ s x) u = 0 := by
    rw [← mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp)) hψs,
      hlevel.mvfderiv_eq, mvfderiv_sub_const, hv]
  have hnear : ∀ᶠ y in 𝓝 (ψ s x), y ∈ W := hW.mem_nhds (hKW hk)
  exact inner_leviCivitaConnection_le_of_eventuallyEq_gradientLift_neg_one hf
    (hX.mdifferentiableAt (by simp)) (hWX _ (hKW hk)).2 (hnear.mono fun y hy ↦ (hWX y hy).1)
    hl hC (hgrad _ hk) u hu (hhess _ hk u hu)

/-- Across a compact band of regular levels from `a` to `b`, suppose the gradient norm is
at least `l > 0` and the Hessian is at least `-C` times the metric on level tangents.
There is a smooth bijection from the top level to the bottom level which increases the
length of curves differentiable on `Ioo s t` and mapping `Ioo s t` into `U ∩ f ⁻¹' {b}`
by at most the factor `exp ((C / l²) * (b - a))`. -/
theorem exists_bijOn_level_pathELength_le_exp_mul {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {U : Set M} (hU : IsOpen U) {l C a b : ℝ}
    (hl : 0 < l) (hC : 0 ≤ C) (hab : a ≤ b)
    (hK : IsCompact (U ∩ f ⁻¹' Icc a b))
    (hgrad : ∀ x ∈ U ∩ f ⁻¹' Icc a b, l ≤ ‖mgradient I f x‖)
    (hhess : ∀ x ∈ U ∩ f ⁻¹' Icc a b, ∀ v : TangentSpace I x, mvfderiv I f x v = 0 →
      -C * ‖v‖ ^ 2 ≤ hessian I f x v v) :
    ∃ Q : M → M, ContMDiff I I ∞ Q ∧ BijOn Q (U ∩ f ⁻¹' {b}) (U ∩ f ⁻¹' {a}) ∧
      ∀ (γ : ℝ → M) (s t : ℝ),
        MDifferentiableOn 𝓘(ℝ) I γ (Ioo s t) →
        MapsTo γ (Ioo s t) (U ∩ f ⁻¹' {b}) →
        Manifold.pathELength I (Q ∘ γ) s t ≤
          ((Real.exp (C / l ^ 2 * (b - a))).toNNReal : ℝ≥0∞) * Manifold.pathELength I γ s t := by
  obtain ⟨ψ, hψ, _, hbij, hbound⟩ :=
    exists_flow_bijOn_level_norm_mfderiv_le_exp hf hU hl hC hab hK hgrad hhess
  let Q := ψ (b - a)
  have hQ : ContMDiff I I ∞ Q := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨Q, hQ, hbij, fun γ s t hγ hmaps ↦ ?_⟩
  refine pathELength_comp_le_mul_of_norm_mfderiv_le (f := Q) hγ
    (fun _ _ ↦ hQ.mdifferentiableAt (by simp)) fun q hq ↦ ?_
  have hconst : (f ∘ γ) =ᶠ[𝓝 q] (fun _ ↦ b) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
    exact mem_singleton_iff.mp (hmaps hr).2
  have hv : mvfderiv I f (γ q) (mfderiv 𝓘(ℝ) I γ q 1) = 0 :=
    mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const (K := 𝓘(ℝ, ℝ)) hconst 1
  simpa only [Real.coe_toNNReal _ (Real.exp_pos _).le] using hbound (γ q) (hmaps hq) _ hv

end TauCeti.Manifold
