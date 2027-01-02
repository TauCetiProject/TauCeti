/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Normed.Module.Alternating.PositiveOneOne
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Normed.Module.Alternating.TwoForm
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.PrescribedPoints
import TauCeti.MeasureTheory.Function.Jacobian.NearIdentity
import TauCeti.MeasureTheory.Integral.Bochner.PositivePart
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Nearly positive two-forms are positive on some pseudoholomorphic disc

Let `J` be a `C¹` almost complex structure near `0` in a finite-dimensional complex inner product
space `F`, with `J(0) = i`. A two-form `p` is a positive `(1,1)`-form at `y` if
`p(J v, w) = -p(v, J w)` and `p(v, J v) ≥ 0`; its integral over every `J`-holomorphic disc is then
nonnegative. Let `f` be a continuous two-form that is only close to the positive `(1,1)`-forms in
`L¹`, and let `V` be a small `C¹` `J`-holomorphic disc. The integral of `f` over `V` itself is not
controlled, since `V` is a set of measure zero. This file shows that `f` has positive integral over
some `J`-holomorphic disc arbitrarily close to `V`, as soon as the mass of `f` near one point `V a`
is large compared with the distance of `f` to the positive forms.

In Taubes's construction of pseudoholomorphic curves from solutions of the Seiberg–Witten equations
at large parameter `r`, `f` is a form representing `2π c₁` of a line bundle that vanishes in the
vacuum region, its distance to the positive forms in `L¹` is `O(r^(-1/2))`, and its mass near a
point of the support of the limit current stays bounded below.

**The argument.** Suppose that `f` has integral at most `0` over all discs near `V`.

* *Averaging.* Let `u` be a disc near `V`. There are discs `u_c`, for small `c ∈ F`, close to the
  translates `u + c` (`ContDiffAt.exists_pos_forall_exists_forall_eq_of_eval_eq_zero`, with the
  constant polynomial). The integral of `f` over each of them is at most `0`, so the integral of its
  positive part is at most that of its negative part. For fixed `z` the map `c ↦ u_c(z)` is close to
  a translation, and it changes integrals by at most a factor `2`. By Tonelli's theorem, the average
  over `c` shows that the positive part of `y ↦ f(y)(ξ, J ξ)`, where `ξ = ∂ₛu(a)`, has integral near
  `u(a)` at most a small multiple of that of `‖f‖`, plus a constant times the integral of the
  distance of `f` to the positive forms, which bounds the negative part of `f` on complex lines.
* *Tilting.* There are finitely many discs `u` near `V` with `u(a) = V(a)` whose tangent lines
  there span `F`: they are close to `V + (z - a) c` for `c = 0` and for small multiples `c` of the
  vectors of a basis.
* *Positive forms.* A positive `(1,1)`-form is bounded by a constant times the sum of its values on
  the complex lines through a spanning set of vectors. So the estimates for the tilted discs bound
  the mass of `f` near `V(a)` by a constant times the integral of its distance to the positive
  forms.

## Main results

* `ContDiffAt.exists_pos_forall_exists_forall_integral_pos`: a nearly positive two-form with enough
  mass near a point of a small pseudoholomorphic disc has positive integral over a
  pseudoholomorphic disc arbitrarily close to it.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter III, §1 (positive
  forms).
-/

public section

noncomputable section

open Metric Set Filter MeasureTheory Module
open scoped ENNReal NNReal Topology Polynomial

namespace TauCeti

/-! ### Families of discs -/
section Discs
variable {F : Type*} [NormedAddCommGroup F]

/-- A `C¹` solution `u` of `∂ₛu + J(u) ∂ₜu = 0` on the open set `U`. -/
private structure IsCRDisc [NormedSpace ℝ F] (J : F → F →L[ℝ] F) (U : Set ℂ) (u : ℂ → F) :
    Prop where
  contDiffOn : ContDiffOn ℝ 1 u U
  eq_zero : ∀ z ∈ U, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0

/-- Discs for the equation stay discs under a real rescaling of the domain. -/
private theorem IsCRDisc.comp_smul [NormedSpace ℝ F] {J : F → F →L[ℝ] F} {u : ℂ → F} {s t : ℝ}
    (hu : IsCRDisc J (ball 0 s) u) (h : ∀ z ∈ ball (0 : ℂ) t, (s * t⁻¹) • z ∈ ball (0 : ℂ) s) :
    IsCRDisc J (ball 0 t) fun z ↦ u ((s * t⁻¹) • z) where
  contDiffOn := hu.contDiffOn.comp (contDiff_const_smul (s * t⁻¹)).contDiffOn h
  eq_zero z hz := by
    have := hu.eq_zero _ (h z hz)
    simp only [fderiv_comp_smul, smul_apply, map_smul]
    rw [← smul_add, this, smul_zero]

private theorem smul_mem_ball {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) t) : (s * t⁻¹) • z ∈ ball (0 : ℂ) s := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc s * t⁻¹ * ‖z‖ < s * t⁻¹ * t := by gcongr
    _ = s := by field_simp

/-- A family of discs `u c`, for small `c`, close to the translates `V + c` of a disc `V = u 0` on
the disc of radius `s`. -/
private structure IsTranslateFamily [NormedSpace ℝ F] (J : F → F →L[ℝ] F) (s κ ρ : ℝ) (V : ℂ → F)
    (u : F → ℂ → F) : Prop where
  isCRDisc : ∀ c, IsCRDisc J (ball 0 s) (u c)
  norm_sub_sub_le : ∀ c c', ‖c‖ ≤ ρ → ‖c'‖ ≤ ρ → ∀ z ∈ ball (0 : ℂ) s,
    ‖u c z - u c' z - (c - c')‖ ≤ κ * ‖c - c'‖
  eqOn : EqOn (u 0) V (ball 0 s)
  eventually_norm_fderiv_sub_le : ∀ R < s, ∀ ε > 0, ∀ᶠ c in 𝓝 (0 : F),
    ∀ z ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ (u c) z - fderiv ℝ V z‖ ≤ ε

private theorem IsTranslateFamily.norm_sub_le [NormedSpace ℝ F]
    {J : F → F →L[ℝ] F} {s κ ρ : ℝ} {V : ℂ → F} {u : F → ℂ → F}
    (hu : IsTranslateFamily J s κ ρ V u) (hκ2 : κ ≤ 2⁻¹) {c : F}
    (hc : ‖c‖ ≤ ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) s) : ‖u c z - V z‖ ≤ 2 * ‖c‖ := by
  have h1 := hu.norm_sub_sub_le c 0 hc (by simpa using (norm_nonneg c).trans hc) z hz
  rw [hu.eqOn hz, sub_zero] at h1
  have h2 := norm_le_norm_add_norm_sub' (u c z - V z) c
  have h3 : κ * ‖c‖ ≤ 2⁻¹ * ‖c‖ := by gcongr
  linarith [norm_nonneg c]

variable [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {J : F → F →L[ℝ] F}

/-- The discs close to the translates `V + c` of a small pseudoholomorphic disc `V`. -/
private theorem exists_pos_forall_exists_translates
    (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ s, 0 < s → s ≤ 1 → ∀ V : ℂ → F, IsCRDisc J (ball 0 s) V →
      (∀ z ∈ ball (0 : ℂ) s, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) s, ‖fderiv ℝ V z‖ ≤ r) →
      ∃ ρ > 0, ∃ u : F → ℂ → F, IsTranslateFamily J s κ ρ V u := by
  obtain ⟨r, hr, H⟩ := hJ.exists_pos_forall_exists_forall_eq_of_eval_eq_zero hJ0 hJsq hκ
  refine ⟨r, hr, fun s hs hs1 V hV hVr hDV ↦ ?_⟩
  have hm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (s * (1 : ℝ)⁻¹) • z ∈ ball (0 : ℂ) s :=
    smul_mem_ball hs one_pos hz
  have hm' {z : ℂ} (hz : z ∈ ball (0 : ℂ) s) : ((1 : ℝ) * s⁻¹) • z ∈ ball (0 : ℂ) 1 :=
    smul_mem_ball one_pos hs hz
  have hV' := hV.comp_smul fun z hz ↦ hm hz
  obtain ⟨ρ, hρ, u, h1, h2, -, h4, h5, h6⟩ := H (fun z ↦ V ((s * (1 : ℝ)⁻¹) • z)) hV'.contDiffOn
    (fun z hz ↦ hVr _ (hm hz)) (fun z hz ↦ by
      rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * r := by
            gcongr
            · simpa using hs1
            · exact hDV _ (hm hz)
        _ = r := one_mul r) hV'.eq_zero 1 one_ne_zero
  have hss (z : ℂ) : (s * (1 : ℝ)⁻¹) • ((1 : ℝ) * s⁻¹) • z = z := by
    rw [smul_smul, inv_one, mul_one, one_mul, mul_inv_cancel₀ hs.ne', one_smul]
  refine ⟨ρ, hρ, fun c z ↦ u c (((1 : ℝ) * s⁻¹) • z), ?_⟩
  refine ⟨fun c ↦ IsCRDisc.comp_smul ⟨h1 c, h2 c⟩ fun z hz ↦ hm' hz,
    fun c c' hc hc' z hz ↦ by simpa using h4 c c' hc hc' _ (hm' hz),
    fun z hz ↦ by simp only [h5 (hm' hz), hss], fun R hR ε hε ↦ ?_⟩
  have hK : closedBall (0 : ℂ) (R / s) ⊆ ball 0 1 := closedBall_subset_ball ((div_lt_one hs).2 hR)
  have h7 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h6 _ hK
    (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h7 (ε * s) (by positivity)] with c hc z hz
  have hz' : ((1 : ℝ) * s⁻¹) • z ∈ closedBall (0 : ℂ) (R / s) := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul, div_eq_inv_mul]
    gcongr
  have h8 := hc _ hz'
  rw [dist_eq_norm, norm_sub_rev, fderiv_comp_smul, hss] at h8
  rw [fderiv_comp_smul]
  have h9 : ((1 : ℝ) * s⁻¹) • fderiv ℝ (u c) (((1 : ℝ) * s⁻¹) • z) - fderiv ℝ V z =
      s⁻¹ • (fderiv ℝ (u c) (((1 : ℝ) * s⁻¹) • z) - (s * (1 : ℝ)⁻¹) • fderiv ℝ V z) := by
    rw [smul_sub, smul_smul, inv_one, mul_one, one_mul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [h9, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_comm s ε]
  exact h8.le

omit [FiniteDimensional ℂ F] in
/-- If the lines through the vectors `v i` span, so do those through `D` and `D + t v i`. -/
private theorem surjective_complexLineSum_option {ι : Type*} [Fintype ι] {ξ : Option ι → F}
    {j : F →L[ℝ] F} {t : ℝ}
    (h : Function.Surjective (complexLineSum (fun i ↦ t⁻¹ • (ξ (some i) - ξ none)) j)) :
    Function.Surjective (complexLineSum ξ j) := by
  rw [surjective_complexLineSum_iff] at h ⊢
  have hξ (o) : ξ o ∈ Submodule.span ℝ (Set.range ξ ∪ Set.range fun i ↦ j (ξ i)) :=
    Submodule.subset_span (.inl ⟨o, rfl⟩)
  have hjξ (o) : j (ξ o) ∈ Submodule.span ℝ (Set.range ξ ∪ Set.range fun i ↦ j (ξ i)) :=
    Submodule.subset_span (.inr ⟨o, rfl⟩)
  refine eq_top_iff.2 (h.symm.le.trans (Submodule.span_le.2 ?_))
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hξ _) (hξ _))
  · simp only [map_smul, map_sub, SetLike.mem_coe]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hjξ _) (hjξ _))

omit [FiniteDimensional ℂ F] in
/-- The derivative of a disc close to `V + (z - a) c` at the point `a`. -/
private theorem norm_fderiv_sub_sub_le {u V : ℂ → F} {a : ℂ} {c : F} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : DifferentiableAt ℝ u a) (hV : DifferentiableAt ℝ V a) (ha : u a = V a)
    (h : ∀ᶠ z in 𝓝 a, ‖u z - V z - (z - a) • c‖ ≤ ε * ‖z - a‖) :
    ‖fderiv ℝ u a 1 - fderiv ℝ V a 1 - c‖ ≤ ε := by
  have hL : HasFDerivAt (fun z : ℂ ↦ (z - a) • c) ((ContinuousLinearMap.id ℝ ℂ).smulRight c) a :=
    ((hasFDerivAt_id a).sub_const a).smul_const c
  have := ((hu.hasFDerivAt.sub hV.hasFDerivAt).sub hL).le_of_lip' hε (by
    filter_upwards [h] with z hz
    simpa [ha] using hz)
  simpa using ContinuousLinearMap.le_of_opNorm_le _ this 1

omit [FiniteDimensional ℂ F] in
/-- The bound of `‖x‖` used for the tilted discs: `x` is close to `b c`, and `b`, `c` are
bounded. -/
private theorem norm_le_of_norm_sub_smul_le {x c : F} {b : ℂ} {ε t δ : ℝ} (hε : 0 ≤ ε)
    (h : ‖x - b • c‖ ≤ ε * ‖b‖ * ‖c‖) (hb : ‖b‖ ≤ 2) (hc : ‖c‖ ≤ t) (ht : t * (2 * (1 + ε)) ≤ δ) :
    ‖x‖ ≤ δ := by
  have h1 := norm_le_norm_add_norm_sub' x (b • c)
  rw [norm_smul] at h1
  have h2 : ε * ‖b‖ * ‖c‖ ≤ ε * 2 * t := by gcongr
  have h3 : ‖b‖ * ‖c‖ ≤ 2 * t := by gcongr
  linarith

omit [FiniteDimensional ℂ F] in
private theorem norm_inv_smul_sub_le {x e : F} {t ε : ℝ} (ht : 0 < t) (h : ‖x - t • e‖ ≤ ε * t) :
    ‖t⁻¹ • x - e‖ ≤ ε := by
  have : t⁻¹ • x - e = t⁻¹ • (x - t • e) := by
    rw [smul_sub _ _ (t • e), smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [this, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht, mul_comm]
  exact h

/-- The complex lines of `j` through the vectors `ξ i` span if `j` is close to multiplication by
`i`, and the `ξ i` are close to an orthonormal basis. -/
private theorem exists_pos_forall_surjective_complexLineSum {j₀ : F →L[ℝ] F}
    (hj₀ : ∀ v, j₀ v = Complex.I • v) :
    ∃ ε > 0, ∀ ξ : Fin (finrank ℂ F) → F, ∀ j : F →L[ℝ] F,
      (∀ i, ‖ξ i - stdOrthonormalBasis ℂ F i‖ ≤ ε) → dist j j₀ < ε →
        Function.Surjective (complexLineSum ξ j) := by
  let e := stdOrthonormalBasis ℂ F
  have he : Function.Surjective (complexLineSum e j₀) := fun x ↦
    ⟨fun i ↦ ((e.repr x i).re, (e.repr x i).im), by
      rw [complexLineSum_apply]
      conv_rhs => rw [← e.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [← Complex.re_add_im (e.repr x i)]
      rw [hj₀, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuous_complexLineSum.tendsto (⇑e, j₀)).eventually
      ((isOpen_setOf_surjective (𝕜 := ℝ)).mem_nhds he))
  refine ⟨ε / 2, half_pos hε, fun ξ j hξ hj ↦ hball (y := (ξ, j)) ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨((dist_pi_le_iff (half_pos hε).le).2 fun i ↦ (dist_eq_norm _ _).trans_le
    (hξ i)).trans_lt (half_lt_self hε), hj.trans (half_lt_self hε)⟩

/-- Through each point of a small pseudoholomorphic disc pass nearby discs whose tangent lines at
that point span the space. -/
private theorem exists_pos_forall_exists_surjective_complexLineSum
    (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ∀ V : ℂ → F, IsCRDisc J (ball 0 1) V →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      ∀ a ∈ ball (0 : ℂ) 1, ∀ s < 1, ∀ δ > 0,
      ∃ u : Option (Fin (finrank ℂ F)) → ℂ → F, (∀ i, IsCRDisc J (ball 0 1) (u i)) ∧
        (∀ i, ∀ z ∈ ball (0 : ℂ) s, ‖u i z - V z‖ ≤ δ ∧ ‖fderiv ℝ (u i) z - fderiv ℝ V z‖ ≤ δ) ∧
        (∀ i, u i a = V a) ∧
        Function.Surjective (complexLineSum (fun i ↦ fderiv ℝ (u i) a 1) (J (V a))) := by
  let e := stdOrthonormalBasis ℂ F
  obtain ⟨ε, hε, hspan⟩ := exists_pos_forall_surjective_complexLineSum hJ0
  obtain ⟨r₀, hr₀, hr₀J⟩ := Metric.eventually_nhds_iff.1
    (hJ.continuousAt.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨r, hr, H⟩ := hJ.exists_pos_forall_exists_forall_eq_of_eval_eq_zero hJ0 hJsq hε
  refine ⟨min r r₀, lt_min hr hr₀, fun V hV hVr hDV a ha s hs δ hδ ↦ ?_⟩
  obtain ⟨ρ, hρ, u, h1, h2, h3, h4, h5, h6⟩ := H V hV.contDiffOn
    (fun z hz ↦ (hVr z hz).trans_le (min_le_left _ _))
    (fun z hz ↦ (hDV z hz).trans (min_le_left _ _)) hV.eq_zero (.X - .C a)
    (Polynomial.X_sub_C_ne_zero a)
  obtain ⟨ρ', hρ', h7⟩ := Metric.eventually_nhds_iff.1 (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h6 _ (closedBall_subset_ball hs)
      (isCompact_closedBall 0 s)) δ hδ)
  obtain ⟨t, ht, htt⟩ : ∃ t > 0, t < min (min ρ ρ') (δ / (2 * (1 + ε))) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at htt
  have hcn (i) : ‖(t : ℝ) • e i‖ = t := by
    rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_of_nonneg ht.le]
  let c : Option (Fin (finrank ℂ F)) → F := fun o ↦ o.elim 0 fun i ↦ t • e i
  have hc (i) : ‖c i‖ ≤ t := by
    cases i
    · simpa [c] using ht.le
    · exact (hcn _).le
  have hu0 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (i) :
      ‖u (c i) z - V z - (z - a) • c i‖ ≤ ε * ‖z - a‖ * ‖c i‖ := by
    have := h4 (c i) 0 ((hc i).trans htt.1.1.le) (by simpa using hρ.le) z hz
    simpa [h5 hz] using this
  have haV (i) : u (c i) a = V a := h3 _ a (by simp)
  have hball' := isOpen_ball.mem_nhds ha
  have hder (i) : ‖fderiv ℝ (u (c (some i))) a 1 - fderiv ℝ V a 1 - t • e i‖ ≤ ε * t :=
    norm_fderiv_sub_sub_le (by positivity) ((h1 _).contDiffAt hball' |>.differentiableAt (by simp))
      (hV.contDiffOn.contDiffAt hball' |>.differentiableAt (by simp)) (haV _) (by
        filter_upwards [hball'] with z hz
        refine (hu0 hz (some i)).trans_eq ?_
        simp only [c, Option.elim_some, hcn]; ring)
  have hnone : fderiv ℝ (u (c none)) a = fderiv ℝ V a :=
    Filter.EventuallyEq.fderiv_eq (h5.eventuallyEq_of_mem hball')
  refine ⟨fun i ↦ u (c i), fun i ↦ ⟨h1 _, h2 _⟩, fun i z hz ↦ ⟨?_, ?_⟩, haV,
    surjective_complexLineSum_option (t := t) (hspan _ _ (fun i ↦ ?_)
      (hr₀J (by simpa using (hVr a ha).trans_le (min_le_right _ _))))⟩
  · have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hs.le hz
    refine norm_le_of_norm_sub_smul_le hε.le (hu0 hz1 i) ?_ (hc i)
      ((lt_div_iff₀ (by positivity)).1 htt.2).le
    rw [mem_ball_zero_iff] at hz1 ha
    linarith [norm_sub_le z a]
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact (h7 (by simpa using (hc i).trans_lt htt.1.2) z (ball_subset_closedBall hz)).le
  · rw [hnone]
    exact norm_inv_smul_sub_le ht (hder i)
end Discs

/-! ### Averaging over a family of discs -/
section Average
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Close two-forms have close values on complex lines. -/
private theorem apply_map_le_add_norm_sub {j : F →L[ℝ] F} (hj : ‖j‖ ≤ 2)
    (f p : F [⋀^Fin 2]→L[ℝ] ℝ) (v : F) :
    p ![v, j v] ≤ f ![v, j v] + 2 * ‖v‖ ^ 2 * ‖f - p‖ := by
  have h1 := (neg_le_abs _).trans ((f - p).norm_apply_vecCons_two_le v (j v))
  have h2 : ‖f - p‖ * ‖v‖ * ‖j v‖ ≤ ‖f - p‖ * ‖v‖ * (2 * ‖v‖) := by
    gcongr
    exact j.le_of_opNorm_le hj v
  rw [sub_apply] at h1
  linarith

/-- The value of a two-form `p` on the complex line of `ξ` changes little when `ξ` is replaced by a
nearby vector `v`. -/
private theorem apply_map_le_add {j : F →L[ℝ] F} (hj : ‖j‖ ≤ 2) (p : F [⋀^Fin 2]→L[ℝ] ℝ) {ξ v : F}
    {M τ : ℝ} (hξ : ‖ξ‖ ≤ M) (hv : ‖v‖ ≤ M) (hτ : ‖ξ - v‖ ≤ τ) :
    p ![ξ, j ξ] ≤ p ![v, j v] + 4 * M * τ * ‖p‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hξ
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have e1 : p ![ξ, j ξ] = p ![v, j v] + p ![ξ - v, j ξ] + p ![v, j (ξ - v)] := by
    have h1 := p.vecCons_add ![j ξ] (ξ - v) v
    have h2 := p.apply_vecCons_add_right v (j (ξ - v)) (j v)
    rw [sub_add_cancel] at h1
    rw [← map_add, sub_add_cancel] at h2
    linarith
  have b1 := (le_abs_self _).trans (p.norm_apply_vecCons_two_le (ξ - v) (j ξ))
  have b2 := (le_abs_self _).trans (p.norm_apply_vecCons_two_le v (j (ξ - v)))
  have c1 : ‖p‖ * ‖ξ - v‖ * ‖j ξ‖ ≤ ‖p‖ * τ * (2 * M) := by
    gcongr
    exact j.le_of_opNorm_le_of_le hj hξ
  have c2 : ‖p‖ * ‖v‖ * ‖j (ξ - v)‖ ≤ ‖p‖ * M * (2 * τ) := by
    gcongr
    exact j.le_of_opNorm_le_of_le hj hτ
  rw [e1]
  linarith

/-- The integrand of a continuous two-form `f` over a disc is continuous. -/
private theorem IsCRDisc.continuousOn_apply {J : F → F →L[ℝ] F} {U : Set ℂ} (hU : IsOpen U)
    {S : Set F} {u : ℂ → F} (hu : IsCRDisc J U u) (huS : MapsTo u U S)
    {f : F → F [⋀^Fin 2]→L[ℝ] ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun z ↦ f (u z) ![fderiv ℝ u z 1, fderiv ℝ u z Complex.I]) U := by
  have hDu : ContinuousOn (fderiv ℝ u) U := hu.contDiffOn.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (hf.comp hu.contDiffOn.continuousOn huS).continuousAlternatingMap_apply_vecCons_two
    (hDu.clm_apply continuousOn_const) (hDu.clm_apply continuousOn_const)

/-- The measurable function `N` bounds the negative part of the two-form `f` on the complex lines of
`J`, on the ball of radius `r`. -/
private structure IsNegBound [MeasurableSpace F] (J : F → F →L[ℝ] F) (r : ℝ)
    (f : F → F [⋀^Fin 2]→L[ℝ] ℝ) (N : F → ℝ≥0∞) : Prop where
  measurable : Measurable N
  ofReal_neg_le : ∀ y ∈ ball (0 : F) r, ∀ v, ENNReal.ofReal (-f y ![v, J y v]) ≤
    ENNReal.ofReal (‖v‖ ^ 2) * N y

variable [MeasurableSpace F]

/-- On a disc on which the integral of `f` is at most zero, the positive part of `f` is controlled
by the negative part, here bounded by `N`; the derivative of the disc is then replaced by the
fixed vector `ξ`. -/
private theorem setLIntegral_indicator_comp_le {J : F → F →L[ℝ] F} {r s R M τ : ℝ} {u : ℂ → F}
    (hJsq : ∀ x ∈ ball (0 : F) r, ∀ v, J x (J x v) = -v) (hJ2 : ∀ x ∈ ball (0 : F) r, ‖J x‖ ≤ 2)
    (hu : IsCRDisc J (ball 0 s) u) (hur : ∀ z ∈ ball (0 : ℂ) s, u z ∈ ball (0 : F) r) (hR : R < s)
    (huM : ∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ u z 1‖ ≤ M) {ξ : F} (hξ : ‖ξ‖ ≤ M)
    {W : Set ℂ} (hWm : MeasurableSet W) (hW : W ⊆ ball 0 R)
    (hτ : ∀ z ∈ W, ‖ξ - fderiv ℝ u z 1‖ ≤ τ)
    {f : F → F [⋀^Fin 2]→L[ℝ] ℝ} (hf : ContinuousOn f (ball 0 r)) {N : F → ℝ≥0∞}
    (hfN : IsNegBound J r f N)
    (hint : ∫ z in ball (0 : ℂ) R, f (u z) ![fderiv ℝ u z 1, fderiv ℝ u z Complex.I] ≤ 0)
    {A : Set F} (hA : A ⊆ ball 0 r) :
    ∫⁻ z in W, A.indicator (fun y ↦ ENNReal.ofReal (f y ![ξ, J y ξ])) (u z) ≤
      (ENNReal.ofReal (M ^ 2) * ∫⁻ z in ball (0 : ℂ) R, N (u z)) +
        ENNReal.ofReal (4 * M * τ) * ∫⁻ z in W, A.indicator (fun y ↦ ‖f y‖ₑ) (u z) := by
  have hRs : closedBall (0 : ℂ) R ⊆ ball 0 s := closedBall_subset_ball hR
  have hRs' : ball (0 : ℂ) R ⊆ ball 0 s := ball_subset_closedBall.trans hRs
  have hJu {z : ℂ} (hz : z ∈ ball (0 : ℂ) s) :
      fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) := by
    have h := congrArg (J (u z)) (hu.eq_zero z hz)
    rw [map_add, hJsq _ (hur z hz), map_zero, add_neg_eq_zero] at h
    exact h.symm
  set g : ℂ → ℝ := fun z ↦ f (u z) ![fderiv ℝ u z 1, fderiv ℝ u z Complex.I] with hg
  have hgc : ContinuousOn g (ball 0 s) := hu.continuousOn_apply isOpen_ball hur hf
  have hgi : IntegrableOn g (ball 0 R) :=
    ((hgc.mono hRs).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hneg : ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (-g z) ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ z in ball (0 : ℂ) R, N (u z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
    simp only [hg, hJu (hRs' hz)]
    refine (hfN.ofReal_neg_le _ (hur z (hRs' hz)) _).trans ?_
    gcongr
    exact huM z hz
  have hpt : ∀ z ∈ W, A.indicator (fun y ↦ ENNReal.ofReal (f y ![ξ, J y ξ])) (u z) ≤
      ENNReal.ofReal (g z) +
        ENNReal.ofReal (4 * M * τ) * A.indicator (fun y ↦ ‖f y‖ₑ) (u z) := by
    intro z hz
    by_cases hzA : u z ∈ A
    · simp only [indicator_of_mem hzA]
      have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ z hz)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hξ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      simp only [hg, hJu (hRs' (hW hz))]
      exact apply_map_le_add (hJ2 _ (hA hzA)) _ hξ (huM z (hW hz)) (hτ z hz)
    · simp [indicator_of_notMem hzA]
  have hgm : AEMeasurable (fun z ↦ ENNReal.ofReal (g z)) (volume.restrict W) :=
    ((hgc.mono (hW.trans hRs')).aemeasurable hWm).ennreal_ofReal
  refine (setLIntegral_mono' hWm hpt).trans ?_
  rw [lintegral_add_left' hgm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact (lintegral_mono_set hW).trans
    ((hgi.integral_nonpos_iff_lintegral_ofReal_le.1 hint).trans hneg)

variable [BorelSpace F]

/-- Maps that approximate the identity with constant `κ` change integrals of nonnegative functions
by a factor at most `2`. -/
private def DistortsLeTwo (μ : Measure F) (κ : ℝ≥0) : Prop :=
  ∀ (s : Set F) (h : F → F), MeasurableSet s →
    ApproximatesLinearOn h (ContinuousLinearMap.id ℝ F) s κ →
    ∀ g : F → ℝ≥0∞, Measurable g → ∫⁻ x in s, g (h x) ∂μ ≤ 2 * ∫⁻ x, g x ∂μ ∧
      ∫⁻ x in h '' s, g x ∂μ ≤ 2 * ∫⁻ x in s, g (h x) ∂μ

variable [FiniteDimensional ℝ F]

private theorem exists_pos_distortsLeTwo (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ κ : ℝ≥0, 0 < κ ∧ κ ≤ 2⁻¹ ∧ DistortsLeTwo μ κ := by
  obtain ⟨κ, ⟨h, hκ2⟩, hκ⟩ := ((eventually_forall_approximatesLinearOn_id_lintegral_le μ
    one_lt_two).and (nhdsWithin_le_nhds (Iic_mem_nhds (by positivity : (0 : ℝ≥0) < 2⁻¹)))).and
      self_mem_nhdsWithin |>.exists
  exact ⟨κ, hκ, hκ2, h⟩

/-- Averages over a family of discs close to the translates of one disc compare with integrals
over the ambient space. -/
private theorem lintegral_lintegral_comp_le_and_le {μ : Measure F} [μ.IsAddHaarMeasure] {κ : ℝ≥0}
    (hμ : DistortsLeTwo μ κ) (hκ2 : κ ≤ 2⁻¹) {ρ : ℝ} (hρ : 0 ≤ ρ) {u : F → ℂ → F} {W : Set ℂ}
    (hWm : MeasurableSet W) (hc : ∀ c, ContinuousOn (u c) W)
    (hκu : ∀ c ∈ closedBall (0 : F) ρ, ∀ c' ∈ closedBall (0 : F) ρ, ∀ z ∈ W,
      ‖u c z - u c' z - (c - c')‖ ≤ κ * ‖c - c'‖) {H : F → ℝ≥0∞} (hH : Measurable H) :
    AEMeasurable (fun c ↦ ∫⁻ z in W, H (u c z)) (μ.restrict (closedBall 0 ρ)) ∧
    (∫⁻ c in closedBall (0 : F) ρ, (∫⁻ z in W, H (u c z)) ∂μ ≤ 2 * volume W * ∫⁻ y, H y ∂μ) ∧
    ∀ A : Set F, (∀ z ∈ W, A ⊆ closedBall (u 0 z) (ρ / 2)) →
      volume W * ∫⁻ y in A, H y ∂μ ≤
        2 * ∫⁻ c in closedBall (0 : F) ρ, (∫⁻ z in W, H (u c z)) ∂μ := by
  have hcont : ContinuousOn (Function.uncurry u) (closedBall (0 : F) ρ ×ˢ W) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ (κ + 1)
      (fun c _ ↦ hc c) fun z hz ↦ LipschitzOnWith.of_dist_le_mul fun c hc' c' hc'' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hκu c hc' c' hc'' z hz
    have h2 := norm_add_le (u c z - u c' z - (c - c')) (c - c')
    rw [sub_add_cancel] at h2
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, NNReal.coe_add, NNReal.coe_one]
    linarith
  have hmeas : AEMeasurable (fun q : F × ℂ ↦ H (u q.1 q.2))
      ((μ.restrict (closedBall 0 ρ)).prod (volume.restrict W)) := by
    rw [Measure.prod_restrict]
    exact hH.comp_aemeasurable (hcont.aemeasurable (measurableSet_closedBall.prod hWm))
  have hswap : ∫⁻ c in closedBall (0 : F) ρ, (∫⁻ z in W, H (u c z)) ∂μ =
      ∫⁻ z in W, ∫⁻ c in closedBall (0 : F) ρ, H (u c z) ∂μ :=
    lintegral_lintegral_swap hmeas
  have hz (z) (hz : z ∈ W) := hμ (closedBall 0 ρ) (fun c ↦ u c z) measurableSet_closedBall
    (fun c hc c' hc' ↦ hκu c hc c' hc' z hz) H hH
  refine ⟨hmeas.lintegral_prod_right', ?_⟩
  rw [hswap]
  refine ⟨(setLIntegral_mono' hWm fun z hzW ↦ (hz z hzW).1).trans_eq ?_, fun A hA ↦ ?_⟩
  · rw [setLIntegral_const]; ring
  · rw [mul_comm, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine setLIntegral_mono' hWm fun z hzW ↦ (lintegral_mono_set ?_).trans (hz z hzW).2
    have hκ2' : (κ : ℝ) ≤ 2⁻¹ := by exact_mod_cast hκ2
    have happ : ApproximatesLinearOn (fun c ↦ u c z) ((1 : ℝ) • ContinuousLinearMap.id ℝ F)
        (closedBall 0 ρ) (κ * ‖(1 : ℝ)‖₊) := by
      rw [one_smul, nnNorm_one, mul_one]
      exact fun c hc c' hc' ↦ hκu c hc c' hc' z hzW
    have hs := ApproximatesLinearOn.surjOn_closedBall_of_smul_id hρ happ
    rw [norm_one, mul_one] at hs
    exact (hA z hzW).trans ((closedBall_subset_closedBall (by nlinarith)).trans hs)

/-- If `G` is controlled by `N` and `Φ` on each disc of a family close to translates, then it is
controlled by them on the ambient space. -/
private theorem volume_mul_setLIntegral_le {μ : Measure F} [μ.IsAddHaarMeasure] {κ : ℝ≥0}
    (hμ : DistortsLeTwo μ κ) (hκ2 : κ ≤ 2⁻¹) {J : F → F →L[ℝ] F} {s ρ ρ' : ℝ}
    {V : ℂ → F} {u : F → ℂ → F} (hu : IsTranslateFamily J s κ ρ V u) (hρ' : 0 ≤ ρ') (hρ'ρ : ρ' ≤ ρ)
    {W W' : Set ℂ} (hWm : MeasurableSet W) (hWm' : MeasurableSet W') (hW : W ⊆ ball 0 s)
    (hW' : W' ⊆ ball 0 s) {A : Set F} (hA : ∀ z ∈ W, A ⊆ closedBall (V z) (ρ' / 2))
    {G Φ N : F → ℝ≥0∞} (hG : Measurable G) (hΦ : Measurable Φ) (hN : Measurable N) {X Y : ℝ≥0∞}
    (hX : X ≠ ∞) (hY : Y ≠ ∞)
    (h : ∀ c ∈ closedBall (0 : F) ρ', ∫⁻ z in W, G (u c z) ≤
      (Y * ∫⁻ z in W', N (u c z)) + X * ∫⁻ z in W, Φ (u c z)) :
    volume W * ∫⁻ y in A, G y ∂μ ≤
      2 * (Y * (2 * volume W' * ∫⁻ y, N y ∂μ) + X * (2 * volume W * ∫⁻ y, Φ y ∂μ)) := by
  have hκ' {S : Set ℂ} (hS : S ⊆ ball 0 s) : ∀ c ∈ closedBall (0 : F) ρ',
      ∀ c' ∈ closedBall (0 : F) ρ', ∀ z ∈ S, ‖u c z - u c' z - (c - c')‖ ≤ κ * ‖c - c'‖ :=
    fun c hc c' hc' z hz ↦ hu.norm_sub_sub_le c c' ((mem_closedBall_zero_iff.1 hc).trans hρ'ρ)
      ((mem_closedBall_zero_iff.1 hc').trans hρ'ρ) z (hS hz)
  have hc {S : Set ℂ} (hS : S ⊆ ball 0 s) (c) : ContinuousOn (u c) S :=
    (hu.isCRDisc c).contDiffOn.continuousOn.mono hS
  have h1 := (lintegral_lintegral_comp_le_and_le hμ hκ2 hρ' hWm (hc hW) (hκ' hW) hG).2.2 A
    fun z hz ↦ by rw [hu.eqOn (hW hz)]; exact hA z hz
  obtain ⟨h2m, h2, -⟩ :=
    lintegral_lintegral_comp_le_and_le hμ hκ2 hρ' hWm' (hc hW') (hκ' hW') hN
  obtain ⟨-, h3, -⟩ := lintegral_lintegral_comp_le_and_le hμ hκ2 hρ' hWm (hc hW) (hκ' hW) hΦ
  have h4 := lintegral_mono_ae (μ := μ.restrict (closedBall 0 ρ'))
    ((ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ h))
  rw [lintegral_add_left' (h2m.const_mul _), lintegral_const_mul' _ _ hY,
    lintegral_const_mul' _ _ hX] at h4
  exact h1.trans (by gcongr; exact h4.trans (by gcongr))

end Average

/-! ### The estimate for one disc -/
section OneLine
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The form `f` has integral at most zero, over the disc of radius `R`, on all pseudoholomorphic
discs within `δ` of `V`. -/
private def IntegralNonposNear (J : F → F →L[ℝ] F) (s R δ : ℝ) (V : ℂ → F)
    (f : F → F [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ w : ℂ → F, IsCRDisc J (ball 0 s) w → (∀ z ∈ ball (0 : ℂ) s, ‖w z - V z‖ ≤ δ) →
    ∫ z in ball (0 : ℂ) R, f (w z) ![fderiv ℝ w z 1, fderiv ℝ w z Complex.I] ≤ 0

/-- Radii for the average over a family of translates: the parameters `c` are bounded by `ρ'`, and
on the disc of radius `r'` about `a` the discs of the family are close to `V a`, with derivative
close to that of `V` at `a`. -/
private theorem exists_averaging_radii {J : F → F →L[ℝ] F} {s R κ ρ δ τ : ℝ} {V : ℂ → F}
    {u : F → ℂ → F} (hV : IsCRDisc J (ball 0 s) V) (hu : IsTranslateFamily J s κ ρ V u)
    (hρ : 0 < ρ) (hR : R < s) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' ≤ δ / 2 ∧ ∃ r' > 0, ball a r' ⊆ ball 0 R ∧
      (∀ z ∈ ball a r', dist (V z) (V a) < ρ' / 4) ∧
      ∀ c : F, ‖c‖ ≤ ρ' → (∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ (u c) z - fderiv ℝ V z‖ ≤ 1) ∧
        ∀ z ∈ ball a r', ‖fderiv ℝ V a 1 - fderiv ℝ (u c) z 1‖ ≤ τ := by
  have has := isOpen_ball.mem_nhds (ball_subset_ball hR.le ha)
  obtain ⟨ρ₁, hρ₁, hDu⟩ := Metric.eventually_nhds_iff.1
    (hu.eventually_norm_fderiv_sub_le R hR (min 1 (τ / 2)) (by positivity))
  obtain ⟨ρ', hρ', hρ'ρ⟩ : ∃ ρ' > 0, ρ' < min ρ (min ρ₁ (δ / 2)) := exists_between (by positivity)
  simp only [lt_min_iff] at hρ'ρ
  have hV1 : ∀ᶠ z in 𝓝 a, dist (V z) (V a) < ρ' / 4 :=
    (hV.contDiffOn.continuousOn.continuousAt has).eventually (ball_mem_nhds _ (by positivity))
  have hV2 : ∀ᶠ z in 𝓝 a, dist (fderiv ℝ V z 1) (fderiv ℝ V a 1) < τ / 2 :=
    (((hV.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
      continuousOn_const).continuousAt has).eventually (ball_mem_nhds _ (by positivity))
  obtain ⟨r', hr', hW⟩ := Metric.eventually_nhds_iff_ball.1
    ((hV1.and hV2).and (isOpen_ball.mem_nhds ha))
  refine ⟨ρ', hρ', hρ'ρ.1.le, hρ'ρ.2.2.le, r', hr', fun z hz ↦ (hW z hz).2,
    fun z hz ↦ (hW z hz).1.1, fun c hc ↦ ?_⟩
  have hDc := hDu (y := c) (by simpa using hc.trans_lt hρ'ρ.2.1)
  refine ⟨fun z hz ↦ (hDc z (ball_subset_closedBall hz)).trans (min_le_left _ _), fun z hz ↦ ?_⟩
  have h4 := (hW z hz).1.2
  have h5 := ContinuousLinearMap.le_of_opNorm_le _
    ((hDc z (ball_subset_closedBall (hW z hz).2)).trans (min_le_right _ _)) 1
  rw [sub_apply, norm_one, mul_one, ← dist_eq_norm] at h5
  rw [← dist_eq_norm, dist_comm]
  linarith [dist_triangle (fderiv ℝ (u c) z 1) (fderiv ℝ V z 1) (fderiv ℝ V a 1)]

private theorem le_mul_add_of_mul_le {v Y W Z X P Q η : ℝ≥0∞} (hv0 : v ≠ 0) (hv1 : v ≠ ∞)
    (hη : η = 4 * X) (h : v * P ≤ 2 * (Y * (2 * W * Z) + X * (2 * v * Q))) :
    P ≤ (η * Q) + v⁻¹ * (2 * (Y * (2 * W))) * Z := by
  calc P = v⁻¹ * (v * P) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hv0 hv1, one_mul]
    _ ≤ v⁻¹ * (2 * (Y * (2 * W * Z) + X * (2 * v * Q))) := by gcongr
    _ = (v⁻¹ * v) * (η * Q) + v⁻¹ * (2 * (Y * (2 * W))) * Z := by
      rw [hη]
      ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hv0 hv1, one_mul]

variable [MeasurableSpace F] [BorelSpace F]

/-- The value of a continuous form on the line of `ξ`, cut off to an open set, is measurable. -/
private theorem measurable_indicator_apply {J : F → F →L[ℝ] F} {f : F → F [⋀^Fin 2]→L[ℝ] ℝ}
    {A : Set F} (hA : IsOpen A) (hf : ContinuousOn f A) (hJ : ContinuousOn J A) (ξ : F) :
    Measurable (A.indicator fun y ↦ ENNReal.ofReal (f y ![ξ, J y ξ])) := by
  classical
  rw [← piecewise_eq_indicator]
  exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
    (hf.continuousAlternatingMap_apply_vecCons_two continuousOn_const
      (hJ.clm_apply continuousOn_const))) continuousOn_const hA.measurableSet

variable [FiniteDimensional ℝ F]

/-- **Averaging over the translates of a disc.** Suppose that `f` has integral at most zero on all
pseudoholomorphic discs near `V`. Then near `V a` the positive part of `f` on the complex line
tangent to `V` at `a` is small in `L¹`, up to an error that is a small multiple of `f`. -/
private theorem exists_setLIntegral_ball_le {μ : Measure F} [μ.IsAddHaarMeasure] {κ : ℝ≥0}
    (hμ : DistortsLeTwo μ κ) (hκ2 : κ ≤ 2⁻¹) {J : F → F →L[ℝ] F} {r s R δ B ρ : ℝ}
    {V : ℂ → F} (hJsq : ∀ x ∈ ball (0 : F) r, ∀ v, J x (J x v) = -v)
    (hJ2 : ∀ x ∈ ball (0 : F) r, ‖J x‖ ≤ 2) (hJc : ContinuousOn J (ball 0 r))
    (hV : IsCRDisc J (ball 0 s) V) (hδ : 0 < δ) (hVr : ∀ z ∈ ball (0 : ℂ) s, ‖V z‖ + δ < r)
    (hB : 0 ≤ B) (hDV : ∀ z ∈ ball (0 : ℂ) s, ‖fderiv ℝ V z‖ ≤ B) (hρ : 0 < ρ) {u : F → ℂ → F}
    (hu : IsTranslateFamily J s κ ρ V u) (hR : R < s) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) {η : ℝ}
    (hη : 0 < η) :
    ∃ s₀ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : F → F [⋀^Fin 2]→L[ℝ] ℝ, ContinuousOn f (ball 0 r) →
      ∀ N, IsNegBound J r f N → IntegralNonposNear J s R δ V f → ∀ t ≤ s₀,
        ∫⁻ y in ball (V a) t, ENNReal.ofReal (f y ![fderiv ℝ V a 1, J y (fderiv ℝ V a 1)]) ∂μ ≤
          (ENNReal.ofReal η * ∫⁻ y in ball (V a) t, ‖f y‖ₑ ∂μ) + C * ∫⁻ y, N y ∂μ := by
  set ξ := fderiv ℝ V a 1
  set M := B + 1
  have hM0 : 0 < M := by positivity
  set τ := η / (16 * M) with hτ
  have hRs : ball (0 : ℂ) R ⊆ ball 0 s := ball_subset_ball hR.le
  obtain ⟨ρ', hρ', hρ'ρ, hρ'δ, r', hr', hWR, hVa, hD⟩ :=
    exists_averaging_radii hV hu hρ hR ha hδ (by positivity : 0 < τ)
  have hv0 : volume (ball a r') ≠ 0 := (measure_ball_pos volume a hr').ne'
  have hnear {c : F} (hc : ‖c‖ ≤ ρ') {z} (hz : z ∈ ball (0 : ℂ) s) : ‖u c z - V z‖ ≤ δ :=
    (hu.norm_sub_le (by exact_mod_cast hκ2) (hc.trans hρ'ρ) hz).trans (by linarith)
  refine ⟨ρ' / 4, by positivity, (volume (ball a r'))⁻¹ * (2 * (ENNReal.ofReal (M ^ 2) *
    (2 * volume (ball (0 : ℂ) R)))), ?_, fun f hf N hfN hint t ht ↦ ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hv0) (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)))
  have hA : ball (V a) t ⊆ ball 0 r := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith [hVr a (hRs ha)])
  have hmain := volume_mul_setLIntegral_le (W := ball a r') (W' := ball 0 R) hμ hκ2 hu hρ'.le
    hρ'ρ measurableSet_ball measurableSet_ball (hWR.trans hRs) hRs (A := ball (V a) t)
    (fun z hz ↦ (ball_subset_ball' (by linarith [hVa z hz, dist_comm (V z) (V a)])).trans
      ball_subset_closedBall)
    (measurable_indicator_apply isOpen_ball (hf.mono hA) (hJc.mono hA) ξ)
    (Φ := (ball (V a) t).indicator fun y ↦ ‖f y‖ₑ) (by
      classical
      rw [← piecewise_eq_indicator]
      exact (hf.mono hA).eNorm.measurable_piecewise continuousOn_const measurableSet_ball)
    hfN.measurable
    (X := ENNReal.ofReal (4 * M * τ)) (Y := ENNReal.ofReal (M ^ 2)) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top fun c hc ↦ ?_
  · rw [setLIntegral_indicator measurableSet_ball, inter_self,
      lintegral_indicator measurableSet_ball] at hmain
    refine le_mul_add_of_mul_le hv0 measure_ball_lt_top.ne ?_ hmain
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num), hτ]
    congr 1
    field_simp
    ring
  · have hc' := mem_closedBall_zero_iff.1 hc
    refine setLIntegral_indicator_comp_le hJsq hJ2 (hu.isCRDisc c) (fun z hz ↦ ?_) hR
      (fun z hz ↦ ?_) ?_ measurableSet_ball hWR (hD c hc').2 hf hfN
      (hint _ (hu.isCRDisc c) fun z hz ↦ hnear hc' hz) hA
    · rw [mem_ball_zero_iff]
      linarith [hnear hc' hz, hVr z hz, norm_le_norm_add_norm_sub' (u c z) (V z)]
    · refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ 1).trans_eq (by rw [norm_one, mul_one])
      linarith [(hD c hc').1 z hz, hDV z (hRs hz),
        norm_le_norm_add_norm_sub' (fderiv ℝ (u c) z) (fderiv ℝ V z)]
    · refine (ContinuousLinearMap.le_of_opNorm_le _ (hDV a (hRs ha)) 1).trans ?_
      rw [norm_one, mul_one]
      linarith
end OneLine

section Negative
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A measurable bound for the negative part of a two-form on the complex lines of `J`, controlled
by the distance to the positive forms. -/
private theorem exists_measurable_ofReal_neg_le {J : F → F →L[ℝ] F} {r : ℝ}
    (hJ2 : ∀ x ∈ ball (0 : F) r, ‖J x‖ ≤ 2) (hJc : ContinuousOn J (ball 0 r))
    {f : F → F [⋀^Fin 2]→L[ℝ] ℝ} (hf : ContinuousOn f (ball 0 r)) {D : F → ℝ≥0∞}
    (hD : ∀ y ∈ ball (0 : F) r, ∃ p, p.IsPositiveOneOne (J y) ∧ ‖f y - p‖ₑ ≤ D y) :
    ∃ N : F → ℝ≥0∞, IsNegBound J r f N ∧
      ∀ y, N y ≤ (ball 0 r).indicator (fun y ↦ 2 * D y) y := by
  let g (v : F) : F → ℝ≥0∞ :=
    (ball 0 r).indicator fun y ↦ ENNReal.ofReal ((‖v‖ ^ 2)⁻¹ * -f y ![v, J y v])
  have hg (v) : LowerSemicontinuous (g v) := by
    have hc : ContinuousOn (fun y ↦ ENNReal.ofReal ((‖v‖ ^ 2)⁻¹ * -f y ![v, J y v]))
        (ball 0 r) :=
      ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        (hf.continuousAlternatingMap_apply_vecCons_two continuousOn_const
          (hJc.clm_apply continuousOn_const)).neg)
    intro y c hc'
    by_cases hy : y ∈ ball (0 : F) r
    · simp only [g, indicator_of_mem hy] at hc'
      filter_upwards [(hc.continuousAt (isOpen_ball.mem_nhds hy)).eventually (lt_mem_nhds hc'),
        isOpen_ball.mem_nhds hy] with x hx hxr
      simpa only [g, indicator_of_mem hxr] using hx
    · simp [g, indicator_of_notMem hy] at hc'
  refine ⟨fun y ↦ ⨆ v, g v y, ⟨(lowerSemicontinuous_iSup hg).measurable, fun y hy v ↦ ?_⟩,
    fun y ↦ iSup_le fun v ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · have : f y ![0, J y 0] = 0 := (f y).map_coord_zero 0 rfl
      rw [this]
      simp
    · refine le_trans ?_ (mul_le_mul_right (le_iSup (fun v ↦ g v y) v) _)
      have := norm_pos_iff.2 hv
      simp only [g, indicator_of_mem hy]
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · by_cases hy : y ∈ ball (0 : F) r
    · simp only [g, indicator_of_mem hy]
      obtain ⟨p, hp, hpD⟩ := hD y hy
      calc _ ≤ ENNReal.ofReal (2 * ‖f y - p‖) := ENNReal.ofReal_le_ofReal ?_
        _ = 2 * ‖f y - p‖ₑ := by
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; simp
        _ ≤ 2 * D y := by gcongr
      have h1 := apply_map_le_add_norm_sub (hJ2 y hy) (f y) p v
      have h2 := hp.nonneg v
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have := norm_pos_iff.2 hv
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
    · simp [g, indicator_of_notMem hy]

end Negative

section Conclusion
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : F → F →L[ℝ] F}

/-- The uniform constants in the averaging estimates near the origin. -/
private theorem exists_constants (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ContinuousOn J (ball 0 r) ∧ (∀ x ∈ ball (0 : F) r, ∀ v, J x (J x v) = -v) ∧
      ∀ x ∈ ball (0 : F) r, ‖J x‖ ≤ 2 := by
  have h1 : ∀ᶠ x in 𝓝 (0 : F), ContinuousAt J x :=
    (hJ.eventually (by simp)).mono fun x hx ↦ hx.continuousAt
  have h0 : ‖J 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [hJ0, norm_smul]
  have h2 : ∀ᶠ x in 𝓝 (0 : F), ‖J x‖ ≤ 2 :=
    hJ.continuousAt.norm.eventually (ge_mem_nhds (h0.trans_lt one_lt_two))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and hJsq).and h2)
  exact ⟨r, hr, fun x hx ↦ (h x hx).1.1.continuousWithinAt, fun x hx ↦ (h x hx).1.2,
    fun x hx ↦ (h x hx).2⟩

/-- A form near a positive form `p` is bounded by its values on lines that control `p`, up to its
distance to `p`. -/
private theorem enorm_le_sum_add {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {j : F →L[ℝ] F} (hj : ‖j‖ ≤ 2) {ξ : ι → F} {C : ℝ} (hC : 0 ≤ C)
    {f p : F [⋀^Fin 2]→L[ℝ] ℝ} (hp : ‖p‖ ≤ C * ∑ i, p ![ξ i, j (ξ i)]) :
    ‖f‖ₑ ≤ (ENNReal.ofReal C * ∑ i, ENNReal.ofReal (f ![ξ i, j (ξ i)])) +
      ENNReal.ofReal (1 + C * ∑ i, 2 * ‖ξ i‖ ^ 2) * ‖f - p‖ₑ := by
  have h1 (i) : p ![ξ i, j (ξ i)] ≤ max (f ![ξ i, j (ξ i)]) 0 + 2 * ‖ξ i‖ ^ 2 * ‖f - p‖ :=
    (apply_map_le_add_norm_sub hj f p (ξ i)).trans (by gcongr; exact le_max_left _ _)
  have h5 : ‖f‖ ≤ C * ∑ i, max (f ![ξ i, j (ξ i)]) 0 +
      (1 + C * ∑ i, 2 * ‖ξ i‖ ^ 2) * ‖f - p‖ := by
    have h6 := norm_add_le (f - p) p
    rw [sub_add_cancel] at h6
    have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i) hC
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h7
    linarith
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  have h8 : ∑ i, ENNReal.ofReal (f ![ξ i, j (ξ i)]) =
      ENNReal.ofReal (∑ i, max (f ![ξ i, j (ξ i)]) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ _]
    simp
  rw [h8, ← ENNReal.ofReal_mul hC]
  exact (ENNReal.ofReal_le_ofReal h5).trans ENNReal.ofReal_add_le

/-- Estimates for the values of `f` on lines that control the positive forms give an estimate for
the mass of `f`, if the multiple of the mass in them is small. -/
private theorem setLIntegral_enorm_le_of_forall_line {F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fintype ι] [MeasurableSpace F] [OpensMeasurableSpace F] {μ : Measure F}
    {J : F → F →L[ℝ] F} {f : F → F [⋀^Fin 2]→L[ℝ] ℝ} {S : Set F} (hS : MeasurableSet S)
    (hf : ContinuousOn f S) (hJ : ContinuousOn J S) (hJ2 : ∀ y ∈ S, ‖J y‖ ≤ 2)
    (hm : ∫⁻ y in S, ‖f y‖ₑ ∂μ ≠ ∞) {ξ : ι → F} {C₀ η : ℝ} (hC₀ : 0 ≤ C₀)
    (hη : C₀ * (Fintype.card ι * η) ≤ 2⁻¹) {D : F → ℝ≥0∞} {Z : ℝ≥0∞} (hDZ : ∫⁻ y in S, D y ∂μ ≤ Z)
    (hp : ∀ y ∈ S, ∃ p : F [⋀^Fin 2]→L[ℝ] ℝ, ‖p‖ ≤ C₀ * ∑ i, p ![ξ i, J y (ξ i)] ∧
      ‖f y - p‖ₑ ≤ D y) {C : ι → ℝ≥0∞}
    (hline : ∀ i, ∫⁻ y in S, ENNReal.ofReal (f y ![ξ i, J y (ξ i)]) ∂μ ≤
      (ENNReal.ofReal η * ∫⁻ y in S, ‖f y‖ₑ ∂μ) + C i * (2 * Z)) :
    ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤ 2 * ((ENNReal.ofReal C₀ * ∑ i, C i * 2) +
      ENNReal.ofReal (1 + C₀ * ∑ i, 2 * ‖ξ i‖ ^ 2)) * Z := by
  set K := ENNReal.ofReal (1 + C₀ * ∑ i, 2 * ‖ξ i‖ ^ 2)
  have hJm (i) : AEMeasurable (fun y ↦ ENNReal.ofReal (f y ![ξ i, J y (ξ i)])) (μ.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hf.continuousAlternatingMap_apply_vecCons_two
      continuousOn_const (hJ.clm_apply continuousOn_const))).aemeasurable hS
  -- The multiple of the mass on the right of the estimate below is at most half of the mass.
  have hX : ENNReal.ofReal C₀ * (Fintype.card ι * ENNReal.ofReal η) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀]
    exact (ENNReal.ofReal_le_ofReal hη).trans_eq (by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp)
  refine (ENNReal.le_mul_two_of_le_add_div_two
    (b := ((ENNReal.ofReal C₀ * ∑ i, C i * 2) + K) * Z) hm (le_trans ?_ (add_le_add_right
      ((mul_le_mul_left hX _).trans_eq ENNReal.div_eq_inv_mul.symm) _))).trans_eq (by ring)
  calc ∫⁻ y in S, ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in S, ((ENNReal.ofReal C₀ * ∑ i, ENNReal.ofReal (f y ![ξ i, J y (ξ i)])) +
          K * D y) ∂μ := by
        refine setLIntegral_mono' hS fun y hy ↦ ?_
        obtain ⟨p, hp, hpD⟩ := hp y hy
        refine (enorm_le_sum_add (hJ2 y hy) hC₀ hp).trans ?_
        gcongr
    _ = (ENNReal.ofReal C₀ * ∑ i, ∫⁻ y in S, ENNReal.ofReal (f y ![ξ i, J y (ξ i)]) ∂μ) +
          K * ∫⁻ y in S, D y ∂μ := by
        rw [lintegral_add_left' ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hJm i).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp [K]),
          lintegral_finsetSum' _ fun i _ ↦ hJm i]
    _ ≤ (ENNReal.ofReal C₀ * ∑ i, ((ENNReal.ofReal η * ∫⁻ y in S, ‖f y‖ₑ ∂μ) + C i * (2 * Z))) +
          K * Z := by
        gcongr with i
        exact hline i
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        simp only [← mul_assoc, ← Finset.sum_mul]
        ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [MeasurableSpace F] [BorelSpace F] {J : F → F →L[ℝ] F}

/-- The mass of a nearly positive form near the common value `V a` of finitely many discs `u i`, if
their tangent lines control the positive forms and the averaged estimate holds for each of them. -/
private theorem exists_forall_setLIntegral_enorm_le {ι : Type*} [Fintype ι] {μ : Measure F}
    [IsLocallyFiniteMeasure μ] {r : ℝ} (hJc : ContinuousOn J (ball 0 r))
    (hJ2 : ∀ x ∈ ball (0 : F) r, ‖J x‖ ≤ 2) {V : ℂ → F} {u : ι → ℂ → F} {a : ℂ} {t R s δ δ' C₀ : ℝ}
    (ht : closedBall (V a) t ⊆ ball 0 r) (hua : ∀ i, u i a = V a) (hC₀ : 0 ≤ C₀)
    (hCp : ∀ y ∈ ball (V a) t, ∀ p : F [⋀^Fin 2]→L[ℝ] ℝ, p.IsPositiveOneOne (J y) →
      ‖p‖ ≤ C₀ * ∑ i, p ![fderiv ℝ (u i) a 1, J y (fderiv ℝ (u i) a 1)])
    (huV : ∀ i, ∀ z ∈ ball (0 : ℂ) s, ‖u i z - V z‖ ≤ δ') (hδ : δ' + δ' ≤ δ) {C : ι → ℝ≥0∞}
    (hC : ∀ i, C i ≠ ∞)
    (hline : ∀ i, ∀ f : F → F [⋀^Fin 2]→L[ℝ] ℝ, ContinuousOn f (ball 0 r) →
      ∀ N, IsNegBound J r f N → IntegralNonposNear J s R δ' (u i) f →
        ∫⁻ y in ball (u i a) t,
            ENNReal.ofReal (f y ![fderiv ℝ (u i) a 1, J y (fderiv ℝ (u i) a 1)]) ∂μ ≤
          (ENNReal.ofReal (2 * (C₀ * Fintype.card ι + 1))⁻¹ * ∫⁻ y in ball (u i a) t, ‖f y‖ₑ ∂μ) +
            C i * ∫⁻ y, N y ∂μ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : F → F [⋀^Fin 2]→L[ℝ] ℝ) (D : F → ℝ≥0∞),
      ContinuousOn f (ball 0 r) →
      (∀ y ∈ ball (0 : F) r, ∃ p, p.IsPositiveOneOne (J y) ∧ ‖f y - p‖ₑ ≤ D y) →
      IntegralNonposNear J s R δ V f →
      ∫⁻ y in ball (V a) t, ‖f y‖ₑ ∂μ ≤ C * ∫⁻ y in ball (0 : F) r, D y ∂μ := by
  have hbr : ball (V a) t ⊆ ball 0 r := ball_subset_closedBall.trans ht
  refine ⟨2 * ((ENNReal.ofReal C₀ * ∑ i, C i * 2) +
    ENNReal.ofReal (1 + C₀ * ∑ i, 2 * ‖fderiv ℝ (u i) a 1‖ ^ 2)), ?_, fun f D hf hp hint ↦ ?_⟩
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top (hC i) (by simp)), by simp⟩)
  · obtain ⟨N, hN, hND⟩ := exists_measurable_ofReal_neg_le hJ2 hJc hf hp
    have hN' : ∫⁻ y, N y ∂μ ≤ 2 * ∫⁻ y in ball (0 : F) r, D y ∂μ := by
      refine (lintegral_mono hND).trans ?_
      rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_enorm_le_of_forall_line measurableSet_ball (hf.mono hbr) (hJc.mono hbr)
      (fun y hy ↦ hJ2 y (hbr hy)) ?_ (ξ := fun i ↦ fderiv ℝ (u i) a 1) (C := C) hC₀
      (η := (2 * (C₀ * Fintype.card ι + 1))⁻¹) ?_ (lintegral_mono_set hbr) (fun y hy ↦ ?_)
      fun i ↦ ?_
    · exact (((hf.mono ht).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall).2.ne
    · rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    · obtain ⟨p, hp, hpD⟩ := hp y (hbr hy)
      exact ⟨p, hCp y hy p hp, hpD⟩
    · have h := hline i f hf N hN fun w hw hwu ↦ hint w hw fun z hz ↦
        (norm_sub_le_norm_sub_add_norm_sub (w z) (u i z) (V z)).trans
          ((add_le_add (hwu z hz) (huV i z hz)).trans hδ)
      rw [hua] at h
      exact h.trans (add_le_add_right (mul_le_mul_right hN' _) _)

/-- The estimate of `exists_setLIntegral_ball_le` for all small discs, with radii that depend only
on `J` and `μ`. -/
private theorem exists_pos_forall_exists_setLIntegral_line_le (μ : Measure F) [μ.IsAddHaarMeasure]
    (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r₁ > 0, ∀ r ≤ r₁, ∀ s, 0 < s → s ≤ 1 → ∀ V : ℂ → F, IsCRDisc J (ball 0 s) V →
      ∀ δ > 0, (∀ z ∈ ball (0 : ℂ) s, ‖V z‖ + δ < r) →
      (∀ z ∈ ball (0 : ℂ) s, ‖fderiv ℝ V z‖ ≤ r) → ∀ R < s, ∀ a ∈ ball (0 : ℂ) R, ∀ η : ℝ, 0 < η →
      ∃ s₀ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : F → F [⋀^Fin 2]→L[ℝ] ℝ, ContinuousOn f (ball 0 r) →
      ∀ N, IsNegBound J r f N → IntegralNonposNear J s R δ V f → ∀ t ≤ s₀,
        ∫⁻ y in ball (V a) t, ENNReal.ofReal (f y ![fderiv ℝ V a 1, J y (fderiv ℝ V a 1)]) ∂μ ≤
          (ENNReal.ofReal η * ∫⁻ y in ball (V a) t, ‖f y‖ₑ ∂μ) + C * ∫⁻ y, N y ∂μ := by
  obtain ⟨κ, hκ, hκ2, hμ⟩ := exists_pos_distortsLeTwo μ
  obtain ⟨rF, hrF, HF⟩ := exists_pos_forall_exists_translates hJ hJ0 hJsq hκ
  obtain ⟨rJ, hrJ, hJc, hJsq', hJ2⟩ := exists_constants hJ hJ0 hJsq
  refine ⟨min rF rJ, by positivity, fun r hr s hs hs1 V hV δ hδ hVr hDV R hR a ha η hη ↦ ?_⟩
  simp only [le_min_iff] at hr
  have hrJ' : ball (0 : F) r ⊆ ball 0 rJ := ball_subset_ball hr.2
  have hr0 : 0 < r := by linarith [norm_nonneg (V 0), hVr 0 (by simpa using hs)]
  obtain ⟨ρ, hρ, u, hu⟩ := HF s hs hs1 V hV (fun z hz ↦ by linarith [hVr z hz])
    fun z hz ↦ (hDV z hz).trans hr.1
  exact exists_setLIntegral_ball_le hμ hκ2 (fun x hx ↦ hJsq' x (hrJ' hx))
    (fun x hx ↦ hJ2 x (hrJ' hx)) (hJc.mono hrJ') hV hδ hVr hr0.le hDV hρ hu hR ha hη

/-- **The mass of a nearly positive form is seen by discs.** If `f` is close to the positive forms
and has integral at most zero on all pseudoholomorphic discs near `V`, then its mass near the point
`V a` is bounded by its distance to the positive forms. -/
private theorem exists_pos_forall_exists_setLIntegral_enorm_le (μ : Measure F) [μ.IsAddHaarMeasure]
    (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r₁ > 0, ∀ r ≤ r₁, ∀ V : ℂ → F, IsCRDisc J (ball 0 1) V →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r / 2) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r / 2) →
      ∀ a : ℂ, ∀ R s : ℝ, ‖a‖ < R → R < s → s < 1 → ∀ δ > 0,
      ∃ t > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : F → F [⋀^Fin 2]→L[ℝ] ℝ) (D : F → ℝ≥0∞),
        ContinuousOn f (ball 0 r) →
        (∀ y ∈ ball (0 : F) r, ∃ p, p.IsPositiveOneOne (J y) ∧ ‖f y - p‖ₑ ≤ D y) →
        IntegralNonposNear J s R δ V f →
        ∫⁻ y in ball (V a) t, ‖f y‖ₑ ∂μ ≤ C * ∫⁻ y in ball (0 : F) r, D y ∂μ := by
  obtain ⟨rF, hrF, HF⟩ := exists_pos_forall_exists_setLIntegral_line_le μ hJ hJ0 hJsq
  obtain ⟨rT, hrT, HT⟩ := exists_pos_forall_exists_surjective_complexLineSum hJ hJ0 hJsq
  obtain ⟨rJ, hrJ, hJc, hJsq', hJ2⟩ := exists_constants hJ hJ0 hJsq
  refine ⟨min rF (min rT rJ), by positivity, fun r hr V hV hVr hDV a R s ha hR hs δ hδ ↦ ?_⟩
  simp only [le_min_iff] at hr
  have hrJ' : ball (0 : F) r ⊆ ball 0 rJ := ball_subset_ball hr.2.2
  have ha1 : a ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hr0 : 0 < r := by linarith [(norm_nonneg _).trans_lt (hVr a ha1)]
  have hs1 : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball hs.le
  obtain ⟨δ', hδ', hδ'δ⟩ : ∃ δ' > 0, δ' < min (δ / 2) (r / 8) := exists_between (by positivity)
  simp only [lt_min_iff] at hδ'δ
  obtain ⟨u, hu, huV, hua, hsurj⟩ := HT V hV (fun z hz ↦ by linarith [hVr z hz])
    (fun z hz ↦ by linarith [hDV z hz]) a ha1 s hs δ' hδ'
  obtain ⟨C₀, hC₀, hC₀J⟩ :=
    exists_eventually_forall_norm_le_mul_sum_of_surjective_complexLineSum hsurj
  have hVa : V a ∈ ball (0 : F) r := by rw [mem_ball_zero_iff]; linarith [hVr a ha1]
  set n := Fintype.card (Option (Fin (finrank ℂ F)))
  choose s₀ hs₀ C hCtop hC using fun i ↦ HF r hr.1 s ((norm_nonneg a).trans_lt (ha.trans hR)) hs.le
    (u i) ⟨(hu i).contDiffOn.mono hs1, fun z hz ↦ (hu i).eq_zero z (hs1 hz)⟩ δ' hδ'
    (fun z hz ↦ by linarith [(huV i z hz).1, hVr z (hs1 hz),
      norm_le_norm_add_norm_sub' (u i z) (V z)])
    (fun z hz ↦ by linarith [(huV i z hz).2, hDV z (hs1 hz),
      norm_le_norm_add_norm_sub' (fderiv ℝ (u i) z) (fderiv ℝ V z)])
    R hR a (by simpa using ha) (2 * (C₀ * n + 1))⁻¹ (by positivity)
  obtain ⟨t₁, ht₁, hJt₁⟩ := Metric.eventually_nhds_iff_ball.1
    ((hJc.continuousAt (isOpen_ball.mem_nhds (hrJ' hVa))).eventually hC₀J)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (((∀ i, t ≤ s₀ i) ∧ t ≤ t₁) ∧ t ≤ r / 4) ∧ 0 < t :=
    ((((eventually_all.2 fun i ↦ nhdsWithin_le_nhds (ge_mem_nhds (hs₀ i))).and
      (nhdsWithin_le_nhds (ge_mem_nhds ht₁))).and (nhdsWithin_le_nhds (ge_mem_nhds
        (by positivity : 0 < r / 4)))).and self_mem_nhdsWithin)
  obtain ⟨t, ⟨⟨hts, htt₁⟩, htr⟩, ht⟩ := hev.exists
  have hcl : closedBall (V a) t ⊆ ball 0 r := closedBall_subset_ball' (by
    rw [dist_zero_right]; linarith [hVr a ha1])
  exact ⟨t, ht, exists_forall_setLIntegral_enorm_le (hJc.mono hrJ') (fun x hx ↦ hJ2 x (hrJ' hx)) hcl
    hua hC₀ (fun y hy ↦ hJt₁ y (ball_subset_ball htt₁ hy)
      (hJsq' y (hrJ' (hcl (ball_subset_closedBall hy))))) (fun i z hz ↦ (huV i z hz).1)
    (by linarith) hCtop fun i f hf N hN hint ↦ hC i f hf N hN hint t (hts i)⟩

/-- **Nearly positive two-forms are positive on some pseudoholomorphic disc.** Let `J` be a `C¹`
almost complex structure near `0` in a finite-dimensional complex inner product space `F`, with
`J(0) = i`, and let `r > 0` be at most a constant depending only on `J` and on the Haar measure
`μ`. Let `V` be a `C¹` `J`-holomorphic disc on the unit disc, with values and derivative smaller
than `r / 2`, let `‖a‖ < R < s < 1`, and let `δ > 0`. Then there are `t > 0` and a constant `C` with
the following property. Let `f` be a continuous two-form on the ball of radius `r` whose distance to
the positive `(1,1)`-forms of `J y` is at most `D y` at each point `y`. If

`C ∫_{|y| < r} D dμ < ∫_{|y - V a| < t} ‖f‖ dμ`,

then there is a `J`-holomorphic disc `w` on the disc of radius `s`, within `δ` of `V`, with
`∫_{|z| < R} f(w z)(∂ₛw, ∂ₜw) dz > 0`. -/
theorem _root_.ContDiffAt.exists_pos_forall_exists_forall_integral_pos (μ : Measure F)
    [μ.IsAddHaarMeasure] (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = Complex.I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r₁ > 0, ∀ r ≤ r₁, ∀ V : ℂ → F, ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r / 2) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r / 2) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z Complex.I) = 0) →
      ∀ a : ℂ, ∀ R s : ℝ, ‖a‖ < R → R < s → s < 1 → ∀ δ > 0,
      ∃ t > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : F → F [⋀^Fin 2]→L[ℝ] ℝ) (D : F → ℝ≥0∞),
        ContinuousOn f (ball 0 r) →
        (∀ y ∈ ball (0 : F) r, ∃ p : F [⋀^Fin 2]→L[ℝ] ℝ,
          p.IsPositiveOneOne (J y) ∧ ‖f y - p‖ₑ ≤ D y) →
        C * ∫⁻ y in ball (0 : F) r, D y ∂μ < ∫⁻ y in ball (V a) t, ‖f y‖ₑ ∂μ →
        ∃ w : ℂ → F, ContDiffOn ℝ 1 w (ball 0 s) ∧
          (∀ z ∈ ball (0 : ℂ) s, fderiv ℝ w z 1 + J (w z) (fderiv ℝ w z Complex.I) = 0) ∧
          (∀ z ∈ ball (0 : ℂ) s, ‖w z - V z‖ ≤ δ) ∧
          0 < ∫ z in ball (0 : ℂ) R, f (w z) ![fderiv ℝ w z 1, fderiv ℝ w z Complex.I] := by
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_exists_setLIntegral_enorm_le μ hJ hJ0 hJsq
  refine ⟨r₁, hr₁, fun r hr V hV hVr hDV hcr a R s ha hR hs δ hδ ↦ ?_⟩
  obtain ⟨t, ht, C, hC, h⟩ := H r hr V ⟨hV, hcr⟩ hVr hDV a R s ha hR hs δ hδ
  refine ⟨t, ht, C, hC, fun f D hf hp hlt ↦ ?_⟩
  by_contra! hcon
  exact hlt.not_ge (h f D hf hp fun w hw hwV ↦ hcon w hw.contDiffOn hw.eq_zero hwV)

end Conclusion

end TauCeti
