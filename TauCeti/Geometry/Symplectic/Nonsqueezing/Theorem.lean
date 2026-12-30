/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Complex.AreaMonotonicity
import TauCeti.Analysis.Complex.Beltrami.Quasilinear.Plane
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.DifferentiableAt
import TauCeti.Geometry.Symplectic.Complex.ImInner.Manifold

/-!
# Gromov's nonsqueezing theorem

Let `f` be a symplectic embedding of the open ball `B(r)` of `ℂⁿ`, with its standard symplectic form
`Im ⟪·, ·⟫`, into the cylinder `{‖y₀‖ < R}`. Then `r ≤ R` (`TauCeti.nonsqueezing`). The
coordinate-free form `TauCeti.nonsqueezing_of_injOn` treats an injective `C¹` map of a ball of a
finite-dimensional complex inner product space `E` whose derivative preserves `Im ⟪·, ·⟫`, and the
closed cylinder `{‖⟪e, y⟫‖ ≤ R}` over a disc in the direction of a unit vector `e`.

## The proof

Let `0 < s < r`. Gromov's argument pushes the standard complex structure of the ball forward by `f`
and finds an almost complex structure of the whole space which agrees with it on `f(B(s))` and is
standard outside the cylinder. It then produces a pseudoholomorphic curve `Z` through `f 0` with
area at most `π R²` in the cylinder. The preimage of the curve in the smaller ball `B(s)` is
holomorphic, passes through the centre and is closed in `B(s)`, so by monotonicity its area is at
least `π s²`.
Hence `π s² ≤ π R²` for every `s < r`, and `r ≤ R` follows by letting `s` tend to `r`.

Here the curve comes from the equation `∂bar Z = D(Z) ∂Z`, as in the work of Sukhov and Tumanov, and
no moduli spaces are used. A real-linear symplectic endomorphism `M` has an invertible
complex-linear part `P`, and with the complex-antilinear part `A` its pushforward Beltrami
coefficient `D = A P⁻¹` (`ContinuousLinearMap.pushforwardBeltramiCoeff`) satisfies
`‖P⁻¹ w‖² = ‖w‖² - ‖D w‖²`. So `‖D‖ < 1`. The coefficient of `f` is transported to `f(B(r))` and
multiplied by a cutoff function with values in `[0, 1]` which is equal to one on `f(B(s))` and
supported in `f(B(r))`. This keeps the bound, and replaces the extension of the almost complex
structure. The entire solution through
`f 0`, with its area bound, is
`Continuous.exists_entire_quasilinear_beltrami`. On the open set
`Z⁻¹(f(B(s)))`, where the cutoff is equal to one, the equation for `Z` says that the weak `∂bar`
derivative of `f⁻¹ ∘ Z` is zero, so this map is holomorphic there by Weyl's lemma, with derivative
`P⁻¹ (∂Z)`. The lower bound for its area is
`TauCeti.ofReal_pi_mul_sq_le_setLIntegral_enorm_deriv_sq`.

## Main results

* `TauCeti.nonsqueezing_of_injOn`: the theorem for injective symplectic `C¹` maps, coordinate-free.
* `TauCeti.nonsqueezing`: the theorem for symplectic embeddings of a ball of `ℂⁿ`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347,
  §0.3.A.
* A. Sukhov and A. Tumanov, *Gromov's non-squeezing theorem and Beltrami type equation*,
  arXiv:1306.5489.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3.
-/

public section

noncomputable section

open MeasureTheory Complex Metric Filter Topology Function Set ContinuousLinearMap TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {f : E → E} {r : ℝ}

/-- The pushforward Beltrami coefficient of `f`, transported to the image of the ball and multiplied
by a cutoff supported there, is continuous on the whole space. -/
private theorem continuous_smul_pushforwardBeltramiCoeff (hf : ContDiffOn ℝ 1 f (ball 0 r))
    (hsympl : ∀ x ∈ ball (0 : E) r, ∀ v w,
      (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) (hW : IsOpen (f '' ball 0 r))
    {g : E → E} (hg : ContinuousOn g (f '' ball 0 r)) (hgf : ∀ x ∈ ball (0 : E) r, g (f x) = x)
    {χ : E → ℝ} (hχ : Continuous χ) (hχW : tsupport χ ⊆ f '' ball 0 r) :
    Continuous fun y ↦ χ y • pushforwardBeltramiCoeff (fderiv ℝ f (g y)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  refine continuous_of_tsupport fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hχW (tsupport_smul_subset_left _ _ hy)
  have hgy : ContinuousAt g (f x) := hg.continuousAt (hW.mem_nhds ⟨x, hx, rfl⟩)
  have h1 : ContinuousAt (fderiv ℝ f) (g (f x)) := by
    rw [hgf x hx]
    exact (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
      (isOpen_ball.mem_nhds hx)
  have h2 : ContinuousAt (pushforwardBeltramiCoeff (E := E)) (fderiv ℝ f (g (f x))) := by
    rw [hgf x hx]
    exact (isUnit_complexLinearPart (hsympl x hx)).continuousAt_pushforwardBeltramiCoeff
  have h3 : ContinuousAt (fun y ↦ fderiv ℝ f (g y)) (f x) := h1.comp hgy
  exact hχ.continuousAt.smul (h2.comp_of_eq h3 rfl)

/-- The cut-off coefficient: a continuous field of endomorphisms of norm at most `a < 1`, vanishing
outside the image of the ball, which on the image of a smaller closed ball is the pushforward
Beltrami coefficient of `f`. -/
private theorem exists_cutoff_coefficient (hf : ContDiffOn ℝ 1 f (ball 0 r))
    (hinj : InjOn f (ball 0 r))
    (hsympl : ∀ x ∈ ball (0 : E) r, ∀ v w,
      (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) {s : ℝ} (hs : s < r) :
    ∃ (D : E → E →L[ℝ] E) (a : ℝ), Continuous D ∧ a < 1 ∧ (∀ y, ‖D y‖ ≤ a) ∧
      (∀ y, D y ≠ 0 → y ∈ f '' ball 0 r) ∧
      ∀ x ∈ closedBall (0 : E) s, D (f x) = pushforwardBeltramiCoeff (fderiv ℝ f x) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hW := hf.isOpen_image_of_forall_im_inner_fderiv isOpen_ball le_rfl hsympl
  set g := invFunOn f (ball 0 r)
  have hg : ContDiffOn ℝ 1 g (f '' ball 0 r) :=
    hf.contDiffOn_invFunOn_of_forall_im_inner_fderiv isOpen_ball le_rfl hinj hsympl
  have hgf : ∀ x ∈ ball (0 : E) r, g (f x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hsub : closedBall (0 : E) s ⊆ ball 0 r := closedBall_subset_ball hs
  obtain ⟨χ, hχ1, hχc, hχW, hχ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    ((isCompact_closedBall (0 : E) s).image_of_continuousOn (hf.continuousOn.mono hsub)) hW
    (image_mono hsub)
  set D : E → E →L[ℝ] E := fun y ↦ χ y • pushforwardBeltramiCoeff (fderiv ℝ f (g y)) with hD
  have hDx : ∀ x ∈ ball (0 : E) r, D (f x) = χ (f x) • pushforwardBeltramiCoeff (fderiv ℝ f x) :=
    fun x hx ↦ by simp only [hD, hgf x hx]
  have hsupp : ∀ y, D y ≠ 0 → y ∈ f '' ball 0 r := fun y hy ↦
    hχW (subset_tsupport _ fun h0 ↦ hy (by simp only [hD, h0, zero_smul]))
  have hcont : Continuous D :=
    continuous_smul_pushforwardBeltramiCoeff hf hsympl hW hg.continuousOn hgf χ.continuous hχW
  have hcpt : HasCompactSupport fun y ↦ ‖D y‖ :=
    (HasCompactSupport.smul_right hχc : HasCompactSupport D).norm
  obtain ⟨y₀, hy₀⟩ := hcont.norm.exists_forall_ge_of_hasCompactSupport hcpt
  refine ⟨D, ‖D y₀‖, hcont, ?_, hy₀, hsupp, fun x hx ↦ ?_⟩
  · by_cases h0 : D y₀ = 0
    · simp [h0]
    obtain ⟨x, hx, hxy⟩ := hsupp y₀ h0
    rw [← hxy, hDx x hx, norm_smul, Real.norm_of_nonneg (hχ01 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2).trans_lt
      (norm_pushforwardBeltramiCoeff_lt_one (hsympl x hx))
  · rw [hDx x (hsub hx), hχ1 (mem_image_of_mem f hx), Pi.one_apply, one_smul]

/-- Where a solution `Z` of the Beltrami equation of `f` lies in the image of the ball, the map
`u = f⁻¹ ∘ Z` is holomorphic and `‖u'‖² = ‖∂Z‖² - ‖∂bar Z‖²`. -/
private theorem exists_differentiableOn (hf : ContDiffOn ℝ 1 f (ball 0 r))
    (hinj : InjOn f (ball 0 r))
    (hsympl : ∀ x ∈ ball (0 : E) r, ∀ v w,
      (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) {D : E → E →L[ℝ] E}
    (hD : ∀ x ∈ ball (0 : E) r, D (f x) = pushforwardBeltramiCoeff (fderiv ℝ f x))
    {Z G : ℂ → E} (hZ : Continuous Z)
    (hZG : HasWeakFDerivOn volume ⊤ Z fun z ↦ wirtingerPartsCLM (G z) (D (Z z) (G z))) :
    IsOpen (Z ⁻¹' (f '' ball 0 r)) ∧ ∃ u : ℂ → E,
      DifferentiableOn ℂ u (Z ⁻¹' (f '' ball 0 r)) ∧
      (∀ z, ∀ x ∈ ball (0 : E) r, Z z = f x → u z = x) ∧
      ∀ᵐ z ∂volume.restrict (Z ⁻¹' (f '' ball 0 r)),
        ‖deriv u z‖ ^ 2 = ‖G z‖ ^ 2 - ‖D (Z z) (G z)‖ ^ 2 := by
  have hW := hf.isOpen_image_of_forall_im_inner_fderiv isOpen_ball le_rfl hsympl
  set g := invFunOn f (ball 0 r)
  have hg : ContDiffOn ℝ 1 g (f '' ball 0 r) :=
    hf.contDiffOn_invFunOn_of_forall_im_inner_fderiv isOpen_ball le_rfl hinj hsympl
  have hgf : ∀ x ∈ ball (0 : E) r, g (f x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hU := hW.preimage hZ
  let Ω : Opens ℂ := ⟨Z ⁻¹' (f '' ball 0 r), hU⟩
  let u : ℂ → E := fun z ↦ g (Z z)
  let H : ℂ → E := fun z ↦ Ring.inverse (fderiv ℝ f (u z)).complexLinearPart (G z)
  have hu : ∀ z, ∀ x ∈ ball (0 : E) r, Z z = f x → u z = x := fun z x hx hz ↦ by
    simp only [u, hz, hgf x hx]
  have hweak : HasWeakFDerivOn volume Ω u fun z ↦ wirtingerPartsCLM (H z) 0 := by
    refine ((hZG.mono le_top).contDiffOn_comp hZ.continuousOn hW hg
      (fun z hz ↦ hz)).congr_ae_deriv ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ ?_))
    rintro z ⟨x, hx, hxz⟩
    have hcomp : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E :=
      fderiv_comp_fderiv_eq_id_of_eqOn_comp_id (isOpen_ball.uniqueDiffWithinAt hx)
        ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
        ((hg.contDiffAt (hW.mem_nhds ⟨x, hx, rfl⟩)).differentiableAt one_ne_zero)
        (fun y hy ↦ hgf y hy) hx
    simp only [H, hu z x hx hxz.symm, ← hxz, hD x hx]
    rw [(isUnit_complexLinearPart (hsympl x hx)).wirtingerPartsCLM_pushforwardBeltramiCoeff,
      ← ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.id_comp]
  have huc : ContinuousOn u Ω := hg.continuousOn.comp hZ.continuousOn fun z hz ↦ hz
  have hdiff : DifferentiableOn ℂ u Ω := by
    refine HasWeakConjWirtingerDerivOn.differentiableOn (μ := volume) ?_ huc
    convert hweak.hasWeakConjWirtingerDerivOn using 1
    ext z
    simp only [Pi.zero_apply, wirtingerPartsCLM_apply, one_smul, map_one, smul_zero, add_zero,
      conj_I, smul_smul, I_mul_I, neg_smul, add_neg_cancel]
  refine ⟨hU, u, hdiff, hu, ?_⟩
  filter_upwards [hweak.ae_eq_fderiv_of_differentiableAt,
    ae_restrict_mem hU.measurableSet] with z hz hzU
  have hdz : DifferentiableAt ℂ u z := hdiff.differentiableAt (hU.mem_nhds hzU)
  have h1 : deriv u z = H z := by
    have := congrArg (· 1) (hz (hdz.restrictScalars ℝ))
    simpa only [hdz.fderiv_restrictScalars ℝ, coe_restrictScalars', fderiv_eq_smul_deriv, one_smul,
      wirtingerPartsCLM_apply, map_one, smul_zero, add_zero] using this.symm
  obtain ⟨x, hx, hxz⟩ := hzU
  rw [h1, ← hxz, hD x hx,
    ← norm_sq_ringInverse_complexLinearPart_apply (hsympl x hx)
      (isUnit_complexLinearPart (hsympl x hx))]
  simp only [H, hu z x hx hxz.symm]

/-- **Gromov's nonsqueezing theorem, coordinate-free.** Let `f` be an injective `C¹` map from the
open ball of radius `r` of a finite-dimensional complex inner product space into the closed cylinder
`‖⟪e, y⟫‖ ≤ R`, for a unit vector `e`. If the derivative of `f` preserves the symplectic form
`Im ⟪·, ·⟫`, then `r ≤ R`. -/
theorem nonsqueezing_of_injOn {e : E} (he : ‖e‖ = 1) {R : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hinj : InjOn f (ball 0 r))
    (hsympl : ∀ x ∈ ball (0 : E) r, ∀ v w,
      (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im)
    (hcylinder : ∀ x ∈ ball (0 : E) r, ‖⟪e, f x⟫_ℂ‖ ≤ R) : r ≤ R := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hR : 0 ≤ R := (norm_nonneg _).trans (hcylinder 0 (mem_ball_self hr))
  refine le_of_forall_lt_imp_le_of_dense fun s hsr ↦ ?_
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans hR
  obtain ⟨D, a, hD, ha, hDa, hDW, hDf⟩ := exists_cutoff_coefficient hf hinj hsympl hsr
  obtain ⟨Z, G, hZ, hZ0, hZG, hbdd, harea⟩ := hD.exists_entire_quasilinear_beltrami ha hDa he hR
    (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := hDW y hy; exact hcylinder x hx) (f 0)
  have hsub : ball (0 : E) s ⊆ ball 0 r := ball_subset_ball hsr.le
  obtain ⟨hU, u, hu, huZ, hderiv⟩ := exists_differentiableOn (hf.mono hsub) (hinj.mono hsub)
    (fun x hx ↦ hsympl x (hsub hx)) (fun x hx ↦ hDf x (ball_subset_closedBall hx)) hZ hZG
  set U := Z ⁻¹' (f '' ball 0 s)
  have h0 : (0 : ℂ) ∈ U := ⟨0, mem_ball_self hs0, hZ0.symm⟩
  have hu0 : u 0 = 0 := huZ 0 0 (mem_ball_self hs0) hZ0
  have hUcyl : U ⊆ {z | ‖innerSL ℂ e (Z z)‖ ≤ R} := by
    rintro z ⟨x, hx, hxz⟩
    simpa [← hxz] using hcylinder x (hsub hx)
  have hK : ∀ t < s, IsCompact {z ∈ U | ‖u z - u 0‖ ≤ t} := fun t ht ↦ by
    have hts : closedBall (0 : E) t ⊆ ball 0 s := closedBall_subset_ball ht
    have heq : {z ∈ U | ‖u z - u 0‖ ≤ t} = Z ⁻¹' (f '' closedBall 0 t) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, hxz⟩, hz⟩
        exact ⟨x, by simpa [huZ z x hx hxz.symm, hu0] using hz, hxz⟩
      · rintro ⟨x, hx, hxz⟩
        exact ⟨⟨x, hts hx, hxz⟩, by simpa [huZ z x (hts hx) hxz.symm, hu0] using hx⟩
    rw [heq]
    refine isCompact_of_isClosed_isBounded (IsClosed.preimage hZ ?_)
      ((hbdd R).subset ((preimage_mono (image_mono hts)).trans hUcyl))
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (hf.continuousOn.mono (hts.trans hsub))).isClosed
  have hle : ENNReal.ofReal (Real.pi * s ^ 2) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := calc
    _ ≤ ∫⁻ z in {z ∈ U | ‖u z - u 0‖ < s}, ‖deriv u z‖ₑ ^ 2 :=
      ofReal_pi_mul_sq_le_setLIntegral_enorm_deriv_sq hU hu h0 hs0.le hK
    _ ≤ ∫⁻ z in U, ‖deriv u z‖ₑ ^ 2 := lintegral_mono_set (sep_subset _ _)
    _ = ∫⁻ z in U, ENNReal.ofReal (‖G z‖ ^ 2 - ‖D (Z z) (G z)‖ ^ 2) := by
      refine lintegral_congr_ae (hderiv.mono fun z hz ↦ ?_)
      dsimp only
      rw [← hz, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := (lintegral_mono_set hUcyl).trans harea
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hle Real.pi_pos) hR

/-- **Gromov's nonsqueezing theorem.** If the open ball of radius `r` of `ℂⁿ` embeds symplectically
into the cylinder `‖y₀‖ < R`, then `r ≤ R`. -/
theorem nonsqueezing {n : ℕ} (hn : 0 < n) {r R : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hsmooth : ContDiffOn ℝ ∞ f (ball 0 r))
    (hembed : IsEmbedding fun x : ball (0 : EuclideanSpace ℂ (Fin n)) r ↦ f x)
    (hsympl : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r, ∀ v w : EuclideanSpace ℂ (Fin n),
      (inner ℂ (fderiv ℝ f x v) (fderiv ℝ f x w)).im = (inner ℂ v w).im)
    (hcylinder : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r, ‖f x ⟨0, hn⟩‖ < R) : r ≤ R :=
  nonsqueezing_of_injOn (e := EuclideanSpace.single ⟨0, hn⟩ 1) (by simp) hr
    (hsmooth.of_le (by simp)) (injOn_iff_injective.2 hembed.injective) hsympl
    fun x hx ↦ by simpa [EuclideanSpace.inner_single_left] using (hcylinder x hx).le

end TauCeti
