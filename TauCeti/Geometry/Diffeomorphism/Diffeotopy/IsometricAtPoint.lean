/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.ScaleInvariantCutoff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Polar.Smooth
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Manifold.Diffeomorph.StronglyMonotone
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Isotopies which are isometric near a point

Let `h t`, `t ∈ [0, 1]`, be an isotopy of a finite-dimensional real inner product space `E` through
diffeomorphisms supported in a closed ball about a point `c`, whose ends `h 0` and `h 1` are the
identity near `c`. At intermediate times `h t` may move `c`. This file shows that the isotopy can be
changed, keeping its ends and inside any larger ball, into an isotopy `k t` which near `c`,
uniformly in `t`, acts by linear isometries about `c`: `k t (c + x) = c + R t x` for `‖x‖ ≤ ε`
(`TauCeti.exists_isotopy_eq_linearIsometryEquiv`).

In general `k t` cannot be made the identity near `c` at all times. In the plane, for instance, a
Dehn twist about a small circle around `c` is isotopic to the identity through rotations about `c`
cut off away from `c`, but not through compactly supported diffeomorphisms fixing a neighbourhood
of `c`. On the other hand `k t` preserves every small sphere about `c`. In the plane this passes
from isotopies of a disc to isotopies of a closed annulus: an isotopy of the disc, which is the
identity near its boundary but may move the centre, is replaced by one which restricts to the
annulus between a small circle about the centre and the boundary circle, acting on the inner circle
by rotations. Isotopies of the disc are provided by Smale's theorem, that the diffeomorphisms of the
disc equal to the identity near the boundary form a contractible space.

## The construction

* **Centring.** The points `h t c` stay in the closed ball which contains the support. There are
  diffeomorphisms `φ a` supported in the larger ball, depending smoothly on the point `a` of the
  closed ball, with `φ a a = c` and `φ c` the identity: shrink the closed ball by a radial
  diffeomorphism, translate by a small vector near `c`, and undo the shrinking. The isotopy
  `g t = φ (h t c) ∘ h t` fixes `c` and has the same ends.
* **Straightening.** Take `c = 0`, and let `R t` be the orthogonal part in the polar decomposition
  of the derivative of `g t` at `0`. The maps `q t = (R t)⁻¹ ∘ g t` have positive definite
  derivatives at `0`, so near `0` they are strongly monotone, uniformly in `t`. Interpolating
  between the identity and `q t` keeps the derivative positive for a cutoff with small
  `‖x‖ ‖Dχ(x)‖` (`TauCeti.exists_contDiff_cutoff_norm_mul_norm_fderiv_le`), so there are
  diffeomorphisms `C t`, equal to `q t` near `0` and to the identity off a small ball
  (`ContDiff.exists_diffeomorph_coe_eq_of_le_inner_fderiv`). Then `k t = g t ∘ (C t)⁻¹` is `R t`
  near `0`.

The derivative of `g t` at `0` enters the construction, so one order of differentiability is lost.

## Main results

* `TauCeti.exists_isotopy_eq_linearIsometryEquiv`: an isotopy supported in a ball about a point,
  which is the identity near that point at both ends, can be changed, with the same ends and inside
  any larger ball, into one which is a linear isometry near that point at all times.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 8, §§1 and 3 (isotopy extension and uniqueness of embedded discs), of which this is a
  version for paths of diffeomorphisms.
* A. Gramain, *Le type d'homotopie du groupe des difféomorphismes d'une surface compacte*,
  Ann. Sci. École Norm. Sup. 6 (1973), 53–66 (diffeomorphisms of the disc and of the annulus).
-/

public section

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace InnerProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Cutting off towards the identity -/

/-- The derivative of the interpolation `x ↦ x + χ x • (f x - x)`. -/
private theorem hasFDerivAt_add_smul_sub {χ : E → ℝ} {f : E → E} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun x ↦ x + χ x • (f x - x)) (ContinuousLinearMap.id ℝ E +
      (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ χ x).smulRight (f x - x))) x :=
  (hasFDerivAt_id x).add (hχ.hasFDerivAt.smul (hf.hasFDerivAt.sub (hasFDerivAt_id x)))

/-- Interpolating between the identity and a map `f` with `c ‖v‖² ≤ ⟪Df(x) v, v⟫` and
`‖f x - x‖ ≤ L ‖x‖` keeps the derivative positive when the scale-invariant gradient
`‖x‖ ‖Dχ(x)‖` of the cutoff is small. -/
private theorem le_inner_fderiv_add_smul_sub {χ : E → ℝ} {f : E → E} {x : E} {c L η : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) (hχI : χ x ∈ Icc (0 : ℝ) 1)
    (hη : ‖x‖ * ‖fderiv ℝ χ x‖ ≤ η) (hL : 0 ≤ L) (hfL : ‖f x - x‖ ≤ L * ‖x‖)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (v : E) :
    (min 1 c - L * η) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x ↦ x + χ x • (f x - x)) x v, v⟫ := by
  rw [(hasFDerivAt_add_smul_sub hχ hf).fderiv]
  have herr : |fderiv ℝ χ x v * ⟪f x - x, v⟫| ≤ L * η * ‖v‖ ^ 2 := by
    rw [abs_mul]
    calc |fderiv ℝ χ x v| * |⟪f x - x, v⟫|
        ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * (L * ‖x‖ * ‖v‖) := by
          gcongr
          · exact (fderiv ℝ χ x).le_opNorm v
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = L * (‖x‖ * ‖fderiv ℝ χ x‖) * ‖v‖ ^ 2 := by ring
      _ ≤ L * η * ‖v‖ ^ 2 := by gcongr
  have hconv : min 1 c * ‖v‖ ^ 2 ≤ (1 - χ x) * ‖v‖ ^ 2 + χ x * ⟪fderiv ℝ f x v, v⟫ := by
    have h₁ : min 1 c * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by gcongr; exact min_le_left _ _
    have h₂ : min 1 c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫ :=
      (by gcongr; exact min_le_right _ _ : _ ≤ c * ‖v‖ ^ 2).trans (hc v)
    nlinarith [hχI.1, hχI.2, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hχI.2),
      mul_le_mul_of_nonneg_left h₂ hχI.1]
  have hinner : ⟪(ContinuousLinearMap.id ℝ E + (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
      (fderiv ℝ χ x).smulRight (f x - x))) v, v⟫ =
      (1 - χ x) * ‖v‖ ^ 2 + χ x * ⟪fderiv ℝ f x v, v⟫ + fderiv ℝ χ x v * ⟪f x - x, v⟫ := by
    simp [inner_add_left, inner_sub_left, inner_smul_left]
    ring
  rw [hinner]
  linarith [(abs_le.1 herr).1]

variable [FiniteDimensional ℝ E]

/-- Let `q t` be a `C¹` family of maps fixing `0`, with derivative at `0` positive for `t` in a
compact set `T`. Near `0` the derivatives of the maps `q t`, `t ∈ T`, are uniformly positive, and
`‖q t x - x‖ ≤ L ‖x‖`. -/
private theorem exists_pos_forall_le_inner_fderiv {q : ℝ × E → E} (hq : ContDiff ℝ 1 q)
    {T : Set ℝ} (hT : IsCompact T) (h0 : ∀ t ∈ T, q (t, 0) = 0)
    (hpos : ∀ t ∈ T, ∀ v ≠ 0, 0 < ⟪fderiv ℝ (fun x ↦ q (t, x)) 0 v, v⟫) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ c > 0, ∃ L ≥ 0, ∀ t ∈ T, ∀ x, ‖x‖ ≤ ρ →
      ‖q (t, x) - x‖ ≤ L * ‖x‖ ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x ↦ q (t, x)) x v, v⟫ := by
  have hslice (t : ℝ) (x : E) : fderiv ℝ (fun x ↦ q (t, x)) x =
      (fderiv ℝ q (t, x)).comp (.inr ℝ ℝ E) :=
    fderiv_slice_right (hq.differentiable one_ne_zero _)
  have hD : Continuous fun p : ℝ × E ↦ fderiv ℝ (fun x ↦ q (p.1, x)) p.2 := by
    simp only [hslice]
    exact (hq.continuous_fderiv one_ne_zero).clm_comp continuous_const
  -- A uniform lower bound over the unit sphere at `x = 0`, then for `x` near `0`.
  have hS : IsCompact (T ×ˢ sphere (0 : E) 1) := hT.prod (isCompact_sphere 0 1)
  have hF : Continuous fun p : E × (ℝ × E) ↦
      ⟪fderiv ℝ (fun x ↦ q (p.2.1, x)) p.1 p.2.2, p.2.2⟫ :=
    ((hD.comp (by fun_prop : Continuous fun p : E × (ℝ × E) ↦ (p.2.1, p.1))).clm_apply
      (by fun_prop)).inner (by fun_prop)
  obtain ⟨c, hc, hcS⟩ := hS.exists_forall_le' (f := fun p : ℝ × E ↦
      ⟪fderiv ℝ (fun x ↦ q (p.1, x)) 0 p.2, p.2⟫) (a := 0)
    (hF.comp (by fun_prop : Continuous fun p : ℝ × E ↦ ((0 : E), p))).continuousOn
    fun p hp ↦ hpos p.1 hp.1 p.2 (ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩)
  have hev : ∀ᶠ x : E in 𝓝 0, ∀ p ∈ T ×ˢ sphere (0 : E) 1,
      c / 2 < ⟪fderiv ℝ (fun x ↦ q (p.1, x)) x p.2, p.2⟫ :=
    hS.eventually_forall_of_forall_eventually fun p hp ↦
      hF.continuousAt.eventually (lt_mem_nhds ((half_lt_self hc).trans_le (hcS p hp)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- A uniform Lipschitz bound on the ball of radius `r`.
  obtain ⟨L, hL⟩ := (hT.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    hD.continuousOn
  refine ⟨min (ρ / 2) r, by positivity, min_le_right _ _, c / 2, half_pos hc, max L 0 + 1,
    by positivity, fun t ht x hx ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · have hq' : ‖q (t, x)‖ ≤ max L 0 * ‖x‖ := by
      have := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fun x ↦ q (t, x)) (C := max L 0)
        (fun y _ ↦ (hq.comp (contDiff_prodMk_right t)).differentiable one_ne_zero y)
        (fun y hy ↦ (hL (t, y) ⟨ht, hy⟩).trans (le_max_left _ _))
        (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.2 (hx.trans (min_le_right _ _)))
      simpa [h0 t ht] using this
    calc ‖q (t, x) - x‖ ≤ ‖q (t, x)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ (max L 0 + 1) * ‖x‖ := by linarith
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h := (hball x (mem_ball_zero_iff.2 ((hx.trans (min_le_left _ _)).trans_lt
      (half_lt_self hρ))) (t, ‖v‖⁻¹ • v) ⟨ht, by simp [norm_smul, hv0.ne']⟩).le
    rw [map_smul, inner_smul_left, inner_smul_right] at h
    calc c / 2 * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪fderiv ℝ (fun x ↦ q (t, x)) x v, v⟫)) * ‖v‖ ^ 2 := by
          gcongr
          simpa using h
      _ = _ := by field_simp

/-- **Cutting a family of germs off towards the identity.** Let `q t` be a `C¹` family of maps
fixing `0`, with derivative at `0` positive for `t` in a compact set `T`. For a suitable cutoff
`χ`, supported in a given ball about `0` and equal to `1` near `0`, the derivatives of the maps
`x ↦ x + χ x • (q t x - x)`, `t ∈ T`, are uniformly positive everywhere. -/
private theorem exists_cutoff_forall_le_inner_fderiv {q : ℝ × E → E} (hq : ContDiff ℝ 1 q)
    {T : Set ℝ} (hT : IsCompact T) (h0 : ∀ t ∈ T, q (t, 0) = 0)
    (hpos : ∀ t ∈ T, ∀ v ≠ 0, 0 < ⟪fderiv ℝ (fun x ↦ q (t, x)) 0 v, v⟫) {r : ℝ} (hr : 0 < r) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 0, χ x = 1) ∧ (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
      ∃ c > 0, ∀ t ∈ T, ∀ x v,
        c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x ↦ x + χ x • (q (t, x) - x)) x v, v⟫ := by
  obtain ⟨ρ, hρ, hρr, c, hc, L, hL, h⟩ := exists_pos_forall_le_inner_fderiv hq hT h0 hpos hr
  obtain ⟨χ, hχ, hχI, hχ1, hχ0, hχη⟩ := exists_contDiff_cutoff_norm_mul_norm_fderiv_le (E := E)
    hρ (η := min 1 c / (2 * (L + 1))) (by positivity)
  refine ⟨χ, hχ, hχ1, fun x hx ↦ hχ0 x (hρr.trans hx), min 1 c / 2, by positivity,
    fun t ht x v ↦ ?_⟩
  rcases le_or_gt ‖x‖ ρ with hx | hx
  · refine le_trans ?_ (le_inner_fderiv_add_smul_sub (hχ.differentiable (by simp) x)
      ((hq.comp (contDiff_prodMk_right t)).differentiable one_ne_zero x) (hχI x) (hχη x) hL
      (h t ht x hx).1 (h t ht x hx).2 v)
    gcongr
    have : L * (min 1 c / (2 * (L + 1))) ≤ min 1 c / 2 := by
      rw [show L * (min 1 c / (2 * (L + 1))) = min 1 c / 2 * (L / (L + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    linarith
  · -- Off the ball the map is the identity.
    have hid : (fun x ↦ x + χ x • (q (t, x) - x)) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      simp [hχ0 y (le_of_lt hy)]
    rw [hid.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    have : min 1 c / 2 ≤ 1 := by linarith [min_le_left 1 c]
    nlinarith [sq_nonneg ‖v‖]

/-! ### Families fixing the origin -/

/-- The inverses of a jointly `C^n` family of diffeomorphisms of `E` are jointly `C^n`: the vector
space form of `Diffeomorph.contMDiff_symm_family`. -/
private theorem contDiff_symm_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {n : ℕ∞ω} {f : P → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hf : ContDiff ℝ n fun p : P × E ↦ f p.1 p.2) (hn : 1 ≤ n) :
    ContDiff ℝ n fun p : P × E ↦ (f p.1).symm p.2 := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf ⊢
  exact Diffeomorph.contMDiff_symm_family hf hn

/-- The polar factor of the identity is the identity. -/
private theorem polarFactor_one : (1 : E →L[ℝ] E).polarFactor = 1 := by
  have h : (1 : E →L[ℝ] E).modulus = 1 := ContinuousLinearMap.isPositive_one.modulus_eq
  ext x
  simpa [h] using (1 : E →L[ℝ] E).polarFactor_modulus_apply x

/-- The orthogonal parts `R t` of the derivatives at `0` of a jointly `C^(n+1)` family of
diffeomorphisms `g t` of `E`: they depend `C^n` on `t`, and the maps `(R t)⁻¹ ∘ g t` have positive
derivatives at `0`. -/
private theorem exists_linearIsometryEquiv_forall_inner_fderiv_pos {n : ℕ∞ω}
    {g : ℝ → E ≃ₘ^(n + 1)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hg : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ g p.1 p.2) :
    ∃ R : ℝ → E ≃ₗᵢ[ℝ] E,
      (ContDiff ℝ n fun t ↦ (R t : E →L[ℝ] E)) ∧
      (ContDiff ℝ n fun t ↦ ((R t).symm : E →L[ℝ] E)) ∧
      (∀ t, ∀ v ≠ 0, 0 < ⟪fderiv ℝ (fun x ↦ (R t).symm (g t x)) 0 v, v⟫) ∧
      (∀ s t, g s = g t → R s = R t) ∧ ∀ t, ⇑(g t) =ᶠ[𝓝 0] id → R t = .refl ℝ E := by
  have hn1 : n + 1 ≠ 0 := by simp
  set A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (g t) 0 with hAdef
  have hAi (t : ℝ) : Function.Injective (A t) := ((g t).fderiv_bijective hn1 0).1
  have hAs (t : ℝ) : DenseRange (A t) := ((g t).fderiv_bijective hn1 0).2.denseRange
  have hA : ContDiff ℝ n A := ContDiff.fderiv (f := fun t x ↦ g t x) hg contDiff_const le_rfl
  have hU : ContDiff ℝ n fun t ↦ (A t).polarFactor :=
    ContinuousLinearMap.contDiffOn_polarFactor.comp_contDiff hA hAi
  set R : ℝ → E ≃ₗᵢ[ℝ] E := fun t ↦ (A t).polarIsometryEquiv (hAi t) (hAs t)
  have hR (t : ℝ) : (R t : E →L[ℝ] E) = (A t).polarFactor :=
    ContinuousLinearMap.polarIsometryEquiv_toContinuousLinearMap ..
  have hR' (t : ℝ) : ((R t).symm : E →L[ℝ] E) = (A t).polarFactor† := by
    rw [← hR, LinearIsometryEquiv.adjoint_eq_symm]
  refine ⟨R, by simpa only [hR] using hU, ?_, fun t v hv ↦ ?_, fun s t hst ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [hR']
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv
      |>.contDiff.comp hU
  · have hd : fderiv ℝ (fun x ↦ (R t).symm (g t x)) 0 = (A t).modulus := by
      rw [← ContinuousLinearMap.adjoint_polarFactor_comp, ← hR']
      exact (((R t).symm : E →L[ℝ] E).hasFDerivAt.comp 0
        ((g t).differentiable hn1 0).hasFDerivAt).fderiv
    rw [hd]
    exact (ContinuousLinearMap.isStrictlyPositive_modulus_of_isInvertible
      ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2
        (hAi t))).inner_pos_left hv
  · have : A s = A t := by simp only [hAdef, hst]
    simp only [R, this]
  · have hA1 : A t = 1 := by simp only [hAdef, ht.fderiv_eq, fderiv_id, ContinuousLinearMap.one_def]
    ext x
    simpa [hA1, polarFactor_one] using DFunLike.congr_fun (hR t) x

/-- **Extending a family of germs with positive derivatives by the identity.** Let `q t` be a
jointly `C^n` family of maps fixing `0`, with positive derivatives at `0`, all of whose members
occur for `t` in a compact set `T`. There is a jointly `C^n` family of diffeomorphisms `D t`, equal
to the identity off a given ball about `0`, which near `0`, uniformly in `t`, are inverse to `q t`.
If `q t` is the identity on the ball, then `D t` is the identity. -/
private theorem exists_family_rightInverse_near_zero {n : ℕ∞} (hn : 1 ≤ n) {q : ℝ × E → E}
    (hq : ContDiff ℝ n q) (hq0 : ∀ t, q (t, 0) = 0)
    (hpos : ∀ t, ∀ v ≠ 0, 0 < ⟪fderiv ℝ (fun x ↦ q (t, x)) 0 v, v⟫)
    {T : Set ℝ} (hT : IsCompact T) (hqT : ∀ t, ∃ s ∈ T, ∀ x, q (t, x) = q (s, x))
    {r : ℝ} (hr : 0 < r) :
    ∃ D : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (ContDiff ℝ n fun p : ℝ × E ↦ D p.1 p.2) ∧
      (∃ ε > 0, ∀ t x, ‖x‖ ≤ ε → q (t, D t x) = x) ∧
      (∀ t x, r ≤ ‖x‖ → D t x = x) ∧
      ∀ t, (∀ x, ‖x‖ < r → q (t, x) = x) → ∀ x, D t x = x := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  obtain ⟨χ, hχ, hχ1, hχ0, c, hc, hχc⟩ := exists_cutoff_forall_le_inner_fderiv
    (hq.of_le hn') hT (fun t _ ↦ hq0 t) (fun t _ ↦ hpos t) hr
  have hCs : ContDiff ℝ n fun p : ℝ × E ↦ p.2 + χ p.2 • (q p - p.2) :=
    contDiff_snd.add (((hχ.of_le (by exact_mod_cast le_top)).comp contDiff_snd).smul
      (hq.sub contDiff_snd))
  have hCc (t : ℝ) (x v : E) :
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x ↦ x + χ x • (q (t, x) - x)) x v, v⟫ := by
    obtain ⟨s, hs, hts⟩ := hqT t
    simpa only [hts] using hχc s hs x v
  -- The diffeomorphisms `C t`, equal to `q t` near `0` and to the identity off the ball.
  choose C hC using fun t ↦ (hCs.comp (contDiff_prodMk_right t)
    ).exists_diffeomorph_coe_eq_of_le_inner_fderiv hn' hc (hCc t)
  have hC' (t : ℝ) (x : E) : C t x = x + χ x • (q (t, x) - x) := congrFun (hC t) x
  have hfix {t : ℝ} {x : E} (hx : C t x = x) : (C t).symm x = x :=
    (C t).toEquiv.symm_apply_eq.2 hx.symm
  refine ⟨fun t ↦ (C t).symm, contDiff_symm_family (by simpa only [hC'] using hCs) hn', ?_,
    fun t x hx ↦ hfix (by simp [hC', hχ0 x hx]), fun t ht x ↦ hfix ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hχ1
    refine ⟨c * (δ / 2), by positivity, fun t x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, C t y = x := (C t).surjective x
    have hy : ‖y‖ < δ := by
      have h := mul_norm_sub_le_norm_sub_of_le_inner_fderiv
        ((hCs.comp (contDiff_prodMk_right t)).differentiable (by positivity)) (hCc t) y 0
      have hCt0 : C t 0 = 0 := by simp [hC', hq0]
      rw [← hC, hCt0, sub_zero, sub_zero] at h
      linarith [le_of_mul_le_mul_left (h.trans hx) hc]
    rw [Diffeomorph.symm_apply_apply, hC', hball y (mem_ball_zero_iff.2 hy), one_smul,
      add_sub_cancel]
  · rcases le_or_gt r ‖x‖ with hx | hx
    · simp [hC', hχ0 x hx]
    · simp [hC', ht x hx]

/-- **Making a family of diffeomorphisms isometric near a fixed point.** Let `g t` be a jointly
`C^(n+1)` family of diffeomorphisms of `E` fixing `0`, all of whose members occur for `t` in a
compact set `T`. Inside a given ball about `0`, the family can be changed to a jointly `C^n` family
of diffeomorphisms `k t` which near `0`, uniformly in `t`, are linear isometries `R t` depending
`C^n` on `t`. The members which are the identity on the ball are not changed. -/
private theorem exists_family_eq_linearIsometryEquiv {n : ℕ∞} (hn : 1 ≤ n)
    {g : ℝ → E ≃ₘ^(n + 1)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hg : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ g p.1 p.2) (hg0 : ∀ t, g t 0 = 0)
    {T : Set ℝ} (hT : IsCompact T) (hgT : ∀ t, ∃ s ∈ T, g t = g s) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (R : ℝ → E ≃ₗᵢ[ℝ] E),
      (ContDiff ℝ n fun p : ℝ × E ↦ k p.1 p.2) ∧
      (ContDiff ℝ n fun t ↦ (R t : E →L[ℝ] E)) ∧
      (∃ ε > 0, ∀ t x, ‖x‖ ≤ ε → k t x = R t x) ∧
      (∀ t x, r ≤ ‖x‖ → k t x = g t x) ∧
      ∀ t, (∀ x, ‖x‖ < r → g t x = x) → ⇑(k t) = g t := by
  have hle : (n : ℕ∞ω) ≤ n + 1 := le_self_add
  obtain ⟨R, hR, hR', hpos, hRg, hR1⟩ := exists_linearIsometryEquiv_forall_inner_fderiv_pos hg
  obtain ⟨D, hD, ⟨ε, hε, hDε⟩, hDr, hD1⟩ := exists_family_rightInverse_near_zero hn
    (q := fun p ↦ (R p.1).symm (g p.1 p.2))
    ((hR'.comp contDiff_fst).clm_apply (hg.of_le hle)) (fun t ↦ by simp [hg0]) hpos hT
    (fun t ↦ by
      obtain ⟨s, hs, hts⟩ := hgT t
      exact ⟨s, hs, fun x ↦ by simp only [hRg t s hts, hts]⟩) hr
  have hk (t : ℝ) (x : E) : (D t).trans ((g t).ofLE hle) x = g t (D t x) := by simp
  refine ⟨fun t ↦ (D t).trans ((g t).ofLE hle), R, ?_, hR,
    ⟨ε, hε, fun t x hx ↦ (hk t x).trans ((R t).symm_apply_eq.1 (hDε t x hx))⟩,
    fun t x hx ↦ by rw [hk, hDr t x hx], fun t ht ↦ funext fun x ↦ ?_⟩
  · simp only [hk]
    exact (hg.of_le hle).comp (contDiff_fst.prodMk hD)
  · have hRt : R t = .refl ℝ E := hR1 t <| by
      filter_upwards [ball_mem_nhds (0 : E) hr] with x hx using ht x (mem_ball_zero_iff.1 hx)
    rw [hk, hD1 t (fun x hx ↦ by
      simp only [ht x hx, LinearIsometryEquiv.symm_apply_eq, hRt, LinearIsometryEquiv.coe_refl,
        id]) x]

/-! ### Isotopies -/

omit [FiniteDimensional ℝ E] in
/-- A map `x ↦ β (‖x‖²) • x` with `β` nondecreasing and `κ ≤ β` has derivative at least `κ`. -/
private theorem le_inner_fderiv_comp_norm_sq_smul {β : ℝ → ℝ} {κ : ℝ} (hβ : Differentiable ℝ β)
    (hmono : Monotone β) (hκ : ∀ s, κ ≤ β s) (x v : E) :
    κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ := by
  have hd : HasFDerivAt (fun x : E ↦ β (‖x‖ ^ 2) • x) _ x :=
    ((hβ _).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul
      (hasFDerivAt_id x)
  have hinner : ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ =
      β (‖x‖ ^ 2) * ‖v‖ ^ 2 + 2 * (deriv β (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2) := by
    rw [hd.fderiv]
    simp [inner_add_left, inner_smul_left]
    ring
  rw [hinner]
  nlinarith [mul_le_mul_of_nonneg_right (hκ (‖x‖ ^ 2)) (sq_nonneg ‖v‖),
    mul_nonneg (hmono.deriv_nonneg (x := ‖x‖ ^ 2)) (sq_nonneg ⟪x, v⟫)]

/-- There is a smooth diffeomorphism of `E` which scales the closed ball of radius `ρ` by a given
factor `κ ∈ (0, 1]` and is the identity off the open ball of radius `ρ' > ρ`. -/
private theorem exists_diffeomorph_eq_smul_of_norm_le {ρ ρ' κ : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ < ρ')
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ S : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x, ‖x‖ ≤ ρ → S x = κ • x) ∧
      ∀ x, ρ' ≤ ‖x‖ → S x = x := by
  have hpos : 0 < ρ' ^ 2 - ρ ^ 2 := by nlinarith
  set β : ℝ → ℝ := fun s ↦ κ + (1 - κ) * Real.smoothTransition ((s - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2))
  have hβ : ContDiff ℝ ∞ β := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hmono : Monotone β := fun s t hst ↦ by
    have := Real.smoothTransition.monotone (by gcongr :
      (s - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) ≤ (t - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2))
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hκ1)
    simpa [β] using this
  obtain ⟨S, hS⟩ := (((hβ.comp (contDiff_norm_sq ℝ)).smul contDiff_id :
    ContDiff ℝ ∞ fun x : E ↦ β (‖x‖ ^ 2) • x)).exists_diffeomorph_coe_eq_of_le_inner_fderiv
      (by simp) hκ (le_inner_fderiv_comp_norm_sq_smul (hβ.differentiable (by simp)) hmono
        fun s ↦ le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.2 hκ1) (Real.smoothTransition.nonneg _)))
  refine ⟨S, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : (‖x‖ ^ 2 - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (by gcongr)) hpos.le
    simp [hS, β, Real.smoothTransition.zero_of_nonpos this]
  · have : 1 ≤ (‖x‖ ^ 2 - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) := by
      rw [one_le_div₀ hpos]
      gcongr
      exact hρ.trans hρρ'.le
    simp [hS, β, Real.smoothTransition.one_of_one_le this]

/-- **Point motions inside a ball.** For `0 ≤ ρ < ρ'` there is a jointly smooth family of
diffeomorphisms `φ a`, `a ∈ E`, equal to the identity off the ball of radius `ρ'`, with `φ a a = 0`
for `‖a‖ ≤ ρ`, and with `φ 0` the identity: conjugates of short cut-off translations by a
diffeomorphism which shrinks the ball of radius `ρ`. -/
private theorem exists_diffeomorph_family_apply_self_eq_zero {ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') :
    ∃ φ : E → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (ContDiff ℝ ∞ fun p : E × E ↦ φ p.1 p.2) ∧
      (∀ a, ‖a‖ ≤ ρ → φ a a = 0) ∧ (∀ a x, ρ' ≤ ‖x‖ → φ a x = x) ∧ ∀ x, φ 0 x = x := by
  obtain ⟨δ, hδ, τ, hτ, hτρ, hτ0, hτδ⟩ := exists_diffeomorph_family_apply_eq_add (0 : E)
    (hρ.trans_lt hρρ') (n := ⊤) le_top
  have hκ : 0 < min 1 (δ / (ρ + 1)) := by positivity
  obtain ⟨S, hS, hSρ⟩ := exists_diffeomorph_eq_smul_of_norm_le (E := E) hρ hρρ' hκ (min_le_left _ _)
  set κ := min 1 (δ / (ρ + 1))
  have hS0 : S.symm 0 = 0 := S.toEquiv.symm_apply_eq.2 (by simp [hS 0 (by simpa using hρ)])
  have hSsymm (x : E) (hx : ρ' ≤ ‖x‖) : S.symm x = x := S.toEquiv.symm_apply_eq.2 (hSρ x hx).symm
  have hτsymm {d x y : E} (h : τ d x = y) : (τ d).symm y = x := by rw [← h, (τ d).symm_apply_apply]
  have hφ (a x : E) : (S.trans (τ (κ • a)).symm).trans S.symm x =
      S.symm ((τ (κ • a)).symm (S x)) := by simp
  refine ⟨fun a ↦ (S.trans (τ (κ • a)).symm).trans S.symm, ?_, fun a ha ↦ ?_, fun a x hx ↦ ?_,
    fun x ↦ ?_⟩
  · simp only [hφ]
    exact S.symm.contMDiff.contDiff.comp ((contDiff_symm_family hτ (by simp)).comp
      ((contDiff_const.smul contDiff_fst).prodMk (S.contMDiff.contDiff.comp contDiff_snd)))
  · have hlt : ‖κ • a‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      calc κ * ‖a‖ ≤ δ / (ρ + 1) * ρ := by gcongr; exact min_le_right _ _
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    rw [hφ, hS a ha, hτsymm (by simpa using hτδ _ hlt), hS0]
  · rw [hφ, hSρ x hx, hτsymm (hτρ _ x (by simpa using hx)), hSsymm x hx]
  · rw [hφ, smul_zero, hτ0]
    simp

/-- An isotopy supported in the closed ball of radius `ρ`, run at the time
`Real.smoothTransition t`, can be moved inside the ball of radius `ρ' > ρ` to fix the origin,
without changing its members which already fix it. -/
private theorem exists_family_apply_zero_eq_zero {n : ℕ∞ω} (hn' : n ≤ ∞)
    {h : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} (hh : ContDiff ℝ n fun p : ℝ × E ↦ h p.1 p.2)
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ < ρ') (hhρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ < ‖x‖ → h t x = x) :
    ∃ g : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (ContDiff ℝ n fun p : ℝ × E ↦ g p.1 p.2) ∧ (∀ t, g t 0 = 0) ∧
      (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, g t = g s) ∧ (∀ t x, ρ' ≤ ‖x‖ → g t x = x) ∧
      ∀ t, h (Real.smoothTransition t) 0 = 0 → ⇑(g t) = h (Real.smoothTransition t) := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ n σ := Real.smoothTransition.contDiff.of_le hn'
  have hσI (t : ℝ) : σ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  -- The point `h t 0` cannot leave the closed ball, whose complement is fixed.
  have hr (t : ℝ) : ‖h (σ t) 0‖ ≤ ρ := by
    by_contra! hlt
    have : h (σ t) 0 = 0 := (h (σ t)).injective (hhρ _ (hσI t) _ hlt)
    rw [this, norm_zero] at hlt
    exact hlt.not_ge hρ
  obtain ⟨φ, hφ, hφa, hφρ, hφ0⟩ := exists_diffeomorph_family_apply_self_eq_zero (E := E) hρ hρρ'
  have hg (t : ℝ) (x : E) : (h (σ t)).trans ((φ (h (σ t) 0)).ofLE hn') x =
      φ (h (σ t) 0) (h (σ t) x) := by simp
  have hhσ : ContDiff ℝ n fun p : ℝ × E ↦ h (σ p.1) p.2 :=
    hh.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨fun t ↦ (h (σ t)).trans ((φ (h (σ t) 0)).ofLE hn'), ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t x hx ↦ ?_, fun t ht ↦ funext fun x ↦ ?_⟩
  · simp only [hg]
    exact (hφ.of_le hn').comp
      ((hhσ.comp (contDiff_fst.prodMk contDiff_const)).prodMk hhσ)
  · rw [hg, hφa _ (hr t)]
  · -- `Real.smoothTransition` takes all its values on `[0, 1]`.
    have hp : σ (projIcc 0 1 zero_le_one t) = σ t := Real.smoothTransition.projIcc
    exact ⟨projIcc 0 1 zero_le_one t, Subtype.coe_prop _, by simp only [hp]⟩
  · rw [hg, hhρ _ (hσI t) x (hρρ'.trans_le hx), hφρ _ x hx]
  · rw [hg, ht, hφ0]

/-- The case `c = 0` of `TauCeti.exists_isotopy_eq_linearIsometryEquiv`, without the smoothness of
the inverses, which is automatic. -/
private theorem exists_isotopy_eq_linearIsometryEquiv_zero {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ → E ≃ₘ^(n + 1)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hh : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ h p.1 p.2) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ < ρ')
    (hhρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ < ‖x‖ → h t x = x)
    (h0 : ∀ᶠ x in 𝓝 0, h 0 x = x) (h1 : ∀ᶠ x in 𝓝 0, h 1 x = x) :
    ∃ (k : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (R : ℝ → E ≃ₗᵢ[ℝ] E),
      (ContDiff ℝ n fun p : ℝ × E ↦ k p.1 p.2) ∧
      (ContDiff ℝ n fun t ↦ (R t : E →L[ℝ] E)) ∧
      (∃ ε > 0, ∀ t x, ‖x‖ ≤ ε → k t x = R t x) ∧
      (∀ t x, ρ' ≤ ‖x‖ → k t x = x) ∧
      (∀ t ≤ 0, ⇑(k t) = h 0) ∧ ∀ t, 1 ≤ t → ⇑(k t) = h 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and h1)
  have hr' : 0 < min r ρ' := lt_min hr (hρ.trans_lt hρρ')
  have hball' (x : E) (hx : ‖x‖ < min r ρ') : h 0 x = x ∧ h 1 x = x :=
    hball x (mem_ball_zero_iff.2 (hx.trans_le (min_le_left _ _)))
  obtain ⟨g, hg, hg0, hgT, hgρ, hgh⟩ := exists_family_apply_zero_eq_zero
    (by exact_mod_cast le_top) hh hρ hρρ' hhρ
  obtain ⟨k, R, hk, hR, hε, hkg, hkid⟩ := exists_family_eq_linearIsometryEquiv hn hg hg0
    isCompact_Icc hgT hr'
  -- At the two ends neither step changes the isotopy.
  have hend (t s : ℝ) (hts : Real.smoothTransition t = s) (hs : ∀ x, ‖x‖ < min r ρ' → h s x = x) :
      ⇑(k t) = h s := by
    have hgs : ⇑(g t) = h s := by
      rw [hgh t (by rw [hts]; exact hs 0 (by simpa using hr')), hts]
    rw [hkid t fun x hx ↦ by rw [hgs, hs x hx], hgs]
  exact ⟨k, R, hk, hR, hε,
    fun t x hx ↦ by rw [hkg t x ((min_le_right _ _).trans hx), hgρ t x hx],
    fun t ht ↦ hend t 0 (Real.smoothTransition.zero_of_nonpos ht) fun x hx ↦ (hball' x hx).1,
    fun t ht ↦ hend t 1 (Real.smoothTransition.one_of_one_le ht) fun x hx ↦ (hball' x hx).2⟩

/-- **An isotopy which is the identity near a point at both ends can be made isometric near that
point at all times.** Let `h t` be a jointly `C^(n+1)` family of diffeomorphisms of a
finite-dimensional real inner product space `E` which for `t ∈ [0, 1]` are the identity off the
closed ball of radius `ρ` about `c`, and suppose that `h 0` and `h 1` are the identity near `c`. Let
`ρ < ρ'`. Then there is a jointly `C^n` family of diffeomorphisms `k t` of `E`, with jointly `C^n`
inverses, all equal to the identity off the open ball of radius `ρ'` about `c`, with `k t = h 0` for
`t ≤ 0` and `k t = h 1` for `1 ≤ t`, which on one ball about `c` are the isometries
`c + x ↦ c + R t x`, for linear isometries `R t` depending `C^n` on `t`. -/
theorem exists_isotopy_eq_linearIsometryEquiv {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ → E ≃ₘ^(n + 1)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hh : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ h p.1 p.2) {c : E} {ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (hhρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ closedBall c ρ, h t x = x)
    (h0 : ∀ᶠ x in 𝓝 c, h 0 x = x) (h1 : ∀ᶠ x in 𝓝 c, h 1 x = x) :
    ∃ (k : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (R : ℝ → E ≃ₗᵢ[ℝ] E),
      (ContDiff ℝ n fun p : ℝ × E ↦ k p.1 p.2) ∧
      (ContDiff ℝ n fun p : ℝ × E ↦ (k p.1).symm p.2) ∧
      (ContDiff ℝ n fun t ↦ (R t : E →L[ℝ] E)) ∧
      (∃ ε > 0, ∀ t x, ‖x‖ ≤ ε → k t (c + x) = c + R t x) ∧
      (∀ t, ∀ x ∉ ball c ρ', k t x = x) ∧
      (∀ t ≤ 0, ⇑(k t) = h 0) ∧ ∀ t, 1 ≤ t → ⇑(k t) = h 1 := by
  -- Conjugate with the translation `x ↦ c + x`.
  let τ (m : ℕ∞ω) : E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Diffeomorph.constVAdd 𝓘(ℝ, E) m c
  have hτ (m : ℕ∞ω) (x : E) : τ m x = c + x := by simp [τ]
  have hτ' (m : ℕ∞ω) (x : E) : (τ m).symm x = -c + x :=
    (τ m).toEquiv.symm_apply_eq.2 (by simp [hτ])
  have hnhds {f : E → E} (hf : ∀ᶠ x in 𝓝 c, f x = x) : ∀ᶠ x in 𝓝 0, -c + f (c + x) = x := by
    have : Tendsto (fun x ↦ c + x) (𝓝 0) (𝓝 c) := by
      simpa using (by fun_prop : Continuous fun x : E ↦ c + x).tendsto 0
    filter_upwards [this.eventually hf] with x hx
    rw [hx, neg_add_cancel_left]
  obtain ⟨k, R, hk, hR, ⟨ε, hε, hkε⟩, hkρ, hk0, hk1⟩ :=
    exists_isotopy_eq_linearIsometryEquiv_zero hn
      (h := fun t ↦ ((τ _).trans (h t)).trans (τ _).symm)
      (by
        simp only [Diffeomorph.coe_trans, Function.comp_apply, hτ, hτ']
        exact contDiff_const.add
          (hh.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))))
      hρ hρρ' (fun t ht x hx ↦ by simp [hτ, hτ', hhρ t ht (c + x) (by simpa using hx)])
      (by simpa [hτ, hτ'] using hnhds h0) (by simpa [hτ, hτ'] using hnhds h1)
  set k' : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun t ↦ ((τ n).symm.trans (k t)).trans (τ n)
  have hkc (t : ℝ) (x : E) : k' t x = c + k t (-c + x) := by simp [k', hτ, hτ']
  have hk' : ContDiff ℝ n fun p : ℝ × E ↦ k' p.1 p.2 := by
    simp only [hkc]
    exact contDiff_const.add
      (hk.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)))
  refine ⟨k', R, hk', contDiff_symm_family hk' (by exact_mod_cast hn), hR,
    ⟨ε, hε, fun t x hx ↦ by rw [hkc, neg_add_cancel_left, hkε t x hx]⟩,
    fun t x hx ↦ ?_, fun t ht ↦ funext fun x ↦ ?_, fun t ht ↦ funext fun x ↦ ?_⟩
  · have : ρ' ≤ ‖-c + x‖ := by simpa [dist_eq_norm, neg_add_eq_sub] using hx
    rw [hkc, hkρ t _ this, add_neg_cancel_left]
  · rw [hkc, hk0 t ht]
    simp [hτ, hτ']
  · rw [hkc, hk1 t ht]
    simp [hτ, hτ']

end TauCeti
