/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.CompactOpen
public import TauCeti.Analysis.Complex.RiemannSurface.SomewhereInjective
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.DoublePoints
import TauCeti.Geometry.Manifold.ContMDiff.ChartPerturbation
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Injective
import TauCeti.Geometry.Manifold.MappingSpace
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.ImmersedPerturbation
import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Immersed perturbations of simple closed pseudoholomorphic curves

Let `N` be a Hausdorff manifold of real dimension greater than two with an almost complex structure
`J` tamed by a two-form `σ`, and let `u : S → N` be a simple `J`-holomorphic curve on a compact
connected Riemann surface, that is, one with an injective point. The curve has finitely many
critical points. This file removes them: arbitrarily close to `u` in the compact-open topology there
is a smooth map `w : S → N`, equal to `u` outside prescribed neighbourhoods of the critical points,
such that

* `w^*σ` is positive, `σ(dw v, dw (i v)) > 0` for `v ≠ 0`, so `w` is an immersion;
* `w` has finitely many double points, and is `J`-holomorphic near each of them;
* if `dim N = 4`, there is a double point of `w` in the prescribed neighbourhood of each critical
  point of `u`

(`TauCeti.IsSomewhereInjective.exists_immersed_perturbation`). In particular, in dimension four, `w`
can be taken homotopic to `u` with at least twice as many ordered double points as `u` has critical
points (`TauCeti.IsSomewhereInjective.exists_homotopic_immersed_perturbation`).

This is the passage from immersed to general simple curves in the adjunction formula
`c₁(u) = χ(S) + A · A - 2 δ(u)`. The numbers `c₁(u)` and `A = u_*[S]` are homotopy invariants, so
they can be computed for the immersion `w`, and `δ(u)` is half the sum of the local intersection
indices of `w` at its ordered double points. These indices are positive, since `w` is
`J`-holomorphic there. Although `w` is not `J`-holomorphic everywhere, the positivity of `w^*σ`
makes the tangent planes of `w` and their `σ`-orthogonal complements symplectic, and this is enough
to split `c₁(w)` into a tangent and a normal part.

## Proof

Near a critical point `c` the curve, read in charts, is a limit in `C¹` of immersed `J`-holomorphic
discs (`TauCeti.exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem`). A cutoff function
joins such a disc near `c` to `u` farther out. The equation is lost in the annulus where the cutoff
function is not constant, so the annulus has to be free of double points.

* **Choice of the annulus.** All but countably many points of `S` are injective points of `u`
  (`TauCeti.countable_setOf_not_isInjectivePoint`). So there are arbitrarily small circles about `c`
  consisting of injective points, and as these form an open set, thin closed annuli. It is not
  necessary to know that `u` is injective near `c`, which is a theorem of Micallef and White.
* **Persistence.** Small perturbations in `C¹` do not create double points in a compact set on which
  `u` is an injective immersion, and do not bring points of the annulus to the image of the rest of
  `S`. They also keep the positivity of `u^*σ` on the annulus.
* **Finiteness.** So the double points of `w` lie where `w` is `J`-holomorphic, and there are
  finitely many of them
  (`TauCeti.IsSomewhereInjective.finite_doublePoints_of_eventually_isPseudoholomorphicAt`).

## Main results

* `TauCeti.IsSomewhereInjective.exists_immersed_perturbation`: a simple closed curve is a limit of
  immersions with positive pulled back form and finitely many double points.
* `TauCeti.IsSomewhereInjective.exists_homotopic_immersed_perturbation`: in dimension four, such an
  immersion homotopic to the curve, with two ordered double points for every critical point.

## References

* D. McDuff, *The local behaviour of holomorphic curves in almost complex 4-manifolds*, J.
  Differential Geom. 34 (1991), 143–164.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
* M. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. 141 (1995), 35–85.
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Cutting off a perturbation in the plane -/

section Planar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℂ → V} {a : ℂ} {r s t R : ℝ}

/-- **Cutting off the difference of two maps.** If `w` is close to `u` in `C¹` on a disc, then there
is a small smooth map supported in the disc which is equal to `w - u` on a smaller disc. -/
private theorem exists_cutoff_sub (hu : ContDiffOn ℝ ∞ u (ball a r)) (hs : 0 < s) (hst : s < t)
    (htr : t < r) : ∃ C > 0, ∀ w : ℂ → V, ContDiffOn ℝ ∞ w (ball a r) → ∀ ε > 0,
      (∀ z ∈ closedBall a t, ‖w z - u z‖ < ε ∧ ‖fderiv ℝ w z - fderiv ℝ u z‖ < ε) →
      ∃ h : ℂ → V, ContDiff ℝ ∞ h ∧ tsupport h ⊆ closedBall a t ∧
        (∀ z ∈ closedBall a s, h z = w z - u z) ∧ ∀ z, ‖h z‖ < C * ε ∧ ‖fderiv ℝ h z‖ < C * ε := by
  let χ : ContDiffBump a := ⟨s, t, hs, hst⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a)
  have hsub : closedBall a t ⊆ ball a r := closedBall_subset_ball htr
  refine ⟨C + 2, by positivity, fun w hw ε hε hclose ↦ ⟨fun z ↦ χ z • (w z - u z), ?_, ?_, ?_, ?_⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ closedBall a t
    · have hz' := isOpen_ball.mem_nhds (hsub hz)
      exact hχ.contDiffAt.smul ((hw.contDiffAt hz').sub (hu.contDiffAt hz'))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      rw [χ.zero_of_le_dist (not_le.1 hy).le, zero_smul]
  · exact (closure_mono (support_smul_subset_left _ _)).trans χ.tsupport_eq.subset
  · intro z hz
    simp only
    rw [χ.one_of_mem_closedBall hz, one_smul]
  · intro z
    have hχ1 : ‖χ z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg χ.nonneg]
      exact χ.le_one
    by_cases hz : z ∈ closedBall a t
    · have hz' := isOpen_ball.mem_nhds (hsub hz)
      have hd := ((hw.contDiffAt hz').sub (hu.contDiffAt hz')).differentiableAt (by simp)
      have hdw := (hw.contDiffAt hz').differentiableAt (by simp)
      have hdu := (hu.contDiffAt hz').differentiableAt (by simp)
      obtain ⟨h₀, h₁⟩ := hclose z hz
      constructor
      · rw [norm_smul]
        nlinarith [norm_nonneg (w z - u z)]
      · have hfd : fderiv ℝ (fun z ↦ χ z • (w z - u z)) z =
            χ z • (fderiv ℝ w z - fderiv ℝ u z) + (fderiv ℝ χ z).smulRight (w z - u z) := by
          rw [fderiv_fun_smul (hχ.differentiable (by simp) z) hd, fderiv_fun_sub hdw hdu]
        rw [hfd]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        nlinarith [norm_nonneg (w z - u z), norm_nonneg (fderiv ℝ w z - fderiv ℝ u z), hC z,
          norm_nonneg (fderiv ℝ χ z), mul_le_mul (hC z) h₀.le (norm_nonneg _) hC0,
          mul_le_mul hχ1 h₁.le (norm_nonneg _) zero_le_one]
    · have h0 : (fun z ↦ χ z • (w z - u z)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
        rw [χ.zero_of_le_dist (not_le.1 hy).le, zero_smul]
      rw [h0.fderiv_eq, h0.self_of_nhds, fderiv_const_apply, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩

/-- **Cut off immersed perturbations.** Let `u` be a pseudoholomorphic disc, not constant near `a`.
For radii `s < s₁ < s₂ < R` small enough, such that the double points of `u` in the disc of radius
`R` lie in the disc of radius `s`, there are smooth maps `h n` supported in the disc of radius `s₂`,
tending to zero in `C¹`, for which `u + h n` is an immersed pseudoholomorphic disc on the disc of
radius `s₁`. In dimension four, if `a` is a critical point of `u`, this disc has a double point. -/
private theorem exists_seq_cutoff_perturbation {J : V → V →L[ℝ] V} (hV : 2 < finrank ℝ V)
    (hJ : ∀ᶠ x in 𝓝 (u a), ContDiffAt ℝ ∞ J x) (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v)
    (hr : 0 < r) (hu : ContDiffOn ℝ ∞ u (ball a r))
    (hCR : ∀ z ∈ ball a r, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hne : ∃ᶠ z in 𝓝 a, u z ≠ u a) :
    ∃ r' > 0, r' ≤ r ∧ ∀ s > 0, ∀ s₁ > s, ∀ s₂ > s₁, ∀ R > s₂, R < r' →
      (∀ q ∈ (closedBall a R).offDiag, u q.1 = u q.2 → q ∈ ball a s ×ˢ ball a s) →
      ∃ h : ℕ → ℂ → V, (∀ n, ContDiff ℝ ∞ (h n)) ∧ (∀ n, tsupport (h n) ⊆ closedBall a s₂) ∧
        TendstoUniformly h 0 atTop ∧ TendstoUniformly (fun n ↦ fderiv ℝ (h n)) 0 atTop ∧
        ∀ n, (∀ z ∈ ball a s₁, fderiv ℝ (u + h n) z 1 +
            J ((u + h n) z) (fderiv ℝ (u + h n) z I) = 0 ∧ Injective (fderiv ℝ (u + h n) z)) ∧
          (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
            ∃ q ∈ (ball a s₁).offDiag, (u + h n) q.1 = (u + h n) q.2) := by
  obtain ⟨r', hr', H⟩ := exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem (ℓ := ⊤) hV
    le_top hJ hJJ ((hu.contDiffAt (ball_mem_nhds a hr)).of_le (by simp))
    (eventually_of_mem (ball_mem_nhds a hr) hCR) hne
  refine ⟨min r r', lt_min hr hr', min_le_left _ _, fun s hs s₁ hs₁ s₂ hs₂ R hR hRr hD ↦ ?_⟩
  have hsR : s < R := hs₁.trans (hs₂.trans hR)
  have hball : ball a (min r r') ⊆ ball a r := ball_subset_ball (min_le_left _ _)
  have hball' : ball a (min r r') ⊆ ball a r' := ball_subset_ball (min_le_right _ _)
  obtain ⟨C, -, hcut⟩ := exists_cutoff_sub (hu.mono hball) (hs.trans hs₁) hs₂ (hR.trans hRr)
  have hε (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose w hw _ hwCR himm hclose hwD _ hnon using fun n : ℕ ↦
    H s hs R hsR (hRr.trans_le (min_le_right _ _)) hD (1 / (n + 1)) (hε n)
  choose h hh hsupp heq hsmall using fun n ↦ hcut (w n) ((hw n).mono hball') (1 / (n + 1)) (hε n)
    fun z hz ↦ hclose n z (closedBall_subset_closedBall hR.le hz)
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have huw (n) : EqOn (u + h n) (w n) (ball a s₁) := fun z hz ↦ by
    rw [Pi.add_apply, heq n z (ball_subset_closedBall hz), add_sub_cancel]
  refine ⟨h, hh, hsupp, Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_,
    Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_, fun n ↦ ⟨fun z hz ↦ ?_, fun h₁ h₂ ↦ ?_⟩⟩
  · filter_upwards [hlim.eventually_lt_const hε] with n hn z
    simpa [dist_eq_norm] using (hsmall n z).1.trans hn
  · filter_upwards [hlim.eventually_lt_const hε] with n hn z
    simpa [dist_eq_norm] using (hsmall n z).2.trans hn
  · have hzr : z ∈ ball a r' := ball_subset_ball ((hs₂.trans (hR.trans hRr)).le.trans
      (min_le_right _ _)) hz
    rw [((huw n).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq, huw n hz]
    exact ⟨hwCR n z hzr, himm n z hzr⟩
  · obtain ⟨q, hq, hq'⟩ := hnon n h₁ h₂
    have hqs := prod_mono (ball_subset_ball hs₁.le) (ball_subset_ball hs₁.le) (hwD n q hq hq')
    exact ⟨q, ⟨hqs.1, hqs.2, hq.2.2⟩, by rw [huw n hqs.1, huw n hqs.2, hq']⟩

/-- If a set `Z` is countable and relatively closed in a disc about `a`, then there is a closed
annulus about `a` in the disc which does not meet `Z`. The annulus is given by four radii, so that
there is a smaller annulus inside it. -/
private theorem exists_annulus_disjoint {Z : Set ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : (Z ∩ ball a r).Countable) (hZo : IsOpen (ball a r \ Z)) :
    ∃ s s₁ s₂ R, 0 < s ∧ s < s₁ ∧ s₁ < s₂ ∧ s₂ < R ∧ R < r ∧
      ∀ z ∈ closedBall a R \ ball a s, z ∉ Z := by
  -- Only countably many circles about `a` meet `Z`.
  obtain ⟨t, ⟨ht₀, htr⟩, ht⟩ : ∃ t ∈ Ioo 0 r, t ∉ (dist · a) '' (Z ∩ ball a r) := by
    by_contra! h
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 ((hZ.image _).mono h)) (not_le.2 hr)
  have hsub : sphere a t ⊆ ball a r \ Z := fun z hz ↦
    ⟨mem_ball.2 (hz.trans_lt htr), fun hzZ ↦ ht ⟨z, ⟨hzZ, mem_ball.2 (hz.trans_lt htr)⟩, hz⟩⟩
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere a t).exists_thickening_subset_open hZo hsub
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hδ (lt_min ht₀ (sub_pos.2 htr)))
  obtain ⟨hηδ, hηt, hηr⟩ := lt_min_iff.1 hη' |>.imp_right lt_min_iff.1
  refine ⟨t - η, t - η / 2, t + η / 2, t + η, by linarith, by linarith, by linarith, by linarith,
    by linarith, fun z hz ↦ (hδO ?_).2⟩
  have hz₁ : dist z a ≤ t + η := hz.1
  have hz₂ : t - η ≤ dist z a := not_lt.1 hz.2
  have hz₀ : 0 < ‖z - a‖ := by rw [← dist_eq_norm]; linarith
  refine mem_thickening_iff.2 ⟨a + (t / ‖z - a‖ : ℝ) • (z - a), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz₀.ne']
  · have h : z - (a + (t / ‖z - a‖ : ℝ) • (z - a)) = (1 - t / ‖z - a‖ : ℝ) • (z - a) := by
      rw [sub_smul, one_smul]
      abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, ← abs_of_pos hz₀, ← abs_mul, abs_of_pos hz₀,
      sub_mul, one_mul, div_mul_cancel₀ _ hz₀.ne', ← dist_eq_norm]
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans_lt hηδ

end Planar

/-- If the images of two compact sets under `f` are disjoint, then so are their images under every
map near `f` in the compact-open topology. -/
private theorem eventually_forall_apply_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : C(X, Y)} {A L : Set X} (hA : IsCompact A) (hL : IsCompact L)
    (h : ∀ x ∈ A, ∀ y ∈ L, f y ≠ f x) :
    ∀ᶠ g : C(X, Y) in 𝓝 f, ∀ x ∈ A, ∀ y ∈ L, g y ≠ g x := by
  obtain ⟨U, V, hU, hV, hAU, hLV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.image f.continuous) (hL.image f.continuous) (disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact h x hx y hy hyx))
  filter_upwards [ContinuousMap.eventually_mapsTo hA hU (mapsTo_iff_image_subset.2 hAU),
    ContinuousMap.eventually_mapsTo hL hV (mapsTo_iff_image_subset.2 hLV)]
    with g h₁ h₂ x hx y hy hxy
  exact disjoint_left.1 hUV (h₁ hx) (hxy ▸ h₂ hy)

/-! ### Positivity of the pulled back form -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {σ : SmoothTwoForm I N} {g : S → N} {c x : S} {y : N}

variable (σ) in
/-- The form `g^*σ` is positive at `x`: `σ(dg v, dg (i v)) > 0` for every nonzero tangent vector `v`
at `x`. -/
private def IsPositiveAt (g : S → N) (x : S) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, ℂ) x, v ≠ 0 → 0 < SmoothBundleForm.eval₂ σ (g x)
    (mfderiv 𝓘(ℝ, ℂ) I g x v) (mfderiv 𝓘(ℝ, ℂ) I g x (ofComplexManifold ℂ S x v))

private theorem IsPositiveAt.congr {g' : S → N} (h : IsPositiveAt σ g x) (hg : g' =ᶠ[𝓝 x] g) :
    IsPositiveAt σ g' x := fun v hv ↦ by
  have := h v hv
  rw [SmoothBundleForm.eval₂_apply] at this ⊢
  rw [hg.mfderiv_eq, hg.self_of_nhds]
  exact this

private theorem IsPositiveAt.injective_mfderiv (h : IsPositiveAt σ g x) :
    Injective (mfderiv 𝓘(ℝ, ℂ) I g x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ (h v hv0).ne' ?_
  rw [hv]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- A taming form is positive on the immersed points of a pseudoholomorphic curve. -/
private theorem isPositiveAt_of_isPseudoholomorphicAt (hσ : σ.Tames J)
    (hg : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J g x)
    (hx : Injective (mfderiv 𝓘(ℝ, ℂ) I g x)) : IsPositiveAt σ g x := fun v hv ↦ by
  rw [hg.mfderiv_apply_commute v]
  exact SmoothTwoForm.tames_iff.1 hσ _ _ fun h ↦ hv (hx (h.trans (map_zero _).symm))

/-- Since the tangent plane is a complex line, positivity need only be checked on one vector. -/
private theorem isPositiveAt_iff_of_ne_zero {v : TangentSpace 𝓘(ℝ, ℂ) x} (hv : v ≠ 0) :
    IsPositiveAt σ g x ↔ 0 < SmoothBundleForm.eval₂ σ (g x)
      (mfderiv 𝓘(ℝ, ℂ) I g x v) (mfderiv 𝓘(ℝ, ℂ) I g x (ofComplexManifold ℂ S x v)) := by
  refine ⟨fun h ↦ h v hv, fun h w hw ↦ ?_⟩
  -- In the model space `ℂ` of the tangent space, `w = (a + b i) v` and the structure is `i`.
  obtain ⟨a, b, hw', hj⟩ : ∃ a b : ℝ, w = a • v + b • ofComplexManifold ℂ S x v ∧
      ofComplexManifold ℂ S x w = (-b) • v + a • ofComplexManifold ℂ S x v := by
    have key : ∀ v w : ℂ, v ≠ 0 → ∃ a b : ℝ, w = a • v + b • (Complex.I • v) ∧
        Complex.I • w = (-b) • v + a • (Complex.I • v) := by
      intro v w hv
      have h : ((w / v).re + (w / v).im * Complex.I) * v = w := by
        rw [re_add_im, div_mul_cancel₀ _ hv]
      refine ⟨(w / v).re, (w / v).im, ?_, ?_⟩ <;> simp only [real_smul, smul_eq_mul, ofReal_neg]
      · linear_combination -h
      · linear_combination -Complex.I * h + (w / v).im * v * Complex.I_sq
    obtain ⟨a, b, h₁, h₂⟩ := key v w hv
    exact ⟨a, b, h₁.trans (by rw [ofComplexManifold_apply_tangentSpace]; rfl),
      (ofComplexManifold_apply_tangentSpace x w).trans
        (h₂.trans (by rw [ofComplexManifold_apply_tangentSpace]; rfl))⟩
  have hab : 0 < a * a + b * b := by
    by_contra! hab
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact hw (by rw [hw', ha, hb, zero_smul, zero_smul, add_zero])
  rw [hj, hw', map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    SmoothTwoForm.eval₂_smul_add_smul, mul_neg, sub_neg_eq_add]
  exact mul_pos hab h

/-- The form `g^*σ` is positive at `x` exactly when `σ`, read in a chart of `N`, is positive on the
partial derivatives of the coordinate expression of `g`. -/
private theorem isPositiveAt_iff_inChartAt (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) c).source)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) I g x) (hgx : g x ∈ (extChartAt I y).source) :
    IsPositiveAt σ g x ↔ 0 < RoughForm.inChartAt σ.val y (extChartAt I y (g x))
      ![fderiv ℝ (extChartAt I y ∘ g ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) (extChartAt 𝓘(ℝ, ℂ) c x) 1,
        fderiv ℝ (extChartAt I y ∘ g ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm)
          (extChartAt 𝓘(ℝ, ℂ) c x) Complex.I] := by
  set φ := extChartAt 𝓘(ℝ, ℂ) c
  have hz : φ x ∈ φ.target := φ.map_source hx
  have hφx : φ.symm (φ x) = x := φ.left_inv hx
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) I g (φ.symm (φ x)) := by rwa [hφx]
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x)) := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hz).injective
  have hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (1 : ℂ) ≠ 0 :=
    fun h ↦ one_ne_zero (α := ℂ) (hinj (h.trans (map_zero _).symm))
  have hI : ofComplexManifold ℂ S (φ.symm (φ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (1 : ℂ)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) Complex.I := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      ofComplexManifold_apply_mfderivWithin_extChartAt_symm_one hz
  have hkey := RoughForm.inChartAt_apply_fderiv_extChartAt_comp σ.val y (f := g ∘ φ.symm)
    (x := φ x) (hg'.comp _ hφ).continuousAt (by rwa [comp_apply, hφx]) ![1, Complex.I]
  have hpair (L : ℂ →L[ℝ] E) : (fun i ↦ L (![1, Complex.I] i)) = ![L 1, L Complex.I] := by
    ext i
    fin_cases i <;> rfl
  have hpair' : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) I (g ∘ φ.symm) (φ x) (![1, Complex.I] i)) =
      ![mfderiv 𝓘(ℝ, ℂ) I g (φ.symm (φ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℂ) I g (φ.symm (φ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) Complex.I)] := by
    rw [mfderiv_comp _ hg' hφ]
    ext i
    fin_cases i <;> rfl
  rw [hpair, hpair', comp_apply, ← hI] at hkey
  have h := isPositiveAt_iff_of_ne_zero (σ := σ) (g := g) hv
  rw [SmoothBundleForm.eval₂_apply, ← hkey] at h
  simpa only [hφx] using h

/-! ### Maps given in charts -/

section Chart

variable {B : Set ℂ} {v : ℂ → E} {z : ℂ}

variable (I) in
/-- The map `v` is the expression of `g` on the plane set `B` in the charts at `c` and at `y`. -/
private def IsChartExpression (g : S → N) (c : S) (y : N) (v : ℂ → E) (B : Set ℂ) : Prop :=
  ∀ z ∈ B, v z ∈ (extChartAt I y).target ∧
    g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) = (extChartAt I y).symm (v z)

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ N] in
private theorem IsChartExpression.apply_mem_source (hg : IsChartExpression I g c y v B)
    (hz : z ∈ B) : g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ∈ (extChartAt I y).source := by
  rw [(hg z hz).2]
  exact (extChartAt I y).map_target (hg z hz).1

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ N] in
private theorem IsChartExpression.eventuallyEq (hg : IsChartExpression I g c y v B)
    (hB : IsOpen B) (hz : z ∈ B) :
    extChartAt I y ∘ g ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm =ᶠ[𝓝 z] v := by
  filter_upwards [hB.mem_nhds hz] with w hw
  rw [comp_apply, comp_apply, (hg w hw).2, (extChartAt I y).right_inv (hg w hw).1]

/-- An immersive coordinate expression comes from an immersion. -/
private theorem IsChartExpression.injective_mfderiv_iff (hg : IsChartExpression I g c y v B)
    (hgc : Continuous g) (hB : IsOpen B) (hBt : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hz : z ∈ B) :
    Injective (fderiv ℝ v z) ↔
      Injective (mfderiv 𝓘(ℝ, ℂ) I g ((extChartAt 𝓘(ℝ, ℂ) c).symm z)) := by
  rw [← hgc.continuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
    ((extChartAt 𝓘(ℝ, ℂ) c).map_target (hBt hz)) (hg.apply_mem_source hz),
    ModelWithCorners.range_eq_univ, fderivWithin_univ, (extChartAt 𝓘(ℝ, ℂ) c).right_inv (hBt hz),
    (hg.eventuallyEq hB hz).fderiv_eq]

private theorem IsChartExpression.isPositiveAt_iff (hg : IsChartExpression I g c y v B)
    (hgd : MDifferentiable 𝓘(ℝ, ℂ) I g) (hB : IsOpen B)
    (hBt : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hz : z ∈ B) :
    IsPositiveAt σ g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ↔
      0 < RoughForm.inChartAt σ.val y (v z) ![fderiv ℝ v z 1, fderiv ℝ v z Complex.I] := by
  rw [isPositiveAt_iff_inChartAt ((extChartAt 𝓘(ℝ, ℂ) c).map_target (hBt hz)) (hgd _)
    (hg.apply_mem_source hz), (extChartAt 𝓘(ℝ, ℂ) c).right_inv (hBt hz),
    (hg.eventuallyEq hB hz).fderiv_eq, (hg z hz).2, (extChartAt I y).right_inv (hg z hz).1]

variable [I.Boundaryless]

/-- A solution of the Cauchy--Riemann equation in charts comes from a pseudoholomorphic map. -/
private theorem IsChartExpression.isPseudoholomorphicAt (hg : IsChartExpression I g c y v B)
    (hB : IsOpen B) (hBt : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hv : DifferentiableAt ℝ v z)
    (hz : z ∈ B) (hCR : fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0) :
    IsPseudoholomorphicAt (ofComplexManifold ℂ S) J g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) := by
  have hx := (extChartAt 𝓘(ℝ, ℂ) c).map_target (hBt hz)
  have hzz := (extChartAt 𝓘(ℝ, ℂ) c).right_inv (hBt hz)
  have hφ : IsPseudoholomorphicAt (ofComplexManifold ℂ S)
      (AlmostComplexStructure.ofComplexModule ℂ).constSmooth (extChartAt 𝓘(ℝ, ℂ) c)
      ((extChartAt 𝓘(ℝ, ℂ) c).symm z) := by
    simpa [mfld_simps] using isPseudoholomorphicAt_chartAt (E := ℂ) (x₀ := c)
      (x := (extChartAt 𝓘(ℝ, ℂ) c).symm z) (by rwa [← extChartAt_source 𝓘(ℝ, ℂ)])
  have h := isPseudoholomorphicAt_extChartAt_symm_comp J y hv (hg z hz).1 hCR
  rw [← hzz] at h
  refine (h.comp hφ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx,
    (continuousAt_extChartAt' hx).eventually_mem (hB.mem_nhds (by rwa [hzz]))] with w hw hwB
  rw [comp_apply, comp_apply, ← (hg _ hwB).2, (extChartAt 𝓘(ℝ, ℂ) c).left_inv hw]

/-- Small perturbations of the coordinate expression of `u`, supported in a compact set, come from
small perturbations of `u`. -/
private theorem exists_tendsto_isChartExpression [T2Space S] (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    {K : Set ℂ} {h : ℕ → ℂ → E} (hu : IsChartExpression I u c y v B)
    (hB : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hK : IsCompact K) (hKB : K ⊆ B)
    (hh : ∀ n, ContDiff ℝ ∞ (h n)) (hsupp : ∀ n, tsupport (h n) ⊆ K)
    (hlim : TendstoUniformly h 0 atTop) :
    ∃ n₀, ∃ p : ℕ → C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯,
      Tendsto (fun n ↦ (p n).toContinuousMap) atTop (𝓝 u.toContinuousMap) ∧
      (∀ n, ∀ x ∉ (extChartAt 𝓘(ℝ, ℂ) c).symm '' K, p n x = u x) ∧
      ∀ n, IsChartExpression I (p n) c y (v + h (n + n₀)) B := by
  have huv {z} (hz : z ∈ B) : extChartAt I y (u ((extChartAt 𝓘(ℝ, ℂ) c).symm z)) = v z := by
    rw [(hu z hz).2, (extChartAt I y).right_inv (hu z hz).1]
  have huK z (hz : z ∈ K) := hu.apply_mem_source (hKB hz)
  have hcs n : HasCompactSupport (h n) := hK.of_isClosed_subset (isClosed_tsupport _) (hsupp n)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Manifold.eventually_forall_add_mem_extChartAt_target
    (I := 𝓘(ℝ, ℂ)) (I' := I) (c := c) (y := y) u.contMDiff.continuous hK (hKB.trans hB) huK hlim)
  have hadd n := hn₀ (n + n₀) (Nat.le_add_left _ _)
  let p : ℕ → C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯ := fun n ↦
    ⟨Manifold.chartPerturbation 𝓘(ℝ, ℂ) I u c y (h (n + n₀)),
      Manifold.contMDiff_chartPerturbation u.contMDiff (hh _) (hcs _)
        ((hsupp _).trans (hKB.trans hB)) (fun z hz ↦ huK z (hsupp _ hz))
        fun z hz ↦ hadd n z (hsupp _ hz)⟩
  refine ⟨n₀, p, ?_, fun n x hx ↦ ?_, fun n z hz ↦ ⟨?_, ?_⟩⟩
  · exact Manifold.tendsto_chartPerturbation (I := 𝓘(ℝ, ℂ)) (I' := I) (c := c) (y := y)
      (k := fun n ↦ h (n + n₀)) hK (hKB.trans hB) huK (fun n ↦ hsupp _)
      (fun V hV ↦ (tendsto_add_atTop_nat n₀).eventually (hlim V hV)) fun n ↦ rfl
  · exact Manifold.chartPerturbation_of_notMem fun hx' ↦ hx (image_mono (hsupp _) hx')
  · by_cases hzK : z ∈ K
    · rw [Pi.add_apply, ← huv hz]
      exact hadd n z hzK
    · rw [Pi.add_apply, image_eq_zero_of_notMem_tsupport fun h ↦ hzK (hsupp _ h), add_zero]
      exact (hu z hz).1
  · refine (Manifold.chartPerturbation_of_mem ((extChartAt 𝓘(ℝ, ℂ) c).map_target (hB hz))
      (hu.apply_mem_source hz)).trans ?_
    rw [(extChartAt 𝓘(ℝ, ℂ) c).right_inv (hB hz), huv hz, Pi.add_apply]

/-- **Positivity persists.** If `g^*σ` is positive on a compact set, then it is positive there for
every map whose coordinate expression is close to that of `g` in `C¹`. -/
private theorem eventually_forall_isPositiveAt {K : Set ℂ} {h : ℕ → ℂ → E} {p : ℕ → S → N}
    (hgd : MDifferentiable 𝓘(ℝ, ℂ) I g) (hp : ∀ n, MDifferentiable 𝓘(ℝ, ℂ) I (p n))
    (hB : IsOpen B) (hBt : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hK : IsCompact K)
    (hKB : K ⊆ B) (hv : ContDiffOn ℝ ∞ v B) (hg : IsChartExpression I g c y v B)
    (hh : ∀ n, ContDiff ℝ ∞ (h n)) (hlim : TendstoUniformly h 0 atTop)
    (hlim' : TendstoUniformly (fun n ↦ fderiv ℝ (h n)) 0 atTop)
    (hpv : ∀ n, IsChartExpression I (p n) c y (v + h n) B)
    (hpos : ∀ z ∈ K, IsPositiveAt σ g ((extChartAt 𝓘(ℝ, ℂ) c).symm z)) :
    ∀ᶠ n in atTop, ∀ z ∈ K, IsPositiveAt σ (p n) ((extChartAt 𝓘(ℝ, ℂ) c).symm z) := by
  let F : E × (ℂ →L[ℝ] E) → ℝ := fun q ↦
    RoughForm.inChartAt σ.val y q.1 ![q.2 1, q.2 Complex.I]
  have hσ : ContinuousOn (RoughForm.inChartAt σ.val y) (extChartAt I y).target := by
    have h := (σ.isSmoothForm.contDiffOn_inChartAt_interior_target y).continuousOn
    rwa [(isOpen_extChartAt_target y).interior_eq] at h
  have hF : ContinuousOn F ((extChartAt I y).target ×ˢ univ) := by
    have h₁ : MapsTo Prod.fst ((extChartAt I y).target ×ˢ (univ : Set (ℂ →L[ℝ] E)))
        (extChartAt I y).target := fun q hq ↦ hq.1
    refine (hσ.comp continuousOn_fst h₁).eval ?_
    refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_snd.clm_apply continuous_const
    · exact continuous_snd.clm_apply continuous_const
  have hO : IsOpen ((extChartAt I y).target ×ˢ univ ∩ F ⁻¹' Ioi 0) :=
    hF.isOpen_inter_preimage ((isOpen_extChartAt_target y).prod isOpen_univ) isOpen_Ioi
  have hvd {z} (hz : z ∈ B) : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)
  have hlim₂ : TendstoUniformlyOn (fun n z ↦ ((v + h n) z, fderiv ℝ (v + h n) z))
      (fun z ↦ (v z, fderiv ℝ v z)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hlim ε hε,
      Metric.tendstoUniformly_iff.1 hlim' ε hε] with n h₁ h₂ z hz
    have hd := fderiv_add (hvd (hKB hz)) ((hh n).differentiable (by simp) z)
    rw [hd, Prod.dist_eq, Pi.add_apply]
    simpa [dist_eq_norm] using And.intro (h₁ z) (h₂ z)
  filter_upwards [hlim₂.eventually_mapsTo_of_isOpen hK
    ((hv.continuousOn.mono hKB).prodMk
      ((hv.continuousOn_fderiv_of_isOpen hB (by simp)).mono hKB)) hO
    fun z hz ↦ ⟨⟨(hg z (hKB hz)).1, mem_univ _⟩,
      (hg.isPositiveAt_iff hgd hB hBt (hKB hz)).1 (hpos z hz)⟩] with n hn z hz
  exact ((hpv n).isPositiveAt_iff (hp n) hB hBt (hKB hz)).2 (hn hz).2

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **Injectivity persists.** Let `O ⊆ K` be an open and a compact plane set such that `u`, read in
charts, is an immersion on `K` and every point of `K` is the only one with its image under `u`. Then
every point of a compact subset `A` of `O` is the only one with its image under `p n`, for maps
`p n` which tend to `u` in the compact-open topology and in `C¹` in the charts. -/
private theorem eventually_forall_eq_of_apply_eq [CompactSpace S] [T2Space N]
    {u : C(S, N)} {A O K : Set ℂ} {h : ℕ → ℂ → E} {p : ℕ → C(S, N)}
    (hpu : Tendsto p atTop (𝓝 u))
    (hBt : B ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hA : IsCompact A) (hAO : A ⊆ O) (hO : IsOpen O)
    (hOK : O ⊆ K) (hK : IsCompact K) (hKB : K ⊆ B)
    (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z) (himm : ∀ z ∈ K, Injective (fderiv ℝ v z))
    (huv : IsChartExpression I u c y v B)
    (hh : ∀ n, ContDiff ℝ ∞ (h n)) (hlim : TendstoUniformly h 0 atTop)
    (hlim' : TendstoUniformly (fun n ↦ fderiv ℝ (h n)) 0 atTop)
    (hpv : ∀ n, IsChartExpression I (p n) c y (v + h n) B)
    (hinj : ∀ z ∈ K, ∀ x, u x = u ((extChartAt 𝓘(ℝ, ℂ) c).symm z) →
      x = (extChartAt 𝓘(ℝ, ℂ) c).symm z) :
    ∀ᶠ n in atTop, ∀ z ∈ A, ∀ x, p n x = p n ((extChartAt 𝓘(ℝ, ℂ) c).symm z) →
      x = (extChartAt 𝓘(ℝ, ℂ) c).symm z := by
  set φ := extChartAt 𝓘(ℝ, ℂ) c
  have hKt := hKB.trans hBt
  -- Points outside the open annulus are kept apart by the convergence `p n → u`.
  have hO' : IsOpen (φ.symm '' O) := by
    rw [φ.symm_image_eq_source_inter_preimage (hOK.trans hKt)]
    exact (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hO
  have hsep := hpu.eventually (eventually_forall_apply_ne (L := (φ.symm '' O)ᶜ)
    (hA.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono ((hAO.trans hOK).trans hKt)))
    hO'.isClosed_compl.isCompact (by
      rintro _ ⟨z, hz, rfl⟩ x hx hxz
      exact hx ⟨z, hAO hz, (hinj z (hOK (hAO hz)) x hxz).symm⟩))
  -- On the annulus, small perturbations of an injective immersion are injective.
  obtain ⟨δ, hδ, H⟩ := hK.exists_pos_forall_mem_of_add_eq_add hv himm isOpen_empty
    fun q hq hq' ↦ (hq.2.2 (φ.symm.injOn (hKt hq.1) (hKt hq.2.1) (hinj q.2 hq.2.1 _ (by
      rw [(huv _ (hKB hq.1)).2, (huv _ (hKB hq.2.1)).2, hq'])))).elim
  filter_upwards [hsep, Metric.tendstoUniformly_iff.1 hlim δ hδ,
    Metric.tendstoUniformly_iff.1 hlim' δ hδ] with n h₁ h₂ h₃ z hz x hx
  by_cases hxO : x ∈ φ.symm '' O
  · obtain ⟨w, hw, rfl⟩ := hxO
    by_contra hwz
    refine H (h n) ((hh n).differentiable (by simp)) (fun z ↦ by simpa using (h₂ z).le)
      (fun z ↦ by simpa using (h₃ z).le) (w, z) ⟨hOK hw, hOK (hAO hz), fun h ↦ hwz (by
        rw [show w = z from h])⟩ ?_
    have hw' := hpv n w (hKB (hOK hw))
    have hz' := hpv n z (hKB (hOK (hAO hz)))
    rw [hw'.2, hz'.2] at hx
    exact (extChartAt I y).symm.injOn hw'.1 hz'.1 hx
  · exact (h₁ _ (mem_image_of_mem _ hz) x hxO hx).elim

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ N] [I.Boundaryless] in
/-- If the points of an annulus are injective points of `u`, then the double points of `u` in the
disc, read in the chart, lie in the inner disc. -/
private theorem IsChartExpression.mem_ball_of_apply_eq {u : S → N} {a : ℂ} {r s R : ℝ}
    (huv : IsChartExpression I u c y v (ball a r))
    (hrt : ball a r ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hRr : R < r)
    (hinj : ∀ z ∈ closedBall a R \ ball a s,
      IsInjectivePoint 𝓘(ℝ, ℂ) I u ((extChartAt 𝓘(ℝ, ℂ) c).symm z)) :
    ∀ q ∈ (closedBall a R).offDiag, v q.1 = v q.2 → q ∈ ball a s ×ˢ ball a s := by
  have hRB := closedBall_subset_ball (x := a) hRr
  have heq {z w} (hz : z ∈ closedBall a R \ ball a s) (hw : w ∈ closedBall a R)
      (h : v w = v z) : w = z :=
    (extChartAt 𝓘(ℝ, ℂ) c).symm.injOn (hrt (hRB hw)) (hrt (hRB hz.1))
      ((hinj z hz).eq_of_apply_eq (by rw [(huv _ (hRB hw)).2, (huv _ (hRB hz.1)).2, h]))
  intro q hq hq'
  by_contra hqs
  rcases not_and_or.1 hqs with h | h
  · exact hq.2.2 (heq ⟨hq.1, h⟩ hq.2.1 hq'.symm).symm
  · exact hq.2.2 (heq ⟨hq.2.1, h⟩ hq.1 hq')

omit [I.Boundaryless] in
/-- At a critical point the coordinate expression has derivative zero. -/
private theorem fderiv_writtenInExtChartAt_eq_zero (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    (hc : mfderiv 𝓘(ℝ, ℂ) I u c = 0) :
    fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u) (extChartAt 𝓘(ℝ, ℂ) c c) = 0 := by
  have huc := u.contMDiff.continuous.continuousAt (x := c)
  have h := (huc.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) c) (mem_extChartAt_source (I := I) (u c))).2 hc
  rwa [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h

end Chart

/-! ### Perturbation near one point -/

section Local

variable [FiniteDimensional ℝ E] [I.Boundaryless]

variable (J σ) in
/-- The properties of the perturbed curve `g` on a closed disc `D`: the form `g^*σ` is positive on
`D`, the curve is pseudoholomorphic off the annulus `A`, and the points of `A` are not double
points. -/
private structure IsImmersedPerturbationOn (D A : Set S) (g : S → N) : Prop where
  isPositiveAt : ∀ x ∈ D, IsPositiveAt σ g x
  eventually_isPseudoholomorphicAt : ∀ x ∈ D \ A, ∀ᶠ x' in 𝓝 x,
    IsPseudoholomorphicAt (ofComplexManifold ℂ S) J g x'
  eq_of_apply_eq : ∀ x ∈ A, ∀ y, g y = g x → y = x

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- On a small disc about the chart image of `c`, a smooth pseudoholomorphic map has a smooth
coordinate expression which satisfies the Cauchy--Riemann equation. -/
private theorem exists_isChartExpression_ball (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (c : S) {W : Set S} (hW : W ∈ 𝓝 c) :
    ∃ r > 0, ball (extChartAt 𝓘(ℝ, ℂ) c c) r ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target ∧
      (∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) c c) r, (extChartAt 𝓘(ℝ, ℂ) c).symm z ∈ W) ∧
      IsChartExpression I u c (u c) (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u)
        (ball (extChartAt 𝓘(ℝ, ℂ) c c) r) ∧
      ContDiffOn ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u) (ball (extChartAt 𝓘(ℝ, ℂ) c c) r) ∧
      ∀ z ∈ ball (extChartAt 𝓘(ℝ, ℂ) c c) r,
        fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u) z 1 +
          J.inChart (u c) (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u z)
            (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I c u) z Complex.I) = 0 := by
  set φ := extChartAt 𝓘(ℝ, ℂ) c
  have hφ : Tendsto φ.symm (𝓝 (φ c)) (𝓝 c) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) c).tendsto
    rwa [extChartAt_to_inv] at h
  have hc := u.contMDiff.continuous.continuousAt.eventually_mem
    (extChartAt_source_mem_nhds (I := I) (u c))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) c) (hφ.eventually (inter_mem hW hc)))
  refine ⟨r, hr, fun z hz ↦ (hsub hz).1, fun z hz ↦ (hsub hz).2.1, fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact ⟨(extChartAt I (u c)).map_source (hsub hz).2.2,
      ((extChartAt I (u c)).left_inv (hsub hz).2.2).symm⟩
  · refine (u.contMDiff.contMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm ?_
      (hsub hz).2.2).contDiffWithinAt
    rw [(isOpen_extChartAt_target c).interior_eq]
    exact (hsub hz).1
  · exact (hJu.isPseudoholomorphicAt _).fderiv_extChartAt_comp_add_eq_zero_of_mem (u c) (hsub hz).1
      (hsub hz).2.2

/-- The chart image of a small punctured neighbourhood of a point contains closed annuli of
injective points of a simple curve, since the other points are countable in number. -/
private theorem exists_annulus_isInjectivePoint [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [T2Space N] (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hu : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) {r : ℝ} (hr : 0 < r) {a : ℂ}
    (hrt : ball a r ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) :
    ∃ s s₁ s₂ R, 0 < s ∧ s < s₁ ∧ s₁ < s₂ ∧ s₂ < R ∧ R < r ∧ ∀ z ∈ closedBall a R \ ball a s,
      IsInjectivePoint 𝓘(ℝ, ℂ) I u ((extChartAt 𝓘(ℝ, ℂ) c).symm z) := by
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u := u.contMDiff.of_le (by simp)
  have hcount := countable_setOf_not_isInjectivePoint hu₂ hJu
    ((isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq hu₂ hJu).1 hu)
  have hopen := isOpen_setOf_isInjectivePoint hu₂ one_le_two
  have hZ : ({z | ¬ IsInjectivePoint 𝓘(ℝ, ℂ) I u ((extChartAt 𝓘(ℝ, ℂ) c).symm z)} ∩
      ball a r).Countable :=
    MapsTo.countable_of_injOn (f := (extChartAt 𝓘(ℝ, ℂ) c).symm) (fun z hz ↦ hz.1)
      ((extChartAt 𝓘(ℝ, ℂ) c).symm.injOn.mono fun z hz ↦ hrt hz.2) hcount
  have hZo : IsOpen (ball a r \
      {z | ¬ IsInjectivePoint 𝓘(ℝ, ℂ) I u ((extChartAt 𝓘(ℝ, ℂ) c).symm z)}) := by
    convert ((continuousOn_extChartAt_symm c).mono hrt).isOpen_inter_preimage isOpen_ball hopen
      using 1
    ext z
    simp
  obtain ⟨s, s₁, s₂, R, hs, hs₁, hs₂, hR, hRr, h⟩ := exists_annulus_disjoint hr hZ hZo
  exact ⟨s, s₁, s₂, R, hs, hs₁, hs₂, hR, hRr, fun z hz ↦ not_not.1 (h z hz)⟩

omit [FiniteDimensional ℝ E] in
/-- The perturbed curves keep their properties on the annulus where the cutoff function is not
constant. -/
private theorem eventually_forall_annulus [CompactSpace S] [T2Space N] (hσ : σ.Tames J)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    {v : ℂ → E} {a : ℂ} {r s s₁ s₂ R : ℝ} {h : ℕ → ℂ → E} {p : ℕ → C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
    (hrt : ball a r ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hs₁ : s < s₁) (hR : s₂ < R) (hRr : R < r)
    (huv : IsChartExpression I u c y v (ball a r)) (hv : ContDiffOn ℝ ∞ v (ball a r))
    (hinj : ∀ z ∈ closedBall a R \ ball a s,
      IsInjectivePoint 𝓘(ℝ, ℂ) I u ((extChartAt 𝓘(ℝ, ℂ) c).symm z))
    (hh : ∀ n, ContDiff ℝ ∞ (h n)) (hlim : TendstoUniformly h 0 atTop)
    (hlim' : TendstoUniformly (fun n ↦ fderiv ℝ (h n)) 0 atTop)
    (hpu : Tendsto (fun n ↦ (p n).toContinuousMap) atTop (𝓝 u.toContinuousMap))
    (hpv : ∀ n, IsChartExpression I (p n) c y (v + h n) (ball a r)) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall a s₂ \ ball a s₁,
      IsPositiveAt σ (p n) ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ∧
        ∀ x, p n x = p n ((extChartAt 𝓘(ℝ, ℂ) c).symm z) → x = (extChartAt 𝓘(ℝ, ℂ) c).symm z := by
  have hd (g : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : MDifferentiable 𝓘(ℝ, ℂ) I g :=
    g.contMDiff.mdifferentiable (by simp)
  have hA : IsCompact (closedBall a s₂ \ ball a s₁) := (isCompact_closedBall a s₂).diff isOpen_ball
  have hAO : closedBall a s₂ \ ball a s₁ ⊆ ball a R \ closedBall a s := fun z hz ↦
    ⟨closedBall_subset_ball hR hz.1, fun h ↦ hz.2 (closedBall_subset_ball hs₁ h)⟩
  have hOK : ball a R \ closedBall a s ⊆ closedBall a R \ ball a s :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hKr : closedBall a R \ ball a s ⊆ ball a r :=
    sdiff_subset.trans (closedBall_subset_ball hRr)
  have hpos := eventually_forall_isPositiveAt (σ := σ) (hd u) (fun n ↦ hd (p n)) isOpen_ball hrt
    hA (hAO.trans (hOK.trans hKr)) hv huv hh hlim hlim' hpv fun z hz ↦
      isPositiveAt_of_isPseudoholomorphicAt hσ (hJu.isPseudoholomorphicAt _)
        (hinj z (hOK (hAO hz))).injective_mfderiv
  have hdp := eventually_forall_eq_of_apply_eq (u := u.toContinuousMap) hpu hrt hA hAO
    (isOpen_ball.sdiff isClosed_closedBall) hOK ((isCompact_closedBall a R).diff isOpen_ball) hKr
    (fun z hz ↦ (hv.contDiffAt (isOpen_ball.mem_nhds (hKr hz))).of_le (by simp))
    (fun z hz ↦ (huv.injective_mfderiv_iff u.contMDiff.continuous isOpen_ball hrt (hKr hz)).2
      (hinj z hz).injective_mfderiv) huv hh hlim hlim' hpv
    fun z hz x hx ↦ (hinj z hz).eq_of_apply_eq hx
  filter_upwards [hpos, hdp] with n h₁ h₂ z hz using ⟨h₁ z hz, h₂ z hz⟩

omit [FiniteDimensional ℝ E] in
/-- A map which in charts is an immersed pseudoholomorphic disc on the inner disc, and which has the
required properties on the surrounding annulus. -/
private theorem isImmersedPerturbationOn_of_isChartExpression (hσ : σ.Tames J)
    (g : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) {v : ℂ → E} {a : ℂ} {r s₁ s₂ : ℝ}
    (hrt : ball a r ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target) (hs : s₂ < r) (hs₁ : s₁ < s₂)
    (hg : IsChartExpression I g c y v (ball a r)) (hv : DifferentiableOn ℝ v (ball a r))
    (hsol : ∀ z ∈ ball a s₁, fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0 ∧
      Injective (fderiv ℝ v z))
    (hA : ∀ z ∈ closedBall a s₂ \ ball a s₁,
      IsPositiveAt σ g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ∧
        ∀ x, g x = g ((extChartAt 𝓘(ℝ, ℂ) c).symm z) → x = (extChartAt 𝓘(ℝ, ℂ) c).symm z) :
    IsImmersedPerturbationOn J σ ((extChartAt 𝓘(ℝ, ℂ) c).symm '' closedBall a s₂)
      ((extChartAt 𝓘(ℝ, ℂ) c).symm '' (closedBall a s₂ \ ball a s₁)) g := by
  have hs₁r : ball a s₁ ⊆ ball a r := ball_subset_ball (hs₁.trans hs).le
  have hJ : ∀ z ∈ ball a s₁, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J g
      ((extChartAt 𝓘(ℝ, ℂ) c).symm z) := fun z hz ↦
    hg.isPseudoholomorphicAt isOpen_ball hrt
      (hv.differentiableAt (isOpen_ball.mem_nhds (hs₁r hz))) (hs₁r hz) (hsol z hz).1
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hzs : z ∈ ball a s₁
    · exact isPositiveAt_of_isPseudoholomorphicAt hσ (hJ z hzs) ((hg.injective_mfderiv_iff
        g.contMDiff.continuous isOpen_ball hrt (hs₁r hzs)).1 (hsol z hzs).2)
    · exact (hA z ⟨hz, hzs⟩).1
  · rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    have hzs : z ∈ ball a s₁ := by_contra fun h ↦ hzA ⟨z, ⟨hz, h⟩, rfl⟩
    have hopen : IsOpen ((extChartAt 𝓘(ℝ, ℂ) c).symm '' ball a s₁) := by
      rw [(extChartAt 𝓘(ℝ, ℂ) c).symm_image_eq_source_inter_preimage (hs₁r.trans hrt)]
      exact (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
        isOpen_ball
    filter_upwards [hopen.mem_nhds (mem_image_of_mem _ hzs)]
    rintro _ ⟨w, hw, rfl⟩
    exact hJ w hw
  · rintro _ ⟨z, hz, rfl⟩ x hx
    exact (hA z hz).2 x hx

/-- **Immersed perturbations near one point.** Every neighbourhood `W` of a point `c` of a simple
closed curve `u` contains a compact disc `D` about `c`, with a compact annulus `A` of points of `D`
which are not double points, and smooth maps `p n` tending to `u` and equal to `u` outside `D` which
have the properties of `IsImmersedPerturbationOn`. In dimension four, if `c` is a critical point,
these maps have double points in `D`. -/
private theorem exists_seq_immersed_near [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [T2Space N] (hE : 2 < finrank ℝ E) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hu : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hσ : σ.Tames J) (c : S) {W : Set S} (hW : W ∈ 𝓝 c) :
    ∃ (D A : Set S) (p : ℕ → C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯), IsCompact D ∧ D ⊆ W ∧ c ∈ D ∧ IsCompact A ∧
      A ⊆ D ∧ A.Nonempty ∧ (∀ x ∈ A, ∀ y, u y = u x → y = x) ∧
      Tendsto (fun n ↦ (p n).toContinuousMap) atTop (𝓝 u.toContinuousMap) ∧
      (∀ n, ∀ x ∉ D, p n x = u x) ∧ ∀ᶠ n in atTop, IsImmersedPerturbationOn J σ D A (p n) ∧
        (finrank ℝ E = 4 → mfderiv 𝓘(ℝ, ℂ) I u c = 0 →
          ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ p n x = p n y) := by
  obtain ⟨r, hr, hrt, hrW, huv, hv, hCR⟩ := exists_isChartExpression_ball u hJu c hW
  set φ := extChartAt 𝓘(ℝ, ℂ) c
  set v := writtenInExtChartAt 𝓘(ℝ, ℂ) I c u
  have hψt := (isOpen_extChartAt_target (I := I) (u c)).mem_nhds (huv _ (mem_ball_self hr)).1
  obtain ⟨r', hr', hr'r, H⟩ := exists_seq_cutoff_perturbation (J := J.inChart (u c)) hE
    (eventually_of_mem hψt fun x hx ↦ J.contDiffAt_inChart (u c) hx)
    (eventually_of_mem hψt fun x hx ↦ J.inChart_inChart (u c) hx) hr hv hCR
    (frequently_iff.2 fun hB ↦ by
      rw [show v (φ c) = extChartAt I (u c) (u c) by simp [v, φ]]
      exact exists_writtenInExtChartAt_ne_of_isPseudoholomorphic (u.contMDiff.of_le (by simp)) hJu
        hu.exists_apply_ne hB)
  obtain ⟨s, s₁, s₂, R, hs, hs₁, hs₂, hR, hRr', hinj⟩ := exists_annulus_isInjectivePoint (c := c) u
    hJu hu hr' ((ball_subset_ball hr'r).trans hrt)
  have hRr : R < r := hRr'.trans_le hr'r
  have hs₁₂ : ball (φ c) s₁ ⊆ closedBall (φ c) s₂ := ball_subset_closedBall.trans
    (closedBall_subset_closedBall hs₂.le)
  have hs₂r : closedBall (φ c) s₂ ⊆ ball (φ c) r := closedBall_subset_ball (hR.trans hRr)
  obtain ⟨h, hh, hsupp, hlim, hlim', hw⟩ := H s hs s₁ hs₁ s₂ hs₂ R hR hRr'
    (huv.mem_ball_of_apply_eq hrt hRr hinj)
  obtain ⟨n₀, p, hpu, hpD, hpv⟩ := exists_tendsto_isChartExpression u huv hrt
    (isCompact_closedBall (φ c) s₂) hs₂r hh hsupp hlim
  have hφc {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball (φ c) r) : IsCompact (φ.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono (hKr.trans hrt))
  have hz : dist (φ c + s₁) (φ c) = s₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (hs.trans hs₁).le]
  refine ⟨φ.symm '' closedBall (φ c) s₂, φ.symm '' (closedBall (φ c) s₂ \ ball (φ c) s₁), p,
    hφc (isCompact_closedBall _ s₂) hs₂r, image_subset_iff.2 fun z hz ↦ hrW z (hs₂r hz),
    ⟨φ c, mem_closedBall_self (hs.trans (hs₁.trans hs₂)).le, extChartAt_to_inv c⟩,
    hφc ((isCompact_closedBall _ s₂).diff isOpen_ball) (sdiff_subset.trans hs₂r),
    image_mono sdiff_subset,
    ⟨_, φ c + s₁, ⟨mem_closedBall.2 (hz.trans_le hs₂.le), fun h ↦ (mem_ball.1 h).ne hz⟩, rfl⟩,
    forall_mem_image.2 fun z hz y hy ↦ (hinj z ⟨closedBall_subset_closedBall hR.le hz.1,
      fun h ↦ hz.2 (ball_subset_ball hs₁.le h)⟩).eq_of_apply_eq hy, hpu, hpD, ?_⟩
  filter_upwards [eventually_forall_annulus hσ u hJu hrt hs₁ hR hRr huv hv hinj (fun n ↦ hh _)
    (fun V hV ↦ (tendsto_add_atTop_nat n₀).eventually (hlim V hV))
    (fun V hV ↦ (tendsto_add_atTop_nat n₀).eventually (hlim' V hV)) hpu hpv] with n hn
  refine ⟨isImmersedPerturbationOn_of_isChartExpression hσ (p n) hrt (hR.trans hRr) hs₂ (hpv n)
    ((hv.differentiableOn (by simp)).add ((hh _).differentiable (by simp)).differentiableOn)
    (hw _).1 hn, fun hE₄ hc ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := (hw (n + n₀)).2 hE₄ (fderiv_writtenInExtChartAt_eq_zero u hc)
  have hq₁ := hs₂r (hs₁₂ hq.1)
  have hq₂ := hs₂r (hs₁₂ hq.2.1)
  exact ⟨_, mem_image_of_mem _ (hs₁₂ hq.1), _, mem_image_of_mem _ (hs₁₂ hq.2.1),
    fun h ↦ hq.2.2 (φ.symm.injOn (hrt hq₁) (hrt hq₂) h),
    by rw [(hpv n _ hq₁).2, (hpv n _ hq₂).2, hq']⟩

end Local

/-! ### The closed curve -/

/-- **Gluing the perturbations.** Let `g` agree near the disc `D c` about each critical point `c`
with a map having the properties of `IsImmersedPerturbationOn` there, and with `u` elsewhere, and
suppose that `g` does not take the same value on the annulus about one critical point and on the
disc about another. Then `g^*σ` is positive, no point of the annuli is a double point of `g`, and
`g` is pseudoholomorphic near its double points. -/
private theorem isPositiveAt_and_isPseudoholomorphicAt_of_glue (hσ : σ.Tames J) {u : S → N}
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {C : Set S} {D A : S → Set S}
    {p : S → S → N} (hC : ∀ x ∉ C, mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0) (hcD : ∀ c ∈ C, c ∈ D c)
    (hAD : ∀ c ∈ C, A c ⊆ D c) (hpD : ∀ c ∈ C, ∀ x ∉ D c, p c x = u x)
    (hp : ∀ c ∈ C, IsImmersedPerturbationOn J σ (D c) (A c) (p c))
    (hg₁ : ∀ c ∈ C, ∀ x ∈ D c, g =ᶠ[𝓝 x] p c) (hg₂ : ∀ x ∉ ⋃ c ∈ C, D c, g =ᶠ[𝓝 x] u)
    (hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x ∈ A c, ∀ y ∈ D c', g y ≠ g x) :
    (∀ x, IsPositiveAt σ g x) ∧ (∀ c ∈ C, ∀ x ∈ A c, ∀ y, g y = g x → y = x) ∧
      ∀ x y, x ≠ y → g x = g y →
        ∀ᶠ z in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J g z := by
  have hgp {c x} (hc : c ∈ C) (hx : x ∈ D c) : g x = p c x := (hg₁ c hc x hx).self_of_nhds
  have hA : ∀ c ∈ C, ∀ x ∈ A c, ∀ y, g y = g x → y = x := fun c hc x hx y hyx ↦ by
    by_cases hy : y ∈ ⋃ c ∈ C, D c
    · obtain ⟨c', hc', hyc'⟩ := mem_iUnion₂.1 hy
      obtain rfl | hcc := eq_or_ne c c'
      · exact (hp c hc).eq_of_apply_eq x hx y
          (by rw [← hgp hc hyc', ← hgp hc (hAD c hc hx), hyx])
      · exact (hsep c hc c' hc' hcc x hx y hyc' hyx).elim
    · refine (hp c hc).eq_of_apply_eq x hx y ?_
      rw [← hgp hc (hAD c hc hx), ← hyx, (hg₂ y hy).self_of_nhds,
        hpD c hc y fun h ↦ hy (mem_biUnion hc h)]
  refine ⟨fun x ↦ ?_, hA, fun x y hxy h ↦ ?_⟩ <;> by_cases hx : x ∈ ⋃ c ∈ C, D c
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact ((hp c hc).isPositiveAt x hxc).congr (hg₁ c hc x hxc)
  · have hJx := hJu.isPseudoholomorphicAt x
    exact (isPositiveAt_of_isPseudoholomorphicAt hσ hJx (hJx.injective_mfderiv_iff_ne_zero.2
      (hC x fun h ↦ hx (mem_biUnion h (hcD x h))))).congr (hg₂ x hx)
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    filter_upwards [(hp c hc).eventually_isPseudoholomorphicAt x
      ⟨hxc, fun hxA ↦ hxy (hA c hc x hxA y h.symm).symm⟩,
      (hg₁ c hc x hxc).eventuallyEq_nhds] with z h₁ h₂ using h₁.congr_of_eventuallyEq h₂
  · filter_upwards [(hg₂ x hx).eventuallyEq_nhds] with z hz using
      (hJu.isPseudoholomorphicAt z).congr_of_eventuallyEq hz

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S]
  [T2Space N] {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- **Immersed perturbations of a simple closed curve.** Let `u : S → N` be a simple
`J`-holomorphic curve on a compact connected Riemann surface, where `dim N > 2` and `J` is tamed by
`σ`. Let `W c` be a neighbourhood of `c` for each critical point `c` of `u`, and let `𝒱` be a
neighbourhood of `u` in the compact-open topology. Then there is a smooth map `w` in `𝒱` which is
equal to `u` near every point outside the sets `W c`, such that

* `w^*σ` is positive, `σ(dw v, dw (i v)) > 0` for `v ≠ 0`; in particular `w` is an immersion;
* `w` has finitely many double points, and is `J`-holomorphic near each of them;
* if `dim N = 4`, then `w` has a double point in `W c` for every critical point `c` of `u`.

Neither `σ` closed nor `N` compact is assumed. -/
theorem IsSomewhereInjective.exists_immersed_perturbation
    (hu : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hE : 2 < finrank ℝ E)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hσ : σ.Tames J)
    {W : S → Set S} (hW : ∀ c, mfderiv 𝓘(ℝ, ℂ) I u c = 0 → W c ∈ 𝓝 c)
    {𝒱 : Set C(S, N)} (h𝒱 : 𝒱 ∈ 𝓝 u.toContinuousMap) :
    ∃ w : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯, w.toContinuousMap ∈ 𝒱 ∧
      (∀ x, (∀ c, mfderiv 𝓘(ℝ, ℂ) I u c = 0 → x ∉ W c) → w =ᶠ[𝓝 x] u) ∧
      (∀ x, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x, v ≠ 0 → 0 < SmoothBundleForm.eval₂ σ (w x)
        (mfderiv 𝓘(ℝ, ℂ) I w x v) (mfderiv 𝓘(ℝ, ℂ) I w x (ofComplexManifold ℂ S x v))) ∧
      {q : S × S | q.1 ≠ q.2 ∧ w q.1 = w q.2}.Finite ∧
      (∀ x y, x ≠ y → w x = w y →
        ∀ᶠ z in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J w z) ∧
      (finrank ℝ E = 4 → ∀ c, mfderiv 𝓘(ℝ, ℂ) I u c = 0 →
        ∃ x ∈ W c, ∃ y ∈ W c, x ≠ y ∧ w x = w y) := by
  set C := {c | mfderiv 𝓘(ℝ, ℂ) I u c = 0}
  have hC : C.Finite := finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic
    (u.contMDiff.of_le (by simp)) hJu hu.exists_apply_ne
  -- Perturb `u` in disjoint discs about the critical points.
  obtain ⟨U, hU, hUd⟩ := hC.t2_separation
  have : Nonempty (ℕ → C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) := ⟨fun _ ↦ u⟩
  choose! D A p hDc hDW hcD hAc hAD hAne hAu hpu hpD hp using fun c (hc : c ∈ C) ↦
    exists_seq_immersed_near hE u hJu hu hσ c (inter_mem (hW c hc) ((hU c).2.mem_nhds (hU c).1))
  have hdisj : C.PairwiseDisjoint D := hUd.mono_on fun c hc ↦ (hDW c hc).trans inter_subset_right
  obtain ⟨g, hgu, hg₁, hg₂⟩ := Manifold.exists_tendsto_contMDiffMap_eventuallyEq hC
    (fun c hc ↦ (hDc c hc).isClosed) hdisj p hpD hpu
  -- The annulus about one critical point and the disc about another keep disjoint images.
  have hsep : ∀ᶠ n in atTop, ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x ∈ A c, ∀ y ∈ D c', g n y ≠ g n x := by
    refine hC.eventually_all.2 fun c hc ↦ hC.eventually_all.2 fun c' hc' ↦ ?_
    by_cases hcc : c = c'
    · exact .of_forall fun n h ↦ (h hcc).elim
    · refine (hgu.eventually (eventually_forall_apply_ne (hAc c hc) (hDc c' hc')
        fun x hx y hy hyx ↦ ?_)).mono fun n hn _ ↦ hn
      obtain rfl := hAu c hc x hx y hyx
      exact disjoint_left.1 (hdisj hc hc' hcc) (hAD c hc hx) hy
  obtain ⟨n, hn𝒱, hnsep, hn⟩ :=
    ((hgu.eventually h𝒱).and (hsep.and (hC.eventually_all.2 hp))).exists
  obtain ⟨hpos, hA, hJ⟩ := isPositiveAt_and_isPseudoholomorphicAt_of_glue hσ hJu (fun x hx ↦ hx)
    hcD hAD (fun c hc ↦ hpD c hc n) (fun c hc ↦ (hn c hc).1) (hg₁ n) (hg₂ n) hnsep
  have hinj : IsSomewhereInjective 𝓘(ℝ, ℂ) I (g n) := by
    rcases C.eq_empty_or_nonempty with h0 | ⟨c, hc⟩
    · rwa [show (g n : S → N) = u from
        funext fun x ↦ (hg₂ n x (by simp [h0])).self_of_nhds]
    · obtain ⟨x, hx⟩ := hAne c hc
      exact isSomewhereInjective_iff.2 ⟨x, (hpos x).injective_mfderiv, hA c hc x hx⟩
  refine ⟨g n, hn𝒱, fun x hx ↦ hg₂ n x fun h ↦ ?_, hpos,
    hinj.finite_doublePoints_of_eventually_isPseudoholomorphicAt ((g n).contMDiff.of_le (by simp))
      (fun x ↦ (hpos x).injective_mfderiv) hJ, hJ, fun h4 c hc ↦ ?_⟩
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 h
    exact hx c hc (hDW c hc hxc).1
  · obtain ⟨x, hx, y, hy, hxy, h⟩ := (hn c hc).2 h4 hc
    exact ⟨x, (hDW c hc hx).1, y, (hDW c hc hy).1, hxy, by
      rw [(hg₁ n c hc x hx).self_of_nhds, (hg₁ n c hc y hy).self_of_nhds, h]⟩

/-- **Critical points and double points.** Let `u : S → N` be a simple `J`-holomorphic curve on a
compact connected Riemann surface in a four-manifold, with `J` tamed by `σ`. Then `u` is homotopic
to a smooth map `w` with `w^*σ` positive, in particular an immersion, which has finitely many double
points, is `J`-holomorphic near each of them, and has at least two ordered double points for every
critical point of `u`. -/
theorem IsSomewhereInjective.exists_homotopic_immersed_perturbation
    (hu : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hσ : σ.Tames J) :
    ∃ w : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯, u.toContinuousMap.Homotopic w.toContinuousMap ∧
      (∀ x, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x, v ≠ 0 → 0 < SmoothBundleForm.eval₂ σ (w x)
        (mfderiv 𝓘(ℝ, ℂ) I w x v) (mfderiv 𝓘(ℝ, ℂ) I w x (ofComplexManifold ℂ S x v))) ∧
      {q : S × S | q.1 ≠ q.2 ∧ w q.1 = w q.2}.Finite ∧
      (∀ x y, x ≠ y → w x = w y →
        ∀ᶠ z in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J w z) ∧
      2 * {c | mfderiv 𝓘(ℝ, ℂ) I u c = 0}.ncard ≤
        {q : S × S | q.1 ≠ q.2 ∧ w q.1 = w q.2}.ncard := by
  set C := {c | mfderiv 𝓘(ℝ, ℂ) I u c = 0}
  have hC : C.Finite := finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic
    (u.contMDiff.of_le (by simp)) hJu hu.exists_apply_ne
  obtain ⟨U, hU, hUd⟩ := hC.t2_separation
  have := ContinuousMap.locallyPathConnectedSpace_of_isManifold S N I
  obtain ⟨w, hw, -, hpos, hfin, hJ, hdp⟩ := hu.exists_immersed_perturbation (by lia) hJu hσ
    (W := U) (fun c _ ↦ (hU c).2.mem_nhds (hU c).1)
    ((IsOpen.pathComponent u.toContinuousMap).mem_nhds (mem_pathComponent_self _))
  refine ⟨w, ?_, hpos, hfin, hJ, ?_⟩
  · -- A path in `C(S, N)` is a homotopy.
    have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
    let γ : Path u.toContinuousMap w.toContinuousMap := hw.somePath
    exact ⟨⟨γ.toContinuousMap.uncurry, fun x ↦ congr($γ.source x), fun x ↦ congr($γ.target x)⟩⟩
  choose! x hx y hy hxy h using hdp hE
  -- The double points `(x c, y c)` and `(y c, x c)` are distinct, as the sets `U c` are disjoint.
  have hx' : InjOn (fun c ↦ (x c, y c)) C := fun c hc c' hc' hcc ↦
    hUd.elim_set hc hc' (x c) (hx c hc) (by
      rw [show x c = x c' from congrArg Prod.fst hcc]
      exact hx c' hc')
  have hy' : InjOn (fun c ↦ (y c, x c)) C := fun c hc c' hc' hcc ↦
    hUd.elim_set hc hc' (y c) (hy c hc) (by
      rw [show y c = y c' from congrArg Prod.fst hcc]
      exact hy c' hc')
  have hdisj : Disjoint ((fun c ↦ (x c, y c)) '' C) ((fun c ↦ (y c, x c)) '' C) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', hcc⟩
    obtain rfl := hUd.elim_set hc' hc (y c') (hy c' hc') (by
      rw [show y c' = x c from congrArg Prod.fst hcc]
      exact hx c hc)
    exact hxy c' hc (congrArg Prod.snd hcc)
  calc 2 * C.ncard = ((fun c ↦ (x c, y c)) '' C ∪ (fun c ↦ (y c, x c)) '' C).ncard := by
        rw [ncard_union_eq hdisj (hC.image _) (hC.image _), hx'.ncard_image, hy'.ncard_image,
          two_mul]
    _ ≤ _ := by
        refine ncard_le_ncard (union_subset ?_ ?_) hfin
        · exact image_subset_iff.2 fun c hc ↦ ⟨hxy c hc, h c hc⟩
        · exact image_subset_iff.2 fun c hc ↦ ⟨(hxy c hc).symm, (h c hc).symm⟩

end TauCeti
