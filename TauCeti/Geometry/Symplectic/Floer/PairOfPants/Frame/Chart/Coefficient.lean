/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ParametrizedChart
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# The coefficients of the Floer equation in exponential charts along a pair of pants

Let `(M, σ)` be a closed manifold with a nondegenerate two-form and a Riemannian metric, and let
`u : S → M` be a map of the pair of pants `S = ℂ ∖ {0, 1}` which converges along the ends, with a
frame `F z : W ≃ T_{u z} M` along `u`. In the exponential charts `Φ z y = exp_{u z} (F z y)` the
maps near `u` are the maps `z ↦ Φ z (ξ z)` for the small functions `ξ : S → W`, and the Floer
equation of a perturbation datum `(J, K)` has the coefficients

* `A(z, y) = (dΦ_z(y))⁻¹ ∘ J(z, Φ z y) ∘ dΦ_z(y)`, the almost complex structure in the chart, and
* `G(z, y) = (dΦ_z(y))⁻¹ (∂_s Φ - X_{K_s} + J (∂_t Φ - X_{K_t}))(z)`, the Floer operator of the map
  `w ↦ Φ w y` in the chart.

For the nonlinear Floer operator to be differentiable on Sobolev spaces with cylindrical ends, the
derivatives of these coefficients in `y` must be bounded uniformly in `z`, although `S` is not
compact. This file proves the bounds
(`TauCeti.Floer.IsPairOfPantsFrame.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`): for
data of class `C^m` in `J` and `C^{m+1}` in `K` and `F`, which on each end are the end data of a
Hamiltonian `H_q` and structures `J_q(t)`, and a frame which on each end is `Θ_q(t)(u)`, there are
one radius `r` and one constant `C` with

`‖D_y^k A(z, y)‖ ≤ C` and `‖ρ(z)^{-1/2} D_y^k G(z, y)‖ ≤ C` for all `z ∈ S`, `‖y‖ < r`, `k ≤ m`,

where `ρ` is the cylindrical weight, whose metric `ρ |dz|²` has cylindrical ends. The factor
`ρ^{-1/2}` is the one relating the coordinate `z` of the plane to the cylindrical coordinates.

## The proof

Over a truncation of `S`, which is compact, the bounds are those of continuous functions on a
compact set. On an end the points `z` leave every compact set, but the chart does not: near
`z = φ_q(s, t)` it is `Φ w = Ψ (t(w), u(w))` for the family `Ψ (t, x) y = exp_x (Θ_q(t)(x) y)` over
`ℝ × M`. As `u` converges with its first derivatives, the points `(t, u)` and the rescaled
derivatives of `w ↦ (t(w), u(w))` stay in a compact set of the tangent bundle of `ℝ × M`, and
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_chart_le` bounds the
coefficients over it.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5, on the uniform quadratic estimates for the operator in exponential charts.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995), on the operator in exponential charts along surfaces with cylindrical ends.
* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775-813.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti.Manifold TauCeti.ThricePuncturedSphere
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-! ### Exponential charts in a family of frames -/

section Exp

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The exponential chart along a map in a frame is regular at the points where the frame is regular
and the vector is in the domain of the exponential map. -/
private theorem contMDiffAt_riemannianExpChart {b : N → M} {τ : ∀ p, W →L[ℝ] TangentSpace I (b p)}
    {n : ℕ∞} {p : N} {y : W}
    (h : ∀ v, ContMDiffAt IN I.tangent n (fun q ↦ (⟨b q, τ q v⟩ : TangentBundle I M)) p)
    (hy : τ p y ∈ expDomain I M (b p)) :
    ContMDiffAt (IN.prod 𝓘(ℝ, W)) I n (uncurry (riemannianExpChart I b τ)) (p, y) := by
  have he : ContMDiffAt I.tangent I n
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) ⟨b p, τ p y⟩ :=
    ((contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hy)).of_le (mod_cast le_top)
  refine (he.comp (p, y) (contMDiffAt_uncurry_of_forall_apply h y)).congr_of_eventuallyEq
    (.of_forall fun q ↦ ?_)
  simp only [uncurry, riemannianExpChart_def, comp_apply]

omit [FiniteDimensional ℝ W] in
/-- A uniform radius for exponential charts in bounded frames, on which the charts are injective,
and on whose closed ball they are still defined and immersive. -/
private theorem exists_radius [CompactSpace M] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧
      ∀ x, ∀ T : W ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
        InjOn (fun y ↦ riemannianExp I M x (T y)) (Metric.ball 0 r) ∧
        (∀ y ∈ Metric.closedBall 0 r, T y ∈ expDomain I M x ∧
          (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible) ∧
        ∀ x', (x, x') ∈ D → ∃ y ∈ Metric.ball 0 r, riemannianExp I M x (T y) = x' := by
  obtain ⟨r, hr, D, hD, hdiag, h⟩ :=
    (isCompact_univ (X := M)).exists_pos_forall_injOn_riemannianExp_frame (I := I) W ha (2 * |b|)
  have hb (v : W) : b * ‖v‖ ≤ |b| * ‖v‖ := by gcongr; exact le_abs_self b
  have hb' (v : W) : 0 ≤ |b| * ‖v‖ := by positivity
  refine ⟨r, hr, D, hD, fun x ↦ hdiag x (mem_univ x), fun x T hT ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := h x (mem_univ x) T fun v ↦
    ⟨(hT v).1, by linarith [(hT v).2, hb v, hb' v]⟩
  refine ⟨h1, fun y hy ↦ ?_, h3⟩
  -- The frame `2 T` satisfies the bounds too, and takes at `y / 2` the value `T y`.
  let T₂ : W ≃L[ℝ] TangentSpace I x :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).trans T
  have hT₂ (v : W) : T₂ v = (2 : ℝ) • T v := T.map_smul (2 : ℝ) v
  obtain ⟨-, h2, -⟩ := h x (mem_univ x) T₂ fun v ↦ by
    rw [hT₂, norm_smul, Real.norm_ofNat]
    have := mul_nonneg ha.le (norm_nonneg v)
    exact ⟨by linarith [(hT v).1], by linarith [(hT v).2, hb v]⟩
  have hy₂ : T₂ ((2 : ℝ)⁻¹ • y) = T y := by rw [hT₂, map_smul, smul_inv_smul₀ two_ne_zero]
  obtain ⟨hdom, hinv, -⟩ := h2 ((2 : ℝ)⁻¹ • y) (by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hy])
  have hd₂ := (hasMFDerivAt_riemannianExp_comp_continuousLinearMap
    (T₂ : W →L[ℝ] TangentSpace I x) hdom).mfderiv
  rw [hy₂] at hdom
  have hd := (hasMFDerivAt_riemannianExp_comp_continuousLinearMap
    (T : W →L[ℝ] TangentSpace I x) hdom).mfderiv
  simp only [ContinuousLinearEquiv.coe_coe] at hd hd₂
  rw [hd₂] at hinv
  have hinv' := (ContinuousLinearMap.isInvertible_comp_equiv (e := T₂)).1 hinv
  rw [hy₂] at hinv'
  rw [hd]
  exact ⟨hdom, hinv'.comp ContinuousLinearMap.isInvertible_equiv⟩

end Exp

/-! ### Coefficients in frames over a cylinder -/

section Cylinder

/-- The perturbation `h(t) dt` of a cylinder, over the parameters `(t, x)` in `ℝ × M`. -/
private def endForm (h : ℝ → M → ℝ) (p : ℝ × M) (x : M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
  h p.1 x • ContinuousLinearMap.fst ℝ ℝ E

private theorem contMDiff_endForm [IsManifold I 1 M] {h : ℝ → M → ℝ} {n : ℕ∞}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry h)) :
    ContMDiff ((𝓘(ℝ, ℝ).prod I).tangent.prod I) 𝓘(ℝ) n
      (fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) × M ↦
        endForm (I := I) h p.1.proj p.2 p.1.snd) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ).tangent n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦
        (⟨p.proj.1, p.snd.1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_fst.comp contMDiff_equivTangentBundleProd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ) n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦ p.snd.1 :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp h1
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ) n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦ p.proj.1 :=
    contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ).prod I)))
  exact (hh.comp ((h3.comp contMDiff_fst).prodMk contMDiff_snd)).mul (h2.comp contMDiff_fst)

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M] [T2Space M]

/-- Bounded velocities `(α, v)` over a compact set of points `(t, x)` of `ℝ × M` form a relatively
compact set of the tangent bundle of `ℝ × M`. -/
private theorem isCompact_velocities {𝒦 : Set (ℝ × M)} (h𝒦 : IsCompact 𝒦) (B : ℝ) :
    IsCompact {ζ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) | ζ.proj ∈ 𝒦 ∧ |ζ.snd.1| ≤ 1 ∧
      ‖(⟨ζ.proj.2, ζ.snd.2⟩ : TangentBundle I M).snd‖ ≤ B} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let g (q : (ℝ × ℝ) × TangentBundle I M) : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) :=
    (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm (⟨q.1.1, q.1.2⟩, q.2)
  have hg : Continuous g :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp continuous_fst).prodMk
        continuous_snd)
  have hc := ((((h𝒦.image continuous_fst).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod
    (isCompact_setOf_norm_le_bundle (F := E) (V := fun x : M ↦ TangentSpace I x)
      (r := fun _ ↦ B) continuous_const)).inter_right
    (h𝒦.isClosed.preimage ((continuous_fst.comp continuous_fst).prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
        continuous_snd)))).image hg
  convert hc using 1
  ext ζ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((ζ.proj.1, ζ.snd.1), ⟨ζ.proj.2, ζ.snd.2⟩),
      ⟨⟨⟨mem_image_of_mem _ h1, abs_le.1 h2⟩, h3⟩, h1⟩, rfl⟩
  · rintro ⟨q, ⟨⟨⟨-, h2⟩, h3⟩, h1⟩, rfl⟩
    exact ⟨h1, abs_le.2 h2, h3⟩

variable [FiniteDimensional ℝ W] [I.Boundaryless] {σ : SmoothTwoForm I M} {m : ℕ}

/-- **Uniform coefficients in frames read off a cylinder.** Let `Θ t x : W → T_x M` be frames
which are regular over a compact set `𝒦` of points `(t, x)`. The coefficients of the Floer equation
in the exponential chart along `u` in the frame `Θ (ψ₂ w) (u w)`, for a coordinate `ψ` and for data
which are `j_t` and `h_t dt` in this coordinate, are bounded in terms of `𝒦` and of a bound on the
rescaled derivatives of `ψ₂` and `u`. -/
private theorem exists_forall_cylinder_coeff_le (hσ : σ.IsNondegenerate) {R B : ℝ}
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {𝒦 : Set (ℝ × M)} (h𝒦 : IsCompact 𝒦)
    (hΘ : ∀ p ∈ 𝒦, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p)
    (hR : ∀ p ∈ 𝒦, ∀ y ∈ Metric.closedBall (0 : W) R, Θ p.1 p.2 y ∈ expDomain I M p.2 ∧
      (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M p.2 (Θ p.1 p.2 y)) y).IsInvertible)
    {j : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2)))
    {h : ℝ → M → ℝ} (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry h)) :
    ∃ C, ∀ (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (Ks Kt : ℝ × ℝ → M → ℝ)
      (u : ℝ × ℝ → M) (F : ∀ z, W →L[ℝ] TangentSpace I (u z)) (ψ : ℝ × ℝ → ℝ × ℝ)
      (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (z : ℝ × ℝ) (r : ℝ) (y : W),
      HasFDerivAt ψ L z → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      (∀ᶠ w in 𝓝 z, ∀ v, F w v = Θ (ψ w).2 (u w) v) → J z = j (ψ z).2 →
      (∀ x, Ks z x = h (ψ z).2 x * (L stdComplexLineReal).2) →
      (∀ x, Kt z x = h (ψ z).2 x * (L stdComplexLineImag).2) → ((ψ z).2, u z) ∈ 𝒦 →
      (∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        |r * (L v).2| ≤ 1 ∧ ‖r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v‖ ≤ B) →
      y ∈ Metric.closedBall 0 R → let Φ := riemannianExpChart I u F
      ∀ k : ℕ, k ≤ m →
        ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
          J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ k (fun y ↦ r • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
          (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  let Ψ : ℝ × M → W → M := riemannianExpChart I Prod.snd fun p ↦ Θ p.1 p.2
  have hΨ (p : ℝ × M) : Ψ p = fun y ↦ riemannianExp I M p.2 (Θ p.1 p.2 y) :=
    funext (riemannianExpChart_def p)
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_chart_le (IN := 𝓘(ℝ, ℝ).prod I) (m := m)
    (Ψ := Ψ) (j := fun p ↦ j p.1) (κ := endForm h)
    ((isCompact_velocities h𝒦 B).prod (isCompact_closedBall (0 : W) R))
    (fun q hq ↦ contMDiffAt_riemannianExpChart (n := (m + 1 : ℕ)) (mod_cast hΘ _ hq.1.1)
      (hR _ hq.1.1 _ hq.2).1)
    (fun q hq ↦ by rw [hΨ]; exact (hR _ hq.1.1 _ hq.2).2)
    (fun _ _ ↦ hj.contMDiffAt.comp _
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    fun _ _ ↦ (contMDiff_endForm (n := (m + 1 : ℕ)) (mod_cast hh)).contMDiffAt
  refine ⟨C, fun J Ks Kt u F ψ L z r y hψ hu hF hJ hKs hKt hz hv hy ↦ ?_⟩
  intro Φ
  have hc := (hψ.snd.hasMFDerivAt).prodMk hu.hasMFDerivAt
  have hd (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) (fun w ↦ ((ψ w).2, u w)) z v =
      ((L v).2, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v) := congr($(hc.mfderiv) v)
  refine hC J Ks Kt Φ z (fun w ↦ ((ψ w).2, u w)) r y hc.mdifferentiableAt ?_ hJ (fun x ↦ ?_)
    (fun x ↦ ?_) fun v hve ↦ ⟨⟨hz, ?_⟩, hy⟩
  · filter_upwards [hF] with w hw
    funext y
    rw [hΨ]
    exact (riemannianExpChart_def w y).trans (congrArg _ (hw y))
  · rw [hd]; exact hKs x
  · rw [hd]; exact hKt x
  · dsimp only
    rw [hd]
    exact hv v hve

end Cylinder

/-! ### Compactness of the ends -/

section End

variable [IsManifold I ∞ M] [FiniteDimensional ℝ W] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- The points near which a family of frames is regular form a neighbourhood. -/
private theorem eventually_contMDiffAt_frame {m : ℕ} {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x}
    {p : ℝ × M} (hΘ : ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) :
    ∀ᶠ p' in 𝓝 p, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p' := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le (n := ∞) (mod_cast le_top)
  have h := contMDiffAt_hom_trivial_of_forall_apply (IB := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (f := Prod.snd) (φ := fun q : ℝ × M ↦ Θ q.1 q.2) hΘ
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h] with p' hp' v
  exact hp'.clm_bundle_apply (E₁ := Trivial M W)
    (Bundle.Trivial.contMDiffAt_mk_iff.2 ⟨contMDiffAt_snd, contMDiffAt_const (c := v)⟩)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Along an end on which `u` converges with its first derivatives, the points `(t, u)` lie in a
compact set of points at which the frame `Θ` is regular, and the derivatives of `u` are bounded. -/
private theorem exists_isCompact_eventually_mem {m : ℕ}
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ℝ → M} {w : ℝ × ℝ → M}
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) (t, x t))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x t), Tendsto
      (fun ζ ↦ (⟨w ζ, mfderiv 𝓘(ℝ, ℝ × ℝ) I w ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, η⟩)) :
    ∃ 𝒞 : Set (ℝ × M), IsCompact 𝒞 ∧ (∀ p ∈ 𝒞, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) ∧
      ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, (t, w (s, t)) ∈ 𝒞 ∧
        ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t) v‖ ≤ B := by
  refine isCompact_Icc.induction_on (p := fun A ↦ ∃ 𝒞 : Set (ℝ × M), IsCompact 𝒞 ∧
    (∀ p ∈ 𝒞, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) ∧
      ∃ B, ∀ᶠ s in atTop, ∀ t ∈ A, (t, w (s, t)) ∈ 𝒞 ∧
        ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t) v‖ ≤ B) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, by simp, 0, by simp⟩
  · rintro A A' hA ⟨𝒞, h𝒞, hr, B, hB⟩
    exact ⟨𝒞, h𝒞, hr, B, hB.mono fun s hs t ht ↦ hs t (hA ht)⟩
  · rintro A A' ⟨𝒞, h𝒞, hr, B, hB⟩ ⟨𝒞', h𝒞', hr', B', hB'⟩
    refine ⟨𝒞 ∪ 𝒞', h𝒞.union h𝒞', fun p hp ↦ hp.elim (hr p) (hr' p), max B B', ?_⟩
    filter_upwards [hB, hB'] with s hs hs' t ht
    rcases ht with ht | ht
    · exact ⟨Or.inl (hs t ht).1, fun v hv ↦ ((hs t ht).2 v hv).trans (le_max_left _ _)⟩
    · exact ⟨Or.inr (hs' t ht).1, fun v hv ↦ ((hs' t ht).2 v hv).trans (le_max_right _ _)⟩
  · intro t ht
    obtain ⟨𝒞, h𝒞t, hsub, h𝒞⟩ :=
      LocallyCompactSpace.local_compact_nhds _ _ (eventually_contMDiffAt_frame (hΘ t ht))
    choose η hη using hw t ht
    have hpos : Tendsto (fun ζ : ℝ × ℝ ↦ (ζ.2, w ζ)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (t, x t)) :=
      ((tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        (((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp (hη 0))
    have hn (v : ℝ × ℝ) : ∀ᶠ ζ in atTop ×ˢ 𝓝[Icc 0 1] t,
        ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w ζ v‖ < ‖η v‖ + 1 :=
      (((TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).tendsto _).comp
        (hη v)).eventually_lt_const (lt_add_one _)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hpos.eventually h𝒞t).and
      ((hn stdComplexLineReal).and (hn stdComplexLineImag)))
    refine ⟨{t | Q t}, hQ, 𝒞, h𝒞, hsub,
      max (‖η stdComplexLineReal‖ + 1) (‖η stdComplexLineImag‖ + 1), hP.mono fun s hs t' ht' ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hPQ hs ht'
    refine ⟨h1, ?_⟩
    rintro v (rfl | rfl)
    · exact h2.le.trans (le_max_left _ _)
    · exact h3.le.trans (le_max_right _ _)

omit [CompactSpace M] [FiniteDimensional ℝ W] in
/-- The points of a compact set at which a regular family of maps satisfies norm bounds form a
compact set. -/
private theorem isCompact_inter_norm_bounds {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x}
    {𝒞 : Set (ℝ × M)} (h𝒞 : IsCompact 𝒞) (hΘ : ∀ p ∈ 𝒞, ∀ v, ContinuousAt
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) (a b : ℝ) :
    IsCompact {p ∈ 𝒞 | ∀ v, a * ‖v‖ ≤ ‖Θ p.1 p.2 v‖ ∧ ‖Θ p.1 p.2 v‖ ≤ b * ‖v‖} := by
  have hc (v : W) : ContinuousOn (fun p : ℝ × M ↦ ‖Θ p.1 p.2 v‖) 𝒞 := fun p hp ↦
    ((TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).continuousAt.comp
      (hΘ p hp v)).continuousWithinAt
  have hcl (v : W) := (hc v).preimage_isClosed_of_isClosed h𝒞.isClosed
    (isClosed_Icc (a := a * ‖v‖) (b := b * ‖v‖))
  refine h𝒞.of_isClosed_subset (s := 𝒞) ?_ (sep_subset _ _)
  convert isClosed_iInter hcl using 1
  ext p
  simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_Icc]
  exact ⟨fun h v ↦ ⟨h.1, h.2 v⟩, fun h ↦ ⟨(h 0).1, fun v ↦ (h v).2⟩⟩

end End

/-! ### The end chart -/

/-- A local inverse of the positive end chart. -/
private theorem exists_localInverse_positiveEndChart (q : Puncture) (ζ : ℝ × ℝ) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (positiveEndChart q ζ) = ζ ∧
      (∀ᶠ w in 𝓝 (positiveEndChart q ζ), positiveEndChart q (ψ w) = w) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ L (positiveEndChart q ζ) ∧
        (∀ e, fderiv ℝ (positiveEndChart q) ζ (L e) = e) ∧
        ∀ e ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          |(L e).1| ≤ (positiveEndChartScale q ζ)⁻¹ ∧
            |(L e).2| ≤ (positiveEndChartScale q ζ)⁻¹ := by
  set A := fderiv ℝ (positiveEndChart q) ζ with hA
  set r := positiveEndChartScale q ζ
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  let e := A.toContinuousLinearEquivOfDetNeZero (det_fderiv_positiveEndChart_pos q ζ).ne'
  have hφ : HasStrictFDerivAt (positiveEndChart q) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) ζ :=
    (contDiff_positiveEndChart q 1).contDiffAt.hasStrictFDerivAt
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).hasFDerivAt one_ne_zero
  have he (v : ℝ × ℝ) : A (e.symm v) = v := e.apply_symm_apply v
  refine ⟨hφ.localInverse _ _ _, hφ.localInverse_apply_image, hφ.eventually_right_inverse,
    e.symm, hφ.to_localInverse.hasFDerivAt, he, fun v hv ↦ ?_⟩
  -- In coordinates, `A (v₁, v₂) = (a v₁ - b v₂, b v₁ + a v₂)` with `a² + b² = r²`.
  have hs := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have h01 := fderiv_positiveEndChart_apply_zero_one q ζ
  have ha := abs_fst_fderiv_positiveEndChart_le q ζ
  have hb := abs_snd_fderiv_positiveEndChart_le q ζ
  rw [← hA] at hs h01 ha hb
  set c := A (1, 0)
  have h := he v
  set w := e.symm v
  have hw : A w = w.1 • c + w.2 • (-c.2, c.1) := by
    rw [← h01, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hw] at h
  have h1 : r ^ 2 * w.1 = c.1 * v.1 + c.2 * v.2 := by
    rw [hs, ← h]; simp; ring
  have h2 : r ^ 2 * w.2 = c.1 * v.2 - c.2 * v.1 := by
    rw [hs, ← h]; simp; ring
  have key {x y : ℝ} (hxy : r ^ 2 * x = y) (hy : |y| ≤ r) : |x| ≤ r⁻¹ := by
    rw [← hxy, abs_mul, abs_of_pos (by positivity)] at hy
    rw [← one_div, le_div_iff₀ hr]
    nlinarith
  rcases hv with rfl | rfl
  · exact ⟨key h1 (by simpa using ha), key h2 (by simpa using hb)⟩
  · exact ⟨key h1 (by simpa using hb), key h2 (by simpa using ha)⟩

omit [TopologicalSpace M] in
/-- The components of a perturbation which is `h(t) dt` in the positive end chart are the multiples
of `h` by the derivatives of the angular coordinate. -/
private theorem perturbation_eq_mul_snd {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
    {q : Puncture} (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) {w e : ℝ × ℝ}
    (he : fderiv ℝ (positiveEndChart q) ζ w = e) (x : M) :
    e.1 * K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x 1 +
        e.2 * K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x Complex.I =
      positiveEndHamiltonian H q ζ.2 x * w.2 := by
  have hs := perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ x
  have ht := perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ x
  rw [perturbationPullback_apply, stdComplexLineReal_eq] at hs
  rw [perturbationPullback_apply, stdComplexLineImag_eq] at ht
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by simp
  rw [← he, hw, map_add, map_smul, map_smul, ← ht]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination w.1 * hs

/-- The reciprocal of the root of the cylindrical weight undoes the conformal scale of an end. -/
private theorem inv_sqrt_cylindricalWeight_mul_inv_scale_le (q : Puncture) (ζ : ℝ × ℝ) :
    (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * (positiveEndChartScale q ζ)⁻¹ ≤ 1 := by
  have hρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  have h := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  have hn : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  rw [inv_mul_le_one₀ hρ, positiveEndChartScale_apply, mul_inv]
  refine le_trans (mul_le_of_le_one_left (inv_nonneg.2 hn.le) (inv_le_one_of_one_le₀ ?_)) h
  linarith [Real.two_le_pi]

/-- An injective linear map, bounded below, between spaces of the same finite dimension, is an
equivalence. -/
private theorem exists_continuousLinearEquiv_of_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    (h : Module.finrank ℝ W = Module.finrank ℝ V) {a : ℝ} (ha : 0 < a) {Θ : W →L[ℝ] V}
    (hΘ : ∀ v, a * ‖v‖ ≤ ‖Θ v‖) : ∃ T : W ≃L[ℝ] V, ∀ v, T v = Θ v := by
  have hinj : Injective (Θ : W →ₗ[ℝ] V) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    have h1 := hΘ v
    rw [show Θ v = 0 from hv, norm_zero] at h1
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 ha)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj h).toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- Rescaled by the cylindrical weight, the derivatives of a map on the pair of pants are bounded by
its derivatives in the positive end chart. -/
private theorem velocity_bounds [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {u : ℝ × ℝ → M} {q : Puncture} {ζ e w : ℝ × ℝ} {B : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ))
    (hw : fderiv ℝ (positiveEndChart q) ζ w = e)
    (hle : |w.1| ≤ (positiveEndChartScale q ζ)⁻¹ ∧ |w.2| ≤ (positiveEndChartScale q ζ)⁻¹)
    (hs : ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ stdComplexLineReal‖ ≤ B)
    (ht : ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ stdComplexLineImag‖ ≤ B) :
    |(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * w.2| ≤ 1 ∧
      ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ) e‖ ≤ B + B := by
  set r := (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹
  have hr : 0 < r := inv_pos.2 (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)
  have key {c : ℝ} (hc : |c| ≤ (positiveEndChartScale q ζ)⁻¹) : |r * c| ≤ 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hc hr.le).trans
      (inv_sqrt_cylindricalWeight_mul_inv_scale_le q ζ)
  refine ⟨key hle.2, ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ)).comp (fderiv ℝ (positiveEndChart q) ζ) :=
    (hu.hasMFDerivAt.comp ζ ((contDiff_positiveEndChart q 1).differentiable
      one_ne_zero ζ).hasFDerivAt.hasMFDerivAt).mfderiv
  have hsplit : r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ) e =
      (r * w.1) • mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ stdComplexLineReal +
        (r * w.2) • mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ stdComplexLineImag := by
    let A : ℝ × ℝ →L[ℝ] TangentSpace I (u (positiveEndChart q ζ)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ
    have hA : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ) e = A w :=
      (congrArg _ hw.symm).trans congr($(hd.symm) w)
    have hw' : w = w.1 • stdComplexLineReal + w.2 • stdComplexLineImag := by
      simp [stdComplexLineReal_eq, stdComplexLineImag_eq]
    calc r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ) e
        = r • A (w.1 • stdComplexLineReal + w.2 • stdComplexLineImag) := by rw [hA, ← hw']
      _ = (r * w.1) • A stdComplexLineReal + (r * w.2) • A stdComplexLineImag := by
        simp only [map_add, map_smul, smul_add, mul_smul]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (key hle.1)).trans hs
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (key hle.2)).trans ht

/-- The coordinate directions of the plane over the truncated pair of pants, rescaled by the
cylindrical weight, lie in a compact set of tangent vectors at points of the pair of pants. -/
private theorem exists_isCompact_rescaled (T : ℝ) :
    ∃ 𝒮 : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), IsCompact 𝒮 ∧
      (∀ p ∈ 𝒮, p.proj ∈ thricePuncturedSphereReal) ∧
      ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T,
        ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          (⟨z, (√(cylindricalWeight z))⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ 𝒮 := by
  have hT := preimage_truncation_subset_thricePuncturedSphereReal T
  let g (p : (ℝ × ℝ) × (ℝ × ℝ)) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (p.1, (√(cylindricalWeight p.1))⁻¹ • p.2)
  have hw : ContinuousOn (fun z ↦ (√(cylindricalWeight z))⁻¹)
      (Complex.equivRealProdCLM.symm ⁻¹' truncation T) := by
    simpa only [Real.sqrt_inv] using (continuousOn_inv_cylindricalWeight.mono hT).sqrt
  have hg : ContinuousOn g ((Complex.equivRealProdCLM.symm ⁻¹' truncation T) ×ˢ
      {stdComplexLineReal, stdComplexLineImag}) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((hw.comp continuousOn_fst fun _ h ↦ (mem_prod.1 h).1).smul
        continuousOn_snd))
  refine ⟨_, ((isCompact_preimage_truncation T).prod
    (toFinite {stdComplexLineReal, stdComplexLineImag}).isCompact).image_of_continuousOn hg, ?_,
    fun z hz v hv ↦ ⟨(z, v), ⟨hz, hv⟩, rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hT hp.1

/-- A one-form with values in functions on `M`, over the points of the plane. -/
private def planeForm (K : ℂ → M → ℂ →L[ℝ] ℝ) (z : ℝ × ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) z →L[ℝ] ℝ :=
  (K (Complex.equivRealProdCLM.symm z) x).comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

/-- A one-form whose components are regular functions on the plane times `M` is a regular function
of the tangent vectors of the plane and the points of `M`. -/
private theorem contMDiffAt_planeForm {n : ℕ∞} {q : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M}
    (hK : ∀ v : ℂ, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (q.1.proj, q.2)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).tangent.prod I) 𝓘(ℝ) n
      (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M ↦ planeForm K p.1.proj p.2 p.1.snd) q := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2) (q.1.proj, q.2) :=
    contMDiffAt_clm_apply.2 hK
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ).tangent 𝓘(ℝ, ℝ × ℝ) n
      fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ p.snd :=
    contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
  exact (h1.comp q (((contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ × ℝ))).contMDiffAt.comp q
    contMDiffAt_fst).prodMk contMDiffAt_snd)).clm_apply
    ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp h2).contMDiffAt.comp q
      contMDiffAt_fst)

/-! ### The bounds on the ends and on the truncated pair of pants -/

section Bounds

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ W]
  {σ : SmoothTwoForm I M} {u : ℝ × ℝ → M} {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {m : ℕ} {a b R : ℝ}

variable (σ F J K m) in
/-- The bound of the main theorem at a point `z` and a vector `y`. -/
private def CoeffLE (C : ℝ) (z : ℝ × ℝ) (y : W) : Prop :=
  let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
  ∀ k : ℕ, k ≤ m →
    ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
      J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
    ‖iteratedFDeriv ℝ k (fun y ↦ (√(cylindricalWeight z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
      (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (fun w ↦ Φ w y) z)) y‖ ≤ C

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
private theorem CoeffLE.mono {C C' : ℝ} {z : ℝ × ℝ} {y : W} (h : CoeffLE σ F J K m C z y)
    (hC : C ≤ C') : CoeffLE σ F J K m C' z y := fun k hk ↦
  ⟨(h k hk).1.trans hC, (h k hk).2.trans hC⟩

/-- The bounds far out on an end. -/
private theorem exists_forall_end_coeffLE (hσ : σ.IsNondegenerate) (ha : 0 < a)
    (hF : ∀ z ∈ thricePuncturedSphereReal, ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖)
    (hR : ∀ x : M, ∀ T : W ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
      ∀ y ∈ Metric.closedBall 0 R, T y ∈ expDomain I M x ∧
        (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible)
    (hus : ∀ z ∈ thricePuncturedSphereReal, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    {T₀ : ℝ} {q : Puncture} {H : Puncture → ℝ → M → ℝ} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry (H q)))
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {j : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2)))
    (hJj : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = j t x)
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ℝ → M}
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M)) (t, x t))
    (hFΘ : ∀ s t, T₀ ≤ s → ∀ v, F (positiveEndChart q (s, t)) v =
      Θ t (u (positiveEndChart q (s, t))) v)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x t), Tendsto
      (fun ζ ↦ (⟨u (positiveEndChart q ζ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, η⟩)) :
    ∃ T C, ∀ ζ : ℝ × ℝ, T < ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ∀ y ∈ Metric.closedBall 0 R,
      CoeffLE σ F J K m C (positiveEndChart q ζ) y := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨𝒞, h𝒞, hΘ𝒞, B, hB⟩ := exists_isCompact_eventually_mem (w := u ∘ positiveEndChart q) hΘ hu
  -- The points of `𝒞` at which `Θ` satisfies the bounds of the frame.
  have h𝒦 := isCompact_inter_norm_bounds h𝒞 (fun p hp v ↦ (hΘ𝒞 p hp v).continuousAt) a b
  have hinj (p : ℝ × M) (h : ∀ v, a * ‖v‖ ≤ ‖Θ p.1 p.2 v‖ ∧ ‖Θ p.1 p.2 v‖ ≤ b * ‖v‖) :
      ∃ T : W ≃L[ℝ] TangentSpace I p.2, ∀ v, T v = Θ p.1 p.2 v :=
    exists_continuousLinearEquiv_of_le (V := TangentSpace I p.2)
      (show Module.finrank ℝ W = Module.finrank ℝ E from (F 0).toLinearEquiv.finrank_eq) ha
      fun v ↦ (h v).1
  obtain ⟨C, hC⟩ := exists_forall_cylinder_coeff_le (B := B + B) (R := R) hσ h𝒦
    (fun p hp ↦ hΘ𝒞 p hp.1) (fun p hp y hy ↦ by
      obtain ⟨T, hT⟩ := hinj p hp.2
      have he : (fun y ↦ riemannianExp I M p.2 (T y)) =
        fun y ↦ riemannianExp I M p.2 (Θ p.1 p.2 y) := funext fun y ↦ congrArg _ (hT y)
      have h := hR p.2 T (fun v ↦ by simpa only [hT] using hp.2 v) y hy
      rwa [he, hT] at h) hj (contMDiff_uncurry_positiveEndHamiltonian hHs)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop (max T₀ 0)))
  refine ⟨T, C, fun ζ hζ hζt y hy ↦ ?_⟩
  obtain ⟨hmem, hder⟩ := (hT ζ.1 hζ.le).1 ζ.2 hζt
  have hT₀ : T₀ < ζ.1 := ((le_max_left _ _).trans (hT T le_rfl).2).trans_lt hζ
  have hS : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (((le_max_right _ _).trans (hT T le_rfl).2).trans_lt hζ)
  obtain ⟨ψ, hψζ, hψ, L, hL, hAL, hLe⟩ := exists_localInverse_positiveEndChart q ζ
  have hJz : J (positiveEndChart q ζ) = j ζ.2 := funext fun x ↦ hJj ζ.1 ζ.2 x hT₀.le
  have hK (e : ℝ × ℝ) (x : M) := perturbation_eq_mul_snd hKH hH hT₀.le (hAL e) x
  refine hC J _ _ u (fun z ↦ F z) ψ L _ _ y hL (hus _ hS) ?_ (by rw [hJz, hψζ]) (fun x ↦ ?_)
    (fun x ↦ ?_) ?_ (fun v hv ↦ ?_) hy
  · have h1 : ∀ᶠ w in 𝓝 (positiveEndChart q ζ), T₀ < (ψ w).1 :=
      (continuous_fst.continuousAt.comp hL.continuousAt).eventually_const_lt
        (by simpa [hψζ] using hT₀)
    filter_upwards [h1, hψ] with w hw hψw v
    have := hFΘ (ψ w).1 (ψ w).2 hw.le v
    rwa [Prod.mk.eta, hψw] at this
  · simpa [hψζ] using hK stdComplexLineReal x
  · simpa [hψζ] using hK stdComplexLineImag x
  · rw [hψζ]
    exact ⟨hmem, fun v ↦ (hFΘ ζ.1 ζ.2 hT₀.le v) ▸ hF _ hS v⟩
  · exact velocity_bounds (hus _ hS) (hAL v) (hLe v hv) (hder _ (Or.inl rfl)) (hder _ (Or.inr rfl))

omit [CompactSpace M] in
/-- The bounds on the truncated pair of pants. -/
private theorem exists_forall_truncation_coeffLE (hσ : σ.IsNondegenerate)
    (hR : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ Metric.closedBall 0 R,
      F z y ∈ expDomain I M (u z) ∧
        (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M (u z) (F z y)) y).IsInvertible)
    (hFm : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
      (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M)) z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2)) (z, x))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1)
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, x)) (T : ℝ) :
    ∃ C, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T, ∀ y ∈ Metric.closedBall 0 R,
      CoeffLE σ F J K m C z y := by
  let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
  have hΦ (z : ℝ × ℝ) : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) :=
    funext (riemannianExpChart_def z)
  obtain ⟨𝒮, h𝒮, hmem, h𝒮v⟩ := exists_isCompact_rescaled T
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_chart_le (IN := 𝓘(ℝ, ℝ × ℝ)) (m := m)
    (Ψ := Φ) (j := J) (κ := planeForm K)
    (h𝒮.prod (isCompact_closedBall (0 : W) R))
    (fun q hq ↦ contMDiffAt_riemannianExpChart (n := (m + 1 : ℕ))
      (mod_cast hFm _ (hmem _ hq.1)) (hR _ (hmem _ hq.1) _ hq.2).1)
    (fun q hq ↦ by rw [hΦ]; exact (hR _ (hmem _ hq.1) _ hq.2).2)
    (fun q hq ↦ hJ _ (hmem _ hq.1) _) fun q hq ↦
      contMDiffAt_planeForm fun v ↦ hK v _ (hmem _ hq.1) _
  · refine ⟨C, fun z hz y hy k hk ↦ hC J _ _ Φ z id _ y mdifferentiableAt_id
      (.of_forall fun _ ↦ rfl) rfl (fun x ↦ ?_) (fun x ↦ ?_) (fun v hv ↦ ⟨?_, hy⟩) k hk⟩
    · rw [mfderiv_id]
      exact congrArg (K (Complex.equivRealProdCLM.symm z) x)
        (by simp : (1 : ℂ) = Complex.equivRealProdCLM.symm stdComplexLineReal)
    · rw [mfderiv_id]
      exact congrArg (K (Complex.equivRealProdCLM.symm z) x)
        (by simp : Complex.I = Complex.equivRealProdCLM.symm stdComplexLineImag)
    · rw [mfderiv_id]
      exact h𝒮v z hz v hv

end Bounds

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm W} {u : ℝ × ℝ → M} {y : Puncture → M}
  {γ : ∀ q, Path (y q) (y q)} {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
  {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
  {H' : Puncture → ℝ → M → ℝ} {Jq : Puncture → ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {x : Puncture → ℝ → M} {Θ : Puncture → ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {m : ℕ}

/-- **Uniform coefficients of the Floer equation in exponential charts along a pair of pants.** Let
`F` be a frame with asymptotic frames along a map `u` of the pair of pants `S` into a closed
Riemannian manifold with a nondegenerate two-form `σ`. Let `J` be a `C^m` family of endomorphisms
of `TM` over `S`, and `K` a `C^{m+1}` one-form on `S` with values in functions on `M`. Suppose that
beyond a height `T₀` of every end `q`

* `K = H_q(t) dt` for a one-periodic Hamiltonian `H_q` of class `C^{m+1}`, and `J = J_q(t)` for a
  `C^m` family `J_q`;
* `F = Θ_q(t)(u)`, for a family of linear maps `Θ_q(t)(x) : W → T_x M` which is `C^{m+1}` at the
  points `(t, x_q(t))`, `t ∈ [0, 1]`;

and that `u` and its first derivatives converge along the end, `u` to `x_q(t)`. Then there are a
radius `r > 0`, an open neighbourhood `D` of the diagonal of `M` and a constant `C` such that, for
every `z ∈ S`, the exponential chart `Φ z y = exp_{u z} (F z y)` is injective on the ball of radius
`r`, takes every value `x` with `(u z, x) ∈ D`, has invertible derivatives there, and the structure
`J` and the Floer operator read in it, the latter rescaled by the cylindrical weight, have
derivatives in `y` of order at most `m` bounded by `C`. -/
theorem IsPairOfPantsFrame.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (hσ : σ.IsNondegenerate)
    (hFm : ∀ z ∈ thricePuncturedSphereReal, ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
      (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M)) z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2)) (z, x))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1)
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, x))
    (hH : ∀ q, Periodic (H' q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry (H' q)))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H' q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (Jq q p.1 p.2)))
    (hu : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x q t), Tendsto
      (fun ζ ↦ (⟨u (positiveEndChart q ζ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x q t, η⟩))
    (hΘ : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun p : ℝ × M ↦ (⟨p.2, Θ q p.1 p.2 v⟩ : TangentBundle I M)) (t, x q t))
    (hFΘ : ∀ q s t, T₀ ≤ s → ∀ v, F (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v) :
    let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
    ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧ ∃ C,
      ∀ z ∈ thricePuncturedSphereReal, InjOn (Φ z) (Metric.ball 0 r) ∧
        (∀ x, (u z, x) ∈ D → ∃ y ∈ Metric.ball 0 r, Φ z y = x) ∧
        ∀ y ∈ Metric.ball 0 r, F z y ∈ expDomain I M (u z) ∧
          (mfderiv 𝓘(ℝ, W) I (Φ z) y).IsInvertible ∧ ∀ k : ℕ, k ≤ m →
            ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
              J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
            ‖iteratedFDeriv ℝ k (fun y ↦ (√(cylindricalWeight z))⁻¹ •
              (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
                (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
                  (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  intro Φ
  have : FiniteDimensional ℝ W := (ρ .inf 0).symm.toLinearEquiv.finiteDimensional
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨a, ha, b, hab⟩ := hF.exists_pos_forall_norm_bounds
  obtain ⟨r, hr, D, hD, hdiag, h⟩ := exists_radius (I := I) (M := M) (W := W) ha b
  have hus (z) (hz : z ∈ thricePuncturedSphereReal) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (contMDiffAt_totalSpace_iff.1 (hFm z hz 0)).1.mdifferentiableAt (by simp)
  choose T C hC using fun q ↦ exists_forall_end_coeffLE (m := m) hσ ha hab
    (fun x T hT ↦ (h x T hT).2.1) hus (hH q) (hHs q) (hKH q) (hJq q) (hJe q) (hΘ q) (hFΘ q) (hu q)
  obtain ⟨T', hT'⟩ := (finite_range T).bddAbove
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨C₀, hC₀⟩ := exists_forall_truncation_coeffLE (m := m) hσ
    (fun z hz ↦ (h (u z) (F z) (hab z hz)).2.1) hFm hJ hK T'
  have key (z) (hz : z ∈ thricePuncturedSphereReal) (y : W) (hy : y ∈ Metric.closedBall 0 r) :
      CoeffLE σ F J K m (max C₀ C') z y := by
    rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart T' hz with hz | hz
    · exact (hC₀ z hz y hy).mono (le_max_left _ _)
    · obtain ⟨q, ζ, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hz
      exact (hC q ζ ((hT' (mem_range_self q)).trans_lt h1) (Ico_subset_Icc_self h2) y hy).mono
        ((hC' (mem_range_self q)).trans (le_max_right _ _))
  refine ⟨r, hr, D, hD, hdiag, max C₀ C', fun z hz ↦ ?_⟩
  have hΦ : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) := funext (riemannianExpChart_def z)
  obtain ⟨h1, h2, h3⟩ := h (u z) (F z) (hab z hz)
  rw [← hΦ] at h1 h2
  exact ⟨h1, fun x hx ↦ by simpa only [hΦ] using h3 x hx, fun y hy ↦
    ⟨(h2 y (Metric.ball_subset_closedBall hy)).1, (h2 y (Metric.ball_subset_closedBall hy)).2,
      key z hz y (Metric.ball_subset_closedBall hy)⟩⟩

end TauCeti.Floer
