/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.CylindricalEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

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
data of class `C^m` in `J` and `C^{m+1}` in `K` and `F`, where on each end `K` is `H_q(t) dt` for a
Hamiltonian `H_q`, and `J` and the frame are `J_q(t)` and `Θ_q(t)(u)` in the positive end chart,
there are one radius `r` and one constant `C` such that `A` and `ρ^{-1/2} G` are `C^m` in `y` and

`‖D_y^k A(z, y)‖ ≤ C` and `‖ρ(z)^{-1/2} D_y^k G(z, y)‖ ≤ C` for all `z ∈ S`, `‖y‖ < r`, `k ≤ m`,

where `ρ` is the cylindrical weight, whose metric `ρ |dz|²` has cylindrical ends. The factor
`ρ^{-1/2}` is the one relating the coordinate `z` of the plane to the cylindrical coordinates.

The positive end charts parametrise cylindrical ends for this weight
(`TauCeti.Floer.isCylindricalEndChart_positiveEndChart`), and the truncations of `S` are compact, so
the bounds are those of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`, for
domains with finitely many cylindrical ends.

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

open Bundle Filter Function Manifold Set TauCeti.Manifold TauCeti.ThricePuncturedSphere
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The ends of the pair of pants are cylindrical ends.** The positive end charts parametrise
cylindrical ends of the pair of pants with its cylindrical weight. -/
theorem isCylindricalEndChart_positiveEndChart (q : Puncture) :
    IsCylindricalEndChart thricePuncturedSphereReal cylindricalWeight (positiveEndChart q) where
  contDiff := contDiff_positiveEndChart q ∞
  mem _ hζ := positiveEndChart_mem_thricePuncturedSphereReal hζ
  exists_localInverse ζ _ := by
    obtain ⟨ψ, hψζ, hψ, L, hL, hLe⟩ := exists_localInverse_positiveEndChart q ζ
    have key {c : ℝ} (hc : |c| ≤ (positiveEndChartScale q ζ)⁻¹) :
        |(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * c| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (inv_sqrt_cylindricalWeight_mul_inv_positiveEndChartScale_le_one q ζ)
    exact ⟨ψ, hψζ, hψ, L, hL, fun e he ↦ ⟨key (hLe e he).1, key (hLe e he).2⟩⟩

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
Riemannian manifold with a nondegenerate two-form `σ`, and let `F` be of class `C^{m+1}` along `u`
at every point of `S`. Let `J` be a `C^m` family of endomorphisms of `TM` over `S`, and `K` a
`C^{m+1}` one-form on `S` with values in functions on `M`. Suppose that beyond a height `T₀` of
every end `q`

* in the end coordinates `ζ_q = s + i t` of `q` (`TauCeti.ThricePuncturedSphere.Puncture.endCoord`),
  `K = H_q(t) dt` for a one-periodic Hamiltonian `H_q`;
* in the positive end chart `φ'_q(s, t)`, `J = J_q(t)` for a family `J_q`, and `F = Θ_q(t)(u)` for
  a family of linear maps `Θ_q(t)(x) : W → T_x M` which is `C^{m+1}` at the points `(t, x_q(t))`,
  `t ∈ [0, 1]`;

and that, in the positive end chart, `u` and its first derivatives converge along the end, `u` to
`x_q(t)`. No regularity of `H_q` or `J_q` is assumed; it follows from that of `K` and `J`. There
are a radius `r > 0`, an open neighbourhood `D` of the diagonal of `M` and a constant `C` such
that, for every `z ∈ S`, the exponential chart `Φ z y = exp_{u z} (F z y)` is injective on the ball
of radius `r`, takes every value `x` with `(u z, x) ∈ D`, and has invertible derivatives there,
and the structure `J` and the Floer operator read in it, the latter rescaled by the cylindrical
weight, are `C^m` in `y` there with derivatives in `y` of order at most `m` bounded by `C`. -/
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
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H' q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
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
          (mfderiv 𝓘(ℝ, W) I (Φ z) y).IsInvertible ∧
          ContDiffAt ℝ m (fun y ↦ ((mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
            J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y : W →L[ℝ] W)) y ∧
          ContDiffAt ℝ m (fun y ↦ (√(cylindricalWeight z))⁻¹ •
            (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
              (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
                (fun w ↦ Φ w y) z)) y ∧ ∀ k : ℕ, k ≤ m →
            ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
              J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
            ‖iteratedFDeriv ℝ k (fun y ↦ (√(cylindricalWeight z))⁻¹ •
              (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
                (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
                  (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  have : FiniteDimensional ℝ W := (ρ .inf 0).symm.toLinearEquiv.finiteDimensional
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨a, ha, b, hab⟩ := hF.exists_pos_forall_norm_bounds
  exact hσ.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le isWeight_cylindricalWeight
    isCylindricalEndChart_positiveEndChart
    (fun T ↦ ⟨_, preimage_truncation_subset_thricePuncturedSphereReal T,
      isCompact_preimage_truncation T,
      subset_preimage_truncation_union_iUnion_image_positiveEndChart T⟩)
    ha hab hFm hJ (hK 1) (hK Complex.I)
    (fun q _ hζ ↦ perturbationPullback_positiveEndChart_of_le (hKH q) (hH q) hζ)
    (fun q ζ hζ x ↦ hJe q ζ.1 ζ.2 x hζ) hΘ (fun q ζ hζ ↦ hFΘ q ζ.1 ζ.2 hζ) hu

end TauCeti.Floer
