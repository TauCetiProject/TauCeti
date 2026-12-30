/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Frame.Chart
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ParametrizedChart
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Coefficient
import TauCeti.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Riemannian.LinearFamily

/-!
# The coefficients of the Floer equation in exponential charts over a domain with cylindrical ends

Let `(M, σ)` be a closed manifold with a nondegenerate two-form and a Riemannian metric, let `U` be
an open set of the plane with a conformal weight `ρ`, and let `u : U → M` be a map with a frame
`F z : W ≃ T_{u z} M` along it. In the exponential charts `Φ z y = exp_{u z} (F z y)` the maps near
`u` are the maps `z ↦ Φ z (ξ z)` for the small functions `ξ : U → W`, and the Floer equation of a
perturbation datum `(J, K_s, K_t)` has the coefficients

* `A(z, y) = (dΦ_z(y))⁻¹ ∘ J(z, Φ z y) ∘ dΦ_z(y)`, the almost complex structure in the chart, and
* `G(z, y) = (dΦ_z(y))⁻¹ (∂_s Φ - X_{K_s} + J (∂_t Φ - X_{K_t}))(z)`, the Floer operator of the map
  `w ↦ Φ w y` in the chart.

For the nonlinear Floer operator to be differentiable on Sobolev spaces of the metric `ρ |dz|²`, the
derivatives in `y` of `A` and of `ρ^{-1/2} G` must be bounded uniformly in `z`. This file proves the
bounds when `U` is the union of a compact set and finitely many cylindrical ends
(`TauCeti.Floer.IsCylindricalEndChart`), on which the data do not depend on the longitudinal
coordinate and `u` converges with its first derivatives. The pair of pants `ℂ ∖ {0, 1}` and the
plane `ℂ`, with their cylindrical weights, are examples.

## Main results

* `TauCeti.Floer.IsCylindricalEndChart`: parametrisations of cylindrical ends of `U`.
* `TauCeti.Floer.IsCylindricalEndChart.contMDiff_comp`: a `Cⁿ` map on `U × M` is `Cⁿ` read at a
  fixed height of an end.
* `TauCeti.Floer.IsCylindricalEndChart.contMDiff_uncurry_of_perturbationPullback_eq`: where a `Cⁿ`
  perturbation is `h(t) dt` on an end, the Hamiltonian `h` is `Cⁿ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`:
  the bounds.
* `TauCeti.Floer.exists_pos_forall_mul_norm_le_norm_le_mul_norm_of_ends`: a frame along `u` which
  converges on the ends is bounded above and below, as the bounds require.

## The proof

Over a compact part of `U` the bounds are those of continuous functions on a compact set. On an end
the points `z` leave every compact set, but the chart does not: near `z = θ(s, t)` it is
`Φ w = Ψ (t(w), u(w))` for the family `Ψ (t, x) y = exp_x (Θ(t)(x) y)` over `ℝ × M`. As `u`
converges with its first derivatives, the points `(t, u)` and the rescaled derivatives of
`w ↦ (t(w), u(w))` stay in a compact set of the tangent bundle of `ℝ × M`
(`TauCeti.Floer.exists_isCompact_eventually_mem_and_norm_mfderiv_le`), and the bounds over
cylindrical ends of `TauCeti.Geometry.Symplectic.Floer.Cylinder.Coefficient` apply. The regularity
of the data on the ends follows from that of `K_s`, `K_t` and `J` on `U`.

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

open Bundle Filter Function Manifold Set TauCeti.ConformalSobolev TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {θ : ℝ × ℝ → ℝ × ℝ}

namespace Floer

/-! ### Cylindrical ends -/

/-- **Parametrisations of a cylindrical end.** A smooth map `θ` of the cylinder coordinates `(s, t)`
into the plane parametrises an end of the domain `U` with the weight `ρ` if it maps the half-plane
`s > 0` into `U` and has a differentiable local right inverse near the image of every point of the
half-plane, whose derivative has components at most `ρ^{1/2}` on the two coordinate vectors: the
metric `ρ |dz|²` of the domain is bounded below on the end by the metric `ds² + dt²` of the
cylinder. -/
structure IsCylindricalEndChart (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The parametrisation is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The half-plane `s > 0` is mapped into the domain. -/
  mem : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → θ ζ ∈ U
  /-- There are local right inverses whose derivatives are bounded for the weight. -/
  exists_localInverse : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (θ ζ) = ζ ∧
    (∀ᶠ w in 𝓝 (θ ζ), θ (ψ w) = w) ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ L (θ ζ) ∧
      ∀ e ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        |(√(ρ (θ ζ)))⁻¹ * (L e).1| ≤ 1 ∧ |(√(ρ (θ ζ)))⁻¹ * (L e).2| ≤ 1

namespace IsCylindricalEndChart

/-- A regular function on `U × M`, read at a fixed height of an end, is a regular function of the
angle and the point of `M`. -/
theorem contMDiff_comp {EN GN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace GN] {IN : ModelWithCorners ℝ EN GN} [TopologicalSpace N] [ChartedSpace GN N]
    {n : ℕ∞} {f : (ℝ × ℝ) × M → N} (hθ : IsCylindricalEndChart U ρ θ)
    (hf : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) IN n f (z, x)) {s : ℝ} (hs : 0 < s) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) IN n fun p : ℝ × M ↦ f (θ (s, p.1), p.2) := fun p ↦
  (hf _ (hθ.mem (s, p.1) hs) p.2).comp p
    (((((hθ.contDiff.of_le (mod_cast le_top)).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) p)

/-- Where the perturbation is `h(t) dt` beyond some height of an end, the Hamiltonian `h` is as
regular as the components of the perturbation. This is the form for functions on a manifold, and
the chart of an end, of `TauCeti.Floer.contDiff_uncurry_of_perturbationPullback_eq`. -/
theorem contMDiff_uncurry_of_perturbationPullback_eq {Ks Kt : ℝ × ℝ → M → ℝ} {h : ℝ → M → ℝ}
    {n : ℕ∞} {T₀ : ℝ} (hθ : IsCylindricalEndChart U ρ θ)
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (z, x))
    (hKh : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v x, perturbationPullback θ Ks Kt v ζ x = h ζ.2 x * v.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry h) := by
  have hs : 0 < max T₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) n
      fun p : ℝ × M ↦ fderiv ℝ θ (max T₀ 1, p.1) stdComplexLineImag :=
    ((((hθ.contDiff.fderiv_right (m := n) (mod_cast le_top)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).contMDiff.comp contMDiff_fst)
  refine (((contDiff_fst.contMDiff.comp hv).mul (hθ.contMDiff_comp hKs hs)).add
    ((contDiff_snd.contMDiff.comp hv).mul (hθ.contMDiff_comp hKt hs))).congr fun p ↦ ?_
  have := hKh (max T₀ 1, p.1) (le_max_left _ _) stdComplexLineImag p.2
  rw [perturbationPullback_apply, stdComplexLineImag_snd, mul_one] at this
  exact this.symm

/-- Rescaled by the weight, the derivatives of a map on an end are bounded by its derivatives in the
cylinder coordinates. -/
private theorem norm_inv_sqrt_smul_mfderiv_le [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hθ : IsCylindricalEndChart U ρ θ) {u : ℝ × ℝ → M} {ζ e w : ℝ × ℝ} {B : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (θ ζ)) (hw : fderiv ℝ θ ζ w = e)
    (hle : |(√(ρ (θ ζ)))⁻¹ * w.1| ≤ 1 ∧ |(√(ρ (θ ζ)))⁻¹ * w.2| ≤ 1)
    (hs : ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ stdComplexLineReal‖ ≤ B)
    (ht : ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ stdComplexLineImag‖ ≤ B) :
    ‖(√(ρ (θ ζ)))⁻¹ • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (θ ζ) e‖ ≤ B + B := by
  set r := (√(ρ (θ ζ)))⁻¹
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (θ ζ)).comp (fderiv ℝ θ ζ) :=
    (hu.hasMFDerivAt.comp ζ
      (hθ.contDiff.differentiable (by simp) ζ).hasFDerivAt.hasMFDerivAt).mfderiv
  have hsplit : r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (θ ζ) e =
      (r * w.1) • mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ stdComplexLineReal +
        (r * w.2) • mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ stdComplexLineImag := by
    let A : ℝ × ℝ →L[ℝ] TangentSpace I (u (θ ζ)) := mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ
    have hA : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (θ ζ) e = A w :=
      (congrArg _ hw.symm).trans congr($(hd.symm) w)
    have hw' : w = w.1 • stdComplexLineReal + w.2 • stdComplexLineImag := by
      simp [stdComplexLineReal_eq, stdComplexLineImag_eq]
    calc r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (θ ζ) e
        = r • A (w.1 • stdComplexLineReal + w.2 • stdComplexLineImag) := by rw [hA, ← hw']
      _ = (r * w.1) • A stdComplexLineReal + (r * w.2) • A stdComplexLineImag := by
        simp only [map_add, map_smul, smul_add, mul_smul]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle.1).trans hs
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle.2).trans ht

end IsCylindricalEndChart

/-- If for every height the domain is the union of a compact set and the parts of its finitely many
ends beyond that height, then the height may depend on the end. -/
private theorem exists_isCompact_subset_union_iUnion_image {ι : Type*} [Finite ι]
    {θ : ι → ℝ × ℝ → ℝ × ℝ}
    (hU : ∀ T, ∃ A ⊆ U, IsCompact A ∧ U ⊆ A ∪ ⋃ i, θ i '' (Ioi T ×ˢ Ico 0 1)) (T : ι → ℝ) :
    ∃ A ⊆ U, IsCompact A ∧ U ⊆ A ∪ ⋃ i, θ i '' (Ioi (T i) ×ˢ Icc 0 1) := by
  obtain ⟨T', hT'⟩ := (finite_range T).bddAbove
  obtain ⟨A, hAU, hA, hUA⟩ := hU T'
  exact ⟨A, hAU, hA, hUA.trans (union_subset_union_right _ (iUnion_mono fun i ↦
    image_mono (prod_mono (Ioi_subset_Ioi (hT' (mem_range_self i))) Ico_subset_Icc_self)))⟩

/-! ### Data over a compact part of the domain -/

/-- The coordinate directions of the plane over a compact part of the domain, rescaled by the
weight, lie in a compact set of tangent vectors at points of the domain. -/
private theorem exists_isCompact_rescaled (hρ : IsWeight U ρ) {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hAU : A ⊆ U) :
    ∃ 𝒮 : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), IsCompact 𝒮 ∧ (∀ p ∈ 𝒮, p.proj ∈ U) ∧
      ∀ z ∈ A, ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        (⟨z, (√(ρ z))⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ 𝒮 := by
  let g (p : (ℝ × ℝ) × (ℝ × ℝ)) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (p.1, (√(ρ p.1))⁻¹ • p.2)
  have hw : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) A :=
    ((hρ.continuousOn.mono hAU).sqrt).inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z (hAU hz))).ne'
  have hg : ContinuousOn g (A ×ˢ {stdComplexLineReal, stdComplexLineImag}) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((hw.comp continuousOn_fst fun _ h ↦ (mem_prod.1 h).1).smul
        continuousOn_snd))
  refine ⟨_, (hA.prod
    (toFinite {stdComplexLineReal, stdComplexLineImag}).isCompact).image_of_continuousOn hg, ?_,
    fun z hz v hv ↦ ⟨(z, v), ⟨hz, hv⟩, rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hAU hp.1

/-- The one-form `K_s ds + K_t dt` over the points of the plane. -/
private def planeForm (Ks Kt : ℝ × ℝ → M → ℝ) (z : ℝ × ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) z →L[ℝ] ℝ :=
  Ks z x • ContinuousLinearMap.fst ℝ ℝ ℝ + Kt z x • ContinuousLinearMap.snd ℝ ℝ ℝ

omit [TopologicalSpace M] in
private theorem planeForm_apply (Ks Kt : ℝ × ℝ → M → ℝ) (z : ℝ × ℝ) (x : M) (v : ℝ × ℝ) :
    planeForm Ks Kt z x v = Ks z x * v.1 + Kt z x * v.2 := rfl

/-- A one-form whose components are regular functions on the plane times `M` is a regular function
of the tangent vectors of the plane and the points of `M`. -/
private theorem contMDiffAt_planeForm {n : ℕ∞} {Ks Kt : ℝ × ℝ → M → ℝ}
    {q : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M}
    (hKs : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (q.1.proj, q.2))
    (hKt : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (q.1.proj, q.2)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).tangent.prod I) 𝓘(ℝ) n
      (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M ↦ planeForm Ks Kt p.1.proj p.2 p.1.snd) q := by
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).tangent.prod I) 𝓘(ℝ, ℝ × ℝ) n
      (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M ↦ p.1.snd) q :=
    (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).contMDiffAt.comp q
      contMDiffAt_fst
  have hp : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).tangent.prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × M ↦ (p.1.proj, p.2)) q :=
    ((contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ × ℝ))).contMDiffAt.comp q
      contMDiffAt_fst).prodMk contMDiffAt_snd
  exact ((hKs.comp q hp).mul (contDiff_fst.contMDiff.contMDiffAt.comp q h2)).add
    ((hKt.comp q hp).mul (contDiff_snd.contMDiff.contMDiffAt.comp q h2))

/-! ### Bounds for the frame -/

section Frame

variable [IsManifold I 1 M] [FiniteDimensional ℝ W]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {u : ℝ × ℝ → M} {F : ∀ z, W →L[ℝ] TangentSpace I (u z)}

/-- The bounds for the frame far out on an end. -/
private theorem exists_pos_forall_end_mul_norm_le {T₀ : ℝ}
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ℝ → M}
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContinuousAt
      (fun p : (ℝ × M) × W ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M)) ((t, x t), v))
    (hΘi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (Θ t (x t)))
    (hFΘ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, F (θ ζ) v = Θ ζ.2 (u (θ ζ)) v)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ θ) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t))) :
    ∃ T, ∃ a > 0, ∃ b, ∀ z ∈ θ '' (Ioi T ×ˢ Icc 0 1), ∀ v,
      a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖ := by
  refine isCompact_Icc.induction_on (p := fun A ↦ ∃ T, ∃ a > 0, ∃ b, ∀ z ∈ θ '' (Ioi T ×ˢ A),
    ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖) ⟨0, 1, one_pos, 0, by simp⟩ ?_ ?_ fun t ht ↦ ?_
  · rintro A A' hA ⟨T, a, ha, b, h⟩
    exact ⟨T, a, ha, b, fun z hz ↦ h z (image_mono (prod_mono_right hA) hz)⟩
  · rintro A A' ⟨T, h⟩ ⟨T', h'⟩
    obtain ⟨a, ha, b, hab⟩ := exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion
      (S := fun k : Bool ↦ cond k (θ '' (Ioi T ×ˢ A)) (θ '' (Ioi T' ×ˢ A')))
      (Bool.forall_bool.2 ⟨h', h⟩)
    rw [← union_eq_iUnion] at hab
    refine ⟨max T T', a, ha, b, fun z hz ↦ hab z ?_⟩
    obtain ⟨ζ, ⟨h₁, h₂⟩, rfl⟩ := hz
    obtain ⟨hT, hT'⟩ := max_lt_iff.1 (mem_Ioi.1 h₁)
    exact h₂.imp (fun h ↦ mem_image_of_mem θ ⟨hT, h⟩) fun h ↦ mem_image_of_mem θ ⟨hT', h⟩
  · obtain ⟨a, ha, b, hab⟩ :=
      exists_pos_eventually_mul_norm_le_norm_le_mul_norm (f := Prod.snd)
        (φ := fun p : ℝ × M ↦ Θ p.1 p.2) (hΘ t ht) (hΘi t ht)
    have h : ∀ᶠ ζ in atTop ×ˢ 𝓝[Icc 0 1] t, ∀ v,
        a * ‖v‖ ≤ ‖Θ ζ.2 (u (θ ζ)) v‖ ∧ ‖Θ ζ.2 (u (θ ζ)) v‖ ≤ b * ‖v‖ :=
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds (hu t ht)).eventually hab
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
    obtain ⟨T, hT⟩ := eventually_atTop.1 hP
    refine ⟨{t | Q t}, hQ, max T T₀, a, ha, b, ?_⟩
    rintro _ ⟨ζ, ⟨h₁, h₂⟩, rfl⟩ v
    obtain ⟨hTζ, hT₀ζ⟩ := max_lt_iff.1 (mem_Ioi.1 h₁)
    rw [hFΘ ζ hT₀ζ.le]
    exact hPQ (hT _ hTζ.le) h₂ v

/-- **A frame which converges on the ends is bounded above and below.** Let `U` be, for every `T`,
the union of a compact set and the parts `s > T`, `0 ≤ t < 1` of finitely many ends `θ_i`. Let `F`
be a continuous family of injective linear maps `F z : W → T_{u z} M` along a map `u : U → M`, which
beyond a height `T₀` of every end `i` is `Θ_i(t)(u)`, for a family `Θ_i(t)(x)` which is continuous
and injective at the points `(t, x_i(t))`, `t ∈ [0, 1]`. If `u ∘ θ_i` converges to `x_i(t)` along
every end, there are `a > 0` and `b` with `a ‖v‖ ≤ ‖F z v‖ ≤ b ‖v‖` for all `z ∈ U` and `v`. -/
theorem exists_pos_forall_mul_norm_le_norm_le_mul_norm_of_ends {ι : Type*} [Finite ι]
    {θ : ι → ℝ × ℝ → ℝ × ℝ}
    (hU : ∀ T, ∃ A ⊆ U, IsCompact A ∧ U ⊆ A ∪ ⋃ i, θ i '' (Ioi T ×ˢ Ico 0 1))
    (hF : ∀ z ∈ U, ∀ v, ContinuousAt
      (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, F p.1 p.2⟩ : TangentBundle I M)) (z, v))
    (hFi : ∀ z ∈ U, Injective (F z)) {T₀ : ℝ}
    {Θ : ι → ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ι → ℝ → M}
    (hΘ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContinuousAt
      (fun p : (ℝ × M) × W ↦ (⟨p.1.2, Θ i p.1.1 p.1.2 p.2⟩ : TangentBundle I M)) ((t, x i t), v))
    (hΘi : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Injective (Θ i t (x i t)))
    (hFΘ : ∀ i, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, F (θ i ζ) v = Θ i ζ.2 (u (θ i ζ)) v)
    (hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (u ∘ θ i) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x i t))) :
    ∃ a > 0, ∃ b, ∀ z ∈ U, ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖ := by
  choose T hT using fun i ↦
    exists_pos_forall_end_mul_norm_le (hΘ i) (hΘi i) (hFΘ i) (hu i)
  obtain ⟨A, hAU, hA, hUA⟩ := exists_isCompact_subset_union_iUnion_image hU T
  obtain ⟨a, ha, b, hab⟩ := exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion
    (S := fun k : Option ι ↦ k.elim A fun i ↦ θ i '' (Ioi (T i) ×ˢ Icc 0 1))
    (Option.forall.2 ⟨hA.exists_pos_forall_mul_norm_le_norm_le_mul_norm
      (fun z hz ↦ hF z (hAU hz)) fun z hz ↦ hFi z (hAU hz), hT⟩)
  refine ⟨a, ha, b, fun z hz ↦ hab z (mem_iUnion.2 ?_)⟩
  rcases hUA hz with h | h
  · exact ⟨none, h⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨some i, hi⟩

end Frame

end Floer

open Floer

/-! ### The bounds on the ends and on compact parts -/

section Bounds

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ W]
  {σ : SmoothTwoForm I M} {u : ℝ × ℝ → M} {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {m : ℕ} {a b R : ℝ}

variable (ρ σ F J Ks Kt m) in
/-- The bound of the main theorem at a point `z` and a vector `y`. -/
private def CoeffLE (C : ℝ) (z : ℝ × ℝ) (y : W) : Prop :=
  let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
  ContDiffAt ℝ m (fun y ↦ ((mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
      J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y : W →L[ℝ] W)) y ∧
    ContDiffAt ℝ m (fun y ↦ (√(ρ z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
      (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y ∧
  ∀ k : ℕ, k ≤ m →
    ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
      J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
    ‖iteratedFDeriv ℝ k (fun y ↦ (√(ρ z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
      (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y‖ ≤ C

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
private theorem CoeffLE.mono {C C' : ℝ} {z : ℝ × ℝ} {y : W} (h : CoeffLE ρ σ F J Ks Kt m C z y)
    (hC : C ≤ C') : CoeffLE ρ σ F J Ks Kt m C' z y :=
  ⟨h.1, h.2.1, fun k hk ↦ ⟨(h.2.2 k hk).1.trans hC, (h.2.2 k hk).2.trans hC⟩⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
/-- If the exponential charts in the frames `T : W ≃ T_x M` with `a ‖v‖ ≤ ‖T v‖ ≤ b ‖v‖` are defined
with invertible derivatives on a ball, so are those of the linear maps with these bounds, since such
a map is a frame. -/
private theorem mem_expDomain_and_isInvertible_of_mul_norm_le (ha : 0 < a) {x₀ : M}
    (F₀ : W ≃L[ℝ] TangentSpace I x₀)
    (hR : ∀ x : M, ∀ T : W ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
      ∀ y ∈ Metric.closedBall 0 R, T y ∈ expDomain I M x ∧
        (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible)
    {x : M} {L : W →L[ℝ] TangentSpace I x} (hL : ∀ v, a * ‖v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ b * ‖v‖) {y : W}
    (hy : y ∈ Metric.closedBall 0 R) :
    L y ∈ expDomain I M x ∧
      (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (L y)) y).IsInvertible := by
  obtain ⟨T, hT⟩ := isInvertible_of_injective_of_equiv_fiber E F₀ (L := L)
    ((injective_iff_map_eq_zero L).2 fun v hv ↦
      norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [hv] using (hL v).1) ha))
  have hTL (v : W) : T v = L v := congr($hT v)
  rw [← funext hTL]
  exact hR x T (fun v ↦ by simpa only [hTL] using hL v) y hy

/-- The bounds far out on an end. -/
private theorem exists_forall_end_coeffLE (hσ : σ.IsNondegenerate)
    (hθ : IsCylindricalEndChart U ρ θ) (ha : 0 < a)
    (hF : ∀ z ∈ U, ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖)
    (hR : ∀ x : M, ∀ T : W ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
      ∀ y ∈ Metric.closedBall 0 R, T y ∈ expDomain I M x ∧
        (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible)
    (hus : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) {T₀ : ℝ} {h : ℝ → M → ℝ}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry h))
    (hKh : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v x, perturbationPullback θ Ks Kt v ζ x = h ζ.2 x * v.2)
    {j : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2)))
    (hJj : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ x, J (θ ζ) x = j ζ.2 x)
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ℝ → M}
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M)) (t, x t))
    (hFΘ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, F (θ ζ) v = Θ ζ.2 (u (θ ζ)) v)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x t), Tendsto
      (fun ζ ↦ (⟨u (θ ζ), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ) ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, η⟩)) :
    ∃ T C, ∀ ζ : ℝ × ℝ, T < ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ∀ y ∈ Metric.closedBall 0 R,
      CoeffLE ρ σ F J Ks Kt m C (θ ζ) y := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨𝒞, h𝒞, hΘ𝒞, B, hB⟩ :=
    exists_isCompact_eventually_mem_and_norm_mfderiv_le (w := u ∘ θ) hΘ hu
  -- The points of `𝒞` at which `Θ` satisfies the bounds of the frame.
  have h𝒦 := h𝒞.sep_forall_mul_norm_le_norm_le_mul_norm (f := Prod.snd)
    (φ := fun p v ↦ Θ p.1 p.2 v) (fun p hp v ↦ (hΘ𝒞 p hp v).continuousAt) a b
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_riemannianExpChart_cylinder_le
    (B := B + B) (R := R) h𝒦
    (fun p hp ↦ hΘ𝒞 p hp.1)
    (fun p hp y hy ↦ mem_expDomain_and_isInvertible_of_mul_norm_le ha (F 0) hR hp.2 hy) hj hh
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop (max T₀ 0)))
  refine ⟨T, C, fun ζ hζ hζt y hy ↦ ?_⟩
  obtain ⟨hmem, hder⟩ := (hT ζ.1 hζ.le).1 ζ.2 hζt
  have hT₀ : T₀ < ζ.1 := ((le_max_left _ _).trans (hT T le_rfl).2).trans_lt hζ
  have hζ₀ : 0 < ζ.1 := ((le_max_right _ _).trans (hT T le_rfl).2).trans_lt hζ
  obtain ⟨ψ, hψζ, hψ, L, hL, hLe⟩ := hθ.exists_localInverse ζ hζ₀
  -- The derivative of the local right inverse is a right inverse of the derivative.
  have hθ' : HasFDerivAt θ (fderiv ℝ θ ζ) (ψ (θ ζ)) := by
    rw [hψζ]; exact (hθ.contDiff.differentiable (by simp) ζ).hasFDerivAt
  have hAL (e : ℝ × ℝ) : fderiv ℝ θ ζ (L e) = e :=
    congr($(hL.hasFDerivWithinAt.comp_eq_id_of_leftInvOn (s := {w | θ (ψ w) = w})
      hθ'.hasFDerivWithinAt (mapsTo_univ _ _) (fun _ hw ↦ hw)
      (uniqueDiffWithinAt_of_mem_nhds hψ) hψ.self_of_nhds) e)
  have hK (e : ℝ × ℝ) (x : M) := hKh ζ hT₀.le (L e) x
  simp only [perturbationPullback_apply, hAL] at hK
  refine hC J _ _ u (fun z ↦ F z) ψ L _ _ y hL (hus _ (hθ.mem ζ hζ₀)) ?_
    (by rw [hψζ]; exact funext (hJj ζ hT₀.le)) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    (fun v hv ↦ ⟨(hLe v hv).2, ?_⟩) hy
  · have h1 : ∀ᶠ w in 𝓝 (θ ζ), T₀ < (ψ w).1 :=
      (continuous_fst.continuousAt.comp hL.continuousAt).eventually_const_lt
        (by simpa [hψζ] using hT₀)
    filter_upwards [h1, hψ] with w hw hψw v
    have := hFΘ (ψ w) hw.le v
    rwa [hψw] at this
  · simpa only [hψζ, stdComplexLineReal_fst, one_mul, stdComplexLineReal_snd, zero_mul, add_zero]
      using hK stdComplexLineReal x
  · simpa only [hψζ, stdComplexLineImag_fst, zero_mul, stdComplexLineImag_snd, one_mul, zero_add]
      using hK stdComplexLineImag x
  · rw [hψζ]
    exact ⟨hmem, fun v ↦ (hFΘ ζ hT₀.le v) ▸ hF _ (hθ.mem ζ hζ₀) v⟩
  · exact hθ.norm_inv_sqrt_smul_mfderiv_le (hus _ (hθ.mem ζ hζ₀)) (hAL v) (hLe v hv)
      (hder _ (Or.inl rfl)) (hder _ (Or.inr rfl))

omit [CompactSpace M] in
/-- The bounds over a compact part of the domain. -/
private theorem exists_forall_isCompact_coeffLE (hσ : σ.IsNondegenerate) (hρ : IsWeight U ρ)
    {A : Set (ℝ × ℝ)} (hA : IsCompact A) (hAU : A ⊆ U)
    (hR : ∀ z ∈ U, ∀ y ∈ Metric.closedBall 0 R, F z y ∈ expDomain I M (u z) ∧
      (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M (u z) (F z y)) y).IsInvertible)
    (hFm : ∀ z ∈ U, ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
      (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M)) z)
    (hJ : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2)) (z, x))
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry Kt) (z, x)) :
    ∃ C, ∀ z ∈ A, ∀ y ∈ Metric.closedBall 0 R, CoeffLE ρ σ F J Ks Kt m C z y := by
  let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
  have hΦ (z : ℝ × ℝ) : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) :=
    funext (riemannianExpChart_def z)
  obtain ⟨𝒮, h𝒮, hmem, h𝒮v⟩ := exists_isCompact_rescaled hρ hA hAU
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_chart_le (IN := 𝓘(ℝ, ℝ × ℝ)) (m := m)
    (Ψ := Φ) (j := J) (κ := planeForm Ks Kt)
    (h𝒮.prod (isCompact_closedBall (0 : W) R))
    (fun q hq ↦ contMDiffAt_riemannianExpChart (n := (m + 1 : ℕ))
      (contMDiffAt_uncurry_of_forall_apply (E := fun x : M ↦ TangentSpace I x)
        (φ := fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))) (mod_cast hFm _ (hmem _ hq.1)) _)
      (hR _ (hmem _ hq.1) _ hq.2).1)
    (fun q hq ↦ by rw [hΦ]; exact (hR _ (hmem _ hq.1) _ hq.2).2)
    (fun q hq ↦ hJ _ (hmem _ hq.1) _) fun q hq ↦
      contMDiffAt_planeForm (n := (m + 1 : ℕ)) (mod_cast hKs _ (hmem _ hq.1) _)
        (mod_cast hKt _ (hmem _ hq.1) _)
  refine ⟨C, fun z hz y hy ↦ hC J _ _ Φ z id _ y mdifferentiableAt_id
    (.of_forall fun _ ↦ rfl) rfl (fun x ↦ ?_) (fun x ↦ ?_) (fun v hv ↦ ⟨?_, hy⟩)⟩
  · rw [mfderiv_id]
    exact (by simp : Ks z x = _).trans (planeForm_apply Ks Kt z x stdComplexLineReal).symm
  · rw [mfderiv_id]
    exact (by simp : Kt z x = _).trans (planeForm_apply Ks Kt z x stdComplexLineImag).symm
  · rw [mfderiv_id]
    exact h𝒮v z hz v hv

/-- **Uniform coefficients of the Floer equation in exponential charts over a domain with
cylindrical ends.** Let `σ` be a nondegenerate two-form on a closed Riemannian manifold `M`, and let
`U` be an open set of the plane with a weight `ρ` which, for every `T`, is the union of a compact
set and the parts `s > T`, `0 ≤ t < 1` of finitely many cylindrical ends `θ_i`. Let `F` be a frame
along a map `u : U → M`, of class `C^{m+1}`, with `a ‖v‖ ≤ ‖F z v‖ ≤ b ‖v‖` on `U` for some `a > 0`.
Let `J` be a `C^m` family of endomorphisms of `TM` over `U`, and `K_s`, `K_t` families of functions
on `M` of class `C^{m+1}`. Suppose that beyond a height `T₀` of every end `i`

* the perturbation `K_s ds + K_t dt` pulls back to `h_i(t) dt`, `J` is `j_i(t)`, and the frame `F`
  is `Θ_i(t)(u)` for a family of linear maps `Θ_i(t)(x) : W → T_x M` which is `C^{m+1}` at the
  points `(t, x_i(t))`, `t ∈ [0, 1]`;

and that `u ∘ θ_i` and its first derivatives converge along the end, `u ∘ θ_i` to `x_i(t)`. No
regularity of `h_i` or `j_i` is assumed; it follows from that of `K_s`, `K_t` and `J`.

There are a radius `r > 0`, an open neighbourhood `D` of the diagonal of `M` and a constant `C` such
that, for every `z ∈ U`, the exponential chart `Φ z y = exp_{u z} (F z y)` is injective on the ball
of radius `r`, takes every value `x` with `(u z, x) ∈ D`, and has invertible derivatives there, and
the structure `J` and the Floer operator read in it, the latter rescaled by `ρ^{-1/2}`, are `C^m` in
`y` there with derivatives in `y` of order at most `m` bounded by `C`. -/
theorem SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le
    {ι : Type*} [Finite ι] (hσ : σ.IsNondegenerate) (hρ : IsWeight U ρ)
    {θ : ι → ℝ × ℝ → ℝ × ℝ} (hθ : ∀ i, IsCylindricalEndChart U ρ (θ i))
    (hU : ∀ T, ∃ A ⊆ U, IsCompact A ∧ U ⊆ A ∪ ⋃ i, θ i '' (Ioi T ×ˢ Ico 0 1))
    (ha : 0 < a) (hF : ∀ z ∈ U, ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖)
    (hFm : ∀ z ∈ U, ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
      (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M)) z)
    (hJ : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2)) (z, x))
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry Kt) (z, x))
    {T₀ : ℝ} {h : ι → ℝ → M → ℝ}
    (hKh : ∀ i, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v x,
      perturbationPullback (θ i) Ks Kt v ζ x = h i ζ.2 x * v.2)
    {j : ι → ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hJj : ∀ i, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ x, J (θ i ζ) x = j i ζ.2 x)
    {Θ : ι → ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ι → ℝ → M}
    (hΘ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun p : ℝ × M ↦ (⟨p.2, Θ i p.1 p.2 v⟩ : TangentBundle I M)) (t, x i t))
    (hFΘ : ∀ i, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, F (θ i ζ) v = Θ i ζ.2 (u (θ i ζ)) v)
    (hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x i t), Tendsto
      (fun ζ ↦ (⟨u (θ i ζ), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ θ i) ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x i t, η⟩)) :
    let Φ := riemannianExpChart I u fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))
    ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧ ∃ C,
      ∀ z ∈ U, InjOn (Φ z) (Metric.ball 0 r) ∧
        (∀ x, (u z, x) ∈ D → ∃ y ∈ Metric.ball 0 r, Φ z y = x) ∧
        ∀ y ∈ Metric.ball 0 r, F z y ∈ expDomain I M (u z) ∧
          (mfderiv 𝓘(ℝ, W) I (Φ z) y).IsInvertible ∧
          ContDiffAt ℝ m (fun y ↦ ((mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
            J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y : W →L[ℝ] W)) y ∧
          ContDiffAt ℝ m (fun y ↦ (√(ρ z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
            (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y ∧ ∀ k : ℕ, k ≤ m →
            ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
              J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
            ‖iteratedFDeriv ℝ k (fun y ↦ (√(ρ z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
              (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  intro Φ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨r, hr, D, hD, hdiag, H⟩ :=
    (isCompact_univ (X := M)).exists_pos_forall_injOn_riemannianExp_frame (I := I) W ha b
  have hus (z) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (contMDiffAt_totalSpace_iff.1 (hFm z hz 0)).1.mdifferentiableAt (by simp)
  -- The data on the ends are read off `K_s`, `K_t` and `J` at a fixed height.
  have hj (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j i p.1 p.2)) :=
    ((hθ i).contMDiff_comp (n := m) hJ (zero_lt_one.trans_le (le_max_right T₀ 1))).congr
      fun p ↦ by rw [hJj i _ (le_max_left _ _)]
  choose T C hC using fun i ↦ exists_forall_end_coeffLE (m := m) hσ (hθ i) ha hF
    (fun x T hT y hy ↦ ((H x (mem_univ x) T hT).2.1 y hy).imp_right And.left) hus
    (mod_cast (hθ i).contMDiff_uncurry_of_perturbationPullback_eq (n := (m + 1 : ℕ))
      (mod_cast hKs) (mod_cast hKt) (hKh i)) (hKh i) (hj i) (hJj i) (hΘ i) (hFΘ i) (hu i)
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨A, hAU, hA, hUA⟩ := exists_isCompact_subset_union_iUnion_image hU T
  obtain ⟨C₀, hC₀⟩ := exists_forall_isCompact_coeffLE (m := m) hσ hρ hA hAU
    (fun z hz y hy ↦ ((H (u z) (mem_univ _) (F z) (hF z hz)).2.1 y hy).imp_right And.left)
    hFm hJ hKs hKt
  have key (z) (hz : z ∈ U) (y : W) (hy : y ∈ Metric.closedBall 0 r) :
      CoeffLE ρ σ F J Ks Kt m (max C₀ C') z y := by
    rcases hUA hz with hz | hz
    · exact (hC₀ z hz y hy).mono (le_max_left _ _)
    · obtain ⟨i, ζ, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hz
      exact (hC i ζ h1 h2 y hy).mono ((hC' (mem_range_self i)).trans (le_max_right _ _))
  refine ⟨r, hr, D, hD, fun x ↦ hdiag x (mem_univ x), max C₀ C', fun z hz ↦ ?_⟩
  have hΦ : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) := funext (riemannianExpChart_def z)
  obtain ⟨h1, h2, h3⟩ := H (u z) (mem_univ _) (F z) (hF z hz)
  rw [← hΦ] at h1 h2
  exact ⟨h1, fun x hx ↦ by simpa only [hΦ] using h3 x hx, fun y hy ↦
    ⟨(h2 y (Metric.ball_subset_closedBall hy)).1, (h2 y (Metric.ball_subset_closedBall hy)).2.1,
      key z hz y (Metric.ball_subset_closedBall hy)⟩⟩

end Bounds

end TauCeti
