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
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Coefficient
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Topology.VectorBundle.Riemannian.Basic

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

## The proof

Over a truncation of `S`, which is compact, the bounds are those of continuous functions on a
compact set. On an end the points `z` leave every compact set, but the chart does not: near
`z = φ'_q(s, t)` it is `Φ w = Ψ (t(w), u(w))` for the family `Ψ (t, x) y = exp_x (Θ_q(t)(x) y)` over
`ℝ × M`. As `u` converges with its first derivatives, the points `(t, u)` and the rescaled
derivatives of `w ↦ (t(w), u(w))` stay in a compact set of the tangent bundle of `ℝ × M`
(`TauCeti.Floer.exists_isCompact_eventually_mem_and_norm_mfderiv_le`), and the bounds over
cylindrical ends of `TauCeti.Geometry.Symplectic.Floer.Cylinder.Coefficient` apply. The regularity
of the end data `H_q` and `J_q` follows from that of `K` and `J` on `S`.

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

/-! ### Velocities rescaled by the cylindrical weight -/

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
      (inv_sqrt_cylindricalWeight_mul_inv_positiveEndChartScale_le_one q ζ)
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
  ContDiffAt ℝ m (fun y ↦ ((mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
      J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y : W →L[ℝ] W)) y ∧
    ContDiffAt ℝ m (fun y ↦ (√(cylindricalWeight z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
      (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (fun w ↦ Φ w y) z)) y ∧
  ∀ k : ℕ, k ≤ m →
    ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
      J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
    ‖iteratedFDeriv ℝ k (fun y ↦ (√(cylindricalWeight z))⁻¹ • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
      (σ.floerOperator J (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (fun w ↦ Φ w y) z)) y‖ ≤ C

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
private theorem CoeffLE.mono {C C' : ℝ} {z : ℝ × ℝ} {y : W} (h : CoeffLE σ F J K m C z y)
    (hC : C ≤ C') : CoeffLE σ F J K m C' z y :=
  ⟨h.1, h.2.1, fun k hk ↦ ⟨(h.2.2 k hk).1.trans hC, (h.2.2 k hk).2.trans hC⟩⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ W] in
/-- A linear map from `W` to a tangent space of `M` which is bounded below is an isomorphism, as
soon as some tangent space of `M` is isomorphic to `W`. -/
private theorem exists_continuousLinearEquiv_of_mul_norm_le (ha : 0 < a) {x₀ x : M}
    (F₀ : W ≃L[ℝ] TangentSpace I x₀) {L : W →L[ℝ] TangentSpace I x} (h : ∀ v, a * ‖v‖ ≤ ‖L v‖) :
    ∃ T : W ≃L[ℝ] TangentSpace I x, ∀ v, T v = L v := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The fibres at `x₀` and at `x` are identified with `E` by the tangent trivializations.
  let e (y : M) : TangentSpace I y ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) y).continuousLinearEquivAt ℝ y
      (FiberBundle.mem_baseSet_trivializationAt' y)
  obtain ⟨T, hT⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    ((F₀.trans (e x₀)).trans (e x).symm).toLinearEquiv.finrank_eq).2
    ((injective_iff_map_eq_zero L).2 fun v hv ↦
      norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [hv] using h v) ha))
  exact ⟨T, fun v ↦ congr($hT v)⟩

/-- The bounds far out on an end. -/
private theorem exists_forall_end_coeffLE (hσ : σ.IsNondegenerate) (ha : 0 < a)
    (hF : ∀ z ∈ thricePuncturedSphereReal, ∀ v, a * ‖v‖ ≤ ‖F z v‖ ∧ ‖F z v‖ ≤ b * ‖v‖)
    (hR : ∀ x : M, ∀ T : W ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
      ∀ y ∈ Metric.closedBall 0 R, T y ∈ expDomain I M x ∧
        (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible)
    (hus : ∀ z ∈ thricePuncturedSphereReal, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    {T₀ : ℝ} {q : Puncture} {H : Puncture → ℝ → M → ℝ} (hH : Periodic (H q) 1)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry (positiveEndHamiltonian H q)))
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
  obtain ⟨𝒞, h𝒞, hΘ𝒞, B, hB⟩ :=
    exists_isCompact_eventually_mem_and_norm_mfderiv_le (w := u ∘ positiveEndChart q) hΘ hu
  -- The points of `𝒞` at which `Θ` satisfies the bounds of the frame.
  have h𝒦 := h𝒞.sep_forall_mul_norm_le_norm_le_mul_norm (f := Prod.snd)
    (φ := fun p v ↦ Θ p.1 p.2 v) (fun p hp v ↦ (hΘ𝒞 p hp v).continuousAt) a b
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_riemannianExpChart_cylinder_le
    (B := B + B) (R := R) h𝒦
    (fun p hp ↦ hΘ𝒞 p hp.1) (fun p hp y hy ↦ by
      obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_of_mul_norm_le ha (F 0) fun v ↦ (hp.2 v).1
      rw [← funext hT]
      exact hR p.2 T (fun v ↦ by simpa only [hT] using hp.2 v) y hy) hj hh
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop (max T₀ 0)))
  refine ⟨T, C, fun ζ hζ hζt y hy ↦ ?_⟩
  obtain ⟨hmem, hder⟩ := (hT ζ.1 hζ.le).1 ζ.2 hζt
  have hT₀ : T₀ < ζ.1 := ((le_max_left _ _).trans (hT T le_rfl).2).trans_lt hζ
  have hS : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (((le_max_right _ _).trans (hT T le_rfl).2).trans_lt hζ)
  obtain ⟨ψ, hψζ, hψ, L, hL, hAL, hLe⟩ := exists_localInverse_positiveEndChart q ζ
  have hJz : J (positiveEndChart q ζ) = j ζ.2 := funext fun x ↦ hJj ζ.1 ζ.2 x hT₀.le
  have hK (e : ℝ × ℝ) (x : M) := perturbationPullback_positiveEndChart_of_le hKH hH hT₀.le (L e) x
  simp only [perturbationPullback_apply, hAL] at hK
  refine hC J _ _ u (fun z ↦ F z) ψ L _ _ y hL (hus _ hS) ?_ (by rw [hJz, hψζ]) (fun x ↦ ?_)
    (fun x ↦ ?_) ?_ (fun v hv ↦ ?_) hy
  · have h1 : ∀ᶠ w in 𝓝 (positiveEndChart q ζ), T₀ < (ψ w).1 :=
      (continuous_fst.continuousAt.comp hL.continuousAt).eventually_const_lt
        (by simpa [hψζ] using hT₀)
    filter_upwards [h1, hψ] with w hw hψw v
    have := hFΘ (ψ w).1 (ψ w).2 hw.le v
    rwa [Prod.mk.eta, hψw] at this
  · simpa only [hψζ, stdComplexLineReal_fst, one_mul, stdComplexLineReal_snd, zero_mul, add_zero]
      using hK stdComplexLineReal x
  · simpa only [hψζ, stdComplexLineImag_fst, zero_mul, stdComplexLineImag_snd, one_mul, zero_add]
      using hK stdComplexLineImag x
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
      (contMDiffAt_uncurry_of_forall_apply (E := fun x : M ↦ TangentSpace I x)
        (φ := fun z ↦ (F z : W →L[ℝ] TangentSpace I (u z))) (mod_cast hFm _ (hmem _ hq.1)) _)
      (hR _ (hmem _ hq.1) _ hq.2).1)
    (fun q hq ↦ by rw [hΦ]; exact (hR _ (hmem _ hq.1) _ hq.2).2)
    (fun q hq ↦ hJ _ (hmem _ hq.1) _) fun q hq ↦
      contMDiffAt_planeForm fun v ↦ hK v _ (hmem _ hq.1) _
  · refine ⟨C, fun z hz y hy ↦ hC J _ _ Φ z id _ y mdifferentiableAt_id
      (.of_forall fun _ ↦ rfl) rfl (fun x ↦ ?_) (fun x ↦ ?_) (fun v hv ↦ ⟨?_, hy⟩)⟩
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
  intro Φ
  have : FiniteDimensional ℝ W := (ρ .inf 0).symm.toLinearEquiv.finiteDimensional
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨a, ha, b, hab⟩ := hF.exists_pos_forall_norm_bounds
  obtain ⟨r, hr, D, hD, hdiag, h⟩ :=
    (isCompact_univ (X := M)).exists_pos_forall_injOn_riemannianExp_frame (I := I) W ha b
  have hus (z) (hz : z ∈ thricePuncturedSphereReal) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (contMDiffAt_totalSpace_iff.1 (hFm z hz 0)).1.mdifferentiableAt (by simp)
  -- The end data are read off `K` and `J` at a fixed height of the end.
  have hs : 0 < max T₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hJq (q : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (Jq q p.1 p.2)) :=
    (contMDiff_comp_positiveEndChart (fun z hz x ↦ hJ z hz x) q hs).congr fun p ↦ by
      rw [hJe q _ p.1 p.2 (le_max_left _ _)]
  choose T C hC using fun q ↦ exists_forall_end_coeffLE (m := m) hσ ha hab
    (fun x T hT y hy ↦ ((h x (mem_univ x) T hT).2.1 y hy).imp_right And.left) hus (hH q)
    (contMDiff_uncurry_positiveEndHamiltonian_of_contMDiffAt (hKH q) (hH q) hK)
    (hKH q) (hJq q) (hJe q) (hΘ q) (hFΘ q) (hu q)
  obtain ⟨T', hT'⟩ := (finite_range T).bddAbove
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨C₀, hC₀⟩ := exists_forall_truncation_coeffLE (m := m) hσ
    (fun z hz y hy ↦ ((h (u z) (mem_univ _) (F z) (hab z hz)).2.1 y hy).imp_right And.left)
    hFm hJ hK T'
  have key (z) (hz : z ∈ thricePuncturedSphereReal) (y : W) (hy : y ∈ Metric.closedBall 0 r) :
      CoeffLE σ F J K m (max C₀ C') z y := by
    rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart T' hz with hz | hz
    · exact (hC₀ z hz y hy).mono (le_max_left _ _)
    · obtain ⟨q, ζ, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hz
      exact (hC q ζ ((hT' (mem_range_self q)).trans_lt h1) (Ico_subset_Icc_self h2) y hy).mono
        ((hC' (mem_range_self q)).trans (le_max_right _ _))
  refine ⟨r, hr, D, hD, fun x ↦ hdiag x (mem_univ x), max C₀ C', fun z hz ↦ ?_⟩
  have hΦ : Φ z = fun y ↦ riemannianExp I M (u z) (F z y) := funext (riemannianExpChart_def z)
  obtain ⟨h1, h2, h3⟩ := h (u z) (mem_univ _) (F z) (hab z hz)
  rw [← hΦ] at h1 h2
  exact ⟨h1, fun x hx ↦ by simpa only [hΦ] using h3 x hx, fun y hy ↦
    ⟨(h2 y (Metric.ball_subset_closedBall hy)).1, (h2 y (Metric.ball_subset_closedBall hy)).2.1,
      key z hz y (Metric.ball_subset_closedBall hy)⟩⟩

end TauCeti.Floer
