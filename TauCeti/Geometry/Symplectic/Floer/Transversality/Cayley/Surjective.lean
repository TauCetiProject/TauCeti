/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Section
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Convex.Uniform.Space
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Linearization.ZeroLeft
import TauCeti.Geometry.Symplectic.Floer.Sobolev.OpenStrip
import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Cokernel
import TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The universal Floer section over perturbations of the complex structure is a submersion

Let `𝓕(ξ, b)` be the universal Floer section `TauCeti.SymplecticForm.cayleyFloerSection`, on pairs
of a map `ξ ∈ W^{1,p}` and a perturbation `b` of the complex structure `J` with support in a compact
set `K ⊆ (0, 1) × V`. This file proves that `𝓕` is a submersion at the zeros `(ξ, b)` given by the
solutions `u = w + ξ` of the Floer equation of a family `J'` that are not stationary, converge to
loops at both ends and have a graph `(t, u(s, t))` meeting the interior of `K`. Here `C` is the
Cayley coordinate of `b`, the operator `1 + C` is assumed to be invertible, and `J'` is the family
defined by `(1 + C) J' = (1 - C) J`, assumed to be tamed by `ω`. Both assumptions hold for small
`b`, but can fail for large `b`. The linearized operator `D_u` is assumed to be Fredholm with
essentially bounded coefficients, and the norm of `V` uniformly convex, as that of an inner product
space is.

Since `1 + C` is invertible, the derivative in `ξ` is `D_u` up to an invertible operator, so its
range is closed of finite codimension, and it is enough that every covector field `θ` in the dual
Lebesgue space that annihilates the range of the derivative vanishes. Testing `θ` on `D_u ξ` and on
the variations of the complex structure puts `θ` in the weak cokernel of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Cokernel`, which is zero. The perturbations
in the separable Banach carrier are dense among the smooth fields supported in `K`, so testing on
them is as good as testing on all smooth fields.

## Main results

* `TauCeti.SymplecticForm.exists_isInvertible_fderiv_cayleyFloerSection_comp_inl_eq`: the derivative
  in the map is `D_u` followed by an invertible operator.
* `TauCeti.SymplecticForm.surjective_fderiv_cayleyFloerSection`: the derivative in the map and the
  perturbation together is onto `Lᵖ`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 (the universal operator is onto).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti.CylinderSobolev
open TauCeti.StripSobolev (stripMeasure ae_mem_openStrip stripMeasure_eq_restrict_univ_prod_Ioo)
open scoped ENNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

open ContinuousLinearMap (antilinearPart antilinearPart_def norm_antilinearPart_le)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J J' : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
  {K : Compacts (ℝ × V)} {p : ℝ≥0∞}

/-- **The carrier is dense among the variations.** If a covector field `θ` annihilates the terms
`C w`, with `C = (Y + A Y A) / 2`, for all fields `Y` in the separable carrier of smooth fields
supported in `K`, then it does so for every smooth field `Y` supported in `K`. The fields take
values in a space `E` of endomorphisms. -/
private theorem integral_antilinearPart_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : E →L[ℝ] V →L[ℝ] V} (hι : ∀ e, ‖ι e‖ ≤ ‖e‖)
    {μ : Measure (ℝ × ℝ)} {θ : ℝ × ℝ → V →L[ℝ] ℝ} {w : ℝ × ℝ → V} {A : ℝ × ℝ → V →L[ℝ] V}
    {g : ℝ × ℝ → ℝ × V} {N : ℝ} (hθ : AEStronglyMeasurable θ μ) (hw : AEStronglyMeasurable w μ)
    (hA : AEStronglyMeasurable A μ) (hg : Continuous g) (hN : ∀ᵐ z ∂μ, ‖A z‖ ≤ N)
    (hint : Integrable (fun z ↦ ‖θ z‖ * ‖w z‖) μ)
    (h : ∀ c : SupportedInCarrier (ℝ × V) E ⊤ K, ∫ z, θ z (antilinearPart (A z) (A z)
      (ι (supportedInCarrierMap (ℝ × V) E ⊤ K c (g z))) (w z)) ∂μ = 0)
    (Y : 𝓓_{K}(ℝ × V, E)) :
    ∫ z, θ z (antilinearPart (A z) (A z) (ι (Y (g z))) (w z)) ∂μ = 0 := by
  -- The integral is a bounded functional of the bounded continuous field `Y`.
  have hbd (f : ℝ × V →ᵇ E) : ∀ᵐ z ∂μ, ‖θ z (antilinearPart (A z) (A z) (ι (f (g z))) (w z))‖ ≤
      (1 + N ^ 2) * ‖f‖ * (‖θ z‖ * ‖w z‖) := by
    filter_upwards [hN] with z hz
    have h₁ : ‖antilinearPart (A z) (A z) (ι (f (g z)))‖ ≤ (1 + N ^ 2) * ‖f‖ :=
      (norm_antilinearPart_le _ _ _).trans (mul_le_mul (by rw [← sq]; gcongr)
        ((hι _).trans (f.norm_coe_le_norm (g z))) (norm_nonneg _) (by positivity))
    calc _ ≤ ‖θ z‖ * (‖antilinearPart (A z) (A z) (ι (f (g z)))‖ * ‖w z‖) :=
          (θ z).le_opNorm_of_le (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖θ z‖ * ((1 + N ^ 2) * ‖f‖ * ‖w z‖) := by gcongr
      _ = _ := by ring
  have hI (f : ℝ × V →ᵇ E) :
      Integrable (fun z ↦ θ z (antilinearPart (A z) (A z) (ι (f (g z))) (w z))) μ := by
    have hf : AEStronglyMeasurable (fun z ↦ ι (f (g z))) μ :=
      (ι.continuous.comp (f.continuous.comp hg)).aestronglyMeasurable
    have hC : AEStronglyMeasurable (fun z ↦ antilinearPart (A z) (A z) (ι (f (g z)))) μ := by
      simp only [antilinearPart_def]
      exact (hf.add (hA.mul (hf.mul hA))).const_smul (2⁻¹ : ℝ)
    have hCw := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂ hC hw
    exact (hint.const_mul _).mono'
      ((ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hθ hCw) (hbd f)
  let T : (ℝ × V →ᵇ E) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z, θ z (antilinearPart (A z) (A z) (ι (f (g z))) (w z)) ∂μ
      map_add' := fun f f' ↦ by
        rw [← integral_add (hI f) (hI f')]
        simp
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        simp }
    ((1 + N ^ 2) * ∫ z, ‖θ z‖ * ‖w z‖ ∂μ) fun f ↦ by
      refine (norm_integral_le_of_norm_le (hint.const_mul _) (hbd f)).trans_eq ?_
      rw [integral_const_mul]
      ring
  exact congrFun ((denseRange_supportedInCarrierMap (ℝ × V) E ⊤ K).equalizer
    (g := T ∘L ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ) (h := fun _ ↦ 0)
    (ContinuousLinearMap.continuous _) continuous_const (funext h)) Y

/-- A continuous function of `(t, y)` is essentially bounded along a bounded map of the strip. -/
private theorem exists_ae_norm_comp_graph_le {G : Type*} [NormedAddCommGroup G] {g : ℝ × V → G}
    (hg : Continuous g) {u : ℝ × ℝ → V} {r : ℝ} (hr : ∀ z, ‖u z‖ ≤ r) :
    ∃ C, ∀ᵐ z ∂stripMeasure, ‖g (z.2, u z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : V) r))
    |>.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) hg.continuousOn
  refine ⟨C, ae_mem_openStrip.mono fun z hz ↦ ?_⟩
  exact hC (z.2, u z) ⟨⟨hz.2.1.le, hz.2.2.le⟩, mem_closedBall_zero_iff.2 (hr z)⟩

/-- **Regular points seen by the perturbations.** If the graph of a nonstationary Floer trajectory
`u` meets an open set `O` of `(0, 1) × V`, then it does so at an open nonempty set of regular
points. -/
private theorem isOpen_nonempty_regularPoints
    (hJ' : ContDiff ℝ 1 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 2 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp) (hm : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hp : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop) (hne : ∃ z, fderiv ℝ u z (1, 0) ≠ 0)
    {O : Set (ℝ × V)} (hO : IsOpen O) (hC : ∃ z, (z.2, u z) ∈ O) :
    IsOpen (Floer.regularPoints u xm xp ∩ (fun z ↦ (z.2, u z)) ⁻¹' O) ∧
      (Floer.regularPoints u xm xp ∩ (fun z ↦ (z.2, u z)) ⁻¹' O).Nonempty := by
  have hO' : IsOpen ((fun z : ℝ × ℝ ↦ (z.2, u z)) ⁻¹' O) :=
    hO.preimage (continuous_snd.prodMk hu.continuous)
  refine ⟨(Floer.isOpen_regularPoints (hu.of_le one_le_two) hxm hxp hm hp).inter hO',
    (Floer.dense_regularPoints
    (J := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) hJ'
    (fun z ↦ by ext v; simp) hH hu hF
    (by simpa [stdComplexLineReal_eq] using hne) hxm hxp
    (fun t ↦ hm.tendsto_at t) fun t ↦ hp.tendsto_at t).inter_open_nonempty _ hO' hC |>.mono
      (inter_comm _ _).subset⟩

/-- The multiplier `1 + C` is invertible everywhere when it is over `[0, 1]`; elsewhere it is `1`.
-/
private theorem isUnit_one_add_carrierCayleyCoord (hK₀ : (K : Set (ℝ × V)) ⊆ Ioo 0 1 ×ˢ univ)
    {b : ω.CayleyCarrier K}
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + carrierCayleyCoord J b (t, y))) (q : ℝ × V) :
    IsUnit (1 + carrierCayleyCoord J b q) := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · exact hunit _ hq _
  · simp [carrierCayleyCoord_eq_zero_of_notMem (J := J) b fun h ↦
      hq (Ioo_subset_Icc_self (hK₀ h).1)]

/-- A smooth field of skew endomorphisms supported in `K` is an element of `𝓓_K`. -/
private theorem exists_contDiffMapSupportedIn_eq {Y : ℝ × V → V →L[ℝ] V}
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hYK : tsupport Y ⊆ K) (hYs : ∀ q, Y q ∈ ω.skewEndomorphisms) :
    ∃ Y' : 𝓓_{K}(ℝ × V, ω.skewEndomorphisms), ∀ q, (Y' q : V →L[ℝ] V) = Y q :=
  ⟨.of_support_subset (f := fun q ↦ ⟨Y q, hYs q⟩)
    (.of_subtypeVal_comp (Submodule.isClosed_of_finiteDimensional _) hY)
    fun _ hq ↦ hYK (subset_closure fun h ↦ hq (Subtype.ext h)), fun _ ↦ rfl⟩

/-- The multiplier `1 + C` is continuous. -/
private theorem continuous_one_add_carrierCayleyCoord
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (b : ω.CayleyCarrier K) : Continuous fun q : ℝ × V ↦ 1 + carrierCayleyCoord J b q :=
  continuous_const.add
    ((contDiff_carrierCayleyCoord hJ).continuous.comp (Continuous.prodMk_right b))

/-- The inverse of the multiplier `1 + C` is continuous. -/
private theorem continuous_inverse_one_add_carrierCayleyCoord
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hK₀ : (K : Set (ℝ × V)) ⊆ Ioo 0 1 ×ˢ univ) {b : ω.CayleyCarrier K}
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + carrierCayleyCoord J b (t, y))) :
    Continuous fun q : ℝ × V ↦ Ring.inverse (1 + carrierCayleyCoord J b q) :=
  continuous_iff_continuousAt.2 fun q ↦ by
    obtain ⟨a, ha⟩ := isUnit_one_add_carrierCayleyCoord hK₀ hunit q
    exact ContinuousAt.comp (g := Ring.inverse) (ha ▸ NormedRing.inverse_continuousAt a)
      (continuous_one_add_carrierCayleyCoord hJ b).continuousAt

/-- Multiplication by `1 + C` along `u` is an invertible operator of `Lᵖ`. -/
private theorem exists_isInvertible_ae_eq [Fact (1 ≤ p)]
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hK₀ : (K : Set (ℝ × V)) ⊆ Ioo 0 1 ×ˢ univ) {b : ω.CayleyCarrier K}
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + carrierCayleyCoord J b (t, y)))
    {u : ℝ × ℝ → V} (hu : Continuous u) {r : ℝ} (hr : ∀ z, ‖u z‖ ≤ r) :
    ∃ M : Lp V p stripMeasure →L[ℝ] Lp V p stripMeasure, M.IsInvertible ∧
      ∀ f, M f =ᵐ[stripMeasure] fun z ↦ (1 + carrierCayleyCoord J b (z.2, u z)) (f z) := by
  have hBc := continuous_one_add_carrierCayleyCoord hJ b
  have hBu := isUnit_one_add_carrierCayleyCoord hK₀ hunit
  have hBi := continuous_inverse_one_add_carrierCayleyCoord hJ hK₀ hunit
  have hmem {g : ℝ × V → V →L[ℝ] V} (hg : Continuous g) :
      MemLp (fun z ↦ g (z.2, u z)) ∞ stripMeasure :=
    (exists_ae_norm_comp_graph_le hg hr).elim fun C hC ↦
      memLp_top_of_bound (hg.comp (continuous_snd.prodMk hu)).aestronglyMeasurable C hC
  refine ⟨Lp.operatorMultiplication p ((hmem hBc).toLp _),
    Lp.isInvertible_operatorMultiplication_of_comp_eq_id (hmem hBc) (hmem hBi)
      (.of_forall fun z ↦ Ring.inverse_mul_cancel _ (hBu _))
      (.of_forall fun z ↦ Ring.mul_inverse_cancel _ (hBu _)), fun f ↦ ?_⟩
  filter_upwards [Lp.operatorMultiplication_ae ((hmem hBc).toLp _) f, (hmem hBc).coeFn_toLp]
    with z h₁ h₂
  rw [h₁, h₂]

/-- The derivative `∂_s u` of a `W^{1,p}` perturbation of the reference map is `Lᵖ`. -/
private theorem memLp_fderiv_one_zero [Fact (1 ≤ p)] (h2p : 2 < p) (hpt : p ≠ ∞) {w : ℝ × ℝ →ᵇ V}
    (hw : ContDiff ℝ 1 w) {S : Lp V p stripMeasure}
    (hS : S =ᵐ[stripMeasure] fun z ↦ fderiv ℝ w z (1, 0)) {x : CylinderSobolev.W1p V p}
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hux : ∀ z, u z = w z + continuousValue p x z) :
    MemLp (fun z ↦ fderiv ℝ u z (1, 0)) p stripMeasure := by
  obtain rfl : u = fun z ↦ w z + continuousValue p x z := funext hux
  exact (((Lp.memLp S).ae_eq hS).add
    (memLp_fderiv_add_continuousValue_sub h2p hpt hw hu (1, 0))).ae_eq
      (.of_forall fun z ↦ by simp)

/-- The Cayley defect of a solution is `Lᵖ` when `∂_s u` is. -/
private theorem memLp_cayleyDefect
    (hJ : Continuous fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ' : Continuous fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) {r : ℝ} (hr : ∀ z, ‖u z‖ ≤ r)
    (hus : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) p stripMeasure) :
    MemLp (ω.cayleyDefect J H u) p stripMeasure := by
  obtain ⟨N, hN⟩ := exists_ae_norm_comp_graph_le hJ hr
  obtain ⟨N', hN'⟩ := exists_ae_norm_comp_graph_le hJ' hr
  refine hus.of_le_mul (c := 1 + N * N')
    (continuous_cayleyDefect hJ hH hu).aestronglyMeasurable ?_
  filter_upwards [hN, hN'] with z h₁ h₂
  rw [cayleyDefect_def]
  set τ := fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z)
  -- By the Floer equation `∂_t u - X_H(u) = J' ∂_s u`.
  have hτ : τ = J' z.2 (u z) (fderiv ℝ u z (1, 0)) := by
    have hF' : fderiv ℝ u z (1, 0) + J' z.2 (u z) τ = 0 := by
      simpa only [floerOperator_zero_left, LinearMap.coe_toContinuousLinearMap'] using hF z
    rw [eq_neg_of_add_eq_zero_left hF', map_neg]
    simp
  have h₃ : ‖τ‖ ≤ N' * ‖fderiv ℝ u z (1, 0)‖ := by
    simpa only [hτ, LinearMap.coe_toContinuousLinearMap'] using
      ContinuousLinearMap.le_of_opNorm_le _ h₂ (fderiv ℝ u z (1, 0))
  have h₄ : ‖J z.2 (u z) τ‖ ≤ N * ‖τ‖ := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      ContinuousLinearMap.le_of_opNorm_le _ h₁ τ
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃ ((norm_nonneg _).trans h₁))
  linarith [norm_sub_le (fderiv ℝ u z (1, 0)) (J z.2 (u z) τ)]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A sum of bounded maps is bounded. -/
private theorem norm_le_of_eq_add {u : ℝ × ℝ → V} {w ξ : ℝ × ℝ →ᵇ V} (h : ∀ z, u z = w z + ξ z)
    (z : ℝ × ℝ) : ‖u z‖ ≤ ‖w‖ + ‖ξ‖ :=
  h z ▸ (norm_add_le _ _).trans (add_le_add (w.norm_coe_le_norm z) (ξ.norm_coe_le_norm z))

/-- **The derivative of the universal Floer section in the map.** Let `b` be a perturbation with
Cayley coordinate `C` such that `1 + C` is invertible, `J'` a `C¹` family with
`(1 + C) J' = (1 - C) J`, and `u = w + ξ` a `C¹` solution of the Floer equation of `(J', H)` whose
linearized operator `D_u` has essentially bounded coefficients. Then the derivative of the universal
section at `(ξ, b)` in the direction of `W^{1,p}` is `D_u` followed by the invertible operator of
multiplication by `1 + C`. In particular one is Fredholm, or surjective, exactly when the other
is. -/
theorem exists_isInvertible_fderiv_cayleyFloerSection_comp_inl_eq [Fact (1 ≤ p)]
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hK₀ : (K : Set (ℝ × V)) ⊆ Ioo 0 1 ×ˢ univ)
    {b : ω.CayleyCarrier K}
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + carrierCayleyCoord J b (t, y)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hJ' : ContDiff ℝ 1 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) (h2p : 2 < p) (hpt : p ≠ ∞)
    {w : ℝ × ℝ →ᵇ V} (hw : ContDiff ℝ 1 w) {S T : Lp V p stripMeasure}
    (hS : S =ᵐ[stripMeasure] fun z ↦ fderiv ℝ w z (1, 0))
    (hT : T =ᵐ[stripMeasure] fun z ↦
      fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z))
    {x : CylinderSobolev.W1p V p} (hux : ∀ z, u z = w z + continuousValue p x z)
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 + carrierCayleyCoord J b (t, y)) *
      (J' t y).toLinearMap.toContinuousLinearMap = (1 - carrierCayleyCoord J b (t, y)) *
        (J t y).toLinearMap.toContinuousLinearMap)
    (hM : MemLp (ω.floerJetCoeff (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u) ∞ stripMeasure) :
    ∃ M : Lp V p stripMeasure →L[ℝ] Lp V p stripMeasure, M.IsInvertible ∧
      (∀ f, M f =ᵐ[stripMeasure] fun z ↦ (1 + carrierCayleyCoord J b (z.2, u z)) (f z)) ∧
      (fderiv ℝ (cayleyFloerSection J H w S T) (x, b)).comp (.inl ℝ _ _) =
        M ∘L ω.floerSobolevOperator p (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun z ↦ H z.2) u := by
  obtain ⟨M, hMi, hMae⟩ := exists_isInvertible_ae_eq (p := p) hJ hK₀ hunit hu.continuous
    (norm_le_of_eq_add hux)
  exact ⟨M, hMi, hMae, ContinuousLinearMap.ext fun η ↦ Lp.ext <|
    (fderiv_cayleyFloerSection_apply_inl_ae hJ hH h2p hpt hw hS hT hu hux hJ' hrel hF
      hM η).trans (hMae _).symm⟩

section Main

variable [Fact (1 ≤ p)]
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y)) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hK₀ : (K : Set (ℝ × V)) ⊆ Ioo 0 1 ×ˢ univ) {b : ω.CayleyCarrier K}
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + carrierCayleyCoord J b (t, y)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hJ' : ContDiff ℝ 2 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ't : ∀ t y, ω.Tames (J' t y))
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp) (hm : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hp : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop) (hne : ∃ z, fderiv ℝ u z (1, 0) ≠ 0)
    (hC : ∃ z, (z.2, u z) ∈ interior (K : Set (ℝ × V)))
include hJ hJc hH hK₀ hunit hu hJ' hJ't hF hxm hxp hm hp hne hC

omit [Fact (1 ≤ p)] in
/-- **The cokernel of the universal operator vanishes.** A covector field annihilating the
derivatives of the universal section, in the map and in the perturbation, is zero. -/
private theorem ae_eq_zero_of_integral_stripMeasure {θ : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞}
    (hq : 1 < q) (hθ : MemLp θ q stripMeasure) {r : ℝ} (hr : ∀ z, ‖u z‖ ≤ r)
    (h₁ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1 → ∫ z, θ z ((1 + carrierCayleyCoord J b (z.2, u z))
        (ω.floerLinearization (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun z ↦ H z.2) u ξ z)) ∂stripMeasure = 0)
    (h₂ : ∀ Y : 𝓓_{K}(ℝ × V, ω.skewEndomorphisms),
      ∫ z, θ z (antilinearPart (J z.2 (u z)).toLinearMap.toContinuousLinearMap
        (J z.2 (u z)).toLinearMap.toContinuousLinearMap
        (Y (z.2, u z) : V →L[ℝ] V) (ω.cayleyDefect J H u z)) ∂stripMeasure = 0) :
    θ =ᵐ[stripMeasure] 0 := by
  set B : ℝ × ℝ → V →L[ℝ] V := fun z ↦ 1 + carrierCayleyCoord J b (z.2, u z)
  have hBc := continuous_one_add_carrierCayleyCoord hJ b
  have hB : Continuous B := hBc.comp (continuous_snd.prodMk hu.continuous)
  have hBu (z : ℝ × ℝ) : IsUnit (B z) := isUnit_one_add_carrierCayleyCoord hK₀ hunit _
  obtain ⟨hUo, hUne⟩ := isOpen_nonempty_regularPoints
    (hJ'.of_le one_le_two) (hH.of_le (WithTop.coe_le_coe.2 le_top)) hu hF hxm hxp hm hp hne
    isOpen_interior hC
  obtain ⟨C, hCb⟩ := exists_ae_norm_comp_graph_le hBc hr
  have hη : MemLp (fun z ↦ θ z ∘L B z) q stripMeasure :=
    hθ.of_le_mul (c := C) ((ContinuousLinearMap.compL ℝ V V ℝ).aestronglyMeasurable_comp₂
      hθ.aestronglyMeasurable hB.aestronglyMeasurable) (hCb.mono fun z hz ↦
        ((θ z).opNorm_comp_le (B z)).trans (by rw [mul_comm]; gcongr))
  -- Uniform convergence of the loops along an end is joint convergence in `(s, t)`.
  have hlim {x : ℝ → V} (hx : Continuous x) {l : Filter ℝ}
      (h : TendstoUniformly (fun s t ↦ u (s, t)) x l) (t : ℝ) : Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t)) :=
    TendstoUniformly.tendsto_comp (F := fun (q : ℝ × ℝ) t ↦ u (q.1, t))
      (fun U hU ↦ tendsto_fst.eventually (h U hU)) hx.continuousAt tendsto_snd
  have hη0 : (fun z ↦ θ z ∘L B z) =ᵐ[volume.restrict (univ ×ˢ Ioo (0 : ℝ) 1)] 0 := by
    refine ae_eq_zero_of_integral_floerLinearization_of_integral_antilinearPart (q := q)
      (A := fun z ↦ Ring.inverse (B z)) (Ω := univ ×ˢ Ioo (0 : ℝ) 1) (W := interior K)
      (U := Floer.regularPoints u xm xp ∩ (fun z ↦ (z.2, u z)) ⁻¹' interior K)
      hJ hJc hJ' hJ't
      (hH.of_le (WithTop.coe_le_coe.2 le_top)) hu (hlim hxm hm) (hlim hxp hp)
      (isOpen_univ.prod isOpen_Ioo) (isPreconnected_univ.prod isPreconnected_Ioo) hq
      (η := fun z ↦ θ z ∘L B z) (MemLp.memLpLoc (by rwa [← stripMeasure_eq_restrict_univ_prod_Ioo]))
      (fun ξ hξ hξc hξΩ ↦ ?_) hUo hUne
      (fun z hz ↦ ⟨mem_univ _, (hK₀ (interior_subset hz.2)).1⟩) inter_subset_left (fun z _ ↦ hF z)
      (fun z hz ↦ isOpen_interior.mem_nhds hz.2)
      ((continuous_inverse_one_add_carrierCayleyCoord hJ hK₀ hunit).comp
        (continuous_snd.prodMk hu.continuous)).continuousOn (fun z _ ↦ (hBu z).ringInverse)
      fun Y hY _ hYK hYs ↦ ?_
    · exact integral_floerLinearization_eq_zero_of_ae_eq hξΩ (EventuallyEq.refl _ _)
        (h₁ ξ hξ hξc hξΩ)
    · obtain ⟨Y', hY'⟩ := exists_contDiffMapSupportedIn_eq hY (hYK.trans interior_subset) hYs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ Ioo (0 : ℝ) 1)
        fun z hz ↦ ?_, ← stripMeasure_eq_restrict_univ_prod_Ioo]
      · refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (h₂ Y')
        rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hBu z),
          one_apply_eq_self, hY']
      · have : Y (z.2, u z) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hz ⟨mem_univ _, (hK₀ (interior_subset (hYK h))).1⟩
        simp [this]
  rw [← stripMeasure_eq_restrict_univ_prod_Ioo] at hη0
  filter_upwards [hη0] with z hz
  ext v
  have := DFunLike.congr_fun hz (Ring.inverse (B z) v)
  rwa [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hBu z)]
    at this

/-- **The universal Floer section is a submersion at its zeros.** Let `V` be uniformly convex, such
as an inner product space. Let `J` be a smooth family of structures compatible with `ω`, `K` a
compact subset of `(0, 1) × V`, and `b` a perturbation with Cayley coordinate `C` such that `1 + C`
is invertible. Let `J'` be the family with `(1 + C) J' = (1 - C) J`, of class `C²` and tamed by `ω`,
and let `u = w + ξ`, for `ξ ∈ W^{1,p}` and `2 < p < ∞`, be a nonstationary solution of the Floer
equation of `(J', H)` converging uniformly to loops at the two ends, whose graph `(t, u(s, t))`
meets the interior of `K`. If the linearized operator `D_u` has essentially bounded coefficients and
is Fredholm on `W^{1,p}`, then the derivative of the universal section at `(ξ, b)`, in the map and
the perturbation together, is surjective. -/
theorem surjective_fderiv_cayleyFloerSection [UniformConvexSpace V] (h2p : 2 < p) (hpt : p ≠ ∞)
    {w : ℝ × ℝ →ᵇ V} (hw : ContDiff ℝ 1 w) {S T : Lp V p stripMeasure}
    (hS : S =ᵐ[stripMeasure] fun z ↦ fderiv ℝ w z (1, 0))
    (hT : T =ᵐ[stripMeasure] fun z ↦
      fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z))
    {x : CylinderSobolev.W1p V p} (hux : ∀ z, u z = w z + continuousValue p x z)
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 + carrierCayleyCoord J b (t, y)) *
      (J' t y).toLinearMap.toContinuousLinearMap = (1 - carrierCayleyCoord J b (t, y)) *
        (J t y).toLinearMap.toContinuousLinearMap)
    (hM : MemLp (ω.floerJetCoeff (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u) ∞ stripMeasure)
    (hD : (ω.floerSobolevOperator p (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u).IsFredholm) :
    Surjective (fderiv ℝ (cayleyFloerSection J H w S T) (x, b)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hr := norm_le_of_eq_add hux
  set D := ω.floerSobolevOperator p (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun z ↦ H z.2) u
  set L := fderiv ℝ (cayleyFloerSection J H w S T) (x, b)
  -- Up to the invertible multiplier `1 + C`, the derivative in the map is `D_u`.
  obtain ⟨M, hMi, hMae, hinl⟩ := exists_isInvertible_fderiv_cayleyFloerSection_comp_inl_eq hJ hH hK₀
    hunit hu1 (hJ'.of_le one_le_two) hF h2p hpt hw hS hT hux hrel hM
  have hMD : (M ∘L D).IsFredholm := hMi.isFredholm.comp hD
  have htop := Lp.sup_span_eq_top_of_forall_ae_eq_zero (𝕜 := ℝ) (ENNReal.one_lt_two.trans h2p) hpt
    hMD.isClosed_range hMD.finite_coker (T := range fun c ↦ L (0, c)) fun θ h₁ h₂ ↦ ?_
  · refine LinearMap.range_eq_top.1 (top_le_iff.1 (htop ▸ sup_le ?_ (Submodule.span_le.2 ?_)))
    · rintro _ ⟨η, rfl⟩
      exact ⟨(η, 0), DFunLike.congr_fun hinl η⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨(0, c), rfl⟩
  refine ae_eq_zero_of_integral_stripMeasure hJ hJc hH hK₀ hunit hu hJ' hJ't hF hxm hxp hm hp hne hC
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 hpt.lt_top) (Lp.memLp θ) hr
    (fun ξ hξ hξc hξΩ ↦ ?_) fun Y ↦ ?_
  · obtain ⟨η, hη⟩ := exists_floerSobolevOperator_ae_eq_floerLinearization (p := p) hM
      (hξ.of_le (WithTop.coe_le_coe.2 le_top)) hξc hξΩ
    refine (integral_congr_ae ?_).trans (h₁ _ ⟨η, rfl⟩)
    filter_upwards [hη, hMae (D η)] with z hz hz'
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hz', hz]
  · obtain ⟨N, hN⟩ := exists_ae_norm_comp_graph_le hJ.continuous hr
    have hw₀ := memLp_cayleyDefect hJ.continuous hJ'.continuous
      (hH.of_le (by exact_mod_cast le_top)) hu1 hF hr (memLp_fderiv_one_zero h2p hpt hw hS hu1 hux)
    refine integral_antilinearPart_eq_zero (ι := ω.skewEndomorphisms.subtypeL) (fun _ ↦ le_rfl)
      (Lp.aestronglyMeasurable θ) hw₀.aestronglyMeasurable
      (hJ.continuous.comp (continuous_snd.prodMk hu.continuous)).aestronglyMeasurable
      (continuous_snd.prodMk hu.continuous) hN
      ((Lp.memLp θ).norm.integrable_mul hw₀.norm) (fun c ↦ ?_) Y
    refine (integral_congr_ae ?_).trans (h₂ _ ⟨c, rfl⟩)
    filter_upwards
      [fderiv_cayleyFloerSection_apply_inr_ae (b := b) hJ hH h2p hpt hw hS hT hu1 hux c] with z hz
    rw [hz, carrierCayleyCoord_def]
    simp only [Submodule.subtypeL_apply, Function.comp_apply]

end Main

end TauCeti.SymplecticForm
