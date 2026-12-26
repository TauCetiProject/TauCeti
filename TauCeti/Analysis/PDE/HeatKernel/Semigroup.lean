/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The heat semigroup on `Lᵖ`

On a finite-dimensional real inner product space `E` of dimension `n`, convolution with the heat
kernel `K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))` defines, for `1 ≤ p < ∞`, the **heat
semigroup** `e^{tΔ}` on `Lᵖ(E; F)` with values in a real Banach space `F`:

`e^{tΔ} f = K_t ⋆ f = ∫ y, K_t(y) • f(· - y) dy` for `t > 0`, and `e^{0Δ} f = f`.

This file proves that it is a **strongly continuous contraction semigroup**:

* each `e^{tΔ}` is a contraction of `Lᵖ`, by Young's inequality, because `K_t ≥ 0` has mass one;
* `e^{(s+t)Δ} = e^{sΔ} e^{tΔ}`, from the Chapman–Kolmogorov identity `K_s ⋆ K_t = K_{s+t}` and
  associativity of convolution on `Lᵖ`;
* `e^{tΔ} f → f` in `Lᵖ` as `t → 0⁺`: the heat kernel is an approximate identity, applied to the
  continuous bounded `Lᵖ`-valued orbit `y ↦ f(· + y)` of translations.

It also proves that the semigroup is **positivity preserving** on real `Lᵖ`, since `K_t > 0`, and
**mass preserving** on `L¹`, `∫ e^{tΔ} f = ∫ f`, since `K_t` has mass one; so on nonnegative
functions it preserves the `L¹` norm.

For `t > 0` the class `e^{tΔ} f` is represented almost everywhere by the classical convolution
`K_t ⋆ f`; for essentially bounded `f`, `TauCeti.hasDerivAt_heatKernel_convolution` shows that
this convolution is smooth and solves the heat equation pointwise. The generator of the
semigroup, the Laplacian on `Lᵖ` with its natural domain, is not identified in this file.

The restriction `p < ∞` is essential: on `L^∞` the operators are still contractions, but the
semigroup is not strongly continuous at `0`.

## Main declarations

* `TauCeti.tendsto_convolutionLp_heatKernel`: `K_t ⋆ f → f` in `Lᵖ` as `t → 0⁺`.
* `TauCeti.heatSemigroup`: the heat semigroup on `Lᵖ`, as a `ContractionSemigroup`.
* `TauCeti.heatSemigroup_apply`, `TauCeti.heatSemigroup_apply_apply`: for `t ≠ 0`, the operator
  at time `t` is convolution with `K_t`.
* `TauCeti.heatSemigroup_realOperator`: the same for the real-time extension at `t > 0`.
* `TauCeti.heatSemigroup_zero`: the operator at time `0` is the identity.
* `TauCeti.heatSemigroup_ae_eq_convolution`: for `t ≠ 0`, `e^{tΔ} f` is represented almost
  everywhere by the classical convolution `K_t ⋆ f`.
* `TauCeti.compLpL_heatSemigroup`: the semigroup commutes with postcomposition by continuous
  linear maps.
* `TauCeti.compLpₗᵢ_heatSemigroup`: the same for postcomposition by linear isometries.
* `TauCeti.isSelfAdjoint_heatSemigroup`: on `L²`, the semigroup is self-adjoint;
  `TauCeti.integral_hilbertSchmidtInner_heatSemigroup`: so is its action on matrix fields, for the
  Hilbert–Schmidt pairing.
* `TauCeti.heatSemigroup_nonneg`, `TauCeti.heatSemigroup_mono`: the semigroup preserves
  positivity and order.
* `TauCeti.integral_heatSemigroup`: the semigroup preserves the integral on `L¹`.
* `TauCeti.norm_heatSemigroup_of_nonneg`: it preserves the `L¹` norm of nonnegative functions.
* `TauCeti.heatSemigroup_realOperator_heatKernel`: the semigroup sends the heat
  kernel `K_s` to `K_{t+s}`.
* `TauCeti.heatKernelL1`: the heat kernel `K_t` as an element of `L¹`, of norm one at positive
  times (`TauCeti.norm_heatKernelL1`), depending continuously on `t > 0`
  (`TauCeti.continuousOn_heatKernelL1`).

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.3.1.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter II, 2.12 (the diffusion semigroup).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Semigroups Topology
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The heat kernel is an approximate identity on `Lᵖ`.** For `1 ≤ p < ∞` and `f ∈ Lᵖ`,
`K_t ⋆ f → f` in `Lᵖ` as `t → 0⁺`. -/
theorem tendsto_convolutionLp_heatKernel [CompleteSpace F] (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    Tendsto (fun t : ℝ ↦ convolutionLp hp (heatKernel t) volume f) (𝓝[>] 0) (𝓝 f) := by
  -- Apply the pointwise approximate-identity theorem to the orbit of translations of `f`, a
  -- continuous `Lᵖ`-valued function of constant norm `‖f‖`, at the point `0`.
  set g : E → Lp F p (volume : Measure E) := fun y ↦ volume.translateLp p y f
  have hg : Continuous g := Measure.continuous_translateLp hp f
  have h := tendsto_heatKernel_convolution hg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (LinearIsometryEquiv.norm_map (volume.translateLp p y) f).le)
    (x₀ := 0) hg.continuousAt
  simp only [g, Measure.translateLp_zero] at h
  refine (h.comp (tendsto_id.prodMk tendsto_const_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply, id_eq, convolution_lsmul, zero_sub,
    convolutionLp_apply hp (integrable_heatKernel ht)]

/-- **The heat semigroup** `e^{tΔ}` on `Lᵖ(E; F)` for `1 ≤ p < ∞`: the identity at time `0`, and
convolution with the heat kernel `K_t` at time `t > 0` (`TauCeti.heatSemigroup_apply`). It is a
strongly continuous contraction semigroup. -/
def heatSemigroup [CompleteSpace F] (hp : p ≠ ∞) :
    ContractionSemigroup (Lp F p (volume : Measure E)) where
  toFun t := if t = 0 then .id ℝ _ else convolutionLp hp (heatKernel (t : ℝ)) volume
  map_zero' := ite_eq_left rfl
  map_add' s t := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hs' : 0 < (s : ℝ) := by positivity
    have ht' : 0 < (t : ℝ) := by positivity
    rw [ite_eq_right (add_pos (pos_iff_ne_zero.2 hs) (pos_iff_ne_zero.2 ht)).ne',
      ite_eq_right hs, ite_eq_right ht, NNReal.coe_add, ← heatKernel_convolution_heatKernel hs' ht',
      convolutionLp_convolution hp (integrable_heatKernel hs') (integrable_heatKernel ht')]
  continuousAt_zero' f := by
    rw [ContinuousAt, ite_eq_left rfl, ContinuousLinearMap.id_apply,
      ← nhdsNE_sup_pure]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa using mem_of_mem_nhds hs)
    -- Away from `t = 0` the operator is convolution with `K_t`, and `(t : ℝ) → 0⁺`.
    have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousWithinAt.tendsto.mono_right
        (by rw [NNReal.coe_zero]),
        eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ Set.mem_Ioi.2 (by positivity)⟩
    refine ((tendsto_convolutionLp_heatKernel hp f).comp hcoe).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ite_eq_right ht]
  contracting t := by
    split_ifs with ht
    · exact ContinuousLinearMap.norm_id_le
    · refine (norm_convolutionLp_le hp _).trans_eq ?_
      have ht' : 0 < (t : ℝ) := by positivity
      simp_rw [Real.norm_of_nonneg (heatKernel_pos ht' _).le, integral_heatKernel ht']

variable [CompleteSpace F]

/-- At time `0` the heat semigroup is the identity. -/
@[simp]
theorem heatSemigroup_zero (hp : p ≠ ∞) :
    heatSemigroup (E := E) (F := F) hp 0 = .id ℝ _ :=
  ite_eq_left rfl

/-- At a positive time `t` the heat semigroup is convolution with the heat kernel `K_t`. -/
theorem heatSemigroup_apply (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) :
    heatSemigroup (E := E) (F := F) hp t = convolutionLp hp (heatKernel t) volume :=
  ite_eq_right ht

/-- At a positive real time `t` the real-time extension of the heat semigroup is convolution with
the heat kernel `K_t`. -/
theorem heatSemigroup_realOperator (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    (heatSemigroup (E := E) (F := F) hp).realOperator t =
      convolutionLp hp (heatKernel t) volume := by
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    heatSemigroup_apply hp (Real.toNNReal_pos.2 ht).ne', Real.coe_toNNReal _ ht.le]

/-- At a positive time `t` the heat semigroup sends `f` to the `Lᵖ`-valued integral
`∫ y, K_t(y) • f(· - y) dy`. -/
theorem heatSemigroup_apply_apply (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    heatSemigroup hp t f = ∫ y, heatKernel t y • volume.translateLp p (-y) f := by
  rw [heatSemigroup_apply hp ht,
    convolutionLp_apply hp (integrable_heatKernel (by positivity))]

/-- At a positive time `t`, the heat semigroup applied to the class of `f ∈ Lᵖ` is represented
almost everywhere by the classical heat convolution `(K_t ⋆ f)(x) = ∫ y, K_t(y) • f(x - y) dy`. -/
theorem heatSemigroup_ae_eq_convolution (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) {f : E → F}
    (hf : MemLp f p volume) : heatSemigroup hp t (hf.toLp f) =ᵐ[volume] heatKernel t ⋆ f := by
  rw [heatSemigroup_apply hp ht]
  exact convolutionLp_ae_eq_convolution hp
    (integrable_heatKernel (by positivity)) hf

/-- At a positive time `t`, the heat semigroup applied to `f : Lp` is represented almost
everywhere by convolution of the heat kernel with the chosen representative of `f`. -/
theorem heatSemigroup_ae_eq_convolution_coeFn (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    heatSemigroup hp t f =ᵐ[volume] heatKernel t ⋆ (f : E → F) := by
  simpa only [Lp.toLp_coeFn] using heatSemigroup_ae_eq_convolution hp ht (Lp.memLp f)

/-- Splitting the evolution in two half-steps writes the heat semigroup at a positive time as the
heat convolution of an essentially bounded function: `e^{tΔ} f = K_{t/2} ⋆ e^{(t/2)Δ} f`. -/
theorem heatSemigroup_ae_eq_convolution_heatSemigroup_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    (heatSemigroup hp t f : E → F) =ᵐ[volume]
      heatKernel ((t / 2 : ℝ≥0) : ℝ) ⋆ (heatSemigroup hp (t / 2) f : E → F) := by
  have he : heatSemigroup hp t f = heatSemigroup hp (t / 2) (heatSemigroup hp (t / 2) f) := by
    simpa only [add_halves, Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      using (heatSemigroup hp).toStronglyContinuousSemigroup.map_add_apply (t / 2) (t / 2) f
  rw [he]
  exact heatSemigroup_ae_eq_convolution_coeFn hp (by positivity) _

/-- The heat semigroup commutes with postcomposition by a continuous linear map between Banach
spaces: `L ∘ e^{tΔ} f = e^{tΔ} (L ∘ f)`. -/
theorem compLpL_heatSemigroup {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hp : p ≠ ∞) (t : ℝ≥0) (L : F →L[ℝ] G) (f : Lp F p (volume : Measure E)) :
    L.compLpL p volume (heatSemigroup hp t f) = heatSemigroup hp t (L.compLpL p volume f) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [heatSemigroup_apply hp ht, heatSemigroup_apply hp ht, compLpL_convolutionLp]

/-- **The heat semigroup is self-adjoint** on `L²(E; H)`, for every real Hilbert space `H`: the
heat kernel is even. -/
theorem isSelfAdjoint_heatSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t : ℝ≥0) :
    IsSelfAdjoint (heatSemigroup (E := E) (F := H) (p := 2) ENNReal.ofNat_ne_top t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [heatSemigroup_zero]
    exact IsSelfAdjoint.one _
  rw [ContinuousLinearMap.isSelfAdjoint_iff', heatSemigroup_apply _ ht, adjoint_convolutionLp]
  simp only [heatKernel_neg]

/-- The heat semigroup commutes with postcomposition by a linear isometry:
`L ∘ e^{tΔ} f = e^{tΔ} (L ∘ f)`. -/
@[simp]
theorem compLpₗᵢ_heatSemigroup {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hp : p ≠ ∞) (t : ℝ≥0) (L : F →ₗᵢ[ℝ] G) (f : Lp F p (volume : Measure E)) :
    L.compLpₗᵢ p volume (heatSemigroup hp t f) = heatSemigroup hp t (L.compLpₗᵢ p volume f) := by
  simpa only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] using
    compLpL_heatSemigroup hp t L.toContinuousLinearMap f

/-- The heat flow does not increase the norm: `0 ≤ ‖f‖² - ‖e^{tΔ} f‖²`. -/
theorem norm_sq_sub_norm_heatSemigroup_sq_nonneg (hp : p ≠ ∞) (t : ℝ≥0)
    (f : Lp F p (volume : Measure E)) : 0 ≤ ‖f‖ ^ 2 - ‖heatSemigroup hp t f‖ ^ 2 :=
  sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _)
    (((heatSemigroup hp t).le_of_opNorm_le ((heatSemigroup hp).contracting t) f).trans_eq
      (one_mul _)) 2)

/-- **The heat semigroup is self-adjoint for the Hilbert–Schmidt pairing** of `L²` matrix fields:
`∫ ⟪e^{tΔ} G₁, G₂⟫_HS = ∫ ⟪G₁, e^{tΔ} G₂⟫_HS`. -/
theorem integral_hilbertSchmidtInner_heatSemigroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t : ℝ≥0)
    (G₁ G₂ : Lp (E →L[ℝ] H) 2 (volume : Measure E)) :
    ∫ x, (heatSemigroup ENNReal.ofNat_ne_top t G₁ x).hilbertSchmidtInner (G₂ x) =
      ∫ x, (G₁ x).hilbertSchmidtInner (heatSemigroup ENNReal.ofNat_ne_top t G₂ x) :=
  Lp.integral_hilbertSchmidtInner_of_isSymmetric (isSelfAdjoint_heatSemigroup t).isSymmetric
    (fun _ _ ↦ compLpL_heatSemigroup _ _ _ _) G₁ G₂

/-- **The heat semigroup preserves positivity.** If `f ∈ Lᵖ` is nonnegative almost everywhere,
so is `e^{tΔ} f`. -/
theorem heatSemigroup_nonneg (hp : p ≠ ∞) (t : ℝ≥0) {f : Lp ℝ p (volume : Measure E)}
    (hf : 0 ≤ f) : 0 ≤ heatSemigroup hp t f := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hf
  rw [heatSemigroup_apply hp ht]
  exact convolutionLp_nonneg hp (ae_of_all _ fun x ↦ (heatKernel_pos (by positivity) x).le) hf

/-- **The heat semigroup is monotone**: `f ≤ g` almost everywhere implies
`e^{tΔ} f ≤ e^{tΔ} g` almost everywhere. -/
theorem heatSemigroup_mono (hp : p ≠ ∞) (t : ℝ≥0) :
    Monotone (heatSemigroup (E := E) (F := ℝ) hp t) := fun f g hfg ↦ by
  simpa using heatSemigroup_nonneg hp t (sub_nonneg.2 hfg)

/-- **The heat semigroup preserves mass on `L¹`**: `∫ e^{tΔ} f = ∫ f` for `f ∈ L¹`. -/
@[simp]
theorem integral_heatSemigroup (t : ℝ≥0) (f : Lp F 1 (volume : Measure E)) :
    ∫ x, heatSemigroup ENNReal.one_ne_top t f x = ∫ x, f x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : 0 < (t : ℝ) := by positivity
  rw [heatSemigroup_apply ENNReal.one_ne_top ht, integral_convolutionLp,
    integral_heatKernel ht', one_smul]

/-- On nonnegative functions the heat semigroup preserves the `L¹` norm: for `0 ≤ f ∈ L¹`,
`‖e^{tΔ} f‖₁ = ‖f‖₁`. -/
theorem norm_heatSemigroup_of_nonneg (t : ℝ≥0) {f : Lp ℝ 1 (volume : Measure E)} (hf : 0 ≤ f) :
    ‖heatSemigroup ENNReal.one_ne_top t f‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_of_nonneg (heatSemigroup_nonneg ENNReal.one_ne_top t hf),
    L1.norm_eq_integral_of_nonneg hf, integral_heatSemigroup]

/-- **The heat semigroup moves the heat kernel forward in time.** For `s > 0` and `t ≥ 0`, if
`f, g ∈ Lᵖ` are the classes of `K_s` and `K_{t+s}`, then `e^{tΔ} f = g`: this is the
Chapman–Kolmogorov identity `K_t ⋆ K_s = K_{t+s}` read in `Lᵖ`. -/
theorem heatSemigroup_realOperator_heatKernel (hp : p ≠ ∞) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) {f g : Lp ℝ p (volume : Measure E)} (hf : f =ᵐ[volume] heatKernel s)
    (hg : g =ᵐ[volume] heatKernel (t + s)) : (heatSemigroup hp).realOperator t f = g := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_add] at hg
    rw [StronglyContinuousSemigroup.realOperator_zero_apply]
    exact Lp.ext (hf.trans hg.symm)
  rw [heatSemigroup_realOperator hp ht]
  refine Lp.ext ((convolutionLp_ae_eq_convolution_coeFn hp (integrable_heatKernel ht) f).trans ?_)
  rw [convolution_congr _ (ae_eq_refl _) hf,
    heatKernel_convolution_heatKernel ht hs]
  exact hg.symm

/-- The heat kernel `K_t` as an element of `L¹(E; ℝ)` for `t > 0`, and `0` for `t ≤ 0`. -/
def heatKernelL1 (t : ℝ) : Lp ℝ 1 (volume : Measure E) :=
  if ht : 0 < t then (integrable_heatKernel ht).toL1 _ else 0

/-- For `t > 0` the class `TauCeti.heatKernelL1 t` is represented by the heat kernel `K_t`. -/
theorem coeFn_heatKernelL1 {t : ℝ} (ht : 0 < t) :
    ⇑(heatKernelL1 (E := E) t) =ᵐ[volume] heatKernel t := by
  simp only [heatKernelL1, ht, ↓reduceDIte]
  exact Integrable.coeFn_toL1 _

/-- At nonpositive times `TauCeti.heatKernelL1` is the junk value `0`. -/
@[simp]
theorem heatKernelL1_of_nonpos {t : ℝ} (ht : t ≤ 0) : heatKernelL1 (E := E) t = 0 := by
  simp only [heatKernelL1, not_lt.2 ht, ↓reduceDIte]

/-- **Mass conservation in `L¹`**: at positive times the heat kernel has `L¹` norm one. -/
@[simp]
theorem norm_heatKernelL1 {t : ℝ} (ht : 0 < t) : ‖heatKernelL1 (E := E) t‖ = 1 := by
  rw [L1.norm_eq_integral_norm, integral_congr_ae ((coeFn_heatKernelL1 ht).mono fun x hx ↦ by
    rw [hx, Real.norm_of_nonneg (heatKernel_pos ht x).le]), integral_heatKernel ht]

/-- The heat kernel has `L¹` norm at most one (exactly one at positive times,
`TauCeti.norm_heatKernelL1`). -/
theorem norm_heatKernelL1_le (t : ℝ) : ‖heatKernelL1 (E := E) t‖ ≤ 1 := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [norm_heatKernelL1 ht]
  · rw [heatKernelL1_of_nonpos ht, norm_zero]
    exact zero_le_one

/-- **The heat kernels form a continuous curve in `L¹` at positive times**: by the
Chapman–Kolmogorov identity, near `t₀ > 0` the curve is an orbit of the strongly continuous heat
semigroup, started at the heat kernel at time `t₀ / 2`. -/
theorem continuousOn_heatKernelL1 : ContinuousOn (heatKernelL1 (E := E)) (Set.Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  set s : ℝ := t₀ / 2
  have hs : 0 < s := by positivity
  set S := (heatSemigroup (E := E) (F := ℝ) ENNReal.one_ne_top).toStronglyContinuousSemigroup
  have hcont : Continuous fun t : ℝ ↦ S.realOperator (t - s) (heatKernelL1 s) :=
    (S.continuous_realOperator_apply _).comp (by fun_prop)
  refine hcont.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with t (ht : s < t)
  refine heatSemigroup_realOperator_heatKernel ENNReal.one_ne_top hs (sub_nonneg.2 ht.le)
    (coeFn_heatKernelL1 hs) ?_
  rw [sub_add_cancel]
  exact coeFn_heatKernelL1 (hs.trans ht)

end TauCeti
