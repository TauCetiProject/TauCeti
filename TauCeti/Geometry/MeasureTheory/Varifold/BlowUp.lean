/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary

/-!
# Dilations of varifolds in a Euclidean space

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`, a Radon measure on `W × G(E, k)`. For `x ∈ E` and `r > 0` let `η_{x,r}(y) = r⁻¹ (y - x)` be
the dilation that blows up the ball of radius `r` about `x` to the unit ball. Its differential is
`r⁻¹ id`, which maps every plane to itself with `k`-dimensional Jacobian `r⁻ᵏ`, so the varifold
push-forward of `V` along `η_{x,r}` is

`V_{x,r} = r⁻ᵏ · (image of V under (y, P) ↦ (r⁻¹ (y - x), P))`

(`Euclidean.blowUp V x r`). It is read as a measure on `E × G(E, k)`, the varifolds on the whole
of `E` (with `E` seen as the open set `⊤`), carried by `η_{x,r}(W)`. It is finite on the compact
subsets of `η_{x,r}(W)` (`Euclidean.blowUp_lt_top_of_isCompact`), which exhaust `E` as `r ↓ 0`
when `x ∈ W`; it need not be finite on the other compact sets. The varifold tangents of `V` at `x`
are the limits of `V_{x,r}` as `r ↓ 0` (Simon, *Lectures on Geometric Measure Theory*, §38 and
§42).

* **Scaling law.** The weight of `V_{x,r}` is the `k`-dimensional blow-up of the weight of `V`
  (`Euclidean.weight_blowUp`), so `‖V_{x,r}‖(A) = r⁻ᵏ ‖V‖(x + r A)`; the masses of balls about `0`
  are given by the density ratios of `‖V‖` at `x` (`Euclidean.weight_blowUp_ball`). Moreover
  `∫ f dV_{x,r} = r⁻ᵏ ∫ f(r⁻¹ (y - x), P) dV(y, P)` (`Euclidean.integral_blowUp`); dilations
  compose, `(V_{x,r})_{0,t} = V_{x,rt}` (`Euclidean.blowUp_blowUp`).
* Dilation commutes with sums, scalar multiples and the restriction `V⌞A`
  (`Euclidean.blowUp_restrict`), and it is continuous for varifold convergence against the test
  functions supported over `η_{x,r}(W)` (`Euclidean.tendsto_integral_blowUp`); for varifolds on
  all of `E` it is continuous for varifold convergence (`Euclidean.varifoldTendsto_blowUp`).
* The limits of the dilations at `x` depend only on `V` near `x`
  (`Euclidean.varifoldTendsto_blowUp_restrict_iff`).
* **First variation.** For a vector field `Y`,
  `∫ div_P Y d V_{x,r} = r^{1-k} ∫ div_P (Y ∘ η_{x,r}) dV`
  (`Euclidean.integral_tangentialDivergence_blowUp`), since `D(Y ∘ η_{x,r}) = r⁻¹ DY ∘ η_{x,r}`.
  Consequently dilations of stationary varifolds are stationary
  (`Euclidean.IsStationary.integral_tangentialDivergence_blowUp_eq_zero`,
  `Euclidean.IsStationary.blowUp`).
* For the line varifold `V` of `a + ℝu` with constant plane `P ∈ G(E, k)`,
  `V_{x,r} = r^{1-k} V'`, where `V'` is the line varifold of the dilated line `r⁻¹ (a - x) + ℝu`
  with the same plane (`Euclidean.blowUp_lineVarifold`); for `k = 1` the dilations of a line are
  lines, and those of a line through `x` are all the line through `0`
  (`Euclidean.blowUp_lineVarifold_one_dim`). The dilations of a half-line are given by the same
  formulas (`Euclidean.blowUp_halfLineVarifold`, `Euclidean.blowUp_halfLineVarifold_one_dim`). Both
  come from the formula for the image of any measure on `ℝ` under `t ↦ (a + t u, P)`
  (`Euclidean.blowUp_map_lineVarifoldParam`).

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 3.
* L. Simon, *Lectures on Geometric Measure Theory*, §38, §39 and §42.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal Distributions CompactlySupported

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
  {W : Opens E} {x : E} {r : ℝ}

/-! ### The dilation map -/

/-- The dilation `(y, P) ↦ (r⁻¹ (y - x), P)` of `W × G(E, k)` into `E × G(E, k)`. -/
private def blowUpMap (x : E) (r : ℝ) (p : W × grassmannian ℝ E k) :
    (⊤ : Opens E) × grassmannian ℝ E k :=
  (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2)

private theorem blowUpMap_apply (x : E) (r : ℝ) (p : W × grassmannian ℝ E k) :
    blowUpMap x r p = (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) :=
  rfl

private theorem continuous_blowUpMap (x : E) (r : ℝ) :
    Continuous (blowUpMap (W := W) (k := k) x r) :=
  ((continuous_const_smul r⁻¹).comp
    ((continuous_subtypeVal.comp continuous_fst).sub continuous_const)).subtype_mk _ |>.prodMk
    continuous_snd

private theorem isOpenEmbedding_blowUpMap (x : E) (hr : r ≠ 0) :
    IsOpenEmbedding (blowUpMap (W := W) (k := k) x r) := by
  have hη := (Measure.blowUpDilation x hr).isOpenEmbedding
  rw [Measure.coe_blowUpDilation] at hη
  have h : IsOpenEmbedding fun y : W ↦ (⟨r⁻¹ • ((y : E) - x), Opens.mem_top _⟩ : (⊤ : Opens E)) :=
    (IsOpenEmbedding.of_comp_iff _ (⊤ : Opens E).isOpenEmbedding').1
      (hη.comp W.isOpenEmbedding')
  exact h.prodMap .id

/-- The dilation map takes the pairs over `W` onto the pairs whose base point `y` has
`x + r y ∈ W`. -/
private theorem range_blowUpMap (x : E) (hr : r ≠ 0) :
    range (blowUpMap (W := W) (k := k) x r) = {q | x + r • (q.1 : E) ∈ W} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    simp [blowUpMap, smul_smul, mul_inv_cancel₀ hr]
  · intro hq
    exact ⟨(⟨x + r • (q.1 : E), hq⟩, q.2), by simp [blowUpMap, smul_smul, inv_mul_cancel₀ hr]⟩

/-- The pairs over `W` that the dilation sends into a compact set lying over `η_{x,r}(W)` form a
compact set. -/
private theorem isCompact_preimage_blowUpMap (hr : r ≠ 0)
    {K : Set ((⊤ : Opens E) × grassmannian ℝ E k)} (hK : IsCompact K)
    (hKW : ∀ q ∈ K, x + r • (q.1 : E) ∈ W) : IsCompact (blowUpMap (W := W) x r ⁻¹' K) := by
  refine (isOpenEmbedding_blowUpMap x hr).isInducing.isCompact_preimage' hK ?_
  rw [range_blowUpMap x hr]
  exact hKW

/-! ### The dilation of a varifold -/

variable [MeasurableSpace E]

/-- The **dilation** `V_{x,r} = (η_{x,r})_# V` of a varifold `V` on `W` by
`η_{x,r}(y) = r⁻¹ (y - x)`: the image of `V` under `(y, P) ↦ (r⁻¹ (y - x), P)` multiplied by
`r⁻ᵏ`, read as a measure on `E × G(E, k)` carried by `η_{x,r}(W)` (Simon, *Lectures on Geometric
Measure Theory*, §38). It is meant for `r > 0`. -/
def blowUp (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    Measure ((⊤ : Opens E) × grassmannian ℝ E k) :=
  (ENNReal.ofReal r)⁻¹ ^ k • V.map fun p ↦ (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2)

variable {V V₁ V₂ : Measure (W × grassmannian ℝ E k)}

/-- The defining formula of `Euclidean.blowUp`. -/
theorem blowUp_def (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    blowUp V x r = (ENNReal.ofReal r)⁻¹ ^ k •
      V.map fun p ↦ (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) :=
  (rfl)

private theorem blowUp_eq (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    blowUp V x r = (ENNReal.ofReal r)⁻¹ ^ k • V.map (blowUpMap x r) :=
  (rfl)

variable [BorelSpace E]

private theorem measurableEmbedding_blowUpMap (x : E) (hr : r ≠ 0) :
    MeasurableEmbedding (blowUpMap (W := W) (k := k) x r) :=
  (isOpenEmbedding_blowUpMap x hr).measurableEmbedding

/-- The dilation gives a set of pairs `r⁻ᵏ` times the mass that `V` gives to its preimage. -/
theorem blowUp_apply (hr : r ≠ 0) (s : Set ((⊤ : Opens E) × grassmannian ℝ E k)) :
    blowUp V x r s = (ENNReal.ofReal r)⁻¹ ^ k *
      V {p | ((⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) :
        (⊤ : Opens E) × grassmannian ℝ E k) ∈ s} := by
  rw [blowUp_eq, smul_apply, smul_eq_mul, (measurableEmbedding_blowUpMap x hr).map_apply V s]
  simp only [preimage, blowUpMap_apply]

/-- The mass of the dilation is `r⁻ᵏ` times the mass of `V`. -/
theorem blowUp_apply_univ (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    blowUp V x r univ = (ENNReal.ofReal r)⁻¹ ^ k * V univ := by
  rw [blowUp_eq, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_blowUpMap x r).measurable MeasurableSet.univ, preimage_univ]

omit [BorelSpace E] in
@[simp]
theorem blowUp_zero (x : E) (r : ℝ) : blowUp (0 : Measure (W × grassmannian ℝ E k)) x r = 0 := by
  simp [blowUp_def]

@[simp]
theorem blowUp_add (V₁ V₂ : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    blowUp (V₁ + V₂) x r = blowUp V₁ x r + blowUp V₂ x r := by
  rw [blowUp_eq, blowUp_eq, blowUp_eq,
    Measure.map_add _ _ (continuous_blowUpMap x r).measurable, smul_add]

@[simp]
theorem blowUp_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    [SMulCommClass ℝ≥0∞ R ℝ≥0∞] (c : R) (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    blowUp (c • V) x r = c • blowUp V x r := by
  rw [blowUp_eq, blowUp_eq, Measure.map_smul c (continuous_blowUpMap x r).measurable.aemeasurable,
    smul_comm]

omit [BorelSpace E] in
/-- Dilating about `0` by the factor `1` does nothing to a varifold on `E`. -/
@[simp]
theorem blowUp_zero_one (V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) : blowUp V 0 1 = V := by
  simp [blowUp_def]

/-- **Dilations compose**: `(V_{x,r})_{0,t} = V_{x,rt}`. -/
theorem blowUp_blowUp (V : Measure (W × grassmannian ℝ E k)) (x : E) (hr : 0 ≤ r) (t : ℝ) :
    blowUp (blowUp V x r) 0 t = blowUp V x (r * t) := by
  rw [blowUp_eq, blowUp_eq, blowUp_eq,
    Measure.map_smul (hf := (continuous_blowUpMap 0 t).measurable.aemeasurable),
    Measure.map_map (continuous_blowUpMap 0 t).measurable (continuous_blowUpMap x r).measurable,
    smul_smul]
  congr 1
  · simp [ENNReal.ofReal_mul hr, mul_pow, ENNReal.mul_inv, mul_comm]
  · congr 1
    ext p <;> simp [blowUpMap, smul_smul, mul_comm]

/-! ### Weight, integrals and local finiteness -/

/-- The weight of the dilation `V_{x,r}` is the `k`-dimensional blow-up `‖V‖_{x,r}` of the weight
of `V`; in particular `‖V_{x,r}‖(A) = r⁻ᵏ ‖V‖(x + r A)` for `r > 0`
(`MeasureTheory.Measure.blowUp_apply_vadd_smul`). -/
@[simp]
theorem weight_blowUp (V : Measure (W × grassmannian ℝ E k)) (x : E) (r : ℝ) :
    weight (blowUp V x r) = (weight V).blowUp k x r := by
  have hη : Measurable fun y : E ↦ r⁻¹ • (y - x) := (continuous_const_smul r⁻¹).measurable.comp
    (measurable_id.sub_const x)
  have hfst {U : Opens E} : Measurable fun p : U × grassmannian ℝ E k ↦ (p.1 : E) :=
    measurable_subtypeVal.comp measurable_fst
  rw [blowUp_eq, weight_smul, Measure.blowUp_def, weight_def, weight_def,
    Measure.map_map hfst (continuous_blowUpMap x r).measurable, Measure.map_map hη hfst]
  simp only [Function.comp_def, blowUpMap]

/-- For `r > 0`, the weight of the dilation `V_{x,r}` gives the ball `B_ρ(0)` the mass `ω_k ρᵏ`
times the density ratio of `‖V‖` at `x` at the radius `r ρ`. -/
theorem weight_blowUp_ball (V : Measure (W × grassmannian ℝ E k)) (x : E) (hr : 0 < r) (ρ : ℝ) :
    weight (blowUp V x r) (Metric.ball 0 ρ) =
      (weight V).densityRatio k x (r * ρ) *
        (TauCeti.unitBallVolume k * ENNReal.ofReal ρ ^ k) := by
  rw [weight_blowUp, ← Measure.densityRatio_blowUp hr,
    Measure.densityRatio_mul_unitBallVolume_mul_pow]

/-- Integrals against the dilation: `∫ f dV_{x,r} = r⁻ᵏ ∫ f(r⁻¹ (y - x), P) dV(y, P)`. -/
theorem integral_blowUp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hr : 0 < r)
    (V : Measure (W × grassmannian ℝ E k)) (x : E) (f : (⊤ : Opens E) × grassmannian ℝ E k → G) :
    ∫ q, f q ∂blowUp V x r =
      (r ^ k)⁻¹ • ∫ p, f (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) ∂V := by
  rw [blowUp_eq, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hr.le, inv_pow, (measurableEmbedding_blowUpMap x hr.ne').integral_map f]
  simp only [blowUpMap_apply]

/-- Lower integrals against the dilation:
`∫⁻ f dV_{x,r} = r⁻ᵏ ∫⁻ f(r⁻¹ (y - x), P) dV(y, P)`. -/
theorem lintegral_blowUp (hr : r ≠ 0) (V : Measure (W × grassmannian ℝ E k)) (x : E)
    (f : (⊤ : Opens E) × grassmannian ℝ E k → ℝ≥0∞) :
    ∫⁻ q, f q ∂blowUp V x r =
      (ENNReal.ofReal r)⁻¹ ^ k * ∫⁻ p, f (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) ∂V := by
  rw [blowUp_eq, lintegral_smul_measure, (measurableEmbedding_blowUpMap x hr).lintegral_map f]
  simp only [blowUpMap_apply, smul_eq_mul]

/-- The dilation of a varifold on `W` is finite on the compact sets lying over `η_{x,r}(W)`, that
is, of pairs `(y, P)` with `x + r y ∈ W`. -/
theorem blowUp_lt_top_of_isCompact [IsFiniteMeasureOnCompacts V] (hr : 0 < r)
    {K : Set ((⊤ : Opens E) × grassmannian ℝ E k)} (hK : IsCompact K)
    (hKW : ∀ q ∈ K, x + r • (q.1 : E) ∈ W) : blowUp V x r K < ∞ := by
  rw [blowUp_eq, smul_apply, smul_eq_mul,
    (measurableEmbedding_blowUpMap x hr.ne').map_apply]
  exact ENNReal.mul_lt_top (by simp [hr])
    (isCompact_preimage_blowUpMap hr.ne' hK hKW).measure_lt_top

/-- The dilation of a varifold on `E` is a varifold on `E`. -/
theorem isFiniteMeasureOnCompacts_blowUp (V : Measure ((⊤ : Opens E) × grassmannian ℝ E k))
    [IsFiniteMeasureOnCompacts V] (x : E) (hr : 0 < r) :
    IsFiniteMeasureOnCompacts (blowUp V x r) :=
  ⟨fun _ hK ↦ blowUp_lt_top_of_isCompact hr hK fun _ _ ↦ Opens.mem_top _⟩

/-- Dilation commutes with the restriction `V⌞A` to the pairs with base point in `A`: the dilation
of `V⌞A` is `V_{x,r}` restricted to the pairs whose base point `y` has `x + r y ∈ A`. -/
theorem blowUp_restrict (V : Measure (W × grassmannian ℝ E k)) (x : E) (hr : r ≠ 0) (A : Set E) :
    blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' A))) x r =
      (blowUp V x r).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' ((fun z ↦ r • z + x) ⁻¹' A))) := by
  rw [blowUp_eq, blowUp_eq, Measure.restrict_smul,
    (measurableEmbedding_blowUpMap x hr).restrict_map]
  congr 3
  ext p
  simp [blowUpMap, smul_smul, mul_inv_cancel₀ hr]

/-- The dilation of the restriction `restrictOpens V h` of `V` to an open set `W' ⊆ W` is the
dilation of `V` restricted to the pairs with base point in `W'`. -/
theorem blowUp_restrictOpens {W' : Opens E} (V : Measure (W × grassmannian ℝ E k)) (h : W' ≤ W)
    (x : E) (r : ℝ) : blowUp (restrictOpens V h) x r =
      blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' (W' : Set E)))) x r := by
  rw [blowUp_def, blowUp_def, ← map_restrictOpens h, Measure.map_map (by fun_prop)
    (measurableEmbedding_inclusion_prodMap h).measurable]
  -- `inclusion h` does not change the underlying point, so both dilation maps agree.
  simp [Function.comp_def]

/-- If `V` is finite on compact sets and `x ∈ W`, there is a ball `B_δ(x)` such that every dilation
at `x`, at a scale `s > 0`, of the restriction of `V` to the pairs over `B_δ(x)` is a finite
measure. By `Euclidean.varifoldTendsto_blowUp_restrict_iff` this restriction does not change the
limits of the dilations at `x`. -/
theorem exists_ball_forall_isFiniteMeasure_blowUp_restrict [IsFiniteMeasureOnCompacts V]
    (hx : x ∈ W) : ∃ δ > 0, ∀ s > 0, IsFiniteMeasure
      (blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' Metric.ball x δ))) x s) := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx)
  refine ⟨δ, hδ, fun s hs ↦ ⟨?_⟩⟩
  rw [blowUp_apply_univ, Measure.restrict_apply_univ, ← weight_apply measurableSet_ball]
  exact ENNReal.mul_lt_top (by simp [hs]) (weight_ball_ne_top hδW).lt_top

/-! ### Continuity under varifold convergence -/

/-- **Continuity of dilations under varifold convergence.** If `V_n → V` as varifolds on `W`,
then `∫ f d(V_n)_{x,r} → ∫ f dV_{x,r}` for every compactly supported continuous `f` on
`E × G(E, k)` supported over `η_{x,r}(W)`. -/
theorem tendsto_integral_blowUp {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} (h : TauCeti.VarifoldTendsto V V₀) (hr : 0 < r)
    (f : C_c((⊤ : Opens E) × grassmannian ℝ E k, ℝ))
    (hf : ∀ q ∈ tsupport f, x + r • (q.1 : E) ∈ W) :
    Tendsto (fun n ↦ ∫ q, f q ∂blowUp (V n) x r) atTop (𝓝 (∫ q, f q ∂blowUp V₀ x r)) := by
  let g : C_c(W × grassmannian ℝ E k, ℝ) :=
    { toFun := f ∘ blowUpMap x r
      continuous_toFun := f.continuous.comp (continuous_blowUpMap x r)
      hasCompactSupport' := HasCompactSupport.intro
        (isCompact_preimage_blowUpMap hr.ne' f.hasCompactSupport hf)
        fun _ hp ↦ image_eq_zero_of_notMem_tsupport (f := ⇑f) hp }
  have hg (p : W × grassmannian ℝ E k) :
      g p = f (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) := by
    simp [g, blowUpMap_apply]
  simp_rw [integral_blowUp hr, ← hg]
  exact (h.tendsto_integral g).const_smul _

/-- **Continuity of dilations under varifold convergence**, for varifolds on all of `E`: if
`V_n → V` then `(V_n)_{x,r} → V_{x,r}`. -/
theorem varifoldTendsto_blowUp {V : ℕ → Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
    {V₀ : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} (h : TauCeti.VarifoldTendsto V V₀)
    (x : E) (hr : 0 < r) : TauCeti.VarifoldTendsto (fun n ↦ blowUp (V n) x r) (blowUp V₀ x r) :=
  TauCeti.varifoldTendsto_iff.2 fun f ↦
    tendsto_integral_blowUp (x := x) h hr f fun _ _ ↦ Opens.mem_top _

/-- **Dilations at a point are local.** Restricting `V` to the pairs over a neighbourhood of `x`
does not change the limit of its dilations at `x`. -/
theorem varifoldTendsto_blowUp_restrict_iff {C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
    {r : ℕ → ℝ} {U : Set E} (hU : U ∈ 𝓝 x) (hr : Tendsto r atTop (𝓝[>] 0)) :
    TauCeti.VarifoldTendsto
        (fun n ↦ blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' U))) x (r n)) C ↔
      TauCeti.VarifoldTendsto (fun n ↦ blowUp V x (r n)) C := by
  simp only [TauCeti.varifoldTendsto_iff]
  refine forall_congr' fun f ↦ tendsto_congr' ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, hR, hfR⟩ := exists_forall_norm_fst_lt f.hasCompactSupport.isCompact
  have hrR : Tendsto (fun n ↦ r n * R) atTop (𝓝[>] 0) := by
    simpa using Filter.TendstoNhdsWithinIoi.mul_const hR hr
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    hrR.eventually (Ioo_mem_nhdsGT hε)] with n hn hnε
  rw [blowUp_restrict V x (ne_of_gt hn)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
  refine image_eq_zero_of_notMem_tsupport fun hqf ↦ hq (hεU ?_)
  rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hn)]
  exact (mul_lt_mul_of_pos_left (hfR q hqf) hn).trans hnε.2

/-! ### The first variation of a dilation -/

/-- **The first variation of a dilation**: for every vector field `Y`,
`∫ div_P Y d V_{x,r} = r^{1-k} ∫ div_P (Y ∘ η_{x,r}) dV`, where `η_{x,r}(y) = r⁻¹ (y - x)`. -/
theorem integral_tangentialDivergence_blowUp (V : Measure (W × grassmannian ℝ E k)) (x : E)
    (hr : 0 < r) (Y : E → E) :
    ∫ q, tangentialDivergence Y q.1 q.2 ∂blowUp V x r =
      r ^ (1 - k : ℤ) * ∫ p, tangentialDivergence (fun y ↦ Y (r⁻¹ • (y - x))) p.1 p.2 ∂V := by
  have hη (y : E) (P : E →L[ℝ] E) :
      tangentialDivergence Y (r⁻¹ • (y - x)) P =
        r * tangentialDivergence (fun y ↦ Y (r⁻¹ • (y - x))) y P := by
    rw [tangentialDivergence_comp_sub (fun z ↦ Y (r⁻¹ • z)), tangentialDivergence_comp_smul,
      mul_inv_cancel_left₀ hr.ne']
  rw [integral_blowUp hr, smul_eq_mul]
  simp only [hη, integral_const_mul, ← mul_assoc]
  rw [zpow_sub₀ hr.ne', zpow_one, zpow_natCast, div_eq_inv_mul]

/-- The first variation of `V_{x,r}` on a `C¹` field `Y` with compact support is `r^{1-k}` times
that of `V` on the test field `Y ∘ η_{x,r}`, when the latter is supported in `W`. -/
private theorem exists_integral_tangentialDivergence_blowUp_eq [IsFiniteMeasureOnCompacts V]
    (x : E) (hr : 0 < r) {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y)
    (hYW : ∀ y ∈ tsupport Y, x + r • y ∈ W) :
    ∃ X : 𝓓^{1}(W, E), (∀ y, X y = Y (r⁻¹ • (y - x))) ∧
      tsupport X = (fun y ↦ r⁻¹ • (y - x)) ⁻¹' tsupport Y ∧
      ∫ q, tangentialDivergence Y q.1 q.2 ∂blowUp V x r =
        r ^ (1 - k : ℤ) * firstVariation V X := by
  let η := Measure.blowUpDilation x hr.ne'
  have hη : ⇑η = fun y ↦ r⁻¹ • (y - x) := Measure.coe_blowUpDilation hr.ne'
  have hts : tsupport (Y ∘ η) = η ⁻¹' tsupport Y := tsupport_comp_eq_preimage Y η
  have hsupp : tsupport (Y ∘ η) ⊆ W := by
    rw [hts]
    intro y hy
    simpa [hη, smul_smul, mul_inv_cancel₀ hr.ne'] using hYW _ hy
  let X : 𝓓^{1}(W, E) := ⟨Y ∘ η, hY.comp (by rw [hη]; fun_prop), hYc.comp_homeomorph η, hsupp⟩
  have hX : ⇑X = fun y ↦ Y (r⁻¹ • (y - x)) := by
    simp [X, hη, Function.comp_def]
  refine ⟨X, congrFun hX, ?_, ?_⟩
  · rw [hX, ← hη, ← hts, hη, Function.comp_def]
  · rw [integral_tangentialDivergence_blowUp V x hr Y, firstVariation_apply, hX]

/-- **Dilations of a stationary varifold are stationary**: if `V` is stationary in `W`, then
`∫ div_P Y d V_{x,r} = 0` for every `C¹` vector field `Y` with compact support whose dilation
`Y ∘ η_{x,r}` is supported in `W`. -/
theorem IsStationary.integral_tangentialDivergence_blowUp_eq_zero [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (x : E) (hr : 0 < r) {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hYc : HasCompactSupport Y) (hYW : ∀ y ∈ tsupport Y, x + r • y ∈ W) :
    ∫ q, tangentialDivergence Y q.1 q.2 ∂blowUp V x r = 0 := by
  obtain ⟨X, -, -, hX⟩ := exists_integral_tangentialDivergence_blowUp_eq (V := V) x hr hY hYc hYW
  rw [hX, isStationary_iff.1 hV X, mul_zero]

/-- **The total first variation bounds the first variation of a dilation.** If `Y` is a `C¹` field
supported in the ball of radius `R` about `0` with `|Y| ≤ c`, the ball `B_{rR}(x)` lies in `W` and
`‖δV‖(B_{rR}(x))` is finite, then `|∫ div_P Y d V_{x,r}| ≤ c r^{1-k} ‖δV‖(B_{rR}(x))`. -/
theorem abs_integral_tangentialDivergence_blowUp_le [IsFiniteMeasureOnCompacts V] (hr : 0 < r)
    {R c : ℝ} (hW : Metric.ball x (r * R) ⊆ W)
    (hδ : firstVariationMass V (Metric.ball x (r * R)) ≠ ∞) {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hYR : tsupport Y ⊆ Metric.ball 0 R) (hc : ∀ y, ‖Y y‖ ≤ c) :
    |∫ q, tangentialDivergence Y q.1 q.2 ∂blowUp V x r| ≤
      c * (r ^ (1 - k : ℤ) * (firstVariationMass V (Metric.ball x (r * R))).toReal) := by
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_tsupport Y) (hYR.trans Metric.ball_subset_closedBall)
  obtain ⟨X, hXY, hXt, hX⟩ := exists_integral_tangentialDivergence_blowUp_eq (V := V) x hr hY hYc
    fun y hy ↦ hW <| by
      simpa [norm_smul, abs_of_pos hr] using mul_lt_mul_of_pos_left
        (mem_ball_zero_iff.1 (hYR hy)) hr
  have hXR : tsupport X ⊆ Metric.ball x (r * R) := by
    rw [hXt]
    intro y hy
    simpa [norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr, dist_eq_norm] using hYR hy
  rw [hX, abs_mul, abs_of_pos (zpow_pos hr _), mul_left_comm]
  gcongr
  exact abs_firstVariation_le_mul_firstVariationMass hδ hXR fun y ↦ (hXY y).symm ▸ hc _

/-- **Dilations of a stationary varifold on `E` are stationary.** -/
theorem IsStationary.blowUp {V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V) (x : E) (hr : 0 < r) :
    IsStationary (blowUp V x r) := by
  have := isFiniteMeasureOnCompacts_blowUp V x hr
  refine isStationary_iff.2 fun Y ↦ ?_
  rw [firstVariation_apply]
  exact hV.integral_tangentialDivergence_blowUp_eq_zero x hr Y.contDiff Y.hasCompactSupport
    fun _ _ ↦ Opens.mem_top _

/-! ### Lines -/

/-- The dilation about `x` of the image of a measure `μ` on `ℝ` under `t ↦ (a + t u, P)` is `r⁻ᵏ`
times the image, under `t ↦ (r⁻¹ (a - x) + t u, P)`, of the image of `μ` under `t ↦ r⁻¹ t`. -/
theorem blowUp_map_lineVarifoldParam (μ : Measure ℝ) (a u : E) (P : grassmannian ℝ E k) (x : E)
    (r : ℝ) :
    blowUp (μ.map (lineVarifoldParam a u P)) x r =
      (ENNReal.ofReal r)⁻¹ ^ k •
        (μ.map (r⁻¹ * ·)).map (lineVarifoldParam (r⁻¹ • (a - x)) u P) := by
  have hcomp : blowUpMap x r ∘ lineVarifoldParam a u P =
      lineVarifoldParam (r⁻¹ • (a - x)) u P ∘ (r⁻¹ * ·) := by
    ext t <;> simp [blowUpMap_apply, smul_sub, smul_add, smul_smul, add_sub_right_comm]
  rw [blowUp_eq, Measure.map_map (continuous_blowUpMap x r).measurable
      (continuous_lineVarifoldParam a u P).measurable, hcomp,
    Measure.map_map (continuous_lineVarifoldParam _ u P).measurable (measurable_const_mul _)]

/-- The dilation about `x` of the line varifold of `a + ℝu` with constant plane `P` is `r^{1-k}`
times the line varifold of the dilated line `r⁻¹ (a - x) + ℝu` with the same plane. -/
theorem blowUp_lineVarifold (a u : E) (P : grassmannian ℝ E k) (x : E) (hr : 0 < r) :
    blowUp (lineVarifold a u P) x r =
      ((ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal r) • lineVarifold (r⁻¹ • (a - x)) u P := by
  rw [lineVarifold_def, blowUp_map_lineVarifoldParam, Real.map_volume_mul_left (inv_ne_zero hr.ne'),
    inv_inv, abs_of_pos hr,
    Measure.map_smul _ (continuous_lineVarifoldParam _ u P).measurable.aemeasurable,
    ← lineVarifold_def, smul_smul]

/-- **The dilations of a line are lines**: for `1`-planes, the dilation about `x` of the line
varifold of `a + ℝu` with constant plane `P` is the line varifold of `r⁻¹ (a - x) + ℝu` with the
plane `P`, for every `r > 0`; for `a = x` this is the line through `0`, whatever `r`. -/
theorem blowUp_lineVarifold_one_dim (a u : E) (P : grassmannian ℝ E 1) (x : E) (hr : 0 < r) :
    blowUp (lineVarifold a u P) x r = lineVarifold (r⁻¹ • (a - x)) u P := by
  rw [blowUp_lineVarifold a u P x hr, pow_one,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top, one_smul]

/-- The dilation about `x` of the half-line varifold from `a` in the direction `u` with constant
plane `P` is `r^{1-k}` times the half-line varifold from `r⁻¹ (a - x)` in the same direction with
the same plane. -/
theorem blowUp_halfLineVarifold (a u : E) (P : grassmannian ℝ E k) (x : E) (hr : 0 < r) :
    blowUp (halfLineVarifold a u P) x r =
      ((ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal r) • halfLineVarifold (r⁻¹ • (a - x)) u P := by
  have hpre : (r⁻¹ * ·) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
    ext t
    simp [hr]
  have hvol : ((volume : Measure ℝ).restrict (Ioi 0)).map (r⁻¹ * ·) =
      ENNReal.ofReal r • (volume : Measure ℝ).restrict (Ioi 0) := by
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioi,
      Real.map_volume_mul_left (inv_ne_zero hr.ne'), inv_inv, abs_of_pos hr, Measure.restrict_smul]
  rw [halfLineVarifold_def, blowUp_map_lineVarifoldParam, hvol,
    Measure.map_smul _ (continuous_lineVarifoldParam _ u P).measurable.aemeasurable,
    ← halfLineVarifold_def, smul_smul]

/-- **The dilations of a half-line are half-lines**: for `1`-planes, the dilation about `x` of the
half-line varifold from `a` in the direction `u` with constant plane `P` is the half-line varifold
from `r⁻¹ (a - x)` in the same direction with the plane `P`, for every `r > 0`. For `a = x` this is
the half-line from `0`, whatever `r`. -/
theorem blowUp_halfLineVarifold_one_dim (a u : E) (P : grassmannian ℝ E 1) (x : E) (hr : 0 < r) :
    blowUp (halfLineVarifold a u P) x r = halfLineVarifold (r⁻¹ • (a - x)) u P := by
  rw [blowUp_halfLineVarifold a u P x hr, pow_one,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top, one_smul]

end Euclidean
