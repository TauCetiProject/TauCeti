/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Basic
import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.FullRange
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# `W^{1,r}` regularity of `W^{1,p}` solutions up to a boundary portion, for VMO coefficients

Let `1 < p ≤ ∞` and `1 ≤ r < ∞`. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`), let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ, Λ`, neither symmetric nor continuous, and let `U` be open. This file
treats functions `u ∈ W^{1,p}(Ω)` that solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω ∩ U`, `u = 0` on `∂Ω ∩ U`,

with `f, G ∈ Lʳ(Ω ∩ U)`. The equation is tested against `φ ∈ C_c^∞(Ω)` with support in `U`, and the
boundary condition means that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `U`.
If the operators `a(x)` have vanishing mean oscillation, then `u, ∇u ∈ Lʳ(Ω ∩ K)` for every compact
`K ⊆ U`, and

`‖u‖_{Lʳ(Ω ∩ K)} + ‖∇u‖_{Lʳ(Ω ∩ K)} ≤ C (‖G‖_{Lʳ} + ‖f‖_{Lʳ} + ‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`,

with the norms on the right over `Ω ∩ U`
(`TauCeti.PDE.exists_memLp_inter_and_eLpNorm_le_of_memVMO_of_contDiff_graph`). The solution does not
need to have finite energy: for `p < 2 = r` the theorem says that it has finite energy up to the
boundary portion. Off `∂Ω` it is the interior theorem
`TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO`, and for solutions in `W^{1,p}_0(Ω)`
with a datum in divergence form on all of `Ω` it is the global theorem
`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`.

The statement is uniform in the coefficients: there is a threshold `δ > 0`, depending only on `n`,
`p`, `r`, `λ` and `Λ`, such that one constant `C` serves all coefficients whose VMO modulus at a
given scale is at most `δ`
(`TauCeti.PDE.exists_memLp_inter_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`).

## The argument

Let `χ` be a cutoff supported in `U`, and `χ'` a second one, equal to one near the support of `χ`.
Suppose that `w = χ' u` lies in `W^{1,s}_0(Ω)`. Then `v = χ u` lies in `W^{1,s}_0(Ω)` and solves

`-∂ᵢ(aⁱʲ ∂ⱼv) = χ f + ⟪G, ∇χ⟫ - ⟨∇χ, a ∇w⟩ - div (χ G + w a ∇χ)` in all of `Ω`.

* By the Sobolev inequality `w ∈ Lᵗ` for `1/s - 1/t < 1/(n + 1)`, so the divergence datum lies in
  `Lᵗ` when `t ≤ r`.
* The scalar datum is only in `Lˢ`, but it is the divergence of the gradient of its Newtonian
  potential, which lies in `Lᵗ(Ω)` for the same range of `t`
  (`TauCeti.PDE.exists_eLpNorm_restrict_le_and_integral_inner_gradient_eq`).

So `v ∈ W^{1,t}_0(Ω)` by the global theorem. Every cutoff of `u` gains the same amount, and finitely
many steps, whose number depends only on `n`, `p` and `r`, reach the exponent `r`.

## Main declarations

* `TauCeti.PDE.exists_w1p0_ae_eq_mul_and_enorm_le_of_vmoModulus_le_of_contDiff_graph`: a cutoff of
  the solution lies in `W^{1,r}_0(Ω)`, uniformly in the VMO modulus.
* `TauCeti.PDE.exists_memLp_inter_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`: the solution
  and its gradient lie in `Lʳ(Ω ∩ K)`, uniformly in the VMO modulus.
* `TauCeti.PDE.exists_memLp_inter_and_eLpNorm_le_of_memVMO_of_contDiff_graph`: the same for a fixed
  coefficient matrix of vanishing mean oscillation.

## References

* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310.
* G. Di Fazio, *`Lᵖ` estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ContDiff ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Preliminary estimates -/

/-- **The Sobolev inequality below the critical exponent**, on a set of finite measure: for
`1 ≤ s ≤ t < ∞` with `1/s - 1/t < 1/(n + 1)`, the `Lᵗ` norm of `v ∈ W^{1,s}_0(Ω)` is bounded by its
`W^{1,s}` norm. -/
private theorem exists_eLpNorm_value_le_mul_enorm {Ω : Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    {s t : ℝ≥0∞} [Fact (1 ≤ s)] (hst : s ≤ t) (ht_top : t ≠ ⊤)
    (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) :
    ∃ C : ℝ≥0, ∀ v : W1p0 volume Ω s,
      eLpNorm (W1p.value (v : W1p volume Ω s)) t (volume.restrict Ω) ≤
        C * ‖(v : W1p volume Ω s)‖ₑ := by
  lift t to ℝ≥0 using ht_top
  set δ := s.toReal⁻¹ - (t : ℝ)⁻¹
  have hδ : δ < (Module.finrank ℝ E : ℝ)⁻¹ := by simpa [δ] using hgap
  set K : ℝ≥0∞ := ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
    volume.real (ball (0 : E) 1) ^ (-(Module.finrank ℝ E : ℝ)⁻¹) *
    ((1 - δ) / ((Module.finrank ℝ E : ℝ)⁻¹ - δ)) ^ (1 - δ)) *
    volume (Ω : Set E) ^ ((Module.finrank ℝ E : ℝ)⁻¹ - δ)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hΩ)
  refine ⟨K.toNNReal, fun v => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  refine (W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt hΩ hst rfl hδ
    v.property).trans ?_
  gcongr
  exact W1p.enorm_gradient_le _

/-- **Scalar data as divergence data, with a gain of integrability.** On a bounded `Ω`, a function
`k ∈ Lˢ` vanishing off `Ω` is minus the divergence, against the test functions of `Ω`, of a field in
`Lᵗ`, as long as `1/s - 1/t < 1/(n + 1)`. -/
private theorem exists_field {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {s t : ℝ≥0∞}
    [Fact (1 ≤ s)] (hst : s ≤ t) (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) :
    ∃ C : ℝ≥0, ∀ {k : E → ℝ}, MemLp k s volume → (∀ x ∉ (Ω : Set E), k x = 0) →
      ∃ H : E → E, MemLp H t volume ∧ eLpNorm H t volume ≤ C * eLpNorm k s volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, k x * φ x = ∫ x, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  have hs : (1 : ℝ≥0∞) ≤ s := Fact.out
  have hΩm := Ω.isOpen.measurableSet
  have hgap' : (Module.finrank ℝ E : ℝ) * (s.toReal⁻¹ - t.toReal⁻¹) < 1 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_add_one, mul_comm]
    rwa [← lt_div_iff₀ (by positivity), one_div]
  set K : ℝ := (volume.real (ball (0 : E) 1))⁻¹ * (rieszDiamConst (volume : Measure E) 1 s t *
    diam (Ω : Set E) ^ (1 - (Module.finrank ℝ E : ℝ) * (s.toReal⁻¹ - t.toReal⁻¹)))
  refine ⟨K.toNNReal, fun {k} hk hk0 => ?_⟩
  have hkc : HasCompactSupport k := HasCompactSupport.intro hΩ.isCompact_closure
    fun x hx => hk0 x fun h => hx (subset_closure h)
  have hki : Integrable k := ((hk.locallyIntegrable hs).integrableOn_isCompact
    hkc.isCompact).integrable_of_forall_notMem_eq_zero
      fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨H, -, hHle, hHφ⟩ :=
    exists_eLpNorm_restrict_le_and_integral_inner_gradient_eq volume hki hkc
  have hle : eLpNorm ((Ω : Set E).indicator H) t volume ≤ K.toNNReal * eLpNorm k s volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]
    exact (hHle hΩ hk0 hs hst hgap').trans (by gcongr; exacts [le_rfl, Measure.restrict_le_self])
  refine ⟨(Ω : Set E).indicator H, ?_, hle, fun φ => ?_⟩
  · exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hs.trans hst)).ne').2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hk.eLpNorm_lt_top))
  · rw [← hHφ φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ (Ω : Set E)
    · simp only [indicator_of_mem hx]
    · simp [indicator_of_notMem hx,
        gradient_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)]

/-- **Absorbing a scalar datum.** On a bounded `Ω`, a right side `k - div F₁` carried by `V ⊆ Ω`,
with `F₁ ∈ Lᵗ` and `k ∈ Lˢ`, is the divergence of a field in `Lᵗ(Ω)`, as long as
`1/s - 1/t < 1/(n + 1)`. -/
private theorem exists_field_add {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {s t : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ t)] (hst : s ≤ t)
    (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) :
    ∃ C : ℝ≥0, ∀ {V : Set E}, MeasurableSet V → V ⊆ Ω → ∀ {F₁ : E → E} {k : E → ℝ},
      MemLp (V.indicator F₁) t volume → MemLp (V.indicator k) s volume →
      ∃ F : E → E, MemLp F t (volume.restrict (Ω : Set E)) ∧
        eLpNorm F t (volume.restrict (Ω : Set E)) ≤
          eLpNorm (V.indicator F₁) t volume + C * eLpNorm (V.indicator k) s volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x in V, (⟪F₁ x, ∇ (φ : E → ℝ) x⟫_ℝ + k x * φ x) =
          -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  obtain ⟨C, hC⟩ := exists_field hΩ hst hgap
  refine ⟨C, fun {V} hV hVΩ {F₁ k} hF hk => ?_⟩
  obtain ⟨H, hH, hHle, hHφ⟩ := hC hk fun x hx => indicator_of_notMem (fun h => hx (hVΩ h)) _
  refine ⟨-(V.indicator F₁ + H), ((hF.add hH).neg).restrict _, ?_, fun φ => ?_⟩
  · rw [eLpNorm_neg]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_add_le Fact.out).trans (add_le_add_right hHle _))
  · rw [setIntegral_inner_add_mul_eq hV hF hk hH φ (hHφ φ), ← integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · simp only [Pi.neg_apply, inner_neg_left, neg_neg]
    · rw [gradient_of_notMem_tsupport fun h => hx (φ.tsupport_subset h), inner_zero_right, neg_zero]

/-! ### The localized problem -/

/-- The data and the solution of the local problem at a boundary portion: `u ∈ W^{1,p}(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω ∩ U`, with `f, G ∈ Lʳ(Ω ∩ U)`, and vanishes on
`∂Ω ∩ U`. -/
private structure IsBoundarySolution {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Opens E) (U : Set E)
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ≥0∞) (u : W1p volume Ω p) (G : E → E)
    (f : E → ℝ) : Prop where
  memLp_field : MemLp G r (volume.restrict ((Ω : Set E) ∩ U))
  memLp_scalar : MemLp f r (volume.restrict ((Ω : Set E) ∩ U))
  eq : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
    ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ
  zero : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∃ v : W1p0 volume Ω p, W1p.value (v : W1p volume Ω p) =ᵐ[volume.restrict Ω]
      fun x => χ x * W1p.value u x

/-- The right side of the estimates: the norms of the data in `Lʳ` and of `u`, `∇u` in `Lᵖ`, on
`Ω ∩ U`. -/
private noncomputable def dataNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E} (U : Set E) (r : ℝ≥0∞)
    (u : W1p volume Ω p) (G : E → E) (f : E → ℝ) : ℝ≥0∞ :=
  eLpNorm G r (volume.restrict ((Ω : Set E) ∩ U)) +
    eLpNorm f r (volume.restrict ((Ω : Set E) ∩ U)) +
    (eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) +
      eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)))

private theorem IsBoundarySolution.dataNorm_lt_top {p r : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E}
    {U : Set E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p volume Ω p} {G : E → E}
    {f : E → ℝ} (hu : IsBoundarySolution Ω U a r u G f) : dataNorm U r u G f < ⊤ := by
  have hle : volume.restrict ((Ω : Set E) ∩ U) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hu.memLp_field.eLpNorm_lt_top,
    hu.memLp_scalar.eLpNorm_lt_top⟩, ENNReal.add_lt_top.2
      ⟨((Lp.memLp (W1p.value u)).mono_measure hle).eLpNorm_lt_top,
        ((Lp.memLp (W1p.gradient u)).mono_measure hle).eLpNorm_lt_top⟩⟩

variable {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The gradient of an element of `W^{1,p}(Ω)` whose value is `χ u` is `χ ∇u + u ∇χ`. -/
private theorem gradient_ae_eq_of_value_ae_eq_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : W1p volume Ω p}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set E)] fun x => χ x * W1p.value u x) :
    W1p.gradient v =ᵐ[volume.restrict (Ω : Set E)]
      fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x := by
  obtain ⟨M, hM, hχM, hgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  have h : v = W1p.contDiffSMul χ hχ hM (fun x _ => hχM x) (fun x _ => hgM x) u :=
    W1p.ext_value_ae (hv.trans <| Filter.EventuallyEq.symm <|
      W1p.value_contDiffSMul_ae hχ hM (fun x _ => hχM x) (fun x _ => hgM x) u)
  rw [h]
  exact W1p.gradient_contDiffSMul_ae hχ hM (fun x _ => hχM x) (fun x _ => hgM x) u

/-- **The equation of a cutoff.** Let `v` be `χ u` for a cutoff `χ` supported in `U`, and let `w`
be `χ' u` for a second cutoff `χ' = 1` near the support of `χ`. Then `v` solves an equation in `Ω`
whose data `χ G + w a ∇χ` and `χ f + ⟪G, ∇χ⟫ - ⟨∇χ, a ∇w⟩` involve `u` only through `w`. -/
private theorem setIntegral_gradient_eq_of_cutoff {p r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hr : 1 ≤ r) (hΩ : volume (Ω : Set E) ≠ ⊤) (hU : IsOpen U) {χ χ' : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ' : tsupport χ ⊆ interior (χ' ⁻¹' {1})) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a volume) {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {u : W1p volume Ω p} {G : E → E} {f : E → ℝ} (hu : IsBoundarySolution Ω U a r u G f)
    {v w : W1p volume Ω s}
    (hv : W1p.gradient v =ᵐ[volume.restrict (Ω : Set E)]
      fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x)
    (hwv : W1p.value w =ᵐ[volume.restrict (Ω : Set E)] fun x => χ' x * W1p.value u x)
    (hwg : W1p.gradient w =ᵐ[volume.restrict (Ω : Set E)]
      fun x => χ' x • W1p.gradient u x + W1p.value u x • ∇ χ' x) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) =
      ∫ x in (Ω : Set E) ∩ U,
        (⟪χ x • G x + W1p.value w x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ χ x),
          ∇ (φ : E → ℝ) x⟫_ℝ +
        (χ x * f x + (⟪G x, ∇ χ x⟫_ℝ -
          matrixBilinearForm (a x) (∇ χ x) (W1p.gradient w x))) * φ x) := by
  set V : Opens E := Ω ⊓ ⟨U, hU⟩
  have hVΩ : V ≤ Ω := inf_le_left
  have hfin : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hVΩ).trans_lt hΩ.lt_top).ne
  have hVle : volume.restrict (V : Set E) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hVΩ le_rfl
  have hts : tsupport (fun x => χ x * φ x) ⊆ V := fun x hx =>
    ⟨φ.tsupport_subset (tsupport_mul_subset_right hx), hχU (tsupport_mul_subset_left hx)⟩
  have e1 := setIntegral_matrixBilinearForm_cutoff_eq ham hbd hVΩ (hu.memLp_field.integrable hr)
    (hu.memLp_scalar.integrable hr) (fun ψ hψ => hu.eq ψ (hψ.trans inter_subset_right)) hχ hχc 0 φ
    hts
  simp only [sub_zero] at e1
  -- Off `U` the gradient of `v` vanishes.
  have e2 : ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) =
      ∫ x in (V : Set E), matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (χ x • W1p.gradient u x + W1p.value u x • ∇ χ x) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hVΩ
      fun x hx => ?_]
    · exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])
    · obtain ⟨h1, h2⟩ := eq_zero_and_gradient_eq_zero_of_notMem_tsupport
        fun h => hx.2 ⟨hx.1, hχU h⟩
      simp only [h1, h2, zero_smul, smul_zero, add_zero, map_zero]
  rw [e2, e1]
  -- On the support of `χ`, where `χ' = 1` nearby, `w` and `∇w` are `u` and `∇u`.
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hVle hwv, ae_mono hVle hwg] with x h1 h2
  by_cases hx : x ∈ tsupport χ
  · have hx1 : χ' x = 1 := interior_subset (hχ' hx)
    have hx2 : ∇ χ' x = 0 := by
      have h : χ' =ᶠ[nhds x] fun _ => 1 := mem_interior_iff_mem_nhds.1 (hχ' hx)
      rw [h.gradient_eq, gradient_fun_const]
    rw [hx1, one_mul] at h1
    rw [hx1, hx2, one_smul, smul_zero, add_zero] at h2
    simp only [h1, h2]
  · obtain ⟨h3, h4⟩ := eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
    simp only [h3, h4, zero_smul, map_zero, smul_zero, zero_mul, inner_zero_right, zero_apply,
      sub_zero, add_zero]

/-- **The data of the localized problem are bounded.** For a cutoff `χ` with `|χ| ≤ 1`,
`1 ≤ s ≤ t ≤ r` and `1/s - 1/t < 1/(n + 1)`, the divergence datum `χ G + w a ∇χ` is bounded in
`Lᵗ(Ω ∩ U)` and the scalar datum `χ f + ⟪G, ∇χ⟫ - ⟨∇χ, a ∇w⟩` in `Lˢ(Ω ∩ U)` by the data of `u` and
the `W^{1,s}` norm of `w ∈ W^{1,s}_0(Ω)`. -/
private theorem exists_cutoff_data_le {p r s t : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hU : IsOpen U) (hst : s ≤ t) (htr : t ≤ r) (ht_top : t ≠ ⊤)
    (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, AEStronglyMeasurable a volume →
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) → ∀ {u : W1p volume Ω p} {G : E → E} {f : E → ℝ},
      MemLp G r (volume.restrict ((Ω : Set E) ∩ U)) →
      MemLp f r (volume.restrict ((Ω : Set E) ∩ U)) → ∀ w : W1p0 volume Ω s,
      eLpNorm (((Ω : Set E) ∩ U).indicator fun x => χ x • G x +
          W1p.value (w : W1p volume Ω s) x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ χ x)) t volume ≤
        C * (dataNorm U r u G f + ‖(w : W1p volume Ω s)‖ₑ) ∧
      eLpNorm (((Ω : Set E) ∩ U).indicator fun x => χ x * f x + (⟪G x, ∇ χ x⟫_ℝ -
          matrixBilinearForm (a x) (∇ χ x) (W1p.gradient (w : W1p volume Ω s) x))) s volume ≤
        C * (dataNorm U r u G f + ‖(w : W1p volume Ω s)‖ₑ) := by
  set V : Set E := (Ω : Set E) ∩ U
  have hVm : MeasurableSet V := (Ω.isOpen.inter hU).measurableSet
  have hsr := hst.trans htr
  have : Fact (1 ≤ t) := ⟨(Fact.out : 1 ≤ s).trans hst⟩
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_left).trans_lt hΩ.lt_top).ne
  have hVle : volume.restrict V ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  obtain ⟨L, -, -, hgL⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  have hgχ := ContDiff.continuous_gradient hχ (by simp)
  obtain ⟨S, hS⟩ := exists_eLpNorm_value_le_mul_enorm hΩ hst ht_top hgap
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ≥0, ∀ h : E → E, eLpNorm h t (volume.restrict V) ≤
      c * eLpNorm h r (volume.restrict V) := exists_eLpNorm_le_mul_eLpNorm_of_le htr
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ≥0, ∀ h : E → E, eLpNorm h s (volume.restrict V) ≤
      c * eLpNorm h r (volume.restrict V) := exists_eLpNorm_le_mul_eLpNorm_of_le hsr
  obtain ⟨c₃, hc₃⟩ : ∃ c : ℝ≥0, ∀ h : E → ℝ, eLpNorm h s (volume.restrict V) ≤
      c * eLpNorm h r (volume.restrict V) := exists_eLpNorm_le_mul_eLpNorm_of_le hsr
  refine ⟨(c₁ + (Lam * L).toNNReal * S) + (c₃ + (L.toNNReal * c₂ + (Lam * L).toNNReal)),
    fun {a} ham hbd {u G f} hG hf w => ?_⟩
  set N : ℝ≥0∞ := dataNorm U r u G f + ‖(w : W1p volume Ω s)‖ₑ
  have hGN : eLpNorm G r (volume.restrict V) ≤ N :=
    (le_self_add.trans le_self_add).trans le_self_add
  have hfN : eLpNorm f r (volume.restrict V) ≤ N :=
    (le_add_self.trans le_self_add).trans le_self_add
  have hwN : ‖(w : W1p volume Ω s)‖ₑ ≤ N := le_add_self
  have h1 := ((eLpNorm_mono_measure _ hVle).trans (hS w)).trans (mul_le_mul_right hwN _)
  have h2 : eLpNorm (W1p.gradient (w : W1p volume Ω s)) s (volume.restrict V) ≤ N :=
    ((eLpNorm_mono_measure _ hVle).trans_eq (Lp.eNorm_def _).symm).trans
      ((W1p.enorm_gradient_le _).trans hwN)
  have h3 := (hc₁ G).trans (mul_le_mul_right hGN _)
  have h4 := (hc₂ G).trans (mul_le_mul_right hGN _)
  have h5 := (hc₃ f).trans (mul_le_mul_right hfN _)
  have hF := eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le (p := t) ham hbd hVm
    hχ.continuous hχ1 hgχ hgL hG.aestronglyMeasurable
    ((Lp.aestronglyMeasurable (W1p.value (w : W1p volume Ω s))).mono_measure hVle)
  have hk := eLpNorm_indicator_cutoff_scalar_datum_le (p := s) (v := fun _ => 0) ham hbd hVm hχ
    hχ1 hgL le_rfl hf.aestronglyMeasurable aestronglyMeasurable_const hG.aestronglyMeasurable
    ((Lp.aestronglyMeasurable (W1p.gradient (w : W1p volume Ω s))).mono_measure hVle)
  simp only [mul_zero, add_zero, ENNReal.ofReal_zero, zero_mul] at hk
  rw [ENNReal.coe_add, add_mul]
  refine ⟨le_add_right (hF.trans ((add_le_add h3 (mul_le_mul_right h1 _)).trans_eq ?_)),
    le_add_left (hk.trans ((add_le_add h5 (add_le_add (mul_le_mul_right h4 _)
      (mul_le_mul_right h2 _))).trans_eq ?_))⟩ <;>
    simp only [ENNReal.ofReal] <;> push_cast <;> ring

/-- **The localized problem.** Let `χ` be a cutoff supported in `U` and let `v`, `w ∈ W^{1,s}_0(Ω)`
be `χ u` and `χ' u` for a second cutoff `χ' = 1` near the support of `χ`. Then `v` solves a problem
in `Ω` with a datum in divergence form, whose `Lᵗ` norm is bounded by the data of `u` and the
`W^{1,s}` norm of `w`, as long as `s ≤ t ≤ r` and `1/s - 1/t < 1/(n + 1)`. -/
private theorem exists_datum {p r s t : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hU : IsOpen U) (hst : s ≤ t) (htr : t ≤ r)
    (ht_top : t ≠ ⊤) (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) {χ χ' : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ1 : ∀ x, |χ x| ≤ 1) (hχ' : tsupport χ ⊆ interior (χ' ⁻¹' {1})) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, AEStronglyMeasurable a volume →
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) → ∀ {u : W1p volume Ω p} {G : E → E} {f : E → ℝ},
      IsBoundarySolution Ω U a r u G f → ∀ v w : W1p0 volume Ω s,
      W1p.gradient (v : W1p volume Ω s) =ᵐ[volume.restrict (Ω : Set E)]
        (fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x) →
      W1p.value (w : W1p volume Ω s) =ᵐ[volume.restrict (Ω : Set E)]
        (fun x => χ' x * W1p.value u x) →
      W1p.gradient (w : W1p volume Ω s) =ᵐ[volume.restrict (Ω : Set E)]
        (fun x => χ' x • W1p.gradient u x + W1p.value u x • ∇ χ' x) →
      ∃ F : E → E, MemLp F t (volume.restrict (Ω : Set E)) ∧
        eLpNorm F t (volume.restrict (Ω : Set E)) ≤
          C * (dataNorm U r u G f + ‖(w : W1p volume Ω s)‖ₑ) ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient (v : W1p volume Ω s) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  have hVm : MeasurableSet ((Ω : Set E) ∩ U) := (Ω.isOpen.inter hU).measurableSet
  have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
  have ht1 : 1 ≤ t := hs1.trans hst
  have : Fact (1 ≤ t) := ⟨ht1⟩
  obtain ⟨C, hC⟩ := exists_cutoff_data_le (p := p) hΩ.measure_lt_top.ne hU hst htr ht_top hgap hχ
    hχc hχ1 Lam
  obtain ⟨D, hD⟩ := exists_field_add hΩ hst hgap
  refine ⟨C + D * C, fun {a} ham hbd {u G f} hu v w hv hwv hwg => ?_⟩
  obtain ⟨hF, hk⟩ := hC ham hbd (u := u) hu.memLp_field hu.memLp_scalar w
  have hN : C * (dataNorm U r u G f + ‖(w : W1p volume Ω s)‖ₑ) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hu.dataNorm_lt_top, eNorm_lt_top⟩)
  obtain ⟨F, hFm, hFle, hFφ⟩ := hD hVm inter_subset_left
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le ht1).ne').2 (hF.trans_lt hN))
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hs1).ne').2 (hk.trans_lt hN))
  refine ⟨F, hFm, hFle.trans ((add_le_add hF (mul_le_mul_right hk _)).trans_eq ?_), fun φ =>
    (setIntegral_gradient_eq_of_cutoff (ht1.trans htr) hΩ.measure_lt_top.ne hU hχ hχc hχU hχ' ham
      hbd hu hv hwv hwg φ).trans (hFφ φ)⟩
  push_cast
  ring

/-! ### Raising the exponent -/

variable (n) in
/-- **The gain of integrability from `p` to `s`** at a boundary portion of a bounded `C¹` domain,
for data in `Lʳ`: every cutoff `χ u` of a solution lies in `W^{1,s}_0(Ω)`, with an estimate. -/
private def BoundaryGain (lam Lam : ℝ) (p r s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ s)] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
    (Ω : Set E).HasC1GraphBoundary → ∀ {U : Set E}, IsOpen U → ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ →
    HasCompactSupport χ → tsupport χ ⊆ U → (∀ x, |χ x| ≤ 1) → ∀ {r₀ : ℝ}, 0 < r₀ →
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {u : W1p volume Ω p} {G : E → E} {f : E → ℝ}, IsBoundarySolution Ω U a r u G f →
        ∃ v : W1p0 volume Ω s,
          W1p.value (v : W1p volume Ω s) =ᵐ[volume.restrict (Ω : Set E)]
            (fun x => χ x * W1p.value u x) ∧
          W1p.gradient (v : W1p volume Ω s) =ᵐ[volume.restrict (Ω : Set E)]
            (fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x) ∧
          ‖(v : W1p volume Ω s)‖ₑ ≤ C * dataNorm U r u G f

/-- **A cutoff in the original exponent.** If `v ∈ W^{1,p}(Ω)` is `χ u` for a cutoff `χ` supported
in `U` with `|χ| ≤ 1` and `‖∇χ‖ ≤ L`, then the norms of `v` and `∇v` over `Ω` are bounded by those
of `u` and `∇u` over `Ω ∩ U`. -/
private theorem eLpNorm_value_le_and_eLpNorm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hU : IsOpen U)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ1 : ∀ x, |χ x| ≤ 1) {L : ℝ} (hgL : ∀ x, ‖∇ χ x‖ ≤ L) {u v : W1p volume Ω p}
    (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set E)] fun x => χ x * W1p.value u x) :
    eLpNorm (W1p.value v) p (volume.restrict (Ω : Set E)) ≤
        eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) ∧
      eLpNorm (W1p.gradient v) p (volume.restrict (Ω : Set E)) ≤
        eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)) +
          ENNReal.ofReal L * eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) := by
  have hVle : volume.restrict ((Ω : Set E) ∩ U) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hum := (Lp.aestronglyMeasurable (W1p.value u)).mono_measure hVle
  have hgm := (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hVle
  have hgχ : Continuous (∇ χ) := ContDiff.continuous_gradient hχ (by simp)
  have hmeas : (volume.restrict (Ω : Set E)).restrict U = volume.restrict ((Ω : Set E) ∩ U) := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_comm]
  constructor
  · rw [eLpNorm_congr_ae hv, ← eLpNorm_restrict_eq_of_support_subset
      (f := fun x => χ x * W1p.value u x)
      (hχ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value u)))
      (s := U) fun x hx => hχU (subset_tsupport _ (left_ne_zero_of_mul hx)), hmeas]
    refine eLpNorm_mono (hχ.continuous.aestronglyMeasurable.mul hum) fun x => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
  · have hsupp : (fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x).support ⊆ U := by
      intro x hx
      by_contra hxU
      obtain ⟨h1, h2⟩ := eq_zero_and_gradient_eq_zero_of_notMem_tsupport fun h => hxU (hχU h)
      exact hx (by simp only [h1, h2, zero_smul, smul_zero, add_zero])
    rw [eLpNorm_congr_ae (gradient_ae_eq_of_value_ae_eq_mul hχ hχc hv),
      ← eLpNorm_restrict_eq_of_support_subset
        (f := fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x)
        ((hχ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (W1p.gradient u))).add
          ((Lp.aestronglyMeasurable (W1p.value u)).smul hgχ.aestronglyMeasurable)) hsupp, hmeas]
    refine (eLpNorm_add_le (f := fun x => χ x • W1p.gradient u x)
      (g := fun x => W1p.value u x • ∇ χ x) Fact.out).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono (hχ.continuous.aestronglyMeasurable.smul hgm) fun x => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hum.smul hgχ.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_) p
      rw [Pi.smul_apply', norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgL x) (norm_nonneg _)

/-- For `s ≤ p` the gain is Hölder's inequality and the boundary condition on `u`. -/
private theorem boundaryGain_of_le {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)] (hsp : s ≤ p)
    (lam Lam : ℝ) (r : ℝ≥0∞) : BoundaryGain n lam Lam p r s := by
  refine ⟨1, one_pos, fun {Ω} hΩ _ {U} hU {χ} hχ hχc hχU hχ1 {r₀} _ => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨L, -, -, hgL⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ h : E → ℝ, eLpNorm h s (volume.restrict (Ω : Set E)) ≤
      c * eLpNorm h p (volume.restrict (Ω : Set E)) := exists_eLpNorm_le_mul_eLpNorm_of_le hsp
  obtain ⟨c', hc'⟩ : ∃ c : ℝ≥0, ∀ h : E → E, eLpNorm h s (volume.restrict (Ω : Set E)) ≤
      c * eLpNorm h p (volume.restrict (Ω : Set E)) := exists_eLpNorm_le_mul_eLpNorm_of_le hsp
  refine ⟨c + c' * (1 + L.toNNReal), fun {a} _ _ _ {u G f} hu => ?_⟩
  obtain ⟨v, hv⟩ := hu.zero χ hχ hχc hχU
  have hval : W1p.value (W1p.ofExponentLE hsp (v : W1p volume Ω p)) =ᵐ[volume.restrict (Ω : Set E)]
      W1p.value (v : W1p volume Ω p) := (W1p.coeFn_value_ofExponentLE hsp _).eventuallyEq
  have hgrad : W1p.gradient (W1p.ofExponentLE hsp (v : W1p volume Ω p))
      =ᵐ[volume.restrict (Ω : Set E)] W1p.gradient (v : W1p volume Ω p) :=
    (W1p.coeFn_gradient_ofExponentLE hsp _).eventuallyEq
  refine ⟨⟨_, W1p.ofExponentLE_mem_w1p0Submodule hsp v.property⟩, hval.trans hv,
    hgrad.trans (gradient_ae_eq_of_value_ae_eq_mul hχ hχc hv), ?_⟩
  obtain ⟨h1, h2⟩ := eLpNorm_value_le_and_eLpNorm_gradient_le hU hχ hχc hχU hχ1 hgL hv
  have hX : eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) ≤ dataNorm U r u G f :=
    le_self_add.trans le_add_self
  have hY : eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)) ≤ dataNorm U r u G f :=
    le_add_self.trans le_add_self
  refine (W1p.enorm_le_enorm_value_add_enorm_gradient _).trans ?_
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hval, eLpNorm_congr_ae hgrad]
  refine (add_le_add
    ((hc _).trans (mul_le_mul_right (h1.trans hX) _))
    ((hc' _).trans
      (mul_le_mul_right (h2.trans (add_le_add hY (mul_le_mul_right hX _))) _))).trans_eq ?_
  simp only [ENNReal.ofReal]
  push_cast
  ring

/-- **One step of the bootstrap.** The gain of integrability to `s` gives the gain to every
`t ≥ s` with `t ≤ r` and `1/s - 1/t < 1/(n + 1)`. -/
private theorem BoundaryGain.step {p r s t : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    {lam Lam : ℝ} (hs : BoundaryGain n lam Lam p r s) (hs1 : 1 < s) (hst : s ≤ t) (htr : t ≤ r)
    (ht_top : t ≠ ⊤) (hgap : s.toReal⁻¹ - t.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) :
    BoundaryGain n lam Lam p r t := by
  rcases le_or_gt lam 0 with hlam | hlam
  · refine ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨0, fun _ hell => ?_⟩⟩
    exact absurd hell.pos hlam.not_gt
  obtain ⟨δ₁, hδ₁, H₁⟩ := hs
  obtain ⟨C₂, δ₂, hδ₂, H₂⟩ :=
    exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph (n := n) hs1
      (hs1.trans_le hst) ht_top (Lam / lam)
  refine ⟨min δ₁ (lam * δ₂), lt_min hδ₁ (mul_pos hlam hδ₂),
    fun {Ω} hΩ hbdry {U} hU {χ} hχ hχc hχU hχ1 {r₀} hr₀ => ?_⟩
  -- A second cutoff, equal to one near the support of `χ`.
  obtain ⟨ψ, -, hψ, hψr, hψ1, hψc, hψU, -, -, -⟩ :=
    hχc.isCompact.exists_contDiff_cutoff_with_bounds hU hχU
  have hψ_abs (x : E) : |ψ x| ≤ 1 := by
    have h := hψr (mem_range_self x)
    rw [abs_of_nonneg h.1]
    exact h.2
  obtain ⟨Cv, hCv⟩ := H₁ hΩ hbdry hU hχ hχc hχU hχ1 hr₀
  obtain ⟨Cw, hCw⟩ := H₁ hΩ hbdry hU hψ hψc hψU hψ_abs hr₀
  obtain ⟨D, hD⟩ := exists_datum (p := p) hΩ hU hst htr ht_top hgap hχ hχc hχU hχ1 hψ1 Lam
  obtain ⟨S, hS⟩ := exists_eLpNorm_value_le_mul_enorm hΩ.measure_lt_top.ne hst ht_top hgap
  obtain ⟨R, hR, H₃⟩ := H₂ hΩ hbdry
  obtain ⟨C₃, hC₃⟩ := exists_coe_eq_mul_one_add_rpow C₂ hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨S * Cv + C₃ * (D * (1 + Cw)) / lam.toNNReal, fun {a} ham hell hη {u G f} hu => ?_⟩
  have hη₁ := hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hη₂ := hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨v, hv, hvg, hvn⟩ := hCv ham hell hη₁ hu
  obtain ⟨w, hw, hwg, hwn⟩ := hCw ham hell hη₁ hu
  obtain ⟨F, hF, hFn, heq⟩ := hD ham (fun x => hell.opNorm_matrixBilinearForm_le (mem_univ x)) hu
    v w hvg hw hwg
  obtain ⟨z, hz, hzg, hzn⟩ := H₃ hr₀ ham hell (div_mul_cancel₀ Lam hlam.ne').ge hη₂ v F hF heq
  refine ⟨z, hz.trans hv, hzg.trans hvg, (W1p.enorm_le_enorm_value_add_enorm_gradient _).trans ?_⟩
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hz, eLpNorm_congr_ae hzg]
  rw [← hC₃] at hzn
  have h1 := (hS v).trans (mul_le_mul_right hvn _)
  have h2 := hzn.trans (ENNReal.div_le_div_right (mul_le_mul_right
    (hFn.trans (mul_le_mul_right (add_le_add_right hwn _) _)) _) _)
  refine (add_le_add h1 h2).trans_eq ?_
  rw [ENNReal.coe_add, ENNReal.coe_div (Real.toNNReal_pos.2 hlam).ne', ENNReal.ofReal,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  push_cast
  ring

/-- **Iterating the step.** After `k` steps every `t` with `p ≤ t ≤ r` and `1/p ≤ 1/t + k ν` is
reached, where `ν = 1/(2 (n + 1))`. -/
private theorem boundaryGain_of_inv_le {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤)
    (lam Lam : ℝ) (k : ℕ) : ∀ (t : ℝ≥0∞) [Fact (1 ≤ t)], p ≤ t → t ≤ r →
      p⁻¹ ≤ t⁻¹ + k * ENNReal.ofReal (((n : ℝ) + 1)⁻¹ / 2) → BoundaryGain n lam Lam p r t := by
  induction k with
  | zero =>
    intro t _ _ _ hk
    rw [Nat.cast_zero, zero_mul, add_zero, ENNReal.inv_le_inv] at hk
    exact boundaryGain_of_le hk lam Lam r
  | succ k ih =>
    intro t _ hpt htr hk
    set ν : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) + 1)⁻¹ / 2)
    -- The last step starts at `s` with `1/s = min (1/p) (1/t + ν)`.
    set s : ℝ≥0∞ := (min p⁻¹ (t⁻¹ + ν))⁻¹
    have hs : s⁻¹ = min p⁻¹ (t⁻¹ + ν) := inv_inv _
    have hst : s ≤ t := by
      rw [← ENNReal.inv_le_inv, hs]
      exact le_min (ENNReal.inv_le_inv.2 hpt) le_self_add
    have hps : p ≤ s := by
      rw [← ENNReal.inv_le_inv, hs]
      exact min_le_left _ _
    have hs1 : 1 < s := hp.trans_le hps
    have : Fact (1 ≤ s) := ⟨hs1.le⟩
    have ht0 : t⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ t)).ne'
    refine (ih s hps (hst.trans htr) ?_).step hs1 hst htr (ne_top_of_le_ne_top hr_top htr) ?_
    · rw [hs, ← min_add_add_right]
      refine le_min le_self_add (hk.trans_eq ?_)
      push_cast
      ring
    · have h : (s⁻¹).toReal ≤ (t⁻¹ + ν).toReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨ht0, ENNReal.ofReal_ne_top⟩) (hs.trans_le (min_le_right _ _))
      rw [ENNReal.toReal_add ht0 ENNReal.ofReal_ne_top, ENNReal.toReal_inv s, ENNReal.toReal_inv t,
        ENNReal.toReal_ofReal (by positivity)] at h
      linarith [half_lt_self (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]

/-- **The full gain of integrability.** For `1 < p` and `r < ∞` the exponent `r` of the data is
reached. -/
private theorem boundaryGain {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p)
    (hr_top : r ≠ ⊤) (lam Lam : ℝ) : BoundaryGain n lam Lam p r r := by
  rcases le_total r p with hrp | hpr
  · exact boundaryGain_of_le hrp lam Lam r
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ((n : ℝ) + 1)⁻¹ / 2)).ne'
    (ENNReal.inv_ne_top.2 (zero_lt_one.trans hp).ne')
  exact boundaryGain_of_inv_le hp hr_top lam Lam k r hpr le_rfl (hk.le.trans le_add_self)

/-! ### Regularity up to a boundary portion -/

/-- **`W^{1,r}` regularity of `W^{1,p}` solutions up to a boundary portion, uniformly in the VMO
modulus of the coefficients.** Let `1 < p ≤ ∞`, `1 ≤ r < ∞` and `λ, Λ` be given. There is a
threshold `δ > 0`, depending only on `n`, `p`, `r`, `λ` and `Λ`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), `U` an open
set, `χ` a smooth function with compact support in `U`, and `r₀ > 0`. Then there is a constant `C`
that serves every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, whose operators `a(x)` have VMO modulus at most `δ` at the scale `r₀`: if `u ∈ W^{1,p}(Ω)`
solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω ∩ U` with `f, G ∈ Lʳ(Ω ∩ U)`, and vanishes on
`∂Ω ∩ U`, in the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `U`,
then `χ u ∈ W^{1,r}_0(Ω)`, and

`‖χ u‖_{W^{1,r}(Ω)} ≤ C (‖G‖_{Lʳ} + ‖f‖_{Lʳ} + ‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`,

with the norms on the right over `Ω ∩ U`. -/
theorem exists_w1p0_ae_eq_mul_and_enorm_le_of_vmoModulus_le_of_contDiff_graph {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∀ {U : Set E}, IsOpen U → ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ U → ∀ {r₀ : ℝ}, 0 < r₀ →
      ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict ((Ω : Set E) ∩ U)) →
          MemLp f r (volume.restrict ((Ω : Set E) ∩ U)) →
          (∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
            ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
              (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
            ∃ v : W1p0 volume Ω p, W1p.value (v : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set E)]
              fun x => ψ x * W1p.value u x) →
          ∃ v : W1p0 volume Ω r,
            W1p.value (v : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
              (fun x => χ x * W1p.value u x) ∧
            W1p.gradient (v : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
              (fun x => χ x • W1p.gradient u x + W1p.value u x • ∇ χ x) ∧
            ‖(v : W1p volume Ω r)‖ₑ ≤ C *
              (eLpNorm G r (volume.restrict ((Ω : Set E) ∩ U)) +
                eLpNorm f r (volume.restrict ((Ω : Set E) ∩ U)) +
                (eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) +
                  eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)))) := by
  obtain ⟨δ, hδ, h⟩ := boundaryGain (n := n) hp hr_top lam Lam
  refine ⟨δ, hδ, fun {Ω} hΩ hbdry {U} hU {χ} hχ hχc hχU {r₀} hr₀ => ?_⟩
  -- Normalize the cutoff to `|χ| ≤ 1`.
  obtain ⟨M, hM, hχM, -⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  have hM1 : 0 < M + 1 := by linarith
  have hts : tsupport (fun x => (M + 1)⁻¹ * χ x) ⊆ tsupport χ := tsupport_mul_subset_right
  obtain ⟨C, hC⟩ := h hΩ hbdry hU (contDiff_const.mul hχ : ContDiff ℝ ∞ fun x => (M + 1)⁻¹ * χ x)
    (hχc.mul_left (f := fun _ => (M + 1)⁻¹)) (hts.trans hχU) (fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hM1), inv_mul_le_one₀ hM1]
      linarith [hχM x]) hr₀
  refine ⟨(M + 1).toNNReal * C, fun {a} ham hell hη u G f hG hf hu hu0 => ?_⟩
  obtain ⟨v, hv, hvg, hvn⟩ := hC ham hell hη ⟨hG, hf, hu, hu0⟩
  have hval : W1p.value (((M + 1) • v : W1p0 volume Ω r) : W1p volume Ω r)
      =ᵐ[volume.restrict (Ω : Set E)] fun x => χ x * W1p.value u x := by
    rw [Submodule.coe_smul]
    filter_upwards [W1p.value_smul_ae (M + 1) (v : W1p volume Ω r), hv] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hM1.ne']
  refine ⟨(M + 1) • v, hval, ?_, ?_⟩
  · rw [Submodule.coe_smul]
    filter_upwards [W1p.gradient_smul_ae (M + 1) (v : W1p volume Ω r), hvg] with x h1 h2
    rw [h1, Pi.smul_apply, h2, gradient_const_mul, conj_trivial, smul_add, mul_smul,
      smul_inv_smul₀ hM1.ne', smul_comm (W1p.value u x), smul_inv_smul₀ hM1.ne']
  · rw [Submodule.coe_smul, eNorm_smul, Real.eNorm_of_nonneg hM1.le, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hvn _

/-- **`W^{1,r}` regularity of `W^{1,p}` solutions near a boundary portion, uniformly in the VMO
modulus of the coefficients.** Let `1 < p ≤ ∞`, `1 ≤ r < ∞` and `λ, Λ` be given. There is a
threshold `δ > 0`, depending only on `n`, `p`, `r`, `λ` and `Λ`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary, `U` an open set, `K ⊆ U` compact, and
`r₀ > 0`. Then there is a constant `C` that serves every measurable coefficient matrix `a` on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)` have VMO modulus at most
`δ` at the scale `r₀`: if `u ∈ W^{1,p}(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω ∩ U` with
`f, G ∈ Lʳ(Ω ∩ U)`, and vanishes on `∂Ω ∩ U`, in the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every
smooth `ψ` with compact support in `U`, then `u, ∇u ∈ Lʳ(Ω ∩ K)`, and

`‖u‖_{Lʳ(Ω ∩ K)} + ‖∇u‖_{Lʳ(Ω ∩ K)} ≤ C (‖G‖_{Lʳ} + ‖f‖_{Lʳ} + ‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`,

with the norms on the right over `Ω ∩ U`. -/
theorem exists_memLp_inter_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr : 1 ≤ r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∀ {U K : Set E}, IsOpen U → IsCompact K → K ⊆ U →
      ∀ {r₀ : ℝ}, 0 < r₀ →
      ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict ((Ω : Set E) ∩ U)) →
          MemLp f r (volume.restrict ((Ω : Set E) ∩ U)) →
          (∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
            ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
              (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
            ∃ v : W1p0 volume Ω p, W1p.value (v : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set E)]
              fun x => ψ x * W1p.value u x) →
          MemLp (W1p.value u) r (volume.restrict ((Ω : Set E) ∩ K)) ∧
          MemLp (W1p.gradient u) r (volume.restrict ((Ω : Set E) ∩ K)) ∧
          eLpNorm (W1p.value u) r (volume.restrict ((Ω : Set E) ∩ K)) +
              eLpNorm (W1p.gradient u) r (volume.restrict ((Ω : Set E) ∩ K)) ≤ C *
            (eLpNorm G r (volume.restrict ((Ω : Set E) ∩ U)) +
              eLpNorm f r (volume.restrict ((Ω : Set E) ∩ U)) +
              (eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) +
                eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)))) := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  obtain ⟨δ, hδ, h⟩ := exists_w1p0_ae_eq_mul_and_enorm_le_of_vmoModulus_le_of_contDiff_graph
    (n := n) (r := r) hp hr_top lam Lam
  refine ⟨δ, hδ, fun {Ω} hΩ hbdry {U K} hU hK hKU {r₀} hr₀ => ?_⟩
  obtain ⟨χ, -, hχ, -, hχ1, hχc, hχU, -, -, -⟩ := hK.exists_contDiff_cutoff_with_bounds hU hKU
  obtain ⟨C, hC⟩ := h hΩ hbdry hU hχ hχc hχU hr₀
  refine ⟨2 * C, fun {a} ham hell hη u G f hG hf hu hu0 => ?_⟩
  obtain ⟨v, hv, hvg, hvn⟩ := hC ham hell hη u G f hG hf hu hu0
  have hle : volume.restrict ((Ω : Set E) ∩ K) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hmem : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ K), x ∈ K :=
    (ae_restrict_mem (Ω.isOpen.measurableSet.inter hK.measurableSet)).mono fun x hx => hx.2
  -- On `K`, where `χ = 1` nearby, `v` is `u`.
  have hval : W1p.value (v : W1p volume Ω r) =ᵐ[volume.restrict ((Ω : Set E) ∩ K)]
      W1p.value u := by
    filter_upwards [ae_mono hle hv, hmem] with x h1 hx
    rw [h1, show χ x = 1 from interior_subset (hχ1 hx), one_mul]
  have hgrad : W1p.gradient (v : W1p volume Ω r) =ᵐ[volume.restrict ((Ω : Set E) ∩ K)]
      W1p.gradient u := by
    filter_upwards [ae_mono hle hvg, hmem] with x h1 hx
    have h : χ =ᶠ[nhds x] fun _ => 1 := mem_interior_iff_mem_nhds.1 (hχ1 hx)
    rw [h1, h.gradient_eq, gradient_fun_const, h.self_of_nhds, one_smul, smul_zero, add_zero]
  refine ⟨((Lp.memLp _).mono_measure hle).ae_eq hval, ((Lp.memLp _).mono_measure hle).ae_eq hgrad,
    ?_⟩
  rw [← eLpNorm_congr_ae hval, ← eLpNorm_congr_ae hgrad, ENNReal.coe_mul, mul_assoc,
    ENNReal.coe_ofNat, two_mul]
  exact add_le_add
    (((eLpNorm_mono_measure _ hle).trans_eq (Lp.eNorm_def _).symm).trans
      ((W1p.enorm_value_le _).trans hvn))
    (((eLpNorm_mono_measure _ hle).trans_eq (Lp.eNorm_def _).symm).trans
      ((W1p.enorm_gradient_le _).trans hvn))

/-- **`W^{1,r}` regularity of `W^{1,p}` solutions near a boundary portion, for coefficients of
vanishing mean oscillation.** Let `1 < p ≤ ∞` and `1 ≤ r < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open
set with `C¹` graph boundary, and let `a` be a uniformly elliptic coefficient matrix on `ℝ^{n+1}`,
not necessarily symmetric, whose operators `a(x)` have vanishing mean oscillation. Let `U` be open
and `K ⊆ U` compact. There is a constant `C` such that, if `u ∈ W^{1,p}(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω ∩ U` with `f, G ∈ Lʳ(Ω ∩ U)`, and vanishes on `∂Ω ∩ U`, in
the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` with compact support in `U`, then
`u, ∇u ∈ Lʳ(Ω ∩ K)`, and

`‖u‖_{Lʳ(Ω ∩ K)} + ‖∇u‖_{Lʳ(Ω ∩ K)} ≤ C (‖G‖_{Lʳ} + ‖f‖_{Lʳ} + ‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`,

with the norms on the right over `Ω ∩ U`. For `r = 2` this says that a solution in `W^{1,p}`,
`p < 2`, has finite energy up to the boundary portion. -/
theorem exists_memLp_inter_and_eLpNorm_le_of_memVMO_of_contDiff_graph {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr : 1 ≤ r) (hr_top : r ≠ ⊤) {lam Lam : ℝ} {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
      MemLp G r (volume.restrict ((Ω : Set E) ∩ U)) →
      MemLp f r (volume.restrict ((Ω : Set E) ∩ U)) →
      (∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
        ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Ω p, W1p.value (v : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set E)]
          fun x => ψ x * W1p.value u x) →
      MemLp (W1p.value u) r (volume.restrict ((Ω : Set E) ∩ K)) ∧
      MemLp (W1p.gradient u) r (volume.restrict ((Ω : Set E) ∩ K)) ∧
      eLpNorm (W1p.value u) r (volume.restrict ((Ω : Set E) ∩ K)) +
          eLpNorm (W1p.gradient u) r (volume.restrict ((Ω : Set E) ∩ K)) ≤ C *
        (eLpNorm G r (volume.restrict ((Ω : Set E) ∩ U)) +
          eLpNorm f r (volume.restrict ((Ω : Set E) ∩ U)) +
          (eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ U)) +
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ U)))) := by
  obtain ⟨δ, hδ, h⟩ := exists_memLp_inter_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
    (n := n) hp hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := h hΩ hbdry hU hK hKU hr₀
  exact ⟨C, hC (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO) hell hη⟩

end PDE

end TauCeti
