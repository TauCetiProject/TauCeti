/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction.CompactSupport
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# The Floer section of smooth data of compact support is smooth

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `(J, K_s, K_t)` be Floer data
that are smooth in the domain point and the target point together (for the last two statements
below, `J` of class `C¹` and `K_s`, `K_t` of class `C²`) and vanish for target points off one
compact set. Let `κ` be a bounded continuous map of the plane `ℝ × ℝ` to itself. This file treats
the pulled back data `(J_{κ z}, K_{s, κ z}, K_{t, κ z})`, whose maps of the target point all occur
over a compact set of domain points. Cylindrical data become of this form after truncation in the
target: over the strip `ℝ × [0, 1]` data that are constant in `s` near the ends are pulled back by
the projection to a compact rectangle.

For such data, and a `C¹` reference map `w` that is bounded with `∂t w` bounded, the Floer section
`ξ ↦ F(w + ξ) - F(w)` (`TauCeti.SymplecticForm.floerSection`) satisfies all hypotheses of its
calculus (the last two statements need less regularity of `w`):

* it is `C^n` for every `n`, which is the regularity that the Sard–Smale theorem needs for solutions
  of arbitrary index (`TauCeti.SymplecticForm.contDiff_floerSection_comp`);
* its derivative at the elements `x₀` of `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, that represent the jet
  of `u - w` for a differentiable map `u` with `∂t u` essentially bounded on the strip is the
  linearized operator `D_u`
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_comp`);
* it is given by its pointwise formula (`TauCeti.SymplecticForm.floerSection_comp_apply_ae`).

The first statement holds because a smooth family of compact support, evaluated along bounded
functions of `z`, is uniformly smooth
(`BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1, on the smoothness of the section.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {S : Set V}
  {w : ℝ × ℝ → V} {M₀ M₁ : ℝ}

section FiniteRegularity

variable (hJ : ContDiff ℝ 1 (uncurry J)) (hKs : ContDiff ℝ 2 (uncurry Ks))
  (hKt : ContDiff ℝ 2 (uncurry Kt)) (hS : IsCompact S) (hJS : ∀ z, ∀ y ∉ S, J z y = 0)
  (hKsS : ∀ z, ∀ y ∉ S, Ks z y = 0) (hKtS : ∀ z, ∀ y ∉ S, Kt z y = 0)

include hJ hKs hKt in
/-- The regularity of the data pulled back by a bounded continuous map `κ` of the domain: the
target derivatives of `J` and of the zeroth-order term `G`, the continuity of `J`, `G` and of
these derivatives, and the differentiability of the Hamiltonian vector fields, with the pulled
back zeroth-order term written as `G (κ z)` where it is differentiated. -/
private theorem floerData_comp (ω : SymplecticForm V) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) :
    (∀ z y, HasFDerivAt (J (κ z)) (fderiv ℝ (J (κ z)) y) y) ∧
    (∀ z y, HasFDerivAt
      (ω.floerZerothOrder (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) z)
      (fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)) y) y) ∧
    Continuous (uncurry fun z ↦ J (κ z)) ∧
    Continuous
      (uncurry (ω.floerZerothOrder (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)))) ∧
    Continuous (uncurry fun z y ↦ fderiv ℝ (J (κ z)) y) ∧
    Continuous (uncurry fun z y ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)) y) ∧
    ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (κ z))) y ∧
      DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (κ z))) y := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  have hκ : Continuous fun q : (ℝ × ℝ) × V ↦ (κ q.1, q.2) :=
    (κ.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun z ↦ hJd (κ z), fun z y ↦ ?_, hJc.comp hκ, ?_, hJ'c.comp hκ, hG'c.comp hκ,
    fun z ↦ hX (κ z)⟩
  · rw [floerZerothOrder_comp]
    exact hGd (κ z) y
  · simpa only [uncurry_def, floerZerothOrder_comp, comp_def] using hGc.comp hκ

include hJ hKs hKt hS hJS hKsS hKtS in
/-- The uniform bounds of the first-order calculus of the Floer section, for pulled back data. -/
private theorem exists_bounds (ω : SymplecticForm V) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) :
    ∃ A : ℝ≥0, (∀ z y, ‖J (κ z) y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J (κ z)) y‖ ≤ A) ∧
      UniformEquicontinuous (fun z ↦ fderiv ℝ (J (κ z))) ∧
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)) y‖ ≤ A) ∧
      UniformEquicontinuous (fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z))) := by
  have hκ (z : ℝ × ℝ) : κ z ∈ Metric.closedBall (0 : ℝ × ℝ) ‖κ‖ :=
    mem_closedBall_zero_iff.2 (κ.norm_coe_le_norm z)
  have hA := isCompact_closedBall (0 : ℝ × ℝ) ‖κ‖
  -- The data and their derivatives in the target point are continuous and vanish off `S`.
  have hG := ω.contDiff_uncurry_floerZerothOrder hJ (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num))
  have hJ' : Continuous (uncurry fun z ↦ fderiv ℝ (J z)) :=
    (hJ.uncurry_fderiv (m := 0) (by simp)).continuous
  have hG' : Continuous (uncurry fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt z)) :=
    (hG.uncurry_fderiv (m := 0) (by simp)).continuous
  have hJ'S (z : ℝ × ℝ) (_ : z ∈ Metric.closedBall (0 : ℝ × ℝ) ‖κ‖) (y : V) (hy : y ∉ S) :
      fderiv ℝ (J z) y = 0 :=
    fderiv_eq_zero_of_eqOn_const ℝ hS.isClosed.isOpen_compl (hJS z) hy
  have hG'S (z : ℝ × ℝ) (_ : z ∈ Metric.closedBall (0 : ℝ × ℝ) ‖κ‖) (y : V) (hy : y ∉ S) :
      fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y = 0 :=
    fderiv_eq_zero_of_eqOn_const ℝ hS.isClosed.isOpen_compl
      (fun _ ↦ ω.floerZerothOrder_eq_zero_of_forall_notMem J hS.isClosed (hKsS z) (hKtS z)) hy
  obtain ⟨C₁, h₁⟩ := hJ.continuous.continuousOn.exists_forall_norm_le_of_isCompact hA hS
    fun z _ ↦ hJS z
  obtain ⟨C₂, h₂⟩ := ContinuousOn.exists_forall_norm_le_of_isCompact
    (g := fun z ↦ fderiv ℝ (J z)) hJ'.continuousOn hA hS hJ'S
  obtain ⟨C₃, h₃⟩ := ContinuousOn.exists_forall_norm_le_of_isCompact
    (g := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt z)) hG'.continuousOn hA hS hG'S
  exact ⟨C₁ ⊔ C₂ ⊔ C₃, fun z y ↦ (h₁ _ (hκ z) y).trans (mod_cast le_sup_left.trans le_sup_left),
    fun z y ↦ (h₂ _ (hκ z) y).trans (mod_cast le_sup_right.trans le_sup_left),
    Continuous.uniformEquicontinuous_of_isCompact (f := fun z ↦ fderiv ℝ (J z)) hJ' hA hS hJ'S hκ,
    fun z y ↦ (h₃ _ (hκ z) y).trans (mod_cast le_sup_right),
    Continuous.uniformEquicontinuous_of_isCompact
      (f := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt z)) hG' hA hS hG'S hκ⟩

variable (hwM₁ : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M₁)

section Section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)

include hJ hKs hKt hS hJS hKsS hKtS hwM₁ he

/-- **The pointwise formula of the Floer section for data of compact support.** For data
`(J, K_s, K_t)` with `J` of class `C¹` and `K_s`, `K_t` of class `C²` that vanish for target points
off a compact set, pulled back by a bounded continuous map `κ` of the domain, the Floer section
around an almost everywhere strongly measurable map `w` with `∂t w` bounded is almost everywhere
`ξ_s + J(w + ξ) (∂t w + ξ_t) - J(w) ∂t w + G(w + ξ) - G(w)`, with `G` the zeroth-order term, the
data taken at `κ z`, and `ξ` read through `e x`. -/
theorem floerSection_comp_apply_ae (hw : AEStronglyMeasurable w μ) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) (x : X) :
    ω.floerSection e (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J (κ z) (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) -
          J (κ z) (w z) (fderiv ℝ w z (0, 1))) +
        (ω.floerZerothOrder J Ks Kt (κ z) (w z + e x z) -
          ω.floerZerothOrder J Ks Kt (κ z) (w z)) := by
  obtain ⟨A, h₁, h₂, -, h₄, -⟩ := exists_bounds hJ hKs hKt hS hJS hKsS hKtS ω κ
  obtain ⟨hJd, hGd, hJc, hGc, -⟩ := floerData_comp hJ hKs hKt ω κ
  have h := floerSection_apply_ae (ω := ω) (J := fun z ↦ J (κ z)) (Ks := fun z ↦ Ks (κ z))
    (Kt := fun z ↦ Kt (κ z)) he hJc hGc hw hwM₁ h₁
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (h₂ z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (h₄ z)) x
  simpa only [floerZerothOrder_comp] using h

end Section

section Linearization

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (jet stripMeasure ae_mem_openStrip)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hJ hKs hKt hS hJS hKsS hKtS hwM₁

/-- **The derivative of the Floer section for data of compact support is the linearized operator.**
Let `(J, K_s, K_t)` be Floer data with `J` of class `C¹` and `K_s`, `K_t` of class `C²` that vanish
for target points off a compact set, pulled back by a bounded continuous map `κ` of the domain, let
`w` be a differentiable map with `∂t w` bounded, and let `2 < p < ∞`. If `u` is differentiable with
`∂t u` essentially bounded on the strip, and `x₀ ∈ W^{1,p}(ℝ × S¹, V)` represents the jet of
`u - w`, then the strict derivative at `x₀` of the Floer section around `w` is the Sobolev
realization `D_u` of the linearized Floer operator along `u`. -/
theorem hasStrictFDerivAt_floerSection_comp (hw : Differentiable ℝ w) (hp : 2 < p) (hpt : p ≠ ∞)
    (κ : ℝ × ℝ →ᵇ ℝ × ℝ) {u : ℝ × ℝ → V} (hu : Differentiable ℝ u) {M : ℝ}
    (huM : ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ u z (0, 1)‖ ≤ M)
    {x₀ : W1p V p} (hx₀ : (x₀ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u - w)) :
    HasStrictFDerivAt (ω.floerSection (continuousValue p) (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z))
        (fun z ↦ Kt (κ z)) w)
      (ω.floerSobolevOperator p (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) u) x₀ := by
  obtain ⟨A, h₁, h₂, h₃, h₄, h₅⟩ := exists_bounds hJ hKs hKt hS hJS hKsS hKtS ω κ
  obtain ⟨hJd, hGd, hJc, hGc, hJ'c, hG'c, hX⟩ := floerData_comp hJ hKs hKt ω κ
  -- On the open strip, `u` is `w` plus the continuous representative of `x₀`.
  have hΩ : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have heq : EqOn (w + ⇑(continuousValue p x₀)) u ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ
      (hw.continuous.add (continuousValue p x₀).continuous).continuousOn hu.continuous.continuousOn
    refine ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Icc_self) ?_
    filter_upwards [hx₀, fst_ae_eq_continuousValue hp hpt x₀] with z h₁ h₂
    rw [Pi.add_apply, ← h₂, h₁, StripSobolev.jet_apply, Pi.sub_apply, add_sub_cancel]
  have hev {z : ℝ × ℝ} (hz : z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :
      w + ⇑(continuousValue p x₀) =ᶠ[nhds z] u :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) heq
  have hD : ω.floerSobolevOperator p (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z))
      (w + ⇑(continuousValue p x₀)) =
      ω.floerSobolevOperator p (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) u := by
    rw [floerSobolevOperator_def, floerSobolevOperator_def, jetOperator_congr_ae]
    filter_upwards [ae_mem_openStrip] with z hz
    exact ω.floerJetCoeff_congr_of_eventuallyEq _ _ _ (hev hz)
  rw [← hD]
  exact hasStrictFDerivAt_floerSection_floerSobolevOperator (ω := ω) hp hpt
    (J := fun z ↦ J (κ z)) (Ks := fun z ↦ Ks (κ z)) (Kt := fun z ↦ Kt (κ z))
    (J' := fun z ↦ fderiv ℝ (J (κ z)))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)))
    hJc hGc hJ'c hG'c hw.continuous.aestronglyMeasurable hwM₁ h₁ hJd h₂ h₃ hGd h₄ h₅ x₀
    (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2)
    (by
      filter_upwards [hx₀, ae_mem_openStrip] with z hz hzΩ
      rw [(hev hzΩ).fderiv_eq, hz, StripSobolev.jet_apply, fderiv_sub (hu z) (hw z)]
      simp)
    (by
      filter_upwards [huM, ae_mem_openStrip] with z hz hzΩ
      rwa [(hev hzΩ).fderiv_eq])

end Linearization

end FiniteRegularity

/-- **The Floer section of smooth data of compact support is smooth.** Let `(J, K_s, K_t)` be smooth
Floer data that vanish for target points off a compact set, pulled back by a bounded continuous map
`κ` of the domain, and let `w` be a bounded `C¹` map with `∂t w` bounded. Then the Floer section
around `w` is `C^n` for every `n`. -/
theorem contDiff_floerSection_comp (hJ : ContDiff ℝ (⊤ : ℕ∞) (uncurry J))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hS : IsCompact S) (hJS : ∀ z, ∀ y ∉ S, J z y = 0) (hKsS : ∀ z, ∀ y ∉ S, Ks z y = 0)
    (hKtS : ∀ z, ∀ y ∉ S, Kt z y = 0) (hwM₁ : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M₁) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
    {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hw : ContDiff ℝ 1 w) (hwM₀ : ∀ z, ‖w z‖ ≤ M₀) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) (n : ℕ) :
    ContDiff ℝ n
      (ω.floerSection e (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) w) := by
  have hJ₁ : ContDiff ℝ 1 (uncurry J) := hJ.of_le (by simp)
  have hKs₂ : ContDiff ℝ 2 (uncurry Ks) := hKs.of_le (by simp)
  have hKt₂ : ContDiff ℝ 2 (uncurry Kt) := hKt.of_le (by simp)
  obtain ⟨A, h₁, -, -, h₄, -⟩ := exists_bounds hJ₁ hKs₂ hKt₂ hS hJS hKsS hKtS ω κ
  obtain ⟨hJd, hGd, hJc, hGc, hJ'c, hG'c, -⟩ := floerData_comp hJ₁ hKs₂ hKt₂ ω κ
  have hG : ContDiff ℝ (⊤ : ℕ∞) (uncurry (ω.floerZerothOrder J Ks Kt)) :=
    ω.contDiff_uncurry_floerZerothOrder hJ (by simpa using hKs) (by simpa using hKt)
  let w' : ℝ × ℝ →ᵇ V := .ofNormedAddCommGroup w hw.continuous M₀ hwM₀
  let b : ℝ × ℝ →ᵇ V := .ofNormedAddCommGroup (fun z ↦ fderiv ℝ w z (0, 1))
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const) M₁ hwM₁
  -- The three families of the regularity theorem are smooth of compact support in the value, with
  -- the bounded parameters `κ z` and, in the second one, `∂t w z`.
  obtain ⟨JF, hJF, -, hJFn⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem hJ hS hJS κ w'
  obtain ⟨G'F, hG'F, ⟨C₁, hG'L⟩, hG'n⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem
      (hG.uncurry_fderiv (by simp)) hS
      (fun z y hy ↦ fderiv_eq_zero_of_eqOn_const ℝ hS.isClosed.isOpen_compl
        (fun _ ↦ ω.floerZerothOrder_eq_zero_of_forall_notMem J hS.isClosed (hKsS z) (hKtS z)) hy)
      κ w'
  have hJ'b : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun (q : (ℝ × ℝ) × V) y ↦ (fderiv ℝ (J q.1) y).flip q.2) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ V V V).contDiff.comp ((hJ.uncurry_fderiv (by simp)).comp
      (contDiff_fst.fst.prodMk contDiff_snd))).clm_apply contDiff_fst.snd
  let ρ : ℝ × ℝ →ᵇ (ℝ × ℝ) × V := .ofNormedAddCommGroup (fun z ↦ (κ z, b z))
    (κ.continuous.prodMk b.continuous) (max ‖κ‖ ‖b‖)
    fun z ↦ max_le_max (κ.norm_coe_le_norm z) (b.norm_coe_le_norm z)
  obtain ⟨JbF, hJbF, ⟨C₂, hJbL⟩, hJbn⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem hJ'b hS
      (fun q y hy ↦ by
        simp [fderiv_eq_zero_of_eqOn_const ℝ hS.isClosed.isOpen_compl (hJS q.1) hy]) ρ w'
  exact (contDiff_floerSection_of_uniformContDiffOn (n := n) (b := b) (J := fun z ↦ J (κ z))
    (J' := fun z ↦ fderiv ℝ (J (κ z)))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z))) he hJc hGc hJ'c hG'c
    hw.continuous.aestronglyMeasurable rfl h₁ hJd hGd h₄ hJF
    (by exact_mod_cast hJFn (n + 1)) hJbF hJbL (hJbn n) hG'F hG'L (hG'n n)).of_le
    (by exact_mod_cast n.le_succ)

end TauCeti.SymplecticForm
