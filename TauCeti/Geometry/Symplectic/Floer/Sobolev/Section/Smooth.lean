/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction.CompactSupport
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The Floer section of smooth data of compact support is smooth

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `(J, K_s, K_t)` be Floer data
that are smooth in the domain point and the target point together and vanish for target points off
one compact set. Let `κ` be a bounded continuous map of the plane `ℝ × ℝ` to itself. This file
treats the pulled back data `(J_{κ z}, K_{s, κ z}, K_{t, κ z})`, whose maps of the target point all
occur over a compact set of domain points. Cylindrical data become of this form after truncation in
the target: over the strip `ℝ × [0, 1]` data that are constant in `s` near the ends are pulled back
by the projection to a compact rectangle.

For such data, and a `C¹` reference map `w` that is bounded with `∂t w` bounded, the Floer section
`ξ ↦ F(w + ξ) - F(w)` (`TauCeti.SymplecticForm.floerSection`) satisfies all hypotheses of its
calculus:

* it is `C^n` for every `n`, which is the regularity that the Sard–Smale theorem needs for solutions
  of arbitrary index (`TauCeti.SymplecticForm.contDiff_floerSection_comp`);
* its derivative at the elements `x₀` of `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, that represent the jet
  of `u - w` for a differentiable map `u` with `∂t u` bounded is the linearized operator `D_u`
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
  {κ : ℝ × ℝ →ᵇ ℝ × ℝ} {w : ℝ × ℝ → V} {M₀ M₁ : ℝ}

variable (ω J Ks Kt κ) in
/-- The zeroth-order term of data pulled back by `κ` is the pullback of the zeroth-order term. -/
theorem floerZerothOrder_comp (z : ℝ × ℝ) :
    ω.floerZerothOrder (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) z =
      ω.floerZerothOrder J Ks Kt (κ z) :=
  funext fun y ↦ by simp only [floerZerothOrder_def]

/-- The Hamiltonian vector field of a Hamiltonian that vanishes off a compact set vanishes there. -/
private theorem hamiltonianVectorField_eq_zero_of_forall_notMem (hS : IsCompact S) {K : V → ℝ}
    (hK : ∀ y ∉ S, K y = 0) {y : V} (hy : y ∉ S) : ω.hamiltonianVectorField K y = 0 :=
  ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦
    hy (closure_minimal (support_subset_iff'.2 hK) hS.isClosed h)

variable (hJ : ContDiff ℝ (⊤ : ℕ∞) (uncurry J)) (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks))
  (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt)) (hS : IsCompact S) (hJS : ∀ z, ∀ y ∉ S, J z y = 0)
  (hKsS : ∀ z, ∀ y ∉ S, Ks z y = 0) (hKtS : ∀ z, ∀ y ∉ S, Kt z y = 0)

include hJ hKs hKt in
/-- The zeroth-order term of smooth data is smooth. -/
private theorem contDiff_infty_floerZerothOrder :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry (ω.floerZerothOrder J Ks Kt)) :=
  ω.contDiff_uncurry_floerZerothOrder hJ (by simpa using hKs) (by simpa using hKt)

include hS hKsS hKtS in
/-- The zeroth-order term of data that vanish off a compact set of target points vanishes there. -/
private theorem floerZerothOrder_eq_zero_of_notMem (z : ℝ × ℝ) (y : V) (hy : y ∉ S) :
    ω.floerZerothOrder J Ks Kt z y = 0 := by
  rw [floerZerothOrder_def, hamiltonianVectorField_eq_zero_of_forall_notMem hS (hKsS z) hy,
    hamiltonianVectorField_eq_zero_of_forall_notMem hS (hKtS z) hy, map_zero, neg_zero, sub_zero]

include hJ hKs hKt hS hJS hKsS hKtS in
/-- The uniform bounds of the first-order calculus of the Floer section, for pulled back data. -/
private theorem exists_bounds (ω : SymplecticForm V) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) :
    ∃ A : ℝ≥0, (∀ z y, ‖J (κ z) y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J (κ z)) y‖ ≤ A) ∧
      (∀ z, LipschitzWith A (fderiv ℝ (J (κ z)))) ∧
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)) y‖ ≤ A) ∧
      ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z))) := by
  have hκ (z : ℝ × ℝ) : κ z ∈ Metric.closedBall (0 : ℝ × ℝ) ‖κ‖ :=
    mem_closedBall_zero_iff.2 (κ.norm_coe_le_norm z)
  obtain ⟨C₁, h₁⟩ := (hJ.of_le
    (by simp)).exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    (isCompact_closedBall 0 ‖κ‖) hS fun z _ ↦ hJS z
  obtain ⟨C₂, h₂⟩ := ((contDiff_infty_floerZerothOrder (ω := ω) hJ hKs hKt).of_le
    (by simp)).exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    (isCompact_closedBall 0 ‖κ‖) hS fun z _ ↦ floerZerothOrder_eq_zero_of_notMem hS hKsS hKtS z
  exact ⟨C₁ ⊔ C₂, fun z y ↦ ((h₁ _ (hκ z)).1 y).trans (mod_cast le_sup_left),
    fun z y ↦ ((h₁ _ (hκ z)).2.1 y).trans (mod_cast le_sup_left),
    fun z ↦ (h₁ _ (hκ z)).2.2.weaken le_sup_left,
    fun z y ↦ ((h₂ _ (hκ z)).2.1 y).trans (mod_cast le_sup_right),
    fun z ↦ (h₂ _ (hκ z)).2.2.weaken le_sup_right⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Pulling a family of maps back by a continuous map keeps it jointly continuous. -/
private theorem continuous_uncurry_comp {W : Type*} [TopologicalSpace W] {f : ℝ × ℝ → V → W}
    (hf : Continuous (uncurry f)) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) :
    Continuous (uncurry fun z ↦ f (κ z)) :=
  hf.comp ((κ.continuous.comp continuous_fst).prodMk continuous_snd)

omit [FiniteDimensional ℝ V] in
/-- The derivative in the target point of a smooth family is smooth. -/
private theorem contDiff_uncurry_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → V → W} (hf : ContDiff ℝ (⊤ : ℕ∞) (uncurry f)) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z ↦ fderiv ℝ (f z)) :=
  ContDiff.fderiv (f := fun q : (ℝ × ℝ) × V ↦ f q.1)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)

omit [FiniteDimensional ℝ V] in
/-- The maps of a smooth family are differentiable in the target point. -/
private theorem hasFDerivAt_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → V → W} (hf : ContDiff ℝ (⊤ : ℕ∞) (uncurry f)) (z : ℝ × ℝ) (y : V) :
    HasFDerivAt (f z) (fderiv ℝ (f z) y) y :=
  ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt

omit [FiniteDimensional ℝ V] in
/-- The derivatives of a family that vanishes off a compact set vanish there. -/
private theorem fderiv_eq_zero_of_forall_notMem {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : V → W} (hS : IsCompact S) (hf : ∀ y ∉ S, f y = 0) {y : V}
    (hy : y ∉ S) : fderiv ℝ f y = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h ↦
    hy (closure_minimal (support_subset_iff'.2 hf) hS.isClosed h)

variable (hw : ContDiff ℝ 1 w) (hwM₁ : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M₁)

section Section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)

include hJ hKs hKt hS hJS hKsS hKtS hw hwM₁ he

/-- **The pointwise formula of the Floer section for data of compact support.** For smooth data
`(J, K_s, K_t)` that vanish for target points off a compact set, pulled back by a bounded continuous
map `κ` of the domain, the Floer section around a `C¹` map `w` with `∂t w` bounded is almost
everywhere `ξ_s + J(w + ξ) (∂t w + ξ_t) - J(w) ∂t w + G(w + ξ) - G(w)`, with `G` the zeroth-order
term, the data taken at `κ z`, and `ξ` read through `e x`. -/
theorem floerSection_comp_apply_ae (κ : ℝ × ℝ →ᵇ ℝ × ℝ) (x : X) :
    ω.floerSection e (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J (κ z) (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) -
          J (κ z) (w z) (fderiv ℝ w z (0, 1))) +
        (ω.floerZerothOrder J Ks Kt (κ z) (w z + e x z) -
          ω.floerZerothOrder J Ks Kt (κ z) (w z)) := by
  obtain ⟨A, h₁, h₂, -, h₄, -⟩ := exists_bounds hJ hKs hKt hS hJS hKsS hKtS ω κ
  have hG := contDiff_infty_floerZerothOrder (ω := ω) hJ hKs hKt
  have h := floerSection_apply_ae (ω := ω) (J := fun z ↦ J (κ z)) (Ks := fun z ↦ Ks (κ z))
    (Kt := fun z ↦ Kt (κ z)) he (continuous_uncurry_comp hJ.continuous κ)
    (by simpa only [uncurry_def, floerZerothOrder_comp] using
      continuous_uncurry_comp hG.continuous κ)
    hw.continuous.aestronglyMeasurable hwM₁ h₁
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hasFDerivAt_slice hJ _) (h₂ z))
    (fun z ↦ by
      rw [floerZerothOrder_comp]
      exact lipschitzWith_of_norm_hasFDerivAt_le (hasFDerivAt_slice hG _) (h₄ z)) x
  simpa only [floerZerothOrder_comp] using h

/-- **The Floer section of smooth data of compact support is smooth.** Let `(J, K_s, K_t)` be smooth
Floer data that vanish for target points off a compact set, pulled back by a bounded continuous map
`κ` of the domain, and let `w` be a bounded `C¹` map with `∂t w` bounded. Then the Floer section
around `w` is `C^n` for every `n`. -/
theorem contDiff_floerSection_comp (hwM₀ : ∀ z, ‖w z‖ ≤ M₀) (κ : ℝ × ℝ →ᵇ ℝ × ℝ) (n : ℕ) :
    ContDiff ℝ n
      (ω.floerSection e (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) w) := by
  obtain ⟨A, h₁, -, -, h₄, -⟩ := exists_bounds hJ hKs hKt hS hJS hKsS hKtS ω κ
  have hG := contDiff_infty_floerZerothOrder (ω := ω) hJ hKs hKt
  have hG0 := floerZerothOrder_eq_zero_of_notMem (ω := ω) (J := J) hS hKsS hKtS
  let w' : ℝ × ℝ →ᵇ V := .ofNormedAddCommGroup w hw.continuous M₀ hwM₀
  let b : ℝ × ℝ →ᵇ V := .ofNormedAddCommGroup (fun z ↦ fderiv ℝ w z (0, 1))
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const) M₁ hwM₁
  -- The three families of the regularity theorem are smooth of compact support in the value, with
  -- the bounded parameters `κ z` and, in the second one, `∂t w z`.
  obtain ⟨JF, hJF, -, hJFn⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem hJ hS hJS κ w'
  obtain ⟨G'F, hG'F, ⟨C₁, hG'L⟩, hG'n⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem
      (contDiff_uncurry_fderiv hG) hS
      (fun z y hy ↦ fderiv_eq_zero_of_forall_notMem hS (hG0 z) hy) κ w'
  have hJ'b : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun (q : (ℝ × ℝ) × V) y ↦ (fderiv ℝ (J q.1) y).flip q.2) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ V V V).contDiff.comp ((contDiff_uncurry_fderiv hJ).comp
      (contDiff_fst.fst.prodMk contDiff_snd))).clm_apply contDiff_fst.snd
  let ρ : ℝ × ℝ →ᵇ (ℝ × ℝ) × V := .ofNormedAddCommGroup (fun z ↦ (κ z, b z))
    (κ.continuous.prodMk b.continuous) (max ‖κ‖ ‖b‖)
    fun z ↦ max_le_max (κ.norm_coe_le_norm z) (b.norm_coe_le_norm z)
  obtain ⟨JbF, hJbF, ⟨C₂, hJbL⟩, hJbn⟩ :=
    BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem hJ'b hS
      (fun q y hy ↦ by simp [fderiv_eq_zero_of_forall_notMem hS (hJS q.1) hy]) ρ w'
  refine (contDiff_floerSection_of_uniformContDiffOn (n := n) (b := b)
    (J' := fun z ↦ fderiv ℝ (J (κ z)))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z))) he
    (continuous_uncurry_comp hJ.continuous κ) ?_
    (continuous_uncurry_comp (contDiff_uncurry_fderiv hJ).continuous κ)
    (continuous_uncurry_comp (contDiff_uncurry_fderiv hG).continuous κ)
    hw.continuous.aestronglyMeasurable rfl h₁ (fun _ ↦ hasFDerivAt_slice hJ _) ?_ h₄ hJF
    (by exact_mod_cast hJFn (n + 1)) hJbF hJbL (hJbn n) hG'F hG'L (hG'n n)).of_le
    (by exact_mod_cast n.le_succ)
  · simpa only [uncurry_def, floerZerothOrder_comp] using
      continuous_uncurry_comp hG.continuous κ
  · intro z y
    rw [floerZerothOrder_comp]
    exact hasFDerivAt_slice hG _ y

end Section

section Linearization

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (jet stripMeasure)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hJ hKs hKt hS hJS hKsS hKtS hw hwM₁

/-- **The derivative of the Floer section for data of compact support is the linearized operator.**
Let `(J, K_s, K_t)` be smooth Floer data that vanish for target points off a compact set, pulled
back by a bounded continuous map `κ` of the domain, let `w` be a `C¹` map with `∂t w` bounded, and
let `2 < p < ∞`. If `u` is differentiable with `∂t u` bounded, and `x₀ ∈ W^{1,p}(ℝ × S¹, V)`
represents the jet of `u - w` and has continuous value `u - w`, then the strict derivative at `x₀`
of the Floer section around `w` is the Sobolev realization `D_u` of the linearized Floer operator
along `u`. -/
theorem hasStrictFDerivAt_floerSection_comp (hp : 2 < p) (hpt : p ≠ ∞) (κ : ℝ × ℝ →ᵇ ℝ × ℝ)
    {u : ℝ × ℝ → V} (hu : Differentiable ℝ u) {M : ℝ} (huM : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ M)
    {x₀ : W1p V p} (hx₀ : (x₀ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u - w))
    (hx₀u : ∀ z, w z + continuousValue p x₀ z = u z) :
    HasStrictFDerivAt (ω.floerSection (continuousValue p) (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z))
        (fun z ↦ Kt (κ z)) w)
      (ω.floerSobolevOperator p (fun z ↦ J (κ z)) (fun z ↦ Ks (κ z)) (fun z ↦ Kt (κ z)) u) x₀ := by
  obtain ⟨A, h₁, h₂, h₃, h₄, h₅⟩ := exists_bounds hJ hKs hKt hS hJS hKsS hKtS ω κ
  have hG := contDiff_infty_floerZerothOrder (ω := ω) hJ hKs hKt
  have hX {K : ℝ × ℝ → V → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) (uncurry K)) (z : ℝ × ℝ) :
      Differentiable ℝ (ω.hamiltonianVectorField (K z)) :=
    ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hK.of_le (by simp))).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have hu' : w + ⇑(continuousValue p x₀) = u := funext hx₀u
  rw [← hu'] at hu huM
  have h := hasStrictFDerivAt_floerSection_floerSobolevOperator (ω := ω) hp hpt
    (J := fun z ↦ J (κ z)) (Ks := fun z ↦ Ks (κ z)) (Kt := fun z ↦ Kt (κ z))
    (J' := fun z ↦ fderiv ℝ (J (κ z)))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder J Ks Kt (κ z)))
    (continuous_uncurry_comp hJ.continuous κ)
    (by simpa only [uncurry_def, floerZerothOrder_comp] using
      continuous_uncurry_comp hG.continuous κ)
    (continuous_uncurry_comp (contDiff_uncurry_fderiv hJ).continuous κ)
    (continuous_uncurry_comp (contDiff_uncurry_fderiv hG).continuous κ)
    hw.continuous.aestronglyMeasurable hwM₁ h₁ (fun _ ↦ hasFDerivAt_slice hJ _) h₂
    (LipschitzWith.uniformEquicontinuous _ A h₃)
    (fun z y ↦ by rw [floerZerothOrder_comp]; exact hasFDerivAt_slice hG _ y) h₄
    (LipschitzWith.uniformEquicontinuous _ A h₅) x₀ (fun _ ↦ hX hKs _ _) (fun _ ↦ hX hKt _ _)
    (by
      filter_upwards [hx₀] with z hz
      rw [hz, StripSobolev.jet_apply, fderiv_sub (hu' ▸ hu z) (hw.differentiable one_ne_zero z),
        hu']
      simp) (.of_forall huM)
  rwa [hu'] at h

end Linearization

end TauCeti.SymplecticForm
