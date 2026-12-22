/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
import TauCeti.NumberTheory.NumberField.Countable

/-!
# The automorphic kernel as a form

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`, let `e` be
an idempotent kernel on `G_∞(s)` with `|e(z)| ‖z‖ ^ B` bounded for some `B > 4 n²`, and let `φ` be a
function on `G_f` with compact support. The kernel of `e ⊗ φ` is
`k(x, g) = ∑ γ, e((x⁻¹ γ g)_∞) φ((x⁻¹ γ g)_f)`, the sum over the rational points. If `φ` is left
invariant under an open subgroup `K`, then `g ↦ k(g, x)` is a form of type `e` and level `K` for
every `x`. If `φ` is right invariant under `K`, then `g ↦ conj k(x, g)` is one.

If `φ` is integrable, the Petersson product with `conj k(x, ·)` computes the action of `φ` on the
forms `v` of type `e`: `⟨conj k(x, ·), v⟩ = ∫ φ(h) v(x h) dh`. For `φ = 1_K`, with `K` compact and
open, and `v` of level `K` it is `vol(K) v(x)`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_eq_partialKernel` and
  `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_conj_eq_partialKernel`: the kernel is
  a form in the first variable if `φ` is left invariant, and its conjugate is one in the second
  variable if `φ` is right invariant.
* `TauCeti.FramedHermitianSpace.petersson_eq_integral_mul_of_conj_eq_partialKernel`: the Petersson
  product of the conjugate of the kernel with a form.
* `TauCeti.FramedHermitianSpace.petersson_eq_measureReal_mul_of_conj_eq_partialKernel`: the
  reproducing property of the kernel of `e ⊗ 1_K`.

## Attribution

Adapted from `New.Space.exists_kernel_form` in
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` and `New.Space.inner_kernel_form` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped ComplexConjugate Pointwise

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The conjugate of the kernel.** Conjugating the kernel of `k ⊗ φ` over `Z` exchanges its two
variables and replaces `k`, `φ` and `Z` by `z ↦ conj k(z⁻¹)`, `y ↦ conj φ(y⁻¹)` and `Z⁻¹`. -/
theorem conj_partialKernel (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    conj (V.partialKernel k φ Z g x) =
      V.partialKernel (fun z ↦ conj (k z⁻¹)) (fun y ↦ conj (φ y⁻¹)) Z⁻¹ x g := by
  classical
  rw [partialKernel_def, partialKernel_def, Complex.conj_tsum, ← (Equiv.inv _).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have hpt : g⁻¹ * V.rationalEmbedding γ⁻¹ * x = (x⁻¹ * V.rationalEmbedding γ * g)⁻¹ := by
    simp [mul_assoc]
  rw [Equiv.inv_apply, kernelTerm_def, kernelTerm_def, hpt, map_inv, map_inv, map_mul, map_mul]
  by_cases hγ : γ⁻¹ ∈ Z <;> simp [Set.indicator, hγ]

section Form

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsMulLeftInvariant] {e : infiniteAdelicUnitaryGroup E s → ℂ} {B : ℕ}

/-- **The kernel is a form in the first variable.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, and let `φ` have compact support and be left invariant
under an open subgroup `K` of `G_f`. For every `x`, the kernel of `e ⊗ φ` at `(g, x)`, as a function
of `g`, is a form of type `e` and level `K`. -/
theorem exists_mem_formsOfTypeOfLevel_eq_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφc : HasCompactSupport φ) (hφK : ∀ u ∈ K, ∀ y, φ (u * y) = φ y)
    (x : adelicUnitaryGroup E s) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, F g = V.partialKernel e φ Set.univ g x := by
  borelize ↥(adelicUnitaryGroup E s)
  have := he.isLocallyFiniteMeasure
  -- `φ` is constant on the open sets `K y`
  have hφ : Continuous φ := ((IsLocallyConstant.iff_eventually_eq φ).2 fun y ↦ by
    filter_upwards [(continuous_mul_const y⁻¹).continuousAt.preimage_mem_nhds
      (by simpa using K.mem_nhds_one)] with z hz
    simpa using hφK _ hz y).continuous
  obtain ⟨C₀, -, hC₀⟩ := V.exists_tsum_norm_kernelTerm_le hB h_decay hφc
    (hφc.exists_bound_of_continuous hφ)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ g,
      Summable (fun γ ↦ ‖V.kernelTerm e φ (Set.univ.indicator 1) g γ x‖) ∧
        ∑' γ, ‖V.kernelTerm e φ (Set.univ.indicator 1) g γ x‖ ≤ C :=
    ⟨_, fun g ↦ hC₀ Set.univ g x⟩
  have h_meas (γ : unitaryGroupOf V.gram) :
      Measurable fun g ↦ V.kernelTerm e φ (Set.univ.indicator 1) g γ x := by
    simp only [kernelTerm_def]
    have := he.continuous
    have := continuous_infinitePart (E := E) s
    have := continuous_finitePart (E := E) s
    exact Continuous.measurable (by fun_prop)
  have hF : Measurable fun g ↦ V.partialKernel e φ Set.univ g x := by
    simp only [partialKernel_def]
    fun_prop
  have h_bound (g) : ‖V.partialKernel e φ Set.univ g x‖ ≤ C := by
    rw [partialKernel_def]
    exact (norm_tsum_le_tsum_norm (hC g).1).trans (hC g).2
  have hΓ (γ) (hγ : γ ∈ V.rationalPoints) (g) :
      V.partialKernel e φ Set.univ (γ * g) x = V.partialKernel e φ Set.univ g x := by
    rw [rationalPoints_def] at hγ
    obtain ⟨ν, rfl⟩ := hγ
    exact V.partialKernel_rationalEmbedding_mul e φ (by simp) g x
  have hK (u) (hu : u ∈ K) (g) :
      V.partialKernel e φ Set.univ (g * ofFinite E s u) x = V.partialKernel e φ Set.univ g x :=
    V.partialKernel_mul_ofFinite e (hφK _ (inv_mem hu)) _ g x
  refine ⟨_, infiniteConvOfMeasurable_mem_formsOfTypeOfLevel he hF h_bound hΓ K hK, fun g ↦ ?_⟩
  -- convolution with `e` reproduces the kernel, whose terms have a sum bounded in `g`
  rw [coe_infiniteConvOfMeasurable, infiniteConv_apply]
  refine V.integral_mul_partialKernel he.continuous.measurable he.integrable.hasFiniteIntegral
    he.integral_mul_inv_mul φ (ENNReal.ofReal_ne_top (r := C)) fun h ↦ ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hC _).1]
  exact ENNReal.ofReal_le_ofReal (hC _).2

/-- **The conjugate of the kernel is a form in the second variable.** Let `e` be an idempotent
kernel with `|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, and let `φ` have compact support and be
right invariant under an open subgroup `K` of `G_f`. For every `x` there is a form of type `e` and
level `K` whose complex conjugate is `g ↦ ∑ γ, e((x⁻¹ γ g)_∞) φ((x⁻¹ γ g)_f)`. -/
theorem exists_mem_formsOfTypeOfLevel_conj_eq_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφc : HasCompactSupport φ) (hφK : ∀ u ∈ K, ∀ y, φ (y * u) = φ y)
    (x : adelicUnitaryGroup E s) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, conj (F g) = V.partialKernel e φ Set.univ x g := by
  obtain ⟨F, hF, h⟩ := V.exists_mem_formsOfTypeOfLevel_eq_partialKernel he hB h_decay K
    (φ := fun y ↦ conj (φ y⁻¹))
    ((hφc.comp_homeomorph (Homeomorph.inv _)).comp_left (map_zero _))
    (fun u hu y ↦ by rw [_root_.mul_inv_rev, hφK _ (inv_mem hu)]) x
  refine ⟨F, hF, fun g ↦ ?_⟩
  rw [h, conj_partialKernel]
  simp only [he.apply_inv, Complex.conj_conj, inv_inv, Set.inv_univ]

end Form

/-! ### The Petersson product with the kernel -/

section Petersson

variable {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsHaarMeasure]
  {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **The kernel computes the action of `φ`.** Let `e` and `φ` be integrable and let `F` be a
function whose complex conjugate is `g ↦ ∑ γ, e((x⁻¹ γ g)_∞) φ((x⁻¹ γ g)_f)`. The Petersson product
of `F` with a form `v` of type `e` is `∫ φ(h) v(x h) dh`. -/
theorem petersson_eq_integral_mul_of_conj_eq_partialKernel (he : Integrable e μ)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : Integrable φ (finiteAdelicUnitaryGroup.haar E ι)) {x : adelicUnitaryGroup E s}
    {F : adelicUnitaryGroup E s → ℂ} (hF : ∀ g, conj (F g) = V.partialKernel e φ Set.univ x g)
    {v : V.BoundedAutomorphicFunction} (hv : v ∈ V.formsOfType μ e) :
    petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) F v =
      ∫ h, φ h * v (x * ofFinite E s h) ∂finiteAdelicUnitaryGroup.haar E ι := by
  let f (y : adelicUnitaryGroup E s) : ℂ :=
    e (infinitePart E s y) * φ (finitePart E s y) * v (x * y)
  have hf : Integrable f (prodHaar E s μ) := by
    refine Integrable.mul_bdd (c := ‖v.val‖) ?_
      (v.continuous.comp (continuous_const_mul x)).aestronglyMeasurable
      (.of_forall fun _ ↦ v.val.norm_coe_le_norm _)
    rw [integrable_prodHaar_iff]
    simpa [Function.comp_def] using he.mul_prod hφ
  let i : unitaryGroupOf V.gram ≃* V.rationalPoints :=
    (MonoidHom.ofInjective V.rationalEmbedding_injective).trans
      (MulEquiv.subgroupCongr V.rationalPoints_def.symm)
  have hi (γ) : (i γ : adelicUnitaryGroup E s) = V.rationalEmbedding γ :=
    MonoidHom.ofInjective_apply V.rationalEmbedding_injective
  have h_sum (g) : conj (F g) * v g = ∑' γ : V.rationalPoints, f (x⁻¹ * (γ * g)) := by
    rw [hF, partialKernel_def, ← tsum_mul_right, ← i.toEquiv.tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    simp [f, kernelTerm_def, hi, mul_assoc,
      v.rationalPoint_mul (V.rationalEmbedding_mem_rationalPoints γ)]
  calc petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) F v
      = ∫ y, f (x⁻¹ * y) ∂prodHaar E s μ := by
        simp only [petersson_def, h_sum]
        exact (V.rationalPoints.integral_cutoffMeasure_tsum (hf.comp_mul_left x⁻¹)).2
    _ = ∫ y, f y ∂prodHaar E s μ := integral_mul_left_eq_self f x⁻¹
    _ = ∫ h, ∫ z, f ((prodEquiv E s).symm (z, h)) ∂μ ∂finiteAdelicUnitaryGroup.haar E ι := by
        rw [integral_prodHaar]
        exact integral_prod_symm _ ((integrable_prodHaar_iff μ).1 hf)
    _ = ∫ h, φ h * v (x * ofFinite E s h) ∂finiteAdelicUnitaryGroup.haar E ι := by
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        have hpt (z) : (prodEquiv E s).symm (z, h) = ofFinite E s h * ofInfinite E s z := by
          rw [← prodEquiv_symm_one_mk, ← prodEquiv_symm_mk_one, ← map_mul, Prod.mk_mul_mk,
            one_mul, mul_one]
        simp only [f, hpt, map_mul, infinitePart_ofFinite, infinitePart_ofInfinite,
          finitePart_ofFinite, finitePart_ofInfinite, one_mul, mul_one, ← mul_assoc x]
        rw [← (mem_formsOfType_iff v).1 hv he (x * ofFinite E s h), infiniteConv_apply,
          ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- **The reproducing property.** Let `e` be integrable, `K` a compact open subgroup of `G_f`, and
`F` a function whose complex conjugate is `g ↦ ∑ γ, e((x⁻¹ γ g)_∞) 1_K((x⁻¹ γ g)_f)`. The Petersson
product of `F` with a form `v` of type `e` and level `K` is `vol(K) v(x)`. -/
theorem petersson_eq_measureReal_mul_of_conj_eq_partialKernel (he : Integrable e μ)
    {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) {x : adelicUnitaryGroup E s}
    {F : adelicUnitaryGroup E s → ℂ}
    (hF : ∀ g, conj (F g) =
      V.partialKernel e ((K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1) Set.univ x g)
    {v : V.BoundedAutomorphicFunction} (hv : v ∈ V.formsOfTypeOfLevel μ e K) :
    petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) F v =
      (finiteAdelicUnitaryGroup.haar E ι).real K * v x := by
  have hK_meas : MeasurableSet (K : Set (finiteAdelicUnitaryGroup E ι)) := K.isOpen.measurableSet
  obtain ⟨hv, hvK⟩ := (mem_formsOfTypeOfLevel_iff _ _).1 hv
  rw [V.petersson_eq_integral_mul_of_conj_eq_partialKernel he
    ((integrable_indicator_iff hK_meas).2 (integrableOn_const hK.measure_ne_top)) hF hv]
  have h_ind (h : finiteAdelicUnitaryGroup E ι) :
      (K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1 h * v (x * ofFinite E s h) =
        (K : Set (finiteAdelicUnitaryGroup E ι)).indicator (fun _ ↦ v x) h := by
    by_cases hh : h ∈ (K : Set (finiteAdelicUnitaryGroup E ι))
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, hvK h hh, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, zero_mul]
  refine (integral_congr_ae (.of_forall h_ind)).trans ?_
  rw [integral_indicator_const _ hK_meas, Complex.real_smul]

end Petersson

end TauCeti.FramedHermitianSpace
