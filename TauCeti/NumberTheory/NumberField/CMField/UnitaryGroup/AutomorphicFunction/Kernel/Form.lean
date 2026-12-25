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
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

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

* `TauCeti.FramedHermitianSpace.infiniteConv_partialKernel`,
  `TauCeti.FramedHermitianSpace.continuous_partialKernel`: over any set of rational points, the
  partial kernel, as a function of its first point, is fixed by `R(e)` and continuous.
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

/-- The partial kernel of continuous `k` and `φ`, as a function of its first point, is
measurable. -/
theorem measurable_partialKernel [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Continuous k) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Continuous φ)
    (Z : Set (unitaryGroupOf V.gram)) (h : adelicUnitaryGroup E s) :
    Measurable (V.partialKernel k φ Z · h) := by
  have h_meas (γ : unitaryGroupOf V.gram) :
      Measurable fun g ↦ V.kernelTerm k φ (Z.indicator 1) g γ h := by
    simp only [kernelTerm_def]
    have := continuous_infinitePart (E := E) s
    have := continuous_finitePart (E := E) s
    exact Continuous.measurable (by fun_prop)
  simp only [partialKernel_def]
  fun_prop

section Form

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsMulLeftInvariant] {e : infiniteAdelicUnitaryGroup E s → ℂ} {B : ℕ}

omit [μ.IsMulLeftInvariant] in
/-- Let `e` be an idempotent kernel with `|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, and let `φ` be
bounded with compact support. The partial kernel of `e ⊗ φ` over any set `Z` of rational points,
as a function of its first point, is fixed by `R(e)`. -/
theorem infiniteConv_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) (Z : Set (unitaryGroupOf V.gram))
    (h : adelicUnitaryGroup E s) :
    infiniteConv μ e (V.partialKernel e φ Z · h) = (V.partialKernel e φ Z · h) := funext fun g ↦ by
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB h_decay hφc hφb
  rw [infiniteConv_apply]
  refine V.integral_mul_partialKernel he.continuous.measurable he.integrable.hasFiniteIntegral
    he.integral_mul_inv_mul φ (C := ENNReal.ofReal
      (C * V.height h ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)))
    ENNReal.ofReal_ne_top fun y ↦ ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hC _ _ _).1]
  exact ENNReal.ofReal_le_ofReal (hC _ _ _).2

/-- Let `e` be an idempotent kernel with `|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, and let `φ`
have compact support and be left invariant under an open subgroup `K` of `G_f`. The partial kernel
of `e ⊗ φ` over any set `Z` of rational points, as a function of its first point, is
continuous. -/
theorem continuous_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφc : HasCompactSupport φ) (hφK : ∀ u ∈ K, ∀ y, φ (u * y) = φ y)
    (Z : Set (unitaryGroupOf V.gram)) (h : adelicUnitaryGroup E s) :
    Continuous (V.partialKernel e φ Z · h) := by
  borelize ↥(adelicUnitaryGroup E s)
  have := he.isLocallyFiniteMeasure
  have hφ : Continuous φ := (K.isLocallyConstant_of_forall_mul_eq hφK).continuous
  have hφb := hφc.exists_bound_of_continuous hφ
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB h_decay hφc hφb
  rw [← V.infiniteConv_partialKernel he hB h_decay hφc hφb Z h]
  exact continuous_infiniteConv_of_measurable he.integrable
    (V.measurable_partialKernel he.continuous hφ Z h)
    (fun g ↦ V.norm_partialKernel_le (hC Z g h)) K
    fun u hu g ↦ V.partialKernel_mul_ofFinite e (hφK _ (inv_mem hu)) Z g h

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
  have hφ : Continuous φ := (K.isLocallyConstant_of_forall_mul_eq hφK).continuous
  have hφb := hφc.exists_bound_of_continuous hφ
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB h_decay hφc hφb
  have hΓ (γ) (hγ : γ ∈ V.rationalPoints) (g) :
      V.partialKernel e φ Set.univ (γ * g) x = V.partialKernel e φ Set.univ g x := by
    rw [rationalPoints_def] at hγ
    obtain ⟨ν, rfl⟩ := hγ
    exact V.partialKernel_rationalEmbedding_mul e φ (by simp) g x
  have hK (u) (hu : u ∈ K) (g) :
      V.partialKernel e φ Set.univ (g * ofFinite E s u) x = V.partialKernel e φ Set.univ g x :=
    V.partialKernel_mul_ofFinite e (hφK _ (inv_mem hu)) _ g x
  refine ⟨_, infiniteConvOfMeasurable_mem_formsOfTypeOfLevel he
    (V.measurable_partialKernel he.continuous hφ _ x)
    (fun g ↦ V.norm_partialKernel_le (hC Set.univ g x)) hΓ K hK, fun g ↦ ?_⟩
  rw [coe_infiniteConvOfMeasurable, V.infiniteConv_partialKernel he hB h_decay hφc hφb]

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
        simp only [f, prodEquiv_symm_mk, map_mul, infinitePart_ofFinite, infinitePart_ofInfinite,
          finitePart_ofFinite, finitePart_ofInfinite, one_mul, mul_one, ← mul_assoc x]
        rw [← (mem_formsOfType_iff v).1 hv he (x * ofFinite E s h), infiniteConv_apply,
          ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- **The reproducing property.** Let `e` be integrable, `K` a compact subgroup of `G_f`, and
`F` a function whose complex conjugate is `g ↦ ∑ γ, e((x⁻¹ γ g)_∞) 1_K((x⁻¹ γ g)_f)`. The Petersson
product of `F` with a form `v` of type `e` and level `K` is `vol(K) v(x)`. -/
theorem petersson_eq_measureReal_mul_of_conj_eq_partialKernel (he : Integrable e μ)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) {x : adelicUnitaryGroup E s}
    {F : adelicUnitaryGroup E s → ℂ}
    (hF : ∀ g, conj (F g) =
      V.partialKernel e ((K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1) Set.univ x g)
    {v : V.BoundedAutomorphicFunction} (hv : v ∈ V.formsOfTypeOfLevel μ e K) :
    petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) F v =
      (finiteAdelicUnitaryGroup.haar E ι).real K * v x := by
  have hK_meas : MeasurableSet (K : Set (finiteAdelicUnitaryGroup E ι)) := hK.measurableSet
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
