/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.Fourier
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Dual
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index as the scalar in the Fourier transform of `ψ ∘ Q`

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`,
`Q` a quadratic form on `K^ι` with nondegenerate polar form `B_Q` of Gram matrix `A`, and `dx` the
product of the self-dual measures of `ψ`. The function `ψ ∘ Q` is not integrable, but it defines a
distribution on the Schwartz–Bruhat space of locally constant compactly supported functions, and
its Fourier transform for the positive kernel `ψ (x · y)` is

`γ_ψ(Q) |det A|^{-1/2} ψ (-Q (A⁻¹ y))`,

that is, for every Schwartz–Bruhat function `f` with transform `f^ (x) = ∫ ψ (x · y) f y dy`,

`∫ ψ (Q x) f^ (x) dx = γ_ψ(Q) |det A|^{-1/2} ∫ ψ (-Q (A⁻¹ y)) f y dy`

(`AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul`). Here `f^` is Mathlib's
`VectorFourier.fourierIntegral` for the character `ψ⁻¹` and the dot product, whose kernel
`ψ⁻¹ (-(y · x))` is `ψ (x · y)`.

The proof completes the square. The transform `f^` has compact support
(`VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant`), so the left side is an
integral over a large box `L = (P ^ m)^ι`, and Fubini moves the `y` integral outside. For
`z = A⁻¹ y` the dot product `x · y` is `B_Q (x, z)`, so
`Q x + x · y = Q (x + z) - Q z`, and when `z ∈ L` translation invariance gives
`∫_L ψ (Q x + x · y) dx = ψ (-Q z) ∫_L ψ (Q x) dx`. Taking `L` large enough to contain `A⁻¹` of the
support of `f` and for `∫_L ψ ∘ Q` to be the stable Gauss integral `γ_ψ(Q) |det A|^{-1/2}`
(`AddChar.exists_weilIndex_eq`) gives the formula.

## Main results

* `AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul`: the Fourier transform of the
  distribution `ψ ∘ Q` is `γ_ψ(Q) |det A|^{-1/2} ψ (-Q (A⁻¹ y))`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Topology ValuativeRel TauCeti Set Function Matrix
open scoped ENNReal

namespace AddChar

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : AddChar K Circle}
  {Q : QuadraticForm K (ι → K)}

/-- Completing the square: for `z = A⁻¹ y`, with `A` the Gram matrix of the nondegenerate polar
form of `Q`, `ψ (Q x) ψ (x · y) = ψ (Q (x + z)) ψ (-Q z)`. -/
private theorem char_mul_char_dotProduct_eq (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (x y : ι → K) :
    (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) =
      ψ (Q (x + (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) *
        ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have hdot : x ⬝ᵥ y = QuadraticMap.polar Q x (A⁻¹ *ᵥ y) := by
    rw [← QuadraticMap.polarBilin_apply_apply, ← Matrix.toBilin'_toMatrix'
      (QuadraticMap.polarBilin Q), Matrix.toBilin'_apply', mulVec_mulVec, mul_nonsing_inv _ hA,
      one_mulVec]
  rw [hdot, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, QuadraticMap.map_add Q x (A⁻¹ *ᵥ y)]
  congr 2
  abel

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
  [BorelSpace K]

/-- Completing the square on a compact open subgroup: if `L` contains `A⁻¹ y`, translating `L` by
`A⁻¹ y` gives `∫_L ψ (Q x) ψ (x · y) dx = ψ (-Q (A⁻¹ y)) ∫_L ψ (Q x) dx`. -/
private theorem setIntegral_char_mul_char_dotProduct
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (L : AddSubgroup (ι → K)) {y : ι → K}
    (hy : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y ∈ L) :
    ∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y)
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) *
        ∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ) ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) := by
  set z := (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y
  simp_rw [char_mul_char_dotProduct_eq hQ]
  rw [integral_mul_const, mul_comm]
  congr 1
  have hpre : (· + z) ⁻¹' (L : Set (ι → K)) = L := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe]
    exact ⟨fun h ↦ by simpa using sub_mem h hy, fun h ↦ add_mem h hy⟩
  rw [← (measurePreserving_add_right _ z).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) (fun x ↦ (ψ (Q x) : ℂ)) L, hpre]

omit [DecidableEq ι] in
/-- The integrand `(x, y) ↦ ψ (Q x) ψ (x · y) f y` is integrable on `L × K^ι` for a set `L` of
finite measure and a locally constant compactly supported `f`. -/
private theorem integrable_char_mul_char_dotProduct_mul (hψ : Continuous ψ) {f : (ι → K) → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) {L : Set (ι → K)}
    (hL : (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) L ≠ ∞) :
    Integrable (uncurry fun x y ↦ (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) * f y)
      (((Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).restrict L).prod
        (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure)) := by
  have : IsFiniteMeasure ((Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).restrict L) :=
    isFiniteMeasure_restrict.mpr hL
  have hcont : Continuous fun p : (ι → K) × (ι → K) ↦
      (ψ (Q p.1) : ℂ) * ψ (p.1 ⬝ᵥ p.2) * f p.2 :=
    ((continuous_subtypeVal.comp (hψ.comp ((QuadraticMap.continuous Q).comp continuous_fst))).mul
      (continuous_subtypeVal.comp (hψ.comp (continuous_fst.dotProduct continuous_snd)))).mul
      (hf.continuous.comp continuous_snd)
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod
    (hf.continuous.integrable_of_hasCompactSupport hfc).norm)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  obtain ⟨x, y⟩ := p
  simp only [uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul, le_refl]

/-- **The Fourier transform of the distribution `ψ ∘ Q`.** For a continuous nontrivial `ψ`, a
quadratic form `Q` on `K^ι` whose polar form has nondegenerate Gram matrix `A`, the product `dx` of
the self-dual measures of `ψ`, and a locally constant compactly supported `f`, whose transform for
the positive kernel is `f^ (x) = ∫ ψ (x · y) f y dy`,
`∫ ψ (Q x) f^ (x) dx = γ_ψ(Q) |det A|^{-1/2} ∫ ψ (-Q (A⁻¹ y)) f y dy`. -/
theorem integral_mul_fourierIntegral_eq_weilIndex_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {f : (ι → K) → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∫ x, (ψ (Q x) : ℂ) * VectorFourier.fourierIntegral ψ⁻¹
        (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) (dotProductBilin K K) f x
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      ψ.weilIndex Q *
        ((√(normalizedAbsoluteValue K
          (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ))⁻¹ *
        ∫ y, (ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) : ℂ) *
          f y ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set F := VectorFourier.fourierIntegral ψ⁻¹ μ (dotProductBilin K K) f
  have hA : A.det ≠ 0 := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ
  have hψ' : Continuous (ψ⁻¹ : AddChar K Circle) := AddChar.continuous_inv hψ
  have h1' : (ψ⁻¹ : AddChar K Circle) ≠ 1 := inv_ne_one.mpr h1
  have hdot : (dotProductBilin K K : LinearMap.BilinForm K (ι → K)).Nondegenerate :=
    (TauCeti.dotProductBilin_isPerfPair K ι).nondegenerate
  have hF : HasCompactSupport F :=
    VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant hψ' h1' hdot μ hf hfc
  have hFx : ∀ x, F x = ∫ y, (ψ (x ⬝ᵥ y) : ℂ) * f y ∂μ := fun x ↦ by
    simp only [F, VectorFourier.fourierIntegral, dotProductBilin_apply_apply,
      AddChar.inv_apply, neg_neg, Circle.smul_def, smul_eq_mul, dotProduct_comm x]
  -- A box `L = (P ^ m)^ι` containing the supports and `A⁻¹` of the support of `f`, on which the
  -- integral of `ψ ∘ Q` is the stable Gauss integral.
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨n₁, hn₁⟩ := hF.isCompact.exists_subset_valuationBox
  obtain ⟨n₂, hn₂⟩ := (hfc.isCompact.image
    ((continuous_const (y := A⁻¹)).matrix_mulVec continuous_id)).exists_subset_valuationBox
  set m := min m₀ (min n₁ n₂)
  set L : Set (ι → K) := (valuationBox K ι m : Set (ι → K))
  have hLm : MeasurableSet L := (isOpen_valuationBox m).measurableSet
  have hFL : tsupport F ⊆ L := fun x hx ↦ valuationBox_anti (by omega) (hn₁ hx)
  have hfL : ∀ y, f y ≠ 0 → A⁻¹ *ᵥ y ∈ L := fun y hy ↦
    valuationBox_anti (by omega) (hn₂ ⟨y, subset_tsupport f hy, rfl⟩)
  have hLfin : μ L ≠ ∞ := (isCompact_valuationBox m).measure_ne_top
  have hγ : ψ.weilIndex Q *
      ((√(normalizedAbsoluteValue K A.det : ℝ) : ℂ))⁻¹ = ∫ x in L, (ψ (Q x) : ℂ) ∂μ := by
    have hs : (√(normalizedAbsoluteValue K A.det : ℝ) : ℂ) ≠ 0 := by
      have := (normalizedAbsoluteValue K).pos hA
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast this)).ne'
    rw [hm₀ m (by omega), mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul,
      quadraticGaussIntegral_def, ← coe_valuationBox]
  calc ∫ x, (ψ (Q x) : ℂ) * F x ∂μ
      = ∫ x in L, (ψ (Q x) : ℂ) * F x ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hFL h), mul_zero]
    _ = ∫ x in L, ∫ y, (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) * f y ∂μ ∂μ := by
        refine setIntegral_congr_fun hLm fun x _ ↦ ?_
        rw [hFx, ← integral_const_mul]
        simp_rw [mul_assoc]
    _ = ∫ y, ∫ x in L, (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) * f y ∂μ ∂μ :=
        integral_integral_swap (integrable_char_mul_char_dotProduct_mul hψ hf hfc hLfin)
    _ = ∫ y, (ψ (-Q (A⁻¹ *ᵥ y)) : ℂ) * f y * ∫ x in L, (ψ (Q x) : ℂ) ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only
        rw [integral_mul_const]
        by_cases hy : f y = 0
        · simp [hy]
        · rw [setIntegral_char_mul_char_dotProduct hQ (valuationBox K ι m) (hfL y hy)]
          ring
    _ = _ := by
        rw [integral_mul_const, hγ, mul_comm]

end AddChar
