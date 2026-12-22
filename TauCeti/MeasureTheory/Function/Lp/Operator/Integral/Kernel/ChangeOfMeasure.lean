/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Trim.Inclusion
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Function.RnDerivL2Isometry
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.Trim

/-!
# Kernels under a change of measure, an isomorphism, and a sub-σ-algebra

Let `k_A` be the kernel of a Hilbert–Schmidt operator `A : L²(ν₂) → L²(ν₁)`
(`TauCeti.SchattenClass.kernel`). This file computes the kernel of `V A W†` for three kinds of
isometries `V : L²(ν₁) → L²(μ₁)` and `W : L²(ν₂) → L²(μ₂)`. In each case an isometry
`T : L²(ν₁ ⊗ ν₂) → L²(μ₁ ⊗ μ₂)` satisfies `T (f ⊗ conj g) = V f ⊗ conj (W g)`, and then
`k_{V A W†} = T k_A` (`TauCeti.SchattenClass.kernel_compCompₗ_adjoint`) and
`k_{V† B W} = T† k_B` (`TauCeti.SchattenClass.kernel_compCompₗ_adjoint_left`).

* **Change of measure.** For `ν₁ ≪ μ₁` and `ν₂ ≪ μ₂` with densities `h₁` and `h₂`, and `V`, `W`
  multiplication by `√h₁` and `√h₂`, the kernel is `√h₁(x) k_A(x, y) √h₂(y)`
  (`TauCeti.SchattenClass.kernel_compCompₗ_rnDerivL2Isometry`).
* **Measure-preserving maps.** For `V` and `W` precomposition with `φ` and `ψ`, the kernel is
  `k_A(φ x, ψ y)` (`TauCeti.SchattenClass.kernel_compCompₗ_compMeasurePreservingₗᵢ`). The maps
  need not be invertible.
* **Sub-σ-algebras.** For `V` and `W` the inclusions of the classes measurable for sub-σ-algebras
  `m` and `m'`, the kernel is `k_A` itself
  (`TauCeti.SchattenClass.kernel_compCompₗ_trimInclusion`), and the kernel of the compression
  `V† B W` is the `L²` conditional expectation of `k_B` given `m ⊗ m'`
  (`TauCeti.SchattenClass.kernel_compCompₗ_adjoint_trimInclusion`).

The operators are rectangular, and the two factors carry unrelated measures. The spaces
`Ω × {1, …, n}` with the measure `μ ⊗` counting are a special case. As `V` and `W` are isometries,
`A ↦ V A W†` preserves every Schatten gauge together with all its amplifications
(`TauCeti.schattenGauge_amplify_compCompₗ_adjoint`), `B ↦ V† B W` is a complete contraction
(`TauCeti.schattenGauge_amplify_compCompₗ_le_of_norm_le_one`), and the second map inverts the first
on the left (`TauCeti.SchattenClass.compCompₗ_adjoint_compCompₗ`).

The projection onto the `m ⊗ m'`-measurable kernels is `MeasureTheory.condExpL2` and not
`MeasureTheory.condExp`, which returns `0` on a kernel that is not integrable.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace InnerProduct

namespace TauCeti.SchattenClass

variable {α₁ α₂ β₁ β₂ 𝕜 : Type*} [RCLike 𝕜] {m₁ mα₁ : MeasurableSpace α₁}
  {m₂ mα₂ : MeasurableSpace α₂} {mβ₁ : MeasurableSpace β₁} {mβ₂ : MeasurableSpace β₂}
  {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite μ₁]
  [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]

/-! ### Transport along a pair of operators -/

/-- **Kernel of `V A W†`.** If `T (f ⊗ conj g) = V f ⊗ conj (W g)` for all `f` and `g`, then the
kernel of `V A W†` is `T k_A`. -/
theorem kernel_compCompₗ_adjoint {V : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 μ₁} {W : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 μ₂}
    {T : Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (μ₁.prod μ₂)}
    (hT : ∀ f g, T (prodMul f (star g)) = prodMul (V f) (star (W g)))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁)) :
    kernel (compCompₗ V (W†) A) = T (kernel A) := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν₁)
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν₂)
  have h : integralOperatorL2 μ₁ μ₂ ∘L T =
      ((compL 𝕜 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 ν₂) (Lp 𝕜 2 μ₁)).flip (W†)) ∘L
        compL 𝕜 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁) (Lp 𝕜 2 μ₁) V ∘L integralOperatorL2 ν₁ ν₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 (b₁.prod b₂).dense_span) ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hb : b₁.prod b₂ (i, j) = prodMul (b₁ i) (star (star (b₂ j))) := by simp
    simp only [hb, comp_apply, hT, integralOperatorL2_prodMul_star, flip_apply, compL_apply,
      InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, adjoint_adjoint]
  rw [kernel_eq_iff, toContinuousLinearMap_compCompₗ, ← integralOperatorL2_kernel A]
  exact congr($h (kernel A))

/-- **Kernel of `V† B W`.** If `T (f ⊗ conj g) = V f ⊗ conj (W g)` for all `f` and `g`, then the
kernel of `V† B W` is `T† k_B`. -/
theorem kernel_compCompₗ_adjoint_left {V : Lp 𝕜 2 ν₁ →L[𝕜] Lp 𝕜 2 μ₁}
    {W : Lp 𝕜 2 ν₂ →L[𝕜] Lp 𝕜 2 μ₂} {T : Lp 𝕜 2 (ν₁.prod ν₂) →L[𝕜] Lp 𝕜 2 (μ₁.prod μ₂)}
    (hT : ∀ f g, T (prodMul f (star g)) = prodMul (V f) (star (W g)))
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₁)) :
    kernel (compCompₗ (V†) W B) = (T†) (kernel B) := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν₁)
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν₂)
  refine (b₁.prod b₂).repr.injective (lp.ext (funext fun ⟨i, j⟩ ↦ ?_))
  have hb : b₁.prod b₂ (i, j) = prodMul (b₁ i) (star (star (b₂ j))) := by simp
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hb, adjoint_inner_right, hT,
    ← inner_integralOperatorL2, ← inner_integralOperatorL2, integralOperatorL2_kernel,
    integralOperatorL2_kernel, toContinuousLinearMap_compCompₗ, comp_apply, comp_apply,
    adjoint_inner_right]

/-! ### Change of measure -/

section Density

variable {ν₁ μ₁ : Measure α₁} {ν₂ μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
  [SigmaFinite ν₁] [SigmaFinite ν₂]

/-- The isometry of the product measure acts on elementary tensors factor by factor. -/
private theorem rnDerivL2Isometry_prodMul_star (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂) (f : Lp 𝕜 2 ν₁)
    (g : Lp 𝕜 2 ν₂) :
    rnDerivL2Isometry 𝕜 (h₁.prod h₂) (prodMul f (star g)) =
      prodMul (rnDerivL2Isometry 𝕜 h₁ f) (star (rnDerivL2Isometry 𝕜 h₂ g)) := by
  have hstar : star g =ᵐ[ν₂] fun y ↦ star (g y) := Lp.coeFn_star g
  refine Lp.ext ?_
  filter_upwards [coeFn_rnDerivL2Isometry 𝕜 (h₁.prod h₂) (prodMul f (star g)),
    (h₁.prod h₂).ae_rnDeriv_ne_zero_imp (coeFn_prodMul f (star g)),
    (h₁.prod h₂).ae_rnDeriv_ne_zero_imp (Measure.quasiMeasurePreserving_snd.ae hstar),
    Measure.rnDeriv_prod_ae_eq h₁ h₂,
    coeFn_prodMul (rnDerivL2Isometry 𝕜 h₁ f) (star (rnDerivL2Isometry 𝕜 h₂ g)),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_rnDerivL2Isometry 𝕜 h₁ f),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_rnDerivL2Isometry 𝕜 h₂ g),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_star (rnDerivL2Isometry 𝕜 h₂ g))]
    with z hz hfg hg hd hz' hf' hg' hs
  rw [hz, hz', hf', hs, Pi.star_apply, hg', hd, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg]
  by_cases h0 : (ν₁.prod ν₂).rnDeriv (μ₁.prod μ₂) z = 0
  · rcases mul_eq_zero.1 (hd.symm.trans h0) with h | h <;> simp [h]
  · rw [hfg h0, hg h0]
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.star_def, map_mul, RCLike.conj_ofReal]
    ring

/-- **Kernels under a change of measure.** Let `ν₁ ≪ μ₁` and `ν₂ ≪ μ₂` with densities `h₁` and
`h₂`, and let `U₁` and `U₂` be the isometries multiplying by `√h₁` and `√h₂`. The kernel of
`U₁ A U₂†` is `√h₁(x) k_A(x, y) √h₂(y)`. -/
theorem kernel_compCompₗ_rnDerivL2Isometry (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁)) :
    kernel (compCompₗ (rnDerivL2Isometry 𝕜 h₁).toContinuousLinearMap
        ((rnDerivL2Isometry 𝕜 h₂).toContinuousLinearMap†) A) =ᵐ[μ₁.prod μ₂]
      fun z ↦ (√(ν₁.rnDeriv μ₁ z.1).toReal : 𝕜) * kernel A z *
        (√(ν₂.rnDeriv μ₂ z.2).toReal : 𝕜) := by
  rw [kernel_compCompₗ_adjoint (T := (rnDerivL2Isometry 𝕜 (h₁.prod h₂)).toContinuousLinearMap)
    (rnDerivL2Isometry_prodMul_star h₁ h₂)]
  filter_upwards [coeFn_rnDerivL2Isometry 𝕜 (h₁.prod h₂) (kernel A),
    Measure.rnDeriv_prod_ae_eq h₁ h₂] with z hz hd
  rw [LinearIsometry.coe_toContinuousLinearMap, hz, hd, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  ring

end Density

/-! ### Measure-preserving maps -/

section MeasurePreserving

variable {φ : α₁ → β₁} {ψ : α₂ → β₂}

omit [SigmaFinite ν₁] [SigmaFinite ν₂] in
/-- Precomposition with a product map acts on elementary tensors factor by factor. -/
private theorem compMeasurePreservingₗᵢ_prodMul_star (hφ : MeasurePreserving φ μ₁ ν₁)
    (hψ : MeasurePreserving ψ μ₂ ν₂) (f : Lp 𝕜 2 ν₁) (g : Lp 𝕜 2 ν₂) :
    compMeasurePreservingₗᵢ 𝕜 (Prod.map φ ψ) (hφ.prod hψ) (prodMul f (star g)) =
      prodMul (compMeasurePreservingₗᵢ 𝕜 φ hφ f) (star (compMeasurePreservingₗᵢ 𝕜 ψ hψ g)) := by
  simp only [compMeasurePreservingₗᵢ_apply]
  have hprod := hφ.prod hψ
  refine Lp.ext ?_
  filter_upwards [coeFn_compMeasurePreserving (prodMul f (star g)) hprod,
    hprod.quasiMeasurePreserving.ae (coeFn_prodMul f (star g)),
    hprod.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_star g)),
    coeFn_prodMul (compMeasurePreserving φ hφ f) (star (compMeasurePreserving ψ hψ g)),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_compMeasurePreserving f hφ),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_compMeasurePreserving g hψ),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_star (compMeasurePreserving ψ hψ g))]
    with z hz hfg hg hz' hf' hg' hs
  rw [hz, hz', hf', hs, Pi.star_apply, hg', Function.comp_apply, hfg, hg]
  -- The two sides agree by unfolding `Prod.map`, composition and the pointwise `star`.
  rfl

/-- **Kernels under measure-preserving maps.** For `φ` and `ψ` measure preserving with composition
isometries `C_φ f = f ∘ φ` and `C_ψ g = g ∘ ψ`, the kernel of `C_φ A C_ψ†` is `k_A(φ x, ψ y)`. -/
theorem kernel_compCompₗ_compMeasurePreservingₗᵢ (hφ : MeasurePreserving φ μ₁ ν₁)
    (hψ : MeasurePreserving ψ μ₂ ν₂) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁)) :
    kernel (compCompₗ (compMeasurePreservingₗᵢ 𝕜 φ hφ).toContinuousLinearMap
        ((compMeasurePreservingₗᵢ 𝕜 ψ hψ).toContinuousLinearMap†) A) =ᵐ[μ₁.prod μ₂]
      fun z ↦ kernel A (φ z.1, ψ z.2) := by
  rw [kernel_compCompₗ_adjoint
    (T := (compMeasurePreservingₗᵢ 𝕜 (Prod.map φ ψ) (hφ.prod hψ)).toContinuousLinearMap)
    (compMeasurePreservingₗᵢ_prodMul_star hφ hψ)]
  exact coeFn_compMeasurePreserving (kernel A) (hφ.prod hψ)

/-- **Kernels of compressions to measure-preserving images.** With `C_φ` and `C_ψ` as in
`TauCeti.SchattenClass.kernel_compCompₗ_compMeasurePreservingₗᵢ`, the kernel `k` of
`C_φ† B C_ψ` is determined by `k(φ x, ψ y) = E[k_B | σ(φ) ⊗ σ(ψ)](x, y)`. -/
theorem kernel_compCompₗ_adjoint_compMeasurePreservingₗᵢ
    (hφ : MeasurePreserving φ μ₁ ν₁) (hψ : MeasurePreserving ψ μ₂ ν₂)
    (hm₁φ : m₁ = mβ₁.comap φ) (hm₂ψ : m₂ = mβ₂.comap ψ) (hm₁ : m₁ ≤ mα₁) (hm₂ : m₂ ≤ mα₂)
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₁)) :
    (fun z ↦ kernel (compCompₗ ((compMeasurePreservingₗᵢ 𝕜 φ hφ).toContinuousLinearMap†)
        (compMeasurePreservingₗᵢ 𝕜 ψ hψ).toContinuousLinearMap B) (φ z.1, ψ z.2)) =ᵐ[μ₁.prod μ₂]
      condExpL2 𝕜 𝕜 (MeasurableSpace.prod_mono hm₁ hm₂) (kernel B) := by
  rw [kernel_compCompₗ_adjoint_left
    (T := (compMeasurePreservingₗᵢ 𝕜 (Prod.map φ ψ) (hφ.prod hψ)).toContinuousLinearMap)
    (compMeasurePreservingₗᵢ_prodMul_star hφ hψ),
    ← compMeasurePreservingₗᵢ_apply_adjoint_apply (hφ.prod hψ)
      (by rw [hm₁φ, hm₂ψ]; exact (MeasurableSpace.comap_prodMap _ _).symm)]
  exact (coeFn_compMeasurePreserving _ (hφ.prod hψ)).symm

end MeasurePreserving

/-! ### Sub-σ-algebras -/

section Trim

omit [SigmaFinite μ₁] [SigmaFinite μ₂]

variable (hm₁ : m₁ ≤ mα₁) (hm₂ : m₂ ≤ mα₂)
  [SigmaFinite (μ₁.trim hm₁)] [SigmaFinite (μ₂.trim hm₂)]

/-- **Kernels over a sub-σ-algebra.** Let `V` and `W` be the inclusions of the classes measurable
for `m₁` and `m₂`. The kernel of `V A W†` is the kernel of `A`, as a class for the larger
σ-algebra. -/
theorem kernel_compCompₗ_trimInclusion [SigmaFinite μ₁] [SigmaFinite μ₂]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (μ₂.trim hm₂)) (Lp 𝕜 2 (μ₁.trim hm₁))) :
    kernel (compCompₗ (trimInclusion 𝕜 hm₁).toContinuousLinearMap
        ((trimInclusion 𝕜 hm₂).toContinuousLinearMap†) A) =ᵐ[μ₁.prod μ₂] kernel A := by
  rw [trimInclusion_eq_compMeasurePreservingₗᵢ, trimInclusion_eq_compMeasurePreservingₗᵢ]
  exact kernel_compCompₗ_compMeasurePreservingₗᵢ (measurePreserving_id_trim hm₁ μ₁)
    (measurePreserving_id_trim hm₂ μ₂) A

/-- **Kernels of compressions to a sub-σ-algebra.** Let `V` and `W` be the inclusions of the
classes measurable for `m₁` and `m₂`. The kernel of `V† B W` is the `L²` conditional expectation
of the kernel of `B` given `m₁ ⊗ m₂`. -/
theorem kernel_compCompₗ_adjoint_trimInclusion [SigmaFinite μ₁] [SigmaFinite μ₂]
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₁)) :
    kernel (compCompₗ ((trimInclusion 𝕜 hm₁).toContinuousLinearMap†)
        (trimInclusion 𝕜 hm₂).toContinuousLinearMap B) =ᵐ[μ₁.prod μ₂]
      condExpL2 𝕜 𝕜 (MeasurableSpace.prod_mono hm₁ hm₂) (kernel B) := by
  rw [trimInclusion_eq_compMeasurePreservingₗᵢ, trimInclusion_eq_compMeasurePreservingₗᵢ]
  exact kernel_compCompₗ_adjoint_compMeasurePreservingₗᵢ (measurePreserving_id_trim hm₁ μ₁)
    (measurePreserving_id_trim hm₂ μ₂) MeasurableSpace.comap_id.symm MeasurableSpace.comap_id.symm
    hm₁ hm₂ B

end Trim

end TauCeti.SchattenClass
