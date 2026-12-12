/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Pointwise products of `L²` functions on a product measure

For an `L²(μ)` function `f` and an `L²(ν)` function `g`, the pointwise product
`(x, y) ↦ f x * g y` belongs to `L²(μ ⊗ ν)`; this is the `p = 2` case of the `Lᵖ` construction
`MeasureTheory.Lp.prodMul` from `TauCeti.MeasureTheory.Function.Lp.Product`. On s-finite measures
the assignment factors the inner product as a tensor:
`⟪f₁ ⊗ g₁, f₂ ⊗ g₂⟫ = ⟪f₁, f₂⟫ * ⟪g₁, g₂⟫`.
Consequently the products of two orthonormal families are an orthonormal family of `L²(μ ⊗ ν)`.

For σ-finite factors the products of two Hilbert bases form a Hilbert basis
`HilbertBasis.prod` of `L²(μ ⊗ ν)`. Its index type is the product of the factor index types,
and its basis vectors are the concrete pointwise products of the factor vectors.

`TauCeti.MeasureTheory.Function.Lp.Product` states the construction for every exponent `p` and
values in any nonunital normed ring, together with its additive and scalar laws and the bounded
bilinear map `MeasureTheory.Lp.prodMulL`. This file uses it with `p = 2` and values in `𝕜`.

The tensor family has dense linear span in `L²(μ ⊗ ν)` for arbitrary factor index types. Thus
expansions in the product Hilbert basis are available without countability assumptions on either
basis. The vanishing-integral lemmas relate orthogonality to all elementary tensors to the
integrals of representatives over finite-measure rectangles and measurable sets.
For a finite measure on a product `X × Y`, the indicators of measurable rectangles are total in
`L²` (`MeasureTheory.Lp.eq_zero_of_forall_inner_indicatorConstLp_prod`).

The scalars are generic over `[RCLike 𝕜]`, so a single construction serves both the real and
complex `L²` spaces.

## Main definitions

* `HilbertBasis.prod` — the Hilbert basis of `L²(μ ⊗ ν)` built from Hilbert bases of the
  factors.

## Main statements

* `MeasureTheory.Lp.inner_prodMul` — the inner product of two tensors factors as a product of inner
  products.
* `MeasureTheory.Lp.norm_prodMul` — the tensor construction is norm-multiplicative, so
  `MeasureTheory.Lp.prodMul_eq_zero_iff`: a tensor vanishes exactly when one of its factors does.
* `MeasureTheory.Lp.norm_prodKernel` — the product kernel is norm-multiplicative as well.
* `MeasureTheory.Lp.inner_prodKernel` — the inner product of two product kernels factors.
* `Orthonormal.prodMul` — products of orthonormal families are orthonormal.
* `HilbertBasis.orthogonal_span_range_prodMul_eq_bot` — the basis tensors have trivial orthogonal
  complement.
* `TauCeti.setIntegral_prod_eq_zero_of_forall_inner` — orthogonality to every elementary tensor
  implies vanishing integrals over finite-measure rectangles.
* `TauCeti.setIntegral_eq_zero_of_forall_inner` — orthogonality to every elementary tensor implies
  vanishing integrals over all measurable sets of finite measure.
* `MeasureTheory.Lp.eq_zero_of_forall_inner_indicatorConstLp_prod` — indicators of measurable
  rectangles are total in `L²` of a finite measure on a product space.
* `HilbertBasis.prod_apply` — the `(i, j)` basis vector is the tensor `b₁ i ⊗ b₂ j`;
  `HilbertBasis.coeFn_prod` gives its a.e. representative.

## References

* `MeasureTheory.Lp.inner_prodKernel` (the inner-product factorization in the proof of
  `norm_prodKernelL2`) and `MeasureTheory.Lp.norm_prodKernel` (`norm_prodKernelL2`) are adapted
  from TauCetiProject/TauCeti#50819 by sqrt-of-2.
-/

public section

open MeasureTheory MeasureTheory.Lp

variable {𝕜 α β : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace MeasureTheory.Lp

/-- **The tensor inner-product identity.** The inner product of two pointwise-product vectors in
`L²(μ ⊗ ν)` factors as the product of the inner products of the factors. -/
@[simp]
theorem inner_prodMul [SFinite μ] [SFinite ν] (F₁ F₂ : Lp 𝕜 2 μ) (G₁ G₂ : Lp 𝕜 2 ν) :
    inner 𝕜 (prodMul F₁ G₁) (prodMul F₂ G₂) = inner 𝕜 F₁ F₂ * inner 𝕜 G₁ G₂ := by
  rw [L2.inner_def]
  calc
    ∫ p, inner 𝕜 (prodMul F₁ G₁ p) (prodMul F₂ G₂ p) ∂(μ.prod ν)
        = ∫ p : α × β, inner 𝕜 (F₁ p.1 * G₁ p.2) (F₂ p.1 * G₂ p.2) ∂(μ.prod ν) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_prodMul F₁ G₁, coeFn_prodMul F₂ G₂] with p hp1 hp2
          rw [hp1, hp2]
    _ = ∫ p : α × β,
          inner 𝕜 (F₁ p.1) (F₂ p.1) * inner 𝕜 (G₁ p.2) (G₂ p.2) ∂(μ.prod ν) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          simp only [RCLike.inner_apply', map_mul]
          ring
    _ = (∫ x, inner 𝕜 (F₁ x) (F₂ x) ∂μ) * ∫ y, inner 𝕜 (G₁ y) (G₂ y) ∂ν :=
          integral_prod_mul (fun x => inner 𝕜 (F₁ x) (F₂ x))
            (fun y => inner 𝕜 (G₁ y) (G₂ y))
    _ = inner 𝕜 F₁ F₂ * inner 𝕜 G₁ G₂ := by rw [← L2.inner_def, ← L2.inner_def]

/-- The inner product of two product kernels factors as the product of the inner products of
the kernels. -/
@[simp]
theorem inner_prodKernel {γ δ : Type*} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}
    {ξ : Measure γ} {η : Measure δ} [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η]
    (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) (L₁ L₂ : Lp 𝕜 2 (ξ.prod η)) :
    inner 𝕜 (prodKernel K₁ L₁) (prodKernel K₂ L₂) = inner 𝕜 K₁ K₂ * inner 𝕜 L₁ L₂ := by
  rw [prodKernel_eq_compMeasurePreserving, prodKernel_eq_compMeasurePreserving]
  simpa only [compMeasurePreservingₗᵢ_apply] using ((compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 _
    (measurePreserving_prodProdProdComm μ ξ ν η)).inner_map_map _ _).trans (inner_prodMul _ _ _ _)

end MeasureTheory.Lp

/-- **Orthonormality of the tensor family.** If `b` and `c` are orthonormal families of `L²(μ)` and
`L²(ν)`, their pointwise products form an orthonormal family of `L²(μ ⊗ ν)`, indexed by the product
of index types. -/
theorem Orthonormal.prodMul [SFinite μ] [SFinite ν] {ι₁ ι₂ : Type*}
    {b : ι₁ → Lp 𝕜 2 μ} {c : ι₂ → Lp 𝕜 2 ν} (hb : Orthonormal 𝕜 b) (hc : Orthonormal 𝕜 c) :
    Orthonormal 𝕜 (fun ij : ι₁ × ι₂ => prodMul (b ij.1) (c ij.2)) := by
  classical
  rw [orthonormal_iff_ite] at hb hc ⊢
  intro ij kl
  rw [inner_prodMul, hb, hc]
  by_cases h1 : ij.1 = kl.1 <;> by_cases h2 : ij.2 = kl.2 <;>
    simp [h1, h2, Prod.ext_iff]

namespace MeasureTheory.Lp

/-- The tensor construction is norm-multiplicative. -/
@[simp]
theorem norm_prodMul [SFinite μ] [SFinite ν] (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    ‖prodMul F G‖ = ‖F‖ * ‖G‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact_mod_cast (by simpa only [inner_self_eq_norm_sq_to_K] using inner_prodMul F F G G :
    ((‖prodMul F G‖ : ℝ) : 𝕜) ^ 2 = ((‖F‖ : ℝ) : 𝕜) ^ 2 * ((‖G‖ : ℝ) : 𝕜) ^ 2)

/-- The `L²` norm of the product kernel is the product of the norms of the two kernels. -/
@[simp] theorem norm_prodKernel {γ δ : Type*} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}
    {ξ : Measure γ} {η : Measure δ} [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) : ‖prodKernel K L‖ = ‖K‖ * ‖L‖ := by
  rw [prodKernel_eq_compMeasurePreserving, norm_compMeasurePreserving, norm_prodMul]

/-- A tensor vanishes exactly when one of its factors does. -/
@[simp]
theorem prodMul_eq_zero_iff [SFinite μ] [SFinite ν] {F : Lp 𝕜 2 μ} {G : Lp 𝕜 2 ν} :
    prodMul F G = 0 ↔ F = 0 ∨ G = 0 := by
  rw [← norm_eq_zero, norm_prodMul, mul_eq_zero, norm_eq_zero, norm_eq_zero]

/-- The product kernel vanishes exactly when one of the two kernels does. -/
@[simp]
theorem prodKernel_eq_zero_iff {γ δ : Type*} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}
    {ξ : Measure γ} {η : Measure δ} [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η]
    {K : Lp 𝕜 2 (μ.prod ν)} {L : Lp 𝕜 2 (ξ.prod η)} : prodKernel K L = 0 ↔ K = 0 ∨ L = 0 := by
  rw [← norm_eq_zero, norm_prodKernel, mul_eq_zero, norm_eq_zero, norm_eq_zero]

end MeasureTheory.Lp

namespace HilbertBasis

/-- **Basis tensors detect all tensors.** A vector orthogonal to every tensor built from two Hilbert
bases is orthogonal to every elementary tensor. Thus the basis tensors suffice for testing
orthogonality to the family of elementary tensors. -/
theorem inner_prodMul_eq_zero_of_forall_basis {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν))
    {h : Lp 𝕜 2 (μ.prod ν)} (hz : ∀ i j, inner 𝕜 h (prodMul (b₁ i) (b₂ j)) = 0)
    (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) : inner 𝕜 h (prodMul F G) = 0 := by
  -- With a left basis vector fixed, the induced functional vanishes on the dense span of b₂.
  have step (i : ι₁) : (innerSL 𝕜 h).comp (prodMulL 𝕜 (b₁ i)) = 0 := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b₂.dense_span)
    rintro _ ⟨j, rfl⟩
    simpa using hz i j
  -- For any right vector, the left functional then vanishes on the dense span of b₁.
  have hzero : (innerSL 𝕜 h).comp ((prodMulL 𝕜).flip G) = 0 := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b₁.dense_span)
    rintro _ ⟨i, rfl⟩
    simpa using DFunLike.congr_fun (step i) G
  simpa using DFunLike.congr_fun hzero F

end HilbertBasis

namespace TauCeti

/-- A vector orthogonal to every elementary tensor has vanishing integral over every measurable
rectangle whose sides have finite measure. This determines its averages on such rectangles. -/
theorem setIntegral_prod_eq_zero_of_forall_inner {h : Lp 𝕜 2 (μ.prod ν)}
    (hz : ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν), inner 𝕜 (prodMul F G) h = 0)
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤)
    {B : Set β} (hB : MeasurableSet B) (hνB : ν B ≠ ⊤) :
    ∫ p in A ×ˢ B, h p ∂(μ.prod ν) = 0 := by
  -- The product of the two indicator vectors is the indicator of the rectangle.
  have := hz (indicatorConstLp 2 hA hμA (1 : 𝕜)) (indicatorConstLp 2 hB hνB (1 : 𝕜))
  rwa [prodMul_indicatorConstLp, mul_one, L2.inner_indicatorConstLp_one] at this

/-- **Orthogonality kills the part of a measurable set inside a finite-measure box.** -/
private theorem setIntegral_inter_prod_eq_zero [SFinite ν] {h : Lp 𝕜 2 (μ.prod ν)}
    (hz : ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν), inner 𝕜 (prodMul F G) h = 0)
    {u : Set (α × β)} (hu : MeasurableSet u)
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤)
    {B : Set β} (hB : MeasurableSet B) (hνB : ν B ≠ ⊤) :
    ∫ p in u ∩ (A ×ˢ B), h p ∂(μ.prod ν) = 0 := by
  -- Inside a finite box the rectangles on which the integral is known to vanish generate the
  -- whole product σ-algebra.
  have hboxfin : (μ.prod ν) (A ×ˢ B) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top hμA.lt_top hνB.lt_top).ne
  have hrect : ∀ s, MeasurableSet s → ∀ t, MeasurableSet t →
      ∫ p in s ×ˢ t, h p ∂((μ.prod ν).restrict (A ×ˢ B)) = 0 := by
    intro s hs t ht
    rw [Measure.restrict_restrict (hs.prod ht), Set.prod_inter_prod]
    exact setIntegral_prod_eq_zero_of_forall_inner hz (hs.inter hA)
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hμA.lt_top).ne
      (ht.inter hB)
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hνB.lt_top).ne
  -- Apply the Dynkin (π-λ) theorem for the finite-box restriction.
  have hdyn := setIntegral_eq_zero_of_forall_prod
    (integrableOn_Lp_of_measure_ne_top h one_le_two hboxfin) hrect u hu
  rwa [Measure.restrict_restrict hu] at hdyn

/-- A vector orthogonal to every elementary tensor has vanishing integral over every measurable
set of finite measure. -/
theorem setIntegral_eq_zero_of_forall_inner [SigmaFinite μ] [SigmaFinite ν] {h : Lp 𝕜 2 (μ.prod ν)}
    (hz : ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν), inner 𝕜 (prodMul F G) h = 0)
    (u : Set (α × β)) (hu : MeasurableSet u) (hfin : (μ.prod ν) u < ⊤) :
    ∫ p in u, h p ∂(μ.prod ν) = 0 := by
  -- Exhaust the product space by finite-measure boxes and pass to the monotone limit.
  have hmono : Monotone fun n => u ∩ (spanningSets μ n ×ˢ spanningSets ν n) := fun m n hmn =>
    Set.inter_subset_inter_right _
      (Set.prod_mono (monotone_spanningSets μ hmn) (monotone_spanningSets ν hmn))
  have hcover : ⋃ n, u ∩ (spanningSets μ n ×ˢ spanningSets ν n) = u := by
    rw [← Set.inter_iUnion,
      Set.iUnion_prod_of_monotone (monotone_spanningSets μ) (monotone_spanningSets ν),
      iUnion_spanningSets, iUnion_spanningSets, Set.univ_prod_univ, Set.inter_univ]
  have htend := tendsto_setIntegral_of_monotone
    (fun n => hu.inter ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)))
    hmono
    (by rw [hcover]; exact integrableOn_Lp_of_measure_ne_top h one_le_two hfin.ne)
  rw [hcover] at htend
  simp only [fun n ↦ setIntegral_inter_prod_eq_zero hz hu (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne (measurableSet_spanningSets ν n)
    (measure_spanningSets_lt_top ν n).ne] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

end TauCeti

namespace MeasureTheory

/-- **Indicators of rectangles are total in `L²` of a product space.** For a finite measure `ρ` on
`X × Y`, a vector of `L²(ρ)` orthogonal to the indicator of every measurable rectangle `A ×ˢ B`
vanishes. -/
theorem Lp.eq_zero_of_forall_inner_indicatorConstLp_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] (w : Lp 𝕜 2 ρ)
    (h : ∀ (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B),
      inner 𝕜 (indicatorConstLp 2 (hA.prod hB) (measure_ne_top ρ _) (1 : 𝕜)) w = 0) :
    w = 0 := by
  have hint : Integrable w ρ := (Lp.memLp w).integrable one_le_two
  have hrect : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B → ∫ z in A ×ˢ B, w z ∂ρ = 0 :=
    fun A hA B hB => by
      rw [← L2.inner_indicatorConstLp_one (hA.prod hB) (measure_ne_top _ _)]
      exact h A B hA hB
  have hset := TauCeti.setIntegral_eq_zero_of_forall_prod hint hrect
  refine Lp.ext ?_
  exact (ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hint.integrableOn)
    fun s hs _ => hset s hs).trans (Lp.coeFn_zero 𝕜 2 _).symm

end MeasureTheory

namespace HilbertBasis

open TauCeti

/-- **Completeness of the tensor family.** The tensors built from two Hilbert bases have trivial
orthogonal complement in `L²(μ ⊗ ν)`. Together with orthonormality, this supplies the completeness
condition for the product Hilbert basis. -/
theorem orthogonal_span_range_prodMul_eq_bot [SigmaFinite μ] [SigmaFinite ν] {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) : (Submodule.span 𝕜
      (Set.range (fun ij : ι₁ × ι₂ => prodMul (b₁ ij.1) (b₂ ij.2))))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
  rw [Submodule.mem_orthogonal] at hh
  -- Upgrade orthogonality to basis tensors to orthogonality to all elementary tensors.
  have hz : ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν), inner 𝕜 (prodMul F G) h = 0 := by
    intro F G
    rw [inner_eq_zero_symm]
    refine inner_prodMul_eq_zero_of_forall_basis b₁ b₂ (fun i j => ?_) F G
    rw [inner_eq_zero_symm]
    exact hh _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  -- Vanishing integrals over finite-measure sets force the representative to vanish a.e.
  have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero h (by norm_num) (by norm_num)
    (fun s _ hs' => integrableOn_Lp_of_measure_ne_top h one_le_two hs'.ne)
    (fun s hs hs' => setIntegral_eq_zero_of_forall_inner hz s hs hs')
  rw [Lp.ext_iff]
  exact hae.trans (Lp.coeFn_zero 𝕜 2 (μ.prod ν)).symm

/-- **The product Hilbert basis.** Pointwise products of two Hilbert bases form a Hilbert basis of
`L²(μ ⊗ ν)`, indexed by the product of the index types. -/
noncomputable def prod [SigmaFinite μ] [SigmaFinite ν] {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (Lp 𝕜 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (b₁.orthonormal.prodMul b₂.orthonormal)
    (orthogonal_span_range_prodMul_eq_bot b₁ b₂)

/-- The vector of `HilbertBasis.prod` at `ij` is the tensor of the corresponding factor vectors. -/
@[simp]
theorem prod_apply [SigmaFinite μ] [SigmaFinite ν] {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) (ij : ι₁ × ι₂) :
    prod b₁ b₂ ij = prodMul (b₁ ij.1) (b₂ ij.2) := by
  rw [prod, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The vector of `HilbertBasis.prod` at `ij` is a.e. the pointwise product of its factors. -/
theorem coeFn_prod [SigmaFinite μ] [SigmaFinite ν] {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) (ij : ι₁ × ι₂) :
    ⇑(prod b₁ b₂ ij) =ᵐ[μ.prod ν] fun q : α × β => b₁ ij.1 q.1 * b₂ ij.2 q.2 := by
  rw [prod_apply]
  exact coeFn_prodMul _ _

end HilbertBasis
