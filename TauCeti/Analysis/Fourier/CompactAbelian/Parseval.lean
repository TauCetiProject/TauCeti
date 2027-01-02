/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Fourier.CompactAbelian.Transform
public import TauCeti.Topology.Algebra.AddChar
public import TauCeti.Topology.Algebra.PontryaginDual.AddChar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.CompactAbelian
import TauCeti.Analysis.Fourier.Pontryagin.ClosedSubgroup
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parseval's identity and Fourier inversion on compact abelian groups

Let `G` be a compact Hausdorff abelian group with Haar probability measure `μ`. The continuous
characters of `G` separate points, by the Peter–Weyl theorem, so their linear span is dense in
`C(G, ℂ)` by the Stone–Weierstrass theorem, and hence in `L²(μ)`. Since distinct characters are
orthogonal, they form a Hilbert basis of `L²(μ)`, and the coordinates in this basis are the
Fourier coefficients `cft f μ ψ`.

This gives Parseval's identity and the `L²` convergence of Fourier series. For a convolution `u ⋆ v`
of two square-integrable functions the Fourier series converges absolutely, and its sum is
`(u ⋆ v) x` at *every* point `x`, not only almost everywhere. No countability of `G` is assumed.

## Main definitions

* `TauCeti.addCharHilbertBasis`: the continuous characters as a Hilbert basis of `L²(μ)`.

## Main results

* `TauCeti.exists_continuousAddChars_apply_ne_one`: continuous characters separate points.
* `TauCeti.dense_span_continuousAddChars`: trigonometric polynomials are dense in `C(G, ℂ)`.
* `TauCeti.ae_eq_of_forall_cft_eq`: integrable functions with the same Fourier coefficients agree
  almost everywhere.
* `TauCeti.sum_norm_cft_sq_le`: Bessel's inequality, which does not need `G` to be Hausdorff.
* `TauCeti.hasSum_norm_cft_sq`: **Parseval's identity** `∑ ψ, ‖cft f μ ψ‖² = ∫ ‖f‖²`, with the
  polarised form `TauCeti.hasSum_cft_mul_conj_cft`.
* `TauCeti.hasSum_cft_smul_toLp`: the Fourier series of an `L²` function converges to it in `L²`.
* `TauCeti.hasSum_cft_mul_cft_mul`: **Fourier inversion** for `u ⋆ v` with `u, v ∈ L²`, at every
  point.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), Chapter 1.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Convolution ENNReal InnerProductSpace

namespace TauCeti

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- **Continuous characters separate the points of a compact Hausdorff abelian group.** -/
theorem exists_continuousAddChars_apply_ne_one [IsTopologicalAddGroup G] [CompactSpace G]
    [T2Space G] {x : G} (hx : x ≠ 0) :
    ∃ ψ : continuousAddChars G, (ψ : AddChar G Circle) x ≠ 1 := by
  have : T2Space (Multiplicative G) := inferInstanceAs (T2Space G)
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one_of_compactSpace
    (G := Multiplicative G) (g := .ofAdd x) (by simpa using hx)
  refine ⟨(continuousAddCharsEquivPontryaginDual G).symm χ, ?_⟩
  rwa [coe_continuousAddCharsEquivPontryaginDual_symm, PontryaginDual.toAddChar_apply]

/-- The continuous characters, as elements of `C(G, ℂ)`, span a dense subspace when `G` is a
compact Hausdorff abelian group. -/
theorem dense_span_continuousAddChars [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] :
    Dense (Submodule.span ℂ (range fun ψ : continuousAddChars G ↦
      (ψ : AddChar G Circle).toContinuousMapCircle (continuous_coe_continuousAddChars ψ)) :
        Set C(G, ℂ)) := by
  let χ : AddChar (Additive (continuousAddChars G)) (AddChar G Circle) :=
    { toFun := fun ψ ↦ (ψ.toMul : AddChar G Circle)
      map_zero_eq_one' := rfl
      map_add_eq_mul' := fun _ _ ↦ rfl }
  have hχ (ψ) : Continuous (χ ψ) := continuous_coe_continuousAddChars ψ.toMul
  have hrange : (range fun ψ : continuousAddChars G ↦ (ψ : AddChar G Circle).toContinuousMapCircle
      (continuous_coe_continuousAddChars ψ)) = range (AddChar.addCharContinuousMap χ hχ) := by
    rw [← Additive.toMul.surjective.range_comp]
    exact congrArg range (funext fun ψ ↦ (AddChar.addCharContinuousMap_apply χ hχ ψ).symm)
  rw [hrange]
  refine AddChar.dense_span_range_addCharContinuousMap χ hχ fun x hx ↦ ?_
  by_contra h
  obtain ⟨ψ, hψ⟩ := exists_continuousAddChars_apply_ne_one h
  exact hψ (hx (.ofMul ψ))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section Bessel

variable {μ : Measure G}

/-- The `L²` inner product of a continuous character `ψ` with a square-integrable function `f` is
the Fourier coefficient of `f` at `ψ`. -/
theorem inner_toLp_addChar [IsFiniteMeasure μ] {ψ : AddChar G Circle} (hψ : Continuous ψ)
    (f : Lp ℂ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℂ (ψ.toContinuousMapCircle hψ), f⟫_ℂ = cft f μ ψ := by
  rw [← inner_conj_symm, L2.inner_toLp_continuousMap, ← integral_conj, cft_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

variable [IsTopologicalAddGroup G] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

variable (μ) in
/-- Continuous characters are orthonormal in `L²` of the Haar probability measure. -/
theorem orthonormal_toLp_continuousAddChars :
    Orthonormal ℂ fun ψ : continuousAddChars G ↦ ContinuousMap.toLp 2 μ ℂ
      ((ψ : AddChar G Circle).toContinuousMapCircle (continuous_coe_continuousAddChars ψ)) := by
  classical
  refine orthonormal_iff_ite.2 fun ψ χ ↦ ?_
  rw [inner_toLp_addChar, cft_congr_ae (ContinuousMap.coeFn_toLp μ _),
    funext (AddChar.toContinuousMapCircle_apply _ (continuous_coe_continuousAddChars χ))]
  have h := cft_addChar (μ := μ) (χ : AddChar G Circle) ψ
  simp only [SetLike.coe_eq_coe, eq_comm (a := χ)] at h
  exact h

/-- **Bessel's inequality** for Fourier coefficients on a compact abelian group. -/
theorem sum_norm_cft_sq_le {f : G → ℂ} (hf : MemLp f 2 μ) (s : Finset (continuousAddChars G)) :
    ∑ ψ ∈ s, ‖cft f μ ψ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := (orthonormal_toLp_continuousAddChars μ).sum_inner_products_le (hf.toLp f) (s := s)
  simpa only [inner_toLp_addChar, cft_congr_ae hf.coeFn_toLp, hf.norm_toLp_sq] using h

end Bessel

section Uniqueness

variable [IsTopologicalAddGroup G] [T2Space G] {μ : Measure G} [μ.Regular] {f g : G → ℂ}

/-- **Uniqueness of Fourier coefficients**: integrable functions on a compact Hausdorff abelian
group with the same Fourier coefficients agree almost everywhere. This holds for every regular
measure, in particular for every Haar measure. -/
theorem ae_eq_of_forall_cft_eq (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ ψ : AddChar G Circle, Continuous ψ → cft f μ ψ = cft g μ ψ) : f =ᵐ[μ] g := by
  rw [← sub_ae_eq_zero]
  refine (hf.sub hg).ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφ _ ↦ ?_
  -- The integral of `f - g` against a character `ψ` is its Fourier coefficient at `ψ⁻¹`.
  have hψ (ψ : continuousAddChars G) : ∫ x, ((ψ : AddChar G Circle) x : ℂ) • (f - g) x ∂μ = 0 := by
    have hc := continuous_coe_continuousAddChars ψ⁻¹
    have h_sub := cft_sub hf hg (continuous_subtypeVal.comp hc).aestronglyMeasurable
    rw [h _ hc, sub_self, cft_def] at h_sub
    simpa only [Subgroup.coe_inv, AddChar.inv_apply', Circle.coe_inv_eq_conj, Complex.conj_conj,
      smul_eq_mul, mul_comm] using h_sub
  simpa [Complex.coe_smul] using (hf.sub hg).integral_smul_eq_zero_of_span_closure_eq_top
    continuous_id (Submodule.dense_iff_topologicalClosure_eq_top.1 dense_span_continuousAddChars)
    (forall_mem_range.2 fun ψ ↦ by simpa using hψ ψ)
    ⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp hφ⟩

end Uniqueness

variable [IsTopologicalAddGroup G] [T2Space G] (μ : Measure G) [μ.IsAddHaarMeasure]
  [IsProbabilityMeasure μ]

/-- **The Hilbert basis of characters.** The continuous characters of a compact Hausdorff abelian
group are a Hilbert basis of `L²` of its Haar probability measure. -/
def addCharHilbertBasis : HilbertBasis (continuousAddChars G) ℂ (Lp ℂ 2 μ) :=
  .mk (orthonormal_toLp_continuousAddChars μ) <| top_le_iff.2 <| by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    have h := (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)).dense_image
      (ContinuousMap.toLp 2 μ ℂ).continuous (dense_span_continuousAddChars (G := G))
    rwa [← ContinuousLinearMap.coe_coe, ← Submodule.map_coe, Submodule.map_span, ← range_comp]
      at h

/-- The basis vector of `addCharHilbertBasis` at `ψ` is the class of the function `ψ`. -/
@[simp]
theorem addCharHilbertBasis_apply (ψ : continuousAddChars G) :
    addCharHilbertBasis μ ψ = ContinuousMap.toLp 2 μ ℂ
      ((ψ : AddChar G Circle).toContinuousMapCircle (continuous_coe_continuousAddChars ψ)) := by
  rw [addCharHilbertBasis, HilbertBasis.coe_mk]

/-- The coordinates in the Hilbert basis of characters are the Fourier coefficients. -/
@[simp]
theorem addCharHilbertBasis_repr_apply (f : Lp ℂ 2 μ) (ψ : continuousAddChars G) :
    (addCharHilbertBasis μ).repr f ψ = cft f μ ψ := by
  rw [HilbertBasis.repr_apply_apply, addCharHilbertBasis_apply, inner_toLp_addChar]

variable {μ} {f g u v : G → ℂ}

/-- The inner product of a vector of the Hilbert basis of characters with the class of a
square-integrable function is its Fourier coefficient. -/
private theorem inner_addCharHilbertBasis_toLp (hf : MemLp f 2 μ) (ψ : continuousAddChars G) :
    ⟪addCharHilbertBasis μ ψ, hf.toLp f⟫_ℂ = cft f μ ψ := by
  rw [addCharHilbertBasis_apply, inner_toLp_addChar, cft_congr_ae hf.coeFn_toLp]

/-- **Parseval's identity** on a compact abelian group: the squares of the absolute values of the
Fourier coefficients of a square-integrable function sum to its squared `L²` norm. -/
theorem hasSum_norm_cft_sq (hf : MemLp f 2 μ) :
    HasSum (fun ψ : continuousAddChars G ↦ ‖cft f μ ψ‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  simpa only [inner_addCharHilbertBasis_toLp, hf.norm_toLp_sq] using
    (addCharHilbertBasis μ).hasSum_norm_inner_sq (hf.toLp f)

/-- **Parseval's identity**, polarised: `∑ ψ, cft f ψ * conj (cft g ψ) = ∫ f * conj g` for
square-integrable `f` and `g`. -/
theorem hasSum_cft_mul_conj_cft (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun ψ : continuousAddChars G ↦ cft f μ ψ * conj (cft g μ ψ))
      (∫ x, f x * conj (g x) ∂μ) := by
  have h := (addCharHilbertBasis μ).hasSum_inner_mul_inner (hg.toLp g) (hf.toLp f)
  rw [L2.inner_toLp, integral_congr_ae (g := fun x ↦ f x * conj (g x)) <| by
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply]] at h
  refine h.congr_fun fun ψ ↦ ?_
  rw [← inner_conj_symm (hg.toLp g), inner_addCharHilbertBasis_toLp,
    inner_addCharHilbertBasis_toLp, mul_comm]

/-- **The Fourier series of a square-integrable function** on a compact abelian group converges to
it in `L²`. -/
theorem hasSum_cft_smul_toLp (hf : MemLp f 2 μ) :
    HasSum (fun ψ : continuousAddChars G ↦ cft f μ ψ • ContinuousMap.toLp 2 μ ℂ
      ((ψ : AddChar G Circle).toContinuousMapCircle (continuous_coe_continuousAddChars ψ)))
      (hf.toLp f) := by
  simpa only [addCharHilbertBasis_apply, addCharHilbertBasis_repr_apply,
    cft_congr_ae hf.coeFn_toLp] using (addCharHilbertBasis μ).hasSum_repr (hf.toLp f)

/-- **Fourier inversion for convolutions**: for square-integrable `u` and `v` on a compact abelian
group, the Fourier series `∑ ψ, cft u ψ * cft v ψ * ψ x` of the convolution `u ⋆ v` converges
unconditionally to `(u ⋆ v) x` at every point `x`. -/
theorem hasSum_cft_mul_cft_mul (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (x : G) :
    HasSum (fun ψ : continuousAddChars G ↦
      cft u μ ψ * cft v μ ψ * ((ψ : AddChar G Circle) x : ℂ))
      ((u ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] v) x) := by
  -- `(u ⋆ v) x` is the pairing of `u` with the conjugate of `y ↦ conj (v (x - y))`.
  have hw : MemLp (fun y ↦ conj (v (x - y))) 2 μ :=
    (hv.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)).star
  have h := hasSum_cft_mul_conj_cft hu hw
  simp only [Complex.conj_conj] at h
  rw [convolution_def]
  refine h.congr_fun fun ψ ↦ ?_
  rw [cft_conj (fun y ↦ v (x - y)), Complex.conj_conj, cft_comp_sub_left, inv_inv,
    AddChar.inv_apply', Circle.coe_inv_eq_conj, Complex.conj_conj]
  ring

/-- The Fourier series of the convolution of two square-integrable functions on a compact abelian
group converges absolutely. -/
theorem summable_norm_cft_mul_cft (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Summable fun ψ : continuousAddChars G ↦ ‖cft u μ ψ * cft v μ ψ‖ := by
  simpa using (hasSum_cft_mul_cft_mul hu hv 0).summable.norm

end TauCeti

end
