/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Pointwise products of `Lᵖ` functions on a product measure

For every exponent `p` and every continuous operation `op` with `‖op a b‖ ≤ C * ‖a‖ * ‖b‖`, such
as a bounded bilinear map or the multiplication of a nonunital seminormed ring, the function
`(x, y) ↦ op (f x) (g y)` built from two `Lᵖ` functions is `Lᵖ` for the product measure. The left
measure `μ` may be arbitrary. The statements also hold when the right measure `ν` is not
s-finite, but only trivially: Mathlib then defines `Measure.prod μ ν` to be the zero measure, so
`MeasureTheory.Lp.prodMul` and `MeasureTheory.Lp.prodMulL` are zero. They carry content for
s-finite `ν`.
`MeasureTheory.eLpNorm_op_fst_snd_le` bounds the seminorm for a.e.-strongly-measurable functions,
and `MeasureTheory.MemLp.op_fst_snd` gives membership; `MeasureTheory.eLpNorm_mul_prod_le` and
`MeasureTheory.MemLp.mul_prod` are the multiplicative cases. `MeasureTheory.Lp.prodMul` packages the
product as an `Lp` vector with its almost-everywhere representative and additive and scalar laws;
the product of two indicator classes is the indicator class of the rectangle
(`MeasureTheory.Lp.coeFn_prodMul_of_ae_eq_indicator`; `MeasureTheory.Lp.prodMul_indicatorConstLp`,
and `MeasureTheory.Lp.prodMul_linftyIndicator` in `L∞` for sets of any measure), and for finite
measures the product of two constant classes is the constant class of the product
(`MeasureTheory.Lp.prodMul_const`).
Precomposition with a product of measure-preserving maps acts factor by factor
(`MeasureTheory.Lp.compMeasurePreserving_prodMul`).
The norm of `prodMul f g` is at most the product of the factor norms, with equality for
multiplicative norms when `ν` is s-finite (`MeasureTheory.Lp.norm_prodMul`). If `ν` is s-finite and
there are no zero divisors, the product vanishes exactly when a factor does
(`MeasureTheory.Lp.prodMul_eq_zero_iff`). For `1 ≤ p` and a
nonunital normed ring that is a normed space over a nontrivially normed field `𝕜` whose scalars
associate and commute with the multiplication (`IsScalarTower 𝕜 A A` and `SMulCommClass 𝕜 A A`;
no unit and no `NormedAlgebra` structure is needed), `MeasureTheory.Lp.prodMulL` bundles `prodMul`
as a bounded bilinear map of norm at most one.

When the factors commute almost everywhere, the conjugate of a product is the product of the
conjugates (`MeasureTheory.Lp.star_prodMul_of_ae_commute` and `MeasureTheory.Lp.star_prodMul`).
For `p = ∞`, where `Lᵖ` is a ring, `prodMul` is multiplicative in the pair of factors:
`(F ⊗ G) (F' ⊗ G') = (F F') ⊗ (G G')` when `G` and `F'` commute almost everywhere
(`MeasureTheory.Lp.prodMul_mul_prodMul_of_ae_commute` and `MeasureTheory.Lp.prodMul_mul_prodMul`),
and `1 ⊗ 1 = 1` (`MeasureTheory.Lp.prodMul_one_one`).
For s-finite `ν` and `ξ` and arbitrary `μ` and `η`, the product kernel
`MeasureTheory.Lp.prodKernel K L`, the `Lᵖ` class on `(μ ⊗ ξ) ⊗ (ν ⊗ η)` represented by
`((x, z), (y, w)) ↦ K (x, y) * L (z, w)` (`MeasureTheory.Lp.coeFn_prodKernel`), is `prodMul K L`
regrouped by `Equiv.prodProdProdComm`; over a commutative ring a product of two product vectors is
the product kernel of the regrouped products (`MeasureTheory.Lp.prodMul_prodMul_eq_prodKernel`). Its
norm is at most `‖K‖ * ‖L‖` (`MeasureTheory.Lp.norm_prodKernel_le`), with equality when the norm is
multiplicative (`MeasureTheory.Lp.norm_prodKernel`). The product kernel vanishes exactly when one
kernel does if there are no zero divisors (`MeasureTheory.Lp.prodKernel_eq_zero_iff`). Conjugation
acts factorwise over commutative star rings (`MeasureTheory.Lp.star_prodKernel`).

For s-finite measures and Hölder exponents `p` and `q` with `1 / p + 1 / q = 1`,
`MeasureTheory.Lp.integrable_mul_comp_swap` shows that `(x, y) ↦ K₁ (x, y) * K₂ (y, x)` is
integrable for `K₁ ∈ Lᵖ(μ ⊗ ν)` and `K₂ ∈ L^q(ν ⊗ μ)`.

The norm need only be submultiplicative. Scalars acting on the left factor must associate with the
multiplication, and scalars acting on the right factor must commute with it.

## References

* `MeasureTheory.Lp.prodKernel`, `MeasureTheory.Lp.coeFn_prodKernel`,
  `MeasureTheory.Lp.star_prodMul`, `MeasureTheory.Lp.prodMul_prodMul_eq_prodKernel` and
  `MeasureTheory.Lp.norm_prodKernel` are adapted from TauCetiProject/TauCeti#50819 by sqrt-of-2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {A α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

namespace MeasureTheory

section Op

variable {E F G : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F] [SeminormedAddGroup G]

/-- The `Lᵖ` seminorm of `(x, y) ↦ op (f x) (g y)` on a product measure is at most
`c * ‖f‖ₚ * ‖g‖ₚ` for a continuous operation `op` with `‖op a b‖ ≤ c * ‖a‖ * ‖b‖`, such as a
bounded bilinear map (with `c = ‖B‖₊`, by `ContinuousLinearMap.le_opNorm₂`). This holds for every
exponent and without finiteness assumptions on `μ`. When `ν` is not s-finite, `μ.prod ν` is the
zero measure and the left side vanishes. -/
theorem eLpNorm_op_fst_snd_le {op : E → F → G} (hop : Continuous op.uncurry) (c : ℝ≥0)
    (hop_norm : ∀ a b, ‖op a b‖ ≤ c * ‖a‖ * ‖b‖) {f : α → E} {g : β → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν) ≤
      c * eLpNorm f p μ * eLpNorm g p ν := by
  by_cases hν : SFinite ν
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hν]
  -- Bound `op` by the real tensor `(c * ‖f x‖) • ‖g y‖`, whose seminorm factors.
  have hfn : AEStronglyMeasurable (fun x => ‖f x‖) μ := continuous_norm.comp_aestronglyMeasurable hf
  have hgn : AEStronglyMeasurable (fun y => ‖g y‖) ν := continuous_norm.comp_aestronglyMeasurable hg
  have hcf : eLpNorm (fun x => (c : ℝ) * ‖f x‖) p μ = c * eLpNorm f p μ := by
    have hsmul : (fun x => (c : ℝ) * ‖f x‖) = (c : ℝ) • fun x => ‖f x‖ := by
      ext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, eLpNorm_norm_of_seminormedAddGroup _ hf,
      Real.eNorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  calc
    eLpNorm (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν)
        ≤ eLpNorm (fun z : α × β => ((c : ℝ) * ‖f z.1‖) • ‖g z.2‖) p (μ.prod ν) := by
      refine eLpNorm_mono_eNorm (hop.comp_aestronglyMeasurable₂ hf.comp_fst hg.comp_snd)
        fun z => ?_
      rw [eNorm_le_iff_norm_le, smul_eq_mul, Real.norm_eq_abs]
      exact (hop_norm _ _).trans (le_abs_self _)
    _ = c * eLpNorm f p μ * eLpNorm g p ν := by
      rw [TauCeti.eLpNorm_prod_smul (hfn.const_mul _) hgn, hcf,
        eLpNorm_norm_of_seminormedAddGroup _ hg]

/-- The function `(x, y) ↦ op (f x) (g y)` is `Lᵖ` for the product measure `μ ⊗ ν` when `f` is
`Lᵖ(μ)`, `g` is `Lᵖ(ν)`, and `op` is continuous with `‖op a b‖ ≤ C * ‖a‖ * ‖b‖` for some `C`,
such as a bounded bilinear map. This is the `Lᵖ` analogue of `Integrable.op_fst_snd`. -/
theorem MemLp.op_fst_snd {op : E → F → G} (hop : Continuous op.uncurry)
    (hop_norm : ∃ C, ∀ a b, ‖op a b‖ ≤ C * ‖a‖ * ‖b‖) {f : α → E} {g : β → F}
    (hf : MemLp f p μ) (hg : MemLp g p ν) :
    MemLp (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hop_norm
  have hlt : eLpNorm (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν) < ∞ := by
    refine (eLpNorm_op_fst_snd_le hop C.toNNReal (fun a b => (hC a b).trans ?_)
      hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
        hg.eLpNorm_lt_top)
    gcongr
    exact C.le_coe_toNNReal
  rcases eq_or_ne p 0 with rfl | hp0
  swap
  · exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 hlt
  -- For `p = 0`, the support lies in the product of the supports of `f` and `g`.
  by_cases hν : SFinite ν
  swap
  · have h0 : μ.prod ν = 0 := Measure.prod_eq_zero_of_not_sfinite hν
    rw [h0]
    exact memLp_measure_zero
  have key : ∀ a b, ‖op a b‖ₑ ≠ 0 → ‖a‖ₑ ≠ 0 ∧ ‖b‖ₑ ≠ 0 := by
    intro a b h
    simp only [← ofReal_norm, ne_eq, ENNReal.ofReal_eq_zero, not_le] at h ⊢
    have hab := hC a b
    constructor
    · by_contra h1
      rw [le_antisymm (not_lt.1 h1) (norm_nonneg a), mul_zero, zero_mul] at hab
      linarith
    · by_contra h1
      rw [le_antisymm (not_lt.1 h1) (norm_nonneg b), mul_zero] at hab
      linarith
  refine memLp_zero_iff.2 ⟨aestronglyMeasurable_of_eLpNorm_lt_top hlt, ?_⟩
  calc (μ.prod ν) (Function.support fun z : α × β => ‖op (f z.1) (g z.2)‖ₑ)
      ≤ (μ.prod ν) (toMeasurable μ (Function.support fun x => ‖f x‖ₑ) ×ˢ
          toMeasurable ν (Function.support fun y => ‖g y‖ₑ)) := by
        refine measure_mono fun z hz => ?_
        obtain ⟨h1, h2⟩ := key _ _ hz
        exact ⟨subset_toMeasurable _ _ h1, subset_toMeasurable _ _ h2⟩
    _ = μ (Function.support fun x => ‖f x‖ₑ) * ν (Function.support fun y => ‖g y‖ₑ) := by
        rw [Measure.prod_prod, measure_toMeasurable, measure_toMeasurable]
    _ < ∞ := ENNReal.mul_lt_top hf.measure_support_lt_top hg.measure_support_lt_top

end Op

variable [NonUnitalSeminormedRing A]

/-- The `Lᵖ` seminorm of a product on a product measure is at most the product of the factor
seminorms, for every exponent and without finiteness assumptions on `μ`. When `ν` is not s-finite,
`μ.prod ν` is the zero measure and the left side vanishes. -/
theorem eLpNorm_mul_prod_le {f : α → A} {g : β → A}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z : α × β => f z.1 * g z.2) p (μ.prod ν) ≤
      eLpNorm f p μ * eLpNorm g p ν := by
  simpa using eLpNorm_op_fst_snd_le continuous_mul 1
    (fun a b => by simpa only [NNReal.coe_one, one_mul] using norm_mul_le a b) hf hg

/-- The pointwise product `(x, y) ↦ f x * g y` of an `Lᵖ(μ)` and an `Lᵖ(ν)` function is `Lᵖ` for
the product measure `μ ⊗ ν`. -/
theorem MemLp.mul_prod {f : α → A} {g : β → A}
    (hf : MemLp f p μ) (hg : MemLp g p ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) p (μ.prod ν) :=
  hf.op_fst_snd continuous_mul ⟨1, fun a b => by simpa only [one_mul] using norm_mul_le a b⟩ hg

end MeasureTheory

namespace MeasureTheory.Lp

section NonUnitalNormedRing

variable [NonUnitalNormedRing A]

/-- The pointwise product `(x, y) ↦ F x * G y` of `F : Lᵖ(μ)` and `G : Lᵖ(ν)`, as a vector of
`Lᵖ(μ ⊗ ν)`. When `ν` is not s-finite, `μ.prod ν` is the zero measure and this is the zero
vector. -/
noncomputable def prodMul (F : Lp A p μ) (G : Lp A p ν) :
    Lp A p (μ.prod ν) :=
  ((Lp.memLp F).mul_prod (Lp.memLp G)).toLp _

/-- The `Lp` representative of `prodMul F G` is the pointwise product of the representatives. -/
theorem coeFn_prodMul (F : Lp A p μ) (G : Lp A p ν) :
    ⇑(prodMul F G) =ᵐ[μ.prod ν] fun z : α × β => F z.1 * G z.2 :=
  MemLp.coeFn_toLp _

/-- The tensor norm is at most the product of the factor norms, for every exponent and without
finiteness assumptions on `μ`. When `ν` is not s-finite, the left side is zero. -/
theorem norm_prodMul_le (F : Lp A p μ) (G : Lp A p ν) : ‖prodMul F G‖ ≤ ‖F‖ * ‖G‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_prodMul F G)]
  have h := ENNReal.toReal_mono (by finiteness)
    (eLpNorm_mul_prod_le (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable G))
  simpa only [ENNReal.toReal_mul, ← Lp.norm_def] using h

/-- The tensor norm factors when the coefficient norm is multiplicative and `ν` is s-finite. -/
@[simp] theorem norm_prodMul [NormMulClass A] [SFinite ν] (F : Lp A p μ) (G : Lp A p ν) :
    ‖prodMul F G‖ = ‖F‖ * ‖G‖ := by
  have : ENormSMulClass A A := ⟨eNorm_mul⟩
  have h : eLpNorm (fun z : α × β ↦ F z.1 * G z.2) p (μ.prod ν) =
      eLpNorm F p μ * eLpNorm G p ν := by
    simpa only [smul_eq_mul] using
      TauCeti.eLpNorm_prod_smul (p := p) (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable G)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_prodMul F G), h, ENNReal.toReal_mul,
    ← Lp.norm_def, ← Lp.norm_def]

/-- The tensor is additive in its first argument. -/
@[simp]
theorem prodMul_add_left (F₁ F₂ : Lp A p μ) (G : Lp A p ν) :
    prodMul (F₁ + F₂) G = prodMul F₁ G + prodMul F₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (F₁ + F₂) G, coeFn_prodMul F₁ G, coeFn_prodMul F₂ G,
    Lp.coeFn_add (prodMul F₁ G) (prodMul F₂ G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_add F₁ F₂)] with q h h1 h2 hadd hf
  simp only [h, hadd, Pi.add_apply, h1, h2, hf, add_mul]

/-- The tensor is additive in its second argument. -/
@[simp]
theorem prodMul_add_right (F : Lp A p μ) (G₁ G₂ : Lp A p ν) :
    prodMul F (G₁ + G₂) = prodMul F G₁ + prodMul F G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (G₁ + G₂), coeFn_prodMul F G₁, coeFn_prodMul F G₂,
    Lp.coeFn_add (prodMul F G₁) (prodMul F G₂),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_add G₁ G₂)] with q h h1 h2 hadd hg
  simp only [h, hadd, Pi.add_apply, h1, h2, hg, mul_add]

/-- The tensor vanishes when its first argument does. -/
@[simp]
theorem prodMul_zero_left (G : Lp A p ν) :
    prodMul (0 : Lp A p μ) G = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (0 : Lp A p μ) G, Lp.coeFn_zero A p (μ.prod ν),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_zero A p μ)] with q h hz hf
  simp only [h, hz, hf, Pi.zero_apply, zero_mul]

/-- The tensor vanishes when its second argument does. -/
@[simp]
theorem prodMul_zero_right (F : Lp A p μ) :
    prodMul F (0 : Lp A p ν) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (0 : Lp A p ν), Lp.coeFn_zero A p (μ.prod ν),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_zero A p ν)] with q h hz hg
  simp only [h, hz, hg, Pi.zero_apply, mul_zero]

/-- Over a ring without zero divisors, a tensor with s-finite right measure vanishes exactly when
one of its factors does. -/
@[simp] theorem prodMul_eq_zero_iff [NoZeroDivisors A] [SFinite ν]
    {F : Lp A p μ} {G : Lp A p ν} : prodMul F G = 0 ↔ F = 0 ∨ G = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfg : ∀ᵐ z ∂μ.prod ν, F z.1 * G z.2 = 0 :=
      (coeFn_prodMul F G).symm.trans (eq_zero_iff_ae_eq_zero.mp h)
    rw [eq_zero_iff_ae_eq_zero, eq_zero_iff_ae_eq_zero]
    simpa only [mul_eq_zero, Filter.eventually_or_distrib_left,
      Filter.eventually_or_distrib_right, Filter.EventuallyEq, Pi.zero_apply] using
        Measure.ae_ae_of_ae_prod hfg
  · rintro (rfl | rfl) <;> simp

/-- If `F` is almost everywhere `c` on `s` and `0` off `s`, and `G` is almost everywhere `d` on `t`
and `0` off `t`, then `prodMul F G` is almost everywhere `c * d` on the rectangle `s ×ˢ t` and `0`
off it. -/
theorem coeFn_prodMul_of_ae_eq_indicator {F : Lp A p μ} {G : Lp A p ν} {s : Set α} {t : Set β}
    {c d : A} (hF : F =ᵐ[μ] s.indicator fun _ ↦ c) (hG : G =ᵐ[ν] t.indicator fun _ ↦ d) :
    prodMul F G =ᵐ[μ.prod ν] (s ×ˢ t).indicator fun _ ↦ c * d := by
  filter_upwards [coeFn_prodMul F G, TauCeti.ae_of_ae_fst (ν := ν) hF,
    TauCeti.ae_of_ae_snd (μ := μ) hG] with z hz h₁ h₂
  rw [hz, h₁, h₂]
  by_cases hz₁ : z.1 ∈ s <;> by_cases hz₂ : z.2 ∈ t <;> simp [Set.mem_prod, hz₁, hz₂]

/-- The product of the indicator classes of `s` and `t` with values `c` and `d` is the indicator
class of the rectangle `s ×ˢ t` with value `c * d`. -/
theorem prodMul_indicatorConstLp {s : Set α} {t : Set β} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (ht : MeasurableSet t) (hνt : ν t ≠ ∞) (c d : A) :
    prodMul (indicatorConstLp p hs hμs c) (indicatorConstLp p ht hνt d) =
      indicatorConstLp p (hs.prod ht) (Measure.prod_prod_ne_top hμs hνt) (c * d) :=
  Lp.ext <| (coeFn_prodMul_of_ae_eq_indicator indicatorConstLp_coeFn indicatorConstLp_coeFn).trans
    indicatorConstLp_coeFn.symm

/-- In `L∞` the product of the indicators of `s` and `t` is the indicator of the rectangle
`s ×ˢ t`, `1_s (x) 1_t (y) = 1_{s ×ˢ t} (x, y)`. Unlike in
`MeasureTheory.Lp.prodMul_indicatorConstLp`, the sets may have infinite measure. -/
theorem prodMul_linftyIndicator {R : Type*} [NormedRing R] {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    prodMul (TauCeti.linftyIndicator μ R s hs) (TauCeti.linftyIndicator ν R t ht) =
      TauCeti.linftyIndicator (μ.prod ν) R (s ×ˢ t) (hs.prod ht) := by
  refine Lp.ext ((coeFn_prodMul_of_ae_eq_indicator (c := (1 : R)) (d := (1 : R))
    (TauCeti.coeFn_linftyIndicator hs) (TauCeti.coeFn_linftyIndicator ht)).trans ?_)
  rw [one_mul]
  exact (TauCeti.coeFn_linftyIndicator (hs.prod ht)).symm

/-- For finite measures, the product of the constant classes `c` and `d` is the constant class
`c * d`. -/
@[simp]
theorem prodMul_const [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c d : A) :
    prodMul (Lp.const p μ c) (Lp.const p ν d) = Lp.const p (μ.prod ν) (c * d) := by
  rw [← indicatorConstLp_univ (μ := μ) (c := c), ← indicatorConstLp_univ (μ := ν) (c := d),
    prodMul_indicatorConstLp]
  simp only [Set.univ_prod_univ, indicatorConstLp_univ]

/-- Precomposition with the product of two measure-preserving maps acts on a product vector factor
by factor: `(F ⊗ G) ∘ (φ × ψ) = (F ∘ φ) ⊗ (G ∘ ψ)`. -/
@[simp]
theorem compMeasurePreserving_prodMul {γ δ : Type*} {mγ : MeasurableSpace γ}
    {mδ : MeasurableSpace δ} {ξ : Measure γ} {η : Measure δ} [SFinite ξ] [SFinite η] {φ : γ → α}
    {ψ : δ → β} (hφ : MeasurePreserving φ ξ μ) (hψ : MeasurePreserving ψ η ν) (F : Lp A p μ)
    (G : Lp A p ν) :
    compMeasurePreserving (Prod.map φ ψ) (hφ.prod hψ) (prodMul F G) =
      prodMul (compMeasurePreserving φ hφ F) (compMeasurePreserving ψ hψ G) := by
  have hprod := hφ.prod hψ
  refine Lp.ext ?_
  filter_upwards [coeFn_compMeasurePreserving (prodMul F G) hprod,
    hprod.quasiMeasurePreserving.ae (coeFn_prodMul F G),
    coeFn_prodMul (compMeasurePreserving φ hφ F) (compMeasurePreserving ψ hψ G),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_compMeasurePreserving F hφ),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_compMeasurePreserving G hψ)]
    with z hz hFG hz' hF hG
  rw [hz, hz', hF, hG, Function.comp_apply, hFG, Prod.map_fst, Prod.map_snd, Function.comp_apply,
    Function.comp_apply]

section SMul

variable {R : Type*} [NormedRing R] [Module R A] [IsBoundedSMul R A]

/-- The tensor is homogeneous in its first argument, for scalars that associate with the
multiplication. -/
@[simp]
theorem prodMul_smul_left [IsScalarTower R A A] (c : R) (F : Lp A p μ) (G : Lp A p ν) :
    prodMul (c • F) G = c • prodMul F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (c • F) G, coeFn_prodMul F G,
    Lp.coeFn_smul c (prodMul F G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_smul c F)] with q h h1 hsmul hf
  simp [h, hsmul, h1, hf, smul_mul_assoc]

/-- The tensor is homogeneous in its second argument, for scalars that commute with the
multiplication. -/
@[simp]
theorem prodMul_smul_right [SMulCommClass R A A] (c : R) (F : Lp A p μ) (G : Lp A p ν) :
    prodMul F (c • G) = c • prodMul F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (c • G), coeFn_prodMul F G,
    Lp.coeFn_smul c (prodMul F G),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_smul c G)] with q h h1 hsmul hg
  simp [h, hsmul, h1, hg, mul_smul_comm]

end SMul

section Bilinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
  [SMulCommClass 𝕜 A A] [Fact (1 ≤ p)]

variable (𝕜) in
/-- **The tensor as a bounded bilinear map.** `prodMulL 𝕜 F G = prodMul F G`, packaged so that
either operand can be fixed: `prodMulL 𝕜 F` fixes the left factor, `(prodMulL 𝕜).flip G` the
right. Its operator norm is at most `1`. The measure `μ` is arbitrary; when `ν` is not s-finite,
`μ.prod ν` is the zero measure and this map is zero. -/
noncomputable def prodMulL :
    Lp A p μ →L[𝕜] Lp A p ν →L[𝕜] Lp A p (μ.prod ν) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 prodMul
      (fun F₁ F₂ G => prodMul_add_left F₁ F₂ G)
      (fun c F G => prodMul_smul_left c F G)
      (fun F G₁ G₂ => prodMul_add_right F G₁ G₂)
      (fun c F G => prodMul_smul_right c F G))
    1 fun F G => by simpa using norm_prodMul_le F G

/-- Applying the bilinear tensor map gives the pointwise-product vector. -/
@[simp]
theorem prodMulL_apply (F : Lp A p μ) (G : Lp A p ν) :
    prodMulL 𝕜 F G = prodMul F G :=
  LinearMap.mkContinuous₂_apply _ _ _ _

/-- The bilinear tensor map has operator norm at most one. -/
theorem norm_prodMulL_le : ‖prodMulL 𝕜 (A := A) (p := p) (μ := μ) (ν := ν)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end Bilinear

section Swap

variable [SFinite μ] [SFinite ν] {q : ℝ≥0∞} [p.HolderTriple q 1]

/-- For Hölder exponents `p` and `q` with `1 / p + 1 / q = 1`, `K₁ ∈ Lᵖ(μ ⊗ ν)` and
`K₂ ∈ L^q(ν ⊗ μ)`, the function `(x, y) ↦ K₁ (x, y) * K₂ (y, x)` is integrable on `μ ⊗ ν`. -/
theorem integrable_mul_comp_swap (K₁ : Lp A p (μ.prod ν)) (K₂ : Lp A q (ν.prod μ)) :
    Integrable (fun z ↦ K₁ z * K₂ z.swap) (μ.prod ν) :=
  memLp_one_iff_integrable.1 <| (Lp.memLp K₁).of_bilin (· * ·) 1
    ((Lp.memLp K₂).comp_measurePreserving Measure.measurePreserving_swap) continuous_mul
    (.of_forall fun z => by simpa only [one_mul] using nnNorm_mul_le _ _)

end Swap

section Kernel

variable {γ δ : Type*} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} {ξ : Measure γ}
  {η : Measure δ} [SFinite ν] [SFinite ξ]

/-- The product kernel: the `Lᵖ` class on `(μ ⊗ ξ) ⊗ (ν ⊗ η)` represented by
`((x, z), (y, w)) ↦ K (x, y) * L (z, w)` (`coeFn_prodKernel`), with the outputs and the inputs of
the two kernels regrouped. -/
noncomputable def prodKernel (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    Lp A p ((μ.prod ξ).prod (ν.prod η)) :=
  compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L)

/-- The product kernel is `prodMul K L` regrouped by `Equiv.prodProdProdComm`. -/
theorem prodKernel_eq_compMeasurePreserving (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    prodKernel K L =
      compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L) :=
  -- This is the definition of `prodKernel`.
  (rfl)

/-- The product kernel is represented almost everywhere by the product of the two kernels. -/
theorem coeFn_prodKernel (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    ⇑(prodKernel K L) =ᵐ[(μ.prod ξ).prod (ν.prod η)]
      fun z ↦ K (z.1.1, z.2.1) * L (z.1.2, z.2.2) := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  rw [prodKernel_eq_compMeasurePreserving]
  filter_upwards [coeFn_compMeasurePreserving (prodMul K L) h,
    h.quasiMeasurePreserving.ae_eq_comp (coeFn_prodMul K L)] with z h₁ h₂
  rw [h₁]
  simpa only [Function.comp_apply, Equiv.prodProdProdComm_apply] using h₂

/-- The `Lᵖ` norm of the product kernel is at most the product of the norms of the kernels. -/
theorem norm_prodKernel_le (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    ‖prodKernel K L‖ ≤ ‖K‖ * ‖L‖ := by
  rw [prodKernel_eq_compMeasurePreserving, norm_compMeasurePreserving]
  exact norm_prodMul_le K L

/-- The norm of the product kernel factors when the coefficient norm is multiplicative. -/
@[simp] theorem norm_prodKernel [NormMulClass A]
    (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) : ‖prodKernel K L‖ = ‖K‖ * ‖L‖ := by
  have := Measure.sFinite_prod_of_sFinite_left ξ η
  rw [prodKernel_eq_compMeasurePreserving, norm_compMeasurePreserving, norm_prodMul]

/-- The product kernel with a zero left kernel is zero. -/
@[simp] theorem prodKernel_zero_left (L : Lp A p (ξ.prod η)) :
    prodKernel (0 : Lp A p (μ.prod ν)) L = 0 := by simp [prodKernel_eq_compMeasurePreserving]

/-- The product kernel with a zero right kernel is zero. -/
@[simp] theorem prodKernel_zero_right (K : Lp A p (μ.prod ν)) :
    prodKernel K (0 : Lp A p (ξ.prod η)) = 0 := by simp [prodKernel_eq_compMeasurePreserving]

/-- Over a ring without zero divisors, the product kernel vanishes exactly when one of the
kernels does. -/
@[simp] theorem prodKernel_eq_zero_iff [NoZeroDivisors A]
    {K : Lp A p (μ.prod ν)} {L : Lp A p (ξ.prod η)} : prodKernel K L = 0 ↔ K = 0 ∨ L = 0 := by
  have := Measure.sFinite_prod_of_sFinite_left ξ η
  rw [prodKernel_eq_compMeasurePreserving, ← prodMul_eq_zero_iff]
  simpa only [eq_zero_iff_ae_eq_zero, Filter.EventuallyEq, Pi.zero_apply, Set.mem_univ,
    true_implies] using ae_compMeasurePreserving_eq_zero_iff
      (measurePreserving_prodProdProdComm μ ξ ν η) MeasurableSet.univ (prodMul K L)

/-- The product kernel is additive in the left kernel. -/
@[simp] theorem prodKernel_add_left (K₁ K₂ : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    prodKernel (K₁ + K₂) L = prodKernel K₁ L + prodKernel K₂ L := by
  simp only [prodKernel_eq_compMeasurePreserving, prodMul_add_left, map_add]

/-- The product kernel is additive in the right kernel. -/
@[simp] theorem prodKernel_add_right (K : Lp A p (μ.prod ν)) (L₁ L₂ : Lp A p (ξ.prod η)) :
    prodKernel K (L₁ + L₂) = prodKernel K L₁ + prodKernel K L₂ := by
  simp only [prodKernel_eq_compMeasurePreserving, prodMul_add_right, map_add]

variable {R : Type*} [NormedRing R] [Module R A] [IsBoundedSMul R A]

/-- Scalars on the left kernel pull out of the product kernel. -/
@[simp] theorem prodKernel_smul_left [IsScalarTower R A A] (c : R) (K : Lp A p (μ.prod ν))
    (L : Lp A p (ξ.prod η)) : prodKernel (c • K) L = c • prodKernel K L := by
  rw [prodKernel_eq_compMeasurePreserving, prodKernel_eq_compMeasurePreserving, prodMul_smul_left,
    compMeasurePreserving_smul]

/-- Scalars on the right kernel pull out of the product kernel. -/
@[simp] theorem prodKernel_smul_right [SMulCommClass R A A] (c : R) (K : Lp A p (μ.prod ν))
    (L : Lp A p (ξ.prod η)) : prodKernel K (c • L) = c • prodKernel K L := by
  rw [prodKernel_eq_compMeasurePreserving, prodKernel_eq_compMeasurePreserving, prodMul_smul_right,
    compMeasurePreserving_smul]

end Kernel

end NonUnitalNormedRing

section Star

/-- The conjugate of a product vector is the product of the conjugates when the factors
commute almost everywhere. -/
theorem star_prodMul_of_ae_commute [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A]
    (F : Lp A p μ) (G : Lp A p ν) (hcomm : ∀ᵐ z ∂μ.prod ν, Commute (F z.1) (G z.2)) :
    star (prodMul F G) = prodMul (star F) (star G) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (prodMul F G), coeFn_prodMul F G, coeFn_prodMul (star F) (star G),
    (Measure.quasiMeasurePreserving_fst (ν := ν)).ae_eq_comp (Lp.coeFn_star F),
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq_comp (Lp.coeFn_star G), hcomm] with
    z h₁ h₂ h₃ h₄ h₅ hz
  simp only [Pi.star_apply, Function.comp_apply] at h₁ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, star_mul, (commute_star_star.mpr hz).eq]

/-- The conjugate of a product vector over a commutative ring is the product of the conjugates. -/
@[simp] theorem star_prodMul [NonUnitalNormedCommRing A] [StarRing A] [NormedStarGroup A]
    (F : Lp A p μ) (G : Lp A p ν) :
    star (prodMul F G) = prodMul (star F) (star G) :=
  star_prodMul_of_ae_commute F G (Filter.Eventually.of_forall fun _ ↦ Commute.all _ _)

end Star

section Linfty

/-- In `L^∞` the product vector of two units is the unit. -/
@[simp] theorem prodMul_one_one [NormedRing A] :
    prodMul (1 : Lp A ∞ μ) (1 : Lp A ∞ ν) = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_prodMul (1 : Lp A ∞ μ) (1 : Lp A ∞ ν), coeFn_one (E := A) (μ := μ.prod ν),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_one (E := A) (μ := μ)),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_one (E := A) (μ := ν))] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one]

/-- In `L^∞` the product of two product vectors is taken factor by factor when the inner factors
commute almost everywhere. -/
theorem prodMul_mul_prodMul_of_ae_commute [NormedRing A] (F F' : Lp A ∞ μ) (G G' : Lp A ∞ ν)
    (hcomm : ∀ᵐ z ∂μ.prod ν, Commute (G z.2) (F' z.1)) :
    prodMul F G * prodMul F' G' = prodMul (F * F') (G * G') := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mul (prodMul F G) (prodMul F' G'), coeFn_prodMul F G, coeFn_prodMul F' G',
    coeFn_prodMul (F * F') (G * G'), Measure.quasiMeasurePreserving_fst.ae (coeFn_mul F F'),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_mul G G'), hcomm] with z h₁ h₂ h₃ h₄ h₅ h₆ hz
  rw [h₁, Pi.mul_apply, h₂, h₃, h₄, h₅, h₆, Pi.mul_apply, Pi.mul_apply, hz.mul_mul_mul_comm]

/-- In `L^∞` over a commutative ring, the product of two product vectors is taken factor by
factor. -/
theorem prodMul_mul_prodMul [NormedCommRing A] (F F' : Lp A ∞ μ) (G G' : Lp A ∞ ν) :
    prodMul F G * prodMul F' G' = prodMul (F * F') (G * G') :=
  prodMul_mul_prodMul_of_ae_commute F F' G G' (.of_forall fun _ ↦ .all _ _)

end Linfty

section CommKernel

variable [NonUnitalNormedCommRing A] {γ δ : Type*} {mγ : MeasurableSpace γ}
  {mδ : MeasurableSpace δ} {ξ : Measure γ} {η : Measure δ}

/-- A product of two product vectors is the product kernel of the regrouped products. -/
theorem prodMul_prodMul_eq_prodKernel [SFinite ν] [SFinite ξ]
    (a : Lp A p μ) (b : Lp A p ξ) (c : Lp A p ν) (d : Lp A p η) :
    prodMul (prodMul a b) (prodMul c d) = prodKernel (prodMul a c) (prodMul b d) := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  apply Lp.ext
  filter_upwards [coeFn_prodMul (prodMul a b) (prodMul c d),
    coeFn_prodKernel (prodMul a c) (prodMul b d),
    (Measure.quasiMeasurePreserving_fst (ν := ν.prod η)).ae_eq_comp (coeFn_prodMul a b),
    (Measure.quasiMeasurePreserving_snd (μ := μ.prod ξ)).ae_eq_comp (coeFn_prodMul c d),
    h.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (ν := ξ.prod η)).ae_eq_comp (coeFn_prodMul a c)),
    h.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).ae_eq_comp (coeFn_prodMul b d))] with
    z h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply, Equiv.prodProdProdComm_apply] at h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_mul_mul_comm]

end CommKernel

section StarKernel

variable [NonUnitalNormedCommRing A] [StarRing A] [NormedStarGroup A] {γ δ : Type*}
  {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} {ξ : Measure γ} {η : Measure δ}
  [SFinite ν] [SFinite ξ]

/-- The conjugate of a product kernel is the product kernel of the conjugates. -/
@[simp] theorem star_prodKernel (K : Lp A p (μ.prod ν)) (L : Lp A p (ξ.prod η)) :
    star (prodKernel K L) = prodKernel (star K) (star L) := by
  rw [prodKernel_eq_compMeasurePreserving, prodKernel_eq_compMeasurePreserving, ← star_prodMul,
    star_compMeasurePreserving]

end StarKernel

end MeasureTheory.Lp
