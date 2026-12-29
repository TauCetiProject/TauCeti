/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The Leibniz rule for the weak gradient and the weak Hessian

Let `ζ` be a smooth function on a finite-dimensional real inner product space. This file computes
the recorded weak derivatives of any Sobolev function whose value is `ζ u`:

* if `u, w ∈ W^{1,p}(Ω)` and `w = ζ u` almost everywhere on `Ω`, then
  `∇w = ζ ∇u + u ∇ζ` (`TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul`);
* if `u, w ∈ W^{2,p}(Ω)` and `w = ζ u` almost everywhere on `Ω`, then the weak Hessian is

  `D²w = ζ D²u + ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`

  (`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`), where `D²w` is
  `TauCeti.Wkp.iteratedGradient 1 w`, a field of endomorphisms of `E`, and `a ⊗ b` denotes the
  rank-one map `v ↦ ⟪a, v⟫ b`. The remainder `∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`
  (`TauCeti.leibnizRemainder`) is at most
  `2 ‖∇ζ‖ ‖∇u‖ + ‖D²ζ‖ |u|` pointwise in operator norm (`TauCeti.norm_leibnizRemainder_le`), and it
  vanishes off the support of `ζ` (`TauCeti.leibnizRemainder_eq_zero_of_notMem_tsupport`).
* consequently `‖D²w - ζ D²u‖ ≤ 2 c₁ ‖∇u‖ + c₂ ‖u‖` for `‖∇ζ‖ ≤ c₁`, `‖D²ζ‖ ≤ c₂`
  (`TauCeti.Wkp.norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul`), and for a cutoff `ζ`
  with `|ζ| ≤ 1`, `‖D²w‖ ≤ ‖D²u‖ + 2 c₁ ‖∇u‖ + c₂ ‖u‖`
  (`TauCeti.Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul`).

Nothing is assumed about `ζ` beyond smoothness, nor about `Ω` beyond openness: the formulas follow
from uniqueness of weak derivatives, so they hold for every `w` with value `ζ u`, however it was
produced. When `ζ` has compact support in `Ω` and `p < ∞`, such a `w` exists in `W^{k,p}_0(Ω)` by
`TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul`.

Such a `w` also exists in `W^{k,p}(Ω)` whenever `ζ` is `Cᵏ` on a set of unique
differentiability, for instance an open set, containing the compact set `closure Ω`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`), for every `1 ≤ p ≤ ∞`. The factor need
not be differentiable away from `closure Ω`: this is the form in which the derivatives of a
coefficient field of class `C^{k+1}` on a larger domain act on Sobolev functions on a compactly
contained subdomain. On an arbitrary open `Ω`, such a `w` exists in `W^{k,p}(Ω)` whenever `ζ` has
compact support (`TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport`); the support may meet
`∂Ω`, which is the situation of a cutoff near a boundary point.

The Hessian formula is what localizes a second-order estimate. Writing `L = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ`, it
gives `L(ζ u) = ζ L u + (terms in ∇u and u)`, so an estimate for compactly supported functions,
applied to `ζ u`, controls `ζ D²u` by `ζ L u` and lower-order norms of `u`. In that form, for `ζ`
compactly supported with `‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`, the remainder is an element `T` of `Lᵖ`
vanishing off the support of `ζ` with `‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖`, and `‖ζ D²u‖ = ‖D²w - T‖`
(`TauCeti.Wkp.exists_iteratedGradient_one_ae_eq_smul_add_of_value_ae_eq_mul`). For `U`
open, `ζ` compactly supported in `U ∩ Ω` and `q ≤ p` finite, the product `ζ u` lies in
`W^{2,q}_0(U)`: some `w ∈ W^{2,q}_0(U)` has value `ζ u` and weak Hessian `ζ D²u + T`
(`TauCeti.Wkp.exists_mem_wkp0Submodule_iteratedGradient_ae_eq`). For `U ⊆ Ω` the remainder, when
measurable, lies in `Lᵖ(U)` with `‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖`
(`TauCeti.Wkp.memLp_leibnizRemainder_and_lpNorm_le`). For `ζ`
compactly supported in a set `K ⊆ Ω` and `p < ∞`, the product `ζ u`, extended by zero, lies in
`W^{2,p}(E)` with value `1_K ζ u` and weak Hessian `1_Ω (ζ D²u + T)`
(`TauCeti.Wkp.exists_value_ae_eq_indicator_mul`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  proof of Theorem 9.11.
-/

public section

namespace TauCeti

open scoped Gradient

section LeibnizRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Leibniz remainder `∇ζ ⊗ v + v ⊗ ∇ζ + s D²ζ` at `x` of the weak Hessian of `ζ u`, for
`v = ∇u(x)` and `s = u(x)` (`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`), where
`a ⊗ b` is the rank-one map `w ↦ ⟪a, w⟫ b`. -/
noncomputable def leibnizRemainder (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) : E →L[ℝ] E :=
  (innerSL ℝ (∇ zeta x)).smulRight v + (innerSL ℝ v).smulRight (∇ zeta x) + s • fderiv ℝ (∇ zeta) x

/-- The defining formula `∇ζ ⊗ v + v ⊗ ∇ζ + s D²ζ` of the Leibniz remainder. -/
theorem leibnizRemainder_def (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) :
    leibnizRemainder zeta v s x = (innerSL ℝ (∇ zeta x)).smulRight v +
      (innerSL ℝ v).smulRight (∇ zeta x) + s • fderiv ℝ (∇ zeta) x :=
  (rfl)

/-- The Leibniz remainder `∇ζ ⊗ v + v ⊗ ∇ζ + s D²ζ` is at most `2 ‖∇ζ‖ ‖v‖ + ‖D²ζ‖ |s|` in
operator norm. -/
theorem norm_leibnizRemainder_le (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) :
    ‖leibnizRemainder zeta v s x‖ ≤ 2 * ‖∇ zeta x‖ * ‖v‖ + ‖fderiv ℝ (∇ zeta) x‖ * ‖s‖ := by
  refine norm_add₃_le.trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, innerSL_apply_norm, norm_smul]
  ring

/-- The Leibniz remainder `∇ζ ⊗ v + v ⊗ ∇ζ + s D²ζ` vanishes off the support of `ζ`. -/
theorem leibnizRemainder_eq_zero_of_notMem_tsupport {zeta : E → ℝ} {x : E}
    (hx : x ∉ tsupport zeta) (v : E) (s : ℝ) : leibnizRemainder zeta v s x = 0 := by
  have hs0 := tsupport_iteratedGradientChain_subset zeta 0
  have hs1 := tsupport_iteratedGradientChain_subset zeta 1
  rw [iteratedGradientChain_zero] at hs0
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero] at hs1
  have h1 : ∇ zeta x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs0 h)
  have h2 : fderiv ℝ (∇ zeta) x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs1 h)
  simp [leibnizRemainder_def, h1, h2]

end LeibnizRemainder

namespace Wkp

open MeasureTheory TopologicalSpace
open scoped Gradient ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {zeta : E → ℝ}

/-- **The Leibniz rule for the weak gradient.** If `u, w ∈ W^{1,p}(Ω)` and `w = ζ u` almost
everywhere on `Ω` for a smooth `ζ`, then `∇w = ζ ∇u + u ∇ζ` almost everywhere on `Ω`. -/
theorem iteratedGradient_zero_ae_eq_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 1}
    (hw : (value 1 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 1 u x) :
    (iteratedGradient 0 w : E → E) =ᵐ[mu.restrict Omega]
      fun x => zeta x • iteratedGradient 0 u x + value 1 u x • ∇ zeta x := by
  have h := ((hasWeakFDerivOn_value u).contDiff_smul_gradient hzeta).congr_ae
    (w := (value 1 w : E → ℝ)) (hw.mono fun x hx => by simp only [hx, smul_eq_mul])
  filter_upwards [(hasWeakFDerivOn_value w).ae_eq h] with x hx
  exact innerSL_inj.1 hx

/-- **The Leibniz rule for the weak Hessian.** If `u, w ∈ W^{2,p}(Ω)` and `w = ζ u` almost
everywhere on `Ω` for a smooth `ζ`, then almost everywhere on `Ω`

`D²w = ζ D²u + ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`,

where `D²` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1`, `∇u` is the weak gradient
`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`, and `a ⊗ b` is the rank-one map
`v ↦ ⟪a, v⟫ b`; the last three terms form the Leibniz remainder `TauCeti.leibnizRemainder`. -/
theorem iteratedGradient_one_ae_eq_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    (iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[mu.restrict Omega] fun x =>
      zeta x • iteratedGradient 1 u x +
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
  -- The weak gradient of `w` is `ζ ∇u + u ∇ζ`, by the first-order rule.
  have hgrad := iteratedGradient_zero_ae_eq_of_value_ae_eq_mul (u := lowerOrder 1 u)
    (w := lowerOrder 1 w) hzeta (by simpa only [value_succ] using hw)
  -- Differentiate the two summands by the two forms of the Leibniz rule.
  have h₁ := (hasWeakFDerivOn_iteratedGradient 0 u).contDiff_smul hzeta
  have h₂ := (hasWeakFDerivOn_value (lowerOrder 1 u)).smul_contDiff
    (hzeta.gradient_right (m := ∞) (by simp))
  have h := (h₁.add h₂).congr_ae hgrad.symm
  have hfd : ∀ x, fderiv ℝ zeta x = innerSL ℝ (∇ zeta x) := fun _ => toDual_gradient.symm
  filter_upwards [(hasWeakFDerivOn_iteratedGradient 0 w).ae_eq h] with x hx
  simp only [hx, Pi.add_apply, value_succ, hfd, leibnizRemainder_def]
  abel

/-- **The Leibniz remainder of a product is measurable.** If `u, w ∈ W^{2,p}(Ω)` and `w = ζ u`
almost everywhere on `Ω` for a smooth `ζ`, then the Leibniz remainder
`∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ` is almost everywhere strongly measurable on `Ω`: it is
`D²w - ζ D²u`. -/
theorem aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    AEStronglyMeasurable
      (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
      (mu.restrict Omega) := by
  refine ((Lp.aestronglyMeasurable (iteratedGradient 1 w)).sub
    (hzeta.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (iteratedGradient 1 u)))).congr ?_
  filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw] with x hx
  rw [Pi.sub_apply, hx, Pi.smul_apply', add_sub_cancel_left]

/-- **The weak Hessian of a product, minus the principal part.** If `u, w ∈ W^{2,p}(Ω)` and
`w = ζ u` almost everywhere on `Ω` for a smooth `ζ` with `‖∇ζ‖ ≤ c₁` and `‖D²ζ‖ ≤ c₂`, and
`ζ D²u ∈ Lᵖ(Ω)`, then

`‖D²w - ζ D²u‖ ≤ 2 c₁ ‖∇u‖ + c₂ ‖u‖`. -/
theorem norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul {u w : Wkp mu Omega p 2}
    {c₁ c₂ : ℝ} (hzeta : ContDiff ℝ ∞ zeta) (hg : ∀ x, ‖∇ zeta x‖ ≤ c₁)
    (hh : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ c₂)
    (hzu : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega))
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ‖iteratedGradient 1 w - hzu.toLp _‖ ≤
      2 * c₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + c₂ * ‖value 2 u‖ := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hg 0)
  have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans (hh 0)
  have hD := iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw
  refine MeasureTheory.Lp.norm_le_add_of_ae_norm_le (by positivity) hc₂ ?_
  filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hzu.toLp _), hD, hzu.coeFn_toLp] with
    x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, add_sub_cancel_left]
  exact (norm_leibnizRemainder_le zeta _ _ x).trans (by gcongr <;> apply_assumption)

/-- **The weak Hessian of a cutoff.** If `u, w ∈ W^{2,p}(Ω)` and `w = η u` almost everywhere on `Ω`
for a smooth `η` with `|η| ≤ 1`, `‖∇η‖ ≤ c₁` and `‖D²η‖ ≤ c₂`, then

`‖D²w‖ ≤ ‖D²u‖ + 2 c₁ ‖∇u‖ + c₂ ‖u‖`. -/
theorem norm_iteratedGradient_one_le_of_value_ae_eq_mul {u w : Wkp mu Omega p 2} {c₁ c₂ : ℝ}
    (hzeta : ContDiff ℝ ∞ zeta) (habs : ∀ x, |zeta x| ≤ 1)
    (hg : ∀ x, ‖∇ zeta x‖ ≤ c₁) (hh : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ c₂)
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ‖iteratedGradient 1 w‖ ≤ ‖iteratedGradient 1 u‖ +
      (2 * c₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + c₂ * ‖value 2 u‖) := by
  have hzu : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) :=
    (memLp_top_of_bound hzeta.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using habs x)).smul
      (Lp.memLp _)
  have hzun : ‖hzu.toLp _‖ ≤ ‖iteratedGradient 1 u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hzu.coeFn_toLp] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (habs x)
  have h := norm_add_le (hzu.toLp _)
    (iteratedGradient 1 w - hzu.toLp _)
  rw [add_sub_cancel] at h
  exact h.trans
    (add_le_add hzun (norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul hzeta hg hh hzu hw))

/-- **The Leibniz remainder in `Lᵖ`.** For `u ∈ W^{2,p}(Ω)`, an open `U ⊆ Ω` and a smooth `ζ` with
`‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`, the Leibniz remainder `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`
(`TauCeti.leibnizRemainder`), when measurable, lies in `Lᵖ(U)` with
`‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖`. -/
theorem memLp_leibnizRemainder_and_lpNorm_le {U : Opens E} (hU : U ≤ Omega) {M₁ M₂ : ℝ}
    (hM₁ : ∀ x, ‖∇ zeta x‖ ≤ M₁) (hM₂ : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) (u : Wkp mu Omega p 2)
    (hT : AEStronglyMeasurable (fun x =>
      leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
      (mu.restrict U)) :
    MemLp (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
        p (mu.restrict U) ∧
      lpNorm (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x)
        (value 2 u x) x) p (mu.restrict U) ≤
        2 * M₁ * lpNorm (iteratedGradient 0 (lowerOrder 1 u)) p (mu.restrict U) +
          M₂ * lpNorm (value 2 u) p (mu.restrict U) := by
  have hres : mu.restrict (U : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono hU le_rfl
  have hG := (Lp.memLp (iteratedGradient 0 (lowerOrder 1 u))).mono_measure hres
  have hV := (Lp.memLp (value 2 u)).mono_measure hres
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hle (x : E) :
      ‖leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x‖ ≤
        2 * M₁ * ‖iteratedGradient 0 (lowerOrder 1 u) x‖ + M₂ * ‖value 2 u x‖ := by
    refine (norm_leibnizRemainder_le zeta _ _ x).trans ?_
    gcongr
    · exact hM₁ x
    · exact hM₂ x
  have hbd := (hG.norm.const_mul (2 * M₁)).add (hV.norm.const_mul M₂)
  refine ⟨hbd.of_le hT (ae_of_all _ fun x => (hle x).trans (Real.le_norm_self _)),
    (lpNorm_mono_real hbd hle).trans ((lpNorm_add_le (hG.norm.const_mul _) Fact.out).trans ?_)⟩
  refine add_le_add ?_ ?_
  · refine (lpNorm_le_mul_lpNorm_of_ae_le_mul (hG.norm.const_mul (2 * M₁)).aestronglyMeasurable hG
      (ae_of_all _ fun x => ?_))
    rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
  · refine (lpNorm_le_mul_lpNorm_of_ae_le_mul (hV.norm.const_mul M₂).aestronglyMeasurable hV
      (ae_of_all _ fun x => ?_))
    rw [norm_mul, Real.norm_of_nonneg hM₂0, norm_norm]

/-- **The Leibniz remainder of a cutoff in `Lᵖ`.** Let `ζ` be smooth with
`‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`, and let `u, w ∈ W^{2,p}(Ω)` with `w = ζ u` almost everywhere on `Ω`.
Then `D²w = ζ D²u + T` for some `T ∈ Lᵖ(Ω)` that vanishes off the support of `ζ` and satisfies
`‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖`, where `∇u` is the weak gradient
`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`; in particular
`‖ζ D²u‖_{Lᵖ(Ω)} = ‖D²w - T‖`. This is the form in which the
Leibniz rule `TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul` enters the localization
of second-order estimates. -/
theorem exists_iteratedGradient_one_ae_eq_smul_add_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {M₁ M₂ : ℝ} (hM₁ : ∀ x, ‖∇ zeta x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ∃ T : Lp (IteratedGradient E 1) p (mu.restrict Omega),
      (∀ᵐ x ∂mu.restrict Omega, iteratedGradient 1 w x = zeta x • iteratedGradient 1 u x + T x) ∧
      (∀ᵐ x ∂mu.restrict Omega, x ∉ tsupport zeta → T x = 0) ∧
      ‖T‖ ≤ 2 * M₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + M₂ * ‖value 2 u‖ ∧
      lpNorm (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) =
        ‖iteratedGradient 1 w - T‖ := by
  -- `D²w - ζ D²u` is the Leibniz remainder, which lies in `Lᵖ`, so `ζ D²u ∈ Lᵖ` too.
  have hDT : (fun x => iteratedGradient 1 w x - zeta x • iteratedGradient 1 u x)
      =ᵐ[mu.restrict Omega] fun x =>
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
    filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw] with x hx
    rw [hx, add_sub_cancel_left]
  have hR := (memLp_leibnizRemainder_and_lpNorm_le le_rfl hM₁ hM₂ u
    (aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hzeta hw)).1.ae_eq hDT.symm
  have hζH : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) := by
    convert (Lp.memLp (iteratedGradient 1 w)).sub hR using 1
    ext x
    simp
  have hT : ∀ᵐ x ∂mu.restrict Omega, (iteratedGradient 1 w - hζH.toLp _) x =
      leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
    filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hζH.toLp _), hDT, hζH.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h3]
    exact h2
  refine ⟨iteratedGradient 1 w - hζH.toLp _, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hζH.toLp _), hζH.coeFn_toLp]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2, add_sub_cancel]
  · filter_upwards [hT] with x hx hxK
    rw [hx, leibnizRemainder_eq_zero_of_notMem_tsupport hxK]
  · exact norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul hzeta hM₁ hM₂ hζH hw
  · rw [sub_sub_cancel, Lp.norm_toLp, toReal_eLpNorm]

/-- **The cutoff of a `W^{2,p}` function in `W^{2,q}_0`.** Let `U` be an open set, `q ≤ p` with
`q < ∞`, and `ζ` a smooth function with compact support in `U ∩ Ω`. For `u ∈ W^{2,p}(Ω)` the product
`ζ u` lies in `W^{2,q}_0(U)`: some `w ∈ W^{2,q}_0(U)` has value `ζ u` almost everywhere on `U`. Its
weak Hessian is `ζ D²u + T` for the Leibniz remainder `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`
(`TauCeti.leibnizRemainder`). The set `U` need not lie in `Ω` nor have finite measure, since `ζ`
vanishes off a compact subset of `U ∩ Ω`. -/
theorem exists_mem_wkp0Submodule_iteratedGradient_ae_eq {q : ENNReal} [Fact (1 ≤ q)]
    (hqp : q ≤ p) (hq : q ≠ ⊤) {U : Opens E} (hzeta : ContDiff ℝ ∞ zeta)
    (hcpt : HasCompactSupport zeta) (hzetaO : tsupport zeta ⊆ Omega) (hzetaU : tsupport zeta ⊆ U)
    (u : Wkp mu Omega p 2) :
    ∃ w ∈ wkp0Submodule mu U q 2,
      (value 2 w : E → ℝ) =ᵐ[mu.restrict U] (fun x => zeta x * value 2 u x) ∧
      ∀ᵐ x ∂mu.restrict U, iteratedGradient 1 w x = zeta x • iteratedGradient 1 u x +
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
  -- Multiply on an open set `V ⊆ U ∩ Ω` of finite measure containing the support of `ζ`.
  obtain ⟨V', hV'o, hts, hV'U, hV'c⟩ := exists_open_between_and_isCompact_closure hcpt.isCompact
    (U ⊓ Omega).isOpen (Set.subset_inter hzetaU hzetaO)
  let V : Opens E := ⟨V', hV'o⟩
  have hVU : V ≤ U := (subset_closure.trans hV'U).trans Set.inter_subset_left
  have hVO : V ≤ Omega := (subset_closure.trans hV'U).trans Set.inter_subset_right
  have : IsFiniteMeasure (mu.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hV'c.measure_ne_top)
  set v := ofExponentLEL hqp 2 (restrictL hVO 2 u)
  obtain ⟨w, hw0, hwv⟩ := exists_mem_wkp0Submodule_value_ae_eq_mul hq hzeta hcpt hts 2 v
  -- The weak derivatives of `v` are those of `u` on `V`.
  have hHv : (iteratedGradient 1 v : E → _) =ᵐ[mu.restrict V] iteratedGradient 1 u :=
    (iteratedGradient_ofExponentLEL_ae hqp 1 _).trans (iteratedGradient_restrictL_ae hVO 1 u)
  have hGv : (iteratedGradient 0 (lowerOrder 1 v) : E → _) =ᵐ[mu.restrict V]
      iteratedGradient 0 (lowerOrder 1 u) := by
    refine (iteratedGradient_lowerOrder_ofExponentLEL_ae hqp 0 _).trans ?_
    rw [lowerOrder_restrictL]
    exact iteratedGradient_restrictL_ae hVO 0 (lowerOrder 1 u)
  have hVv : (value 2 v : E → ℝ) =ᵐ[mu.restrict V] value 2 u :=
    (value_ofExponentLEL_ae hqp 2 _).trans (value_restrictL_ae hVO 2 u)
  -- Extend the product by zero from `V` to `U`; off `V` both `ζ` and the remainder vanish.
  have hz : ∀ x ∉ (V : Set E), x ∉ tsupport zeta := fun x hx h => hx (hts h)
  refine ⟨Wkp0.extendByZeroₗᵢ hVU 2 ⟨w, hw0⟩, SetLike.coe_mem _, ?_, ?_⟩
  · rw [Wkp0.value_extendByZeroₗᵢ]
    refine coeFn_extendByZeroLpₗᵢ_of_ae_eq ℝ _ _ (Function.support_subset_iff'.2 fun x hx => ?_)
      (hwv.trans (hVv.mono fun x hx => congrArg (zeta x * ·) hx))
    rw [image_eq_zero_of_notMem_tsupport (hz x hx), zero_mul]
  · rw [Wkp0.iteratedGradient_extendByZeroₗᵢ]
    refine coeFn_extendByZeroLpₗᵢ_of_ae_eq ℝ _ _ (Function.support_subset_iff'.2 fun x hx => ?_) ?_
    · rw [image_eq_zero_of_notMem_tsupport (hz x hx), zero_smul, zero_add,
        leibnizRemainder_eq_zero_of_notMem_tsupport (hz x hx)]
    · filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hwv, hHv, hGv, hVv]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]

/-- **The cutoff of a `W^{2,p}` function, extended by zero.** For `p < ∞` and a smooth `ζ` with
compact support in a set `K ⊆ Ω`, some `w ∈ W^{2,p}(E)` has value `1_K ζ u` and weak Hessian
`1_Ω (ζ D²u + T)`, where `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ` is the Leibniz remainder
(`TauCeti.leibnizRemainder`); the remainder is measurable on `Ω`. -/
theorem exists_value_ae_eq_indicator_mul (hp_top : p ≠ ⊤) {K : Set E}
    (hKΩ : K ⊆ Omega) (hzeta : ContDiff ℝ ∞ zeta) (hcpt : HasCompactSupport zeta)
    (hts : tsupport zeta ⊆ K) (u : Wkp mu Omega p 2) :
    ∃ w : Wkp mu ⊤ p 2,
      (value 2 w : E → ℝ) =ᵐ[mu] K.indicator (fun x => zeta x * value 2 u x) ∧
      (iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[mu] (Omega : Set E).indicator (fun x =>
        zeta x • (iteratedGradient 1 u x : E →L[ℝ] E) + leibnizRemainder zeta
          (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x) ∧
      AEStronglyMeasurable (fun x => leibnizRemainder zeta
        (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
        (mu.restrict (Omega : Set E)) := by
  obtain ⟨w, -, hwv, hwD⟩ := exists_mem_wkp0Submodule_iteratedGradient_ae_eq (U := ⊤) le_rfl hp_top
    hzeta hcpt (hts.trans hKΩ) (Set.subset_univ _) u
  obtain ⟨w0, -, hw0⟩ :=
    exists_mem_wkp0Submodule_value_ae_eq_mul hp_top hzeta hcpt (hts.trans hKΩ) 2 u
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hwv
  rw [Measure.ae_restrict_coe_opens_top] at hwD
  -- Off `K`, and so off `Ω`, both `ζ` and the remainder vanish.
  have hz : ∀ x ∉ K, x ∉ tsupport zeta := fun x hx h => hx (hts h)
  refine ⟨w, ?_, ?_, aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hzeta hw0⟩
  · rwa [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 fun x hx => ?_)]
    rw [image_eq_zero_of_notMem_tsupport (hz x hx), zero_mul]
  · rwa [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 fun x hx => ?_)]
    have hxz := hz x fun h => hx (hKΩ h)
    rw [image_eq_zero_of_notMem_tsupport hxz, zero_smul, zero_add,
      leibnizRemainder_eq_zero_of_notMem_tsupport hxz]

/-- **Multiplication by a `Cᵏ` function in `W^{k,p}`.** Let `Ω` have compact closure inside a set
`U` of unique differentiability, for instance an open set. If `ψ` is `Cᵏ` on `U` and
`u ∈ W^{k,p}(Ω)`, then `ψ u` lies in `W^{k,p}(Ω)`: some element of `W^{k,p}(Ω)` has value `ψ u`
almost everywhere on `Ω`.

The hypothesis asks for as many derivatives of `ψ` as the Sobolev order. No bound on `ψ` or its
derivatives is assumed: they are bounded on the compact set `closure Ω`, so this is a case of
`TauCeti.Wkp.exists_value_ae_eq_mul_of_bddDerivOn`. The set `U` need not be open, so `ψ` may be
`Cᵏ` only up to the boundary of `Ω`, as for the chart reading of a smooth function on a manifold
with boundary. On `Ω` the derivative of `ψ` within `U` is its derivative. -/
theorem exists_value_ae_eq_mul_of_contDiffOn {U : Set E} (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    {psi : E → ℝ} (hpsi : ContDiffOn ℝ k psi U) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x :=
  exists_value_ae_eq_mul_of_bddDerivOn
    (hpsi.bddDerivOn_of_isCompact_closure hU Omega.isOpen hΩ hΩU) u

/-- **Multiplication by a compactly supported smooth function in `W^{k,p}`.** If `ψ` is smooth with
compact support and `u ∈ W^{k,p}(Ω)`, then `ψ u` lies in `W^{k,p}(Ω)`: some element of
`W^{k,p}(Ω)` has value `ψ u` almost everywhere on `Ω`. The open set `Ω` is arbitrary, and the
support of `ψ` may meet `∂Ω`. -/
theorem exists_value_ae_eq_mul_of_hasCompactSupport (k : ℕ) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (hcpt : HasCompactSupport psi) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x := by
  -- Multiply on the bounded set `Ω ∩ B(0, r)` containing `Ω ∩ tsupport ψ`, then extend by zero.
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).1 hcpt.isCompact.isBounded
  set Omega' : Opens E := Omega ⊓ ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hsub : Omega' ≤ Omega := inf_le_left
  have hcl : closure (Omega' : Set E) ⊆ Metric.closedBall 0 r :=
    closure_minimal (fun x hx => Metric.ball_subset_closedBall hx.2) Metric.isClosed_closedBall
  obtain ⟨w', hw'⟩ := exists_value_ae_eq_mul_of_contDiffOn uniqueDiffOn_univ
    ((isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure hcl) (Set.subset_univ _) k
    (hpsi.contDiffOn.of_le (by simp)) (restrictL hsub k u)
  obtain ⟨w, hw⟩ := exists_value_ae_eq_indicator_of_isClosed (V := Omega) (isClosed_tsupport psi)
    (fun x hx => Opens.mem_inf.2 ⟨hx.1, hr hx.2⟩) k w' (by
      filter_upwards [hw'] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hm : MeasurableSet (Omega' : Set E) := Omega'.isOpen.measurableSet
  refine ⟨w, ?_⟩
  filter_upwards [hw, ae_restrict_of_ae ((ae_restrict_iff' hm).1 hw'),
    ae_restrict_of_ae ((ae_restrict_iff' hm).1 (value_restrictL_ae hsub k u)),
    ae_restrict_mem Omega.isOpen.measurableSet] with x h₁ h₂ h₃ hxΩ
  rw [h₁]
  by_cases hx : x ∈ (Omega' : Set E)
  · rw [Set.indicator_of_mem hx, h₂ hx, h₃ hx]
  · have hxψ : x ∉ tsupport psi := fun h => hx (Opens.mem_inf.2 ⟨hxΩ, hr h⟩)
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]

end Wkp

end TauCeti
