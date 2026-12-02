/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.Strip.W1p

/-!
# Weak derivatives of the elements of `W^{1,p}` of the strip

The Sobolev space `W^{1,p}_F(ℝ × [0, 1], V)` of the strip with boundary values in subspaces `F₀`
and `F₁` (`TauCeti.StripSobolev.W1p F₀ F₁ p`) is the closure of the jets `(ξ, ∂s ξ, ∂t ξ)` of test
sections in `Lᵖ(ℝ × [0, 1], V × V × V)`, so its elements are `Lᵖ` jets `(ξ, ξ_s, ξ_t)`. This file
shows that `ξ_s` and `ξ_t` are the weak partial derivatives of `ξ` on the open strip
`ℝ × (0, 1)`, for Lebesgue measure, in the sense of `TauCeti.HasWeakFDerivOn` used by the local
Sobolev classes and by interior elliptic regularity.

* **Weak derivatives of the value.** For every `1 ≤ p`, `z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` is the weak
  derivative of `ξ` on the open strip (`TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p`). The
  identity for test functions supported in the open strip is integration by parts on the strip,
  with no boundary terms, and passes from test sections to their closure
  (`TauCeti.StripSobolev.hasWeakLineDerivOn_of_mem_jetClosure`). Hence `ξ` lies in the first-order
  local Sobolev class `W^{1,p}_loc` of the open strip
  (`TauCeti.StripSobolev.memW1pLoc_of_mem_W1p`): the restriction of an element of `W^{1,p}` to
  the open strip is a local Sobolev function in the sense of `TauCeti.MemW1pLoc`.
* **The continuous representative.** For `2 < p < ∞` the value has a continuous representative,
  `TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p x`, the Sobolev embedding of the strip
  read on the plane. It has the same weak derivative on the open strip
  (`TauCeti.StripSobolev.hasWeakFDerivOn_continuousValueIccExtend`) and lies in `W^{1,p}_loc` of
  the open strip (`TauCeti.StripSobolev.memW1pLoc_continuousValueIccExtend`).

The boundary conditions play no role in these interior statements. The nonlinear Floer section of
a strip is formed on increments in `W^{1,p}`, `p > 2`; these weak derivatives are the passage from
such increments to the weak solutions of Cauchy–Riemann equations on the open strip, to which
interior elliptic bootstrapping applies (`TauCeti.Analysis.Sobolev.Strip.CauchyRiemann`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on weak derivatives and Sobolev spaces on surfaces.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞}

/-- The open strip `ℝ × (0, 1)` lies in the closed strip `ℝ × [0, 1]` carrying the strip
measure. -/
private lemma openStrip_subset : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
  prod_mono subset_rfl Ioo_subset_Icc_self

/-- A function in `Lᵖ` of the strip is locally `Lᵖ` on the open strip for Lebesgue measure. -/
private lemma memLpLoc_openStrip {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : MemLp f p stripMeasure) : MemLpLoc p (univ ×ˢ Ioo 0 1) f :=
  (MemLp.memLpLoc hf).mono_set openStrip_subset

variable [Fact (1 ≤ p)]

/-- The weak derivative `z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` of an element of `W^{1,p}` of the strip is
locally `Lᵖ` on the open strip. -/
private lemma memLpLoc_jetDeriv (x : W1p F₀ F₁ p) :
    MemLpLoc p (univ ×ˢ Ioo 0 1) (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.2) := by
  have hy := Lp.memLp (x : Lp (V × V × V) p stripMeasure)
  have hs := memLpLoc_openStrip
    (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hy)
  have ht := memLpLoc_openStrip
    (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hy)
  refine ((hs.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V
    (ContinuousLinearMap.fst ℝ ℝ ℝ))).add (ht.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun z _ ↦ ?_
  ext <;> simp

variable [CompleteSpace V]

/-! ### Weak derivatives of the value -/

/-- **The weak derivative of an element of `W^{1,p}` of the strip.** For `1 ≤ p` and
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)`, the map `z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` is the weak
derivative of `ξ` on the open strip `ℝ × (0, 1)`, for Lebesgue measure. -/
theorem hasWeakFDerivOn_of_mem_W1p (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) (fun z ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((x : Lp (V × V × V) p stripMeasure) z).2.2) := by
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hs := (hasWeakLineDerivOn_of_mem_jetClosure x.property (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
      fun ξ z ↦ by rw [jet_apply]; rfl).of_restrict hS openStrip_subset
  have ht := (hasWeakLineDerivOn_of_mem_jetClosure x.property (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
      fun ξ z ↦ by rw [jet_apply]; rfl).of_restrict hS openStrip_subset
  refine (Module.Basis.finTwoProd ℝ).hasWeakFDerivOn_of_forall hs.locallyIntegrableOn fun i ↦ ?_
  fin_cases i
  · simpa using hs
  · simpa using ht

/-- **`W^{1,p}` of the strip lies in `W^{1,p}_loc` of the open strip.** For `1 ≤ p`, the value
`ξ` of an element `x = (ξ, ξ_s, ξ_t)` of `W^{1,p}_F(ℝ × [0, 1], V)` belongs to the first-order local
Sobolev class of the open strip `ℝ × (0, 1)`, with weak derivative `z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z`
(`TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p`). -/
theorem memW1pLoc_of_mem_W1p (x : W1p F₀ F₁ p) :
    MemW1pLoc p ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) :=
  memW1pLoc_iff.2 ⟨memLpLoc_openStrip
      ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp'
        (Lp.memLp (x : Lp (V × V × V) p stripMeasure))),
    _, hasWeakFDerivOn_of_mem_W1p x, memLpLoc_jetDeriv x⟩

/-! ### The continuous representative -/

/-- **The weak derivative of the continuous representative.** For `2 < p < ∞` and
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)`, the map `z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` is the weak
derivative on the open strip `ℝ × (0, 1)` of the continuous representative
`TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p x` of `ξ`. -/
theorem hasWeakFDerivOn_continuousValueIccExtend (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (continuousValueIccExtend F₀ F₁ p x) (fun z ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((x : Lp (V × V × V) p stripMeasure) z).2.2) :=
  (hasWeakFDerivOn_of_mem_W1p x).congr_ae <| ae_restrict_of_ae_restrict_of_subset openStrip_subset
    (fst_ae_eq_continuousValueIccExtend hp hpt x)

/-- **The continuous representative lies in `W^{1,p}_loc` of the open strip.** For `2 < p < ∞`,
the continuous representative `TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p x` of the
value of an element of `W^{1,p}_F(ℝ × [0, 1], V)` belongs to the first-order local Sobolev class of
the open strip `ℝ × (0, 1)`. -/
theorem memW1pLoc_continuousValueIccExtend (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    MemW1pLoc p ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (continuousValueIccExtend F₀ F₁ p x) :=
  memW1pLoc_iff.2 ⟨(continuousValueIccExtend F₀ F₁ p x).continuous.memLpLoc, _,
    hasWeakFDerivOn_continuousValueIccExtend hp hpt x, memLpLoc_jetDeriv x⟩

end TauCeti.StripSobolev
