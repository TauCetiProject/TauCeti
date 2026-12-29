/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Contraction
public import TauCeti.Probability.Malliavin.MultipleIntegral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# Contractions of symmetric kernels

Let `(T, μ)` be a σ-finite measure space, and let `f ⊗ᵣ g = TauCeti.contraction μ r f g` be the
contraction of `r` variables of a kernel `f` of order `p` and a kernel `g` of order `q`. For
symmetric kernels it does not matter which variables are contracted, and an exchange of the order
of integration gives, for `r ≤ min p q`, the identity

`‖f ⊗ᵣ g‖² = ⟪f ⊗_{p−r} f, g ⊗_{q−r} g⟫`

in `L²(μ^{2r})` and hence, by the Cauchy–Schwarz inequality, the *contraction inequality*

`‖f ⊗ᵣ g‖² ≤ ‖f ⊗_{p−r} f‖ ‖g ⊗_{q−r} g‖`.

It bounds the contractions of two different kernels by the contractions of each kernel with itself.

The contraction of two symmetric kernels is in general not symmetric. This file also defines the
*symmetrized contraction* `sym(f ⊗ᵣ g)`, the orthogonal projection of `f ⊗ᵣ g` onto the symmetric
kernels.

The orders `p + p − 2(p − r)` and `q + q − 2(q − r)` of `f ⊗_{p−r} f` and `g ⊗_{q−r} g` are both
equal to `r + r`, but not by definition. So the inner products of the two are taken after reading
both kernels on `T^r × T^r`, through the concatenation of tuples
`TauCeti.measurePreserving_append_kernelMeasure`.

## Main definitions

* `TauCeti.symContraction μ r f g`: the symmetrized contraction `sym(f ⊗ᵣ g)`.
* `TauCeti.symContractionL μ hr`: for `r ≤ min p q`, the symmetrized contraction as a continuous
  bilinear map.

## Main results

* `TauCeti.compMeasurePreserving_append_swap_of_mem_symmetricKernels`: a symmetric kernel does not
  change when the first `m` and the last `k` of its variables are exchanged.
* `TauCeti.coeFn_compMeasurePreserving_append_kernelTensorPow`: the tensor power `h^{⊗(m+k)}`, read
  on `T^m × T^k`, is the product of `h^{⊗m}` and `h^{⊗k}`.
* `TauCeti.compMeasurePreserving_contraction_of_mem_symmetricKernels`: for symmetric `g`, the
  contraction is the composed kernel of `(s, u) ↦ f(s, u)` and `(u, t) ↦ g(u, t)`.
* `TauCeti.inner_contraction_contraction`: `⟪f₁ ⊗ᵣ g₁, f₂ ⊗ᵣ g₂⟫ = ⟪f₁ ⊗_{p−r} f₂, g₁ ⊗_{q−r} g₂⟫`
  for symmetric kernels, and `TauCeti.norm_contraction_sq_eq_inner`, the case of the norm.
* `TauCeti.norm_contraction_sq_le`: the contraction inequality.
* `TauCeti.symContraction_mem_symmetricKernels`, `TauCeti.norm_symContraction_le`: `sym(f ⊗ᵣ g)` is
  symmetric, and `‖sym(f ⊗ᵣ g)‖ ≤ ‖f ⊗ᵣ g‖`.
* `TauCeti.symContraction_eq_contraction_iff`: `sym(f ⊗ᵣ g) = f ⊗ᵣ g` exactly when `f ⊗ᵣ g` is
  symmetric.
* `TauCeti.norm_symContractionL_le`: the bundled symmetrized contraction has operator norm at
  most `1`.
* `TauCeti.IsMultipleWienerIntegral.apply_symContraction`: `sym(f ⊗ᵣ g)` and `f ⊗ᵣ g` have the same
  multiple integral.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, p. 41, (6.2.3)–(6.2.5), p. 121, and (B.4.6), p. 208.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

/-! ### Exchanging blocks of variables of a symmetric kernel -/

section SigmaFinite

variable [SigmaFinite μ]

/-- A tensor power `h^{⊗N}`, read on `T^m × T^k` for `N = m + k`, is the product of `h^{⊗m}` and
`h^{⊗k}`. -/
theorem coeFn_compMeasurePreserving_append_kernelTensorPow (h : Lp ℝ 2 μ) {m k N : ℕ}
    (hN : N = m + k) :
    Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ hN)
        (kernelTensorPow μ h N) =ᵐ[(kernelMeasure μ m).prod (kernelMeasure μ k)]
      fun z ↦ (∏ i, h (z.1 i)) * ∏ j, h (z.2 j) := by
  have e := measurePreserving_append_kernelMeasure μ hN
  filter_upwards [Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) e,
    e.quasiMeasurePreserving.ae_eq_comp (coeFn_kernelTensorPow μ h N)] with z h₁ h₂
  rw [h₁, h₂]
  subst hN
  simp [Fin.prod_univ_add]

/-- **Exchange of blocks.** For a symmetric kernel `f` of order `N = m + k`, `f(s, u) = f(u, s)`
for almost all `u ∈ T^k` and `s ∈ T^m`. -/
theorem compMeasurePreserving_append_swap_of_mem_symmetricKernels {m k N : ℕ} (hN : N = m + k)
    {f : Lp ℝ 2 (kernelMeasure μ N)} (hf : f ∈ symmetricKernels μ N) :
    Lp.compMeasurePreserving _
        ((measurePreserving_append_kernelMeasure μ hN).comp Measure.measurePreserving_swap) f =
      Lp.compMeasurePreserving _
        (measurePreserving_append_kernelMeasure μ (hN.trans (add_comm m k))) f := by
  have e := measurePreserving_append_kernelMeasure μ hN
  have hs := Measure.measurePreserving_swap (μ := kernelMeasure μ k) (ν := kernelMeasure μ m)
  have hN' : N = k + m := hN.trans (add_comm m k)
  have e' := measurePreserving_append_kernelMeasure μ hN'
  have htensor (h : Lp ℝ 2 μ) : Lp.compMeasurePreserving _ (e.comp hs) (kernelTensorPow μ h N) =
      Lp.compMeasurePreserving _ e' (kernelTensorPow μ h N) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) (e.comp hs),
      hs.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) e),
      hs.quasiMeasurePreserving.ae_eq_comp
        (coeFn_compMeasurePreserving_append_kernelTensorPow h hN),
      coeFn_compMeasurePreserving_append_kernelTensorPow h hN'] with z h₁ h₂ h₃ h₄
    rw [h₁, h₄, mul_comm]
    exact h₂.symm.trans h₃
  -- The kernels with the asserted property form a closed subspace.
  have hmem := symmetricKernels_le (ContinuousLinearMap.isClosed_eqLocus
    (Lp.compMeasurePreservingₗᵢ ℝ _ (e.comp hs)).toContinuousLinearMap
    (Lp.compMeasurePreservingₗᵢ ℝ _ e').toContinuousLinearMap)
    (fun h ↦ by simpa [Lp.compMeasurePreservingₗᵢ_apply] using htensor h) hf
  simpa [Lp.compMeasurePreservingₗᵢ_apply] using hmem

/-! ### The contraction inequality -/

/-- For a symmetric kernel `g`, the contraction `f ⊗ᵣ g` read on `T^a × T^b`, where `p = a + r` and
`q = r + b`, is the composed kernel of `(s, u) ↦ f(s, u)` and `(u, t) ↦ g(u, t)`. -/
theorem compMeasurePreserving_contraction_of_mem_symmetricKernels {a b p q r : ℕ}
    (hp : p = a + r) (hq : q = r + b)
    (f : Lp ℝ 2 (kernelMeasure μ p)) {g : Lp ℝ 2 (kernelMeasure μ q)}
    (hg : g ∈ symmetricKernels μ q) :
    Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
        (by omega : p + q - 2 * r = a + b)) (contraction μ r f g) =
      compKernel (Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ hp) f)
        (Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ hq) g) := by
  obtain rfl : a = p - r := by omega
  obtain rfl : b = q - r := by omega
  rw [compMeasurePreserving_contraction (by omega) f g,
    compMeasurePreserving_append_swap_of_mem_symmetricKernels (by omega) hg]

/-- Exchanging the arguments of a symmetric kernel read on `T^m × T^k` gives the same kernel read on
`T^k × T^m`. -/
private theorem adjointKernel_append_of_mem_symmetricKernels {m k N : ℕ} (hN : N = m + k)
    {f : Lp ℝ 2 (kernelMeasure μ N)} (hf : f ∈ symmetricKernels μ N) :
    adjointKernel (Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ hN) f) =
      Lp.compMeasurePreserving _
        (measurePreserving_append_kernelMeasure μ (hN.trans (add_comm m k))) f := by
  rw [← compMeasurePreserving_append_swap_of_mem_symmetricKernels hN hf,
    Lp.compMeasurePreserving_comp_apply f (measurePreserving_append_kernelMeasure μ hN)
      Measure.measurePreserving_swap, ← Lp.swapKernel_eq_compMeasurePreserving,
    adjointKernel_eq_star_swapKernel, star_trivial]

/-- **Contractions of symmetric kernels, exchanged.** For `r ≤ min p q` and symmetric kernels
`f₁`, `f₂` of order `p` and `g₁`, `g₂` of order `q`,
`⟪f₁ ⊗ᵣ g₁, f₂ ⊗ᵣ g₂⟫ = ⟪f₁ ⊗_{p−r} f₂, g₁ ⊗_{q−r} g₂⟫`, where the two kernels on the right, both of
order `r + r`, are read on `T^r × T^r`. -/
theorem inner_contraction_contraction {p q r : ℕ} (hr : r ≤ min p q)
    {f₁ f₂ : Lp ℝ 2 (kernelMeasure μ p)} {g₁ g₂ : Lp ℝ 2 (kernelMeasure μ q)}
    (hf₁ : f₁ ∈ symmetricKernels μ p) (hf₂ : f₂ ∈ symmetricKernels μ p)
    (hg₁ : g₁ ∈ symmetricKernels μ q) (hg₂ : g₂ ∈ symmetricKernels μ q) :
    ⟪contraction μ r f₁ g₁, contraction μ r f₂ g₂⟫ =
      ⟪Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : p + p - 2 * (p - r) = r + r)) (contraction μ (p - r) f₁ f₂),
        Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : q + q - 2 * (q - r) = r + r)) (contraction μ (q - r) g₁ g₂)⟫ := by
  have hp : p = p - r + r := by omega
  have hp' : p = r + (p - r) := by omega
  have hq : q = r + (q - r) := by omega
  have hq' : q = q - r + r := by omega
  rw [compMeasurePreserving_contraction_of_mem_symmetricKernels hp' hp f₁ hf₂,
    compMeasurePreserving_contraction_of_mem_symmetricKernels hq hq' g₁ hg₂,
    ← adjointKernel_append_of_mem_symmetricKernels hp hf₁,
    ← adjointKernel_append_of_mem_symmetricKernels hq hg₂, ← inner_compKernel_compKernel,
    ← compMeasurePreserving_contraction_of_mem_symmetricKernels hp hq f₁ hg₁,
    ← compMeasurePreserving_contraction_of_mem_symmetricKernels hp hq f₂ hg₂,
    Lp.inner_compMeasurePreserving, real_inner_comm]

/-- **The norm of a contraction.** For `r ≤ min p q` and symmetric `f` and `g`,
`‖f ⊗ᵣ g‖² = ⟪f ⊗_{p−r} f, g ⊗_{q−r} g⟫`, where the two kernels on the right, both of order `r + r`,
are read on `T^r × T^r`. -/
theorem norm_contraction_sq_eq_inner {p q r : ℕ} (hr : r ≤ min p q)
    {f : Lp ℝ 2 (kernelMeasure μ p)} {g : Lp ℝ 2 (kernelMeasure μ q)}
    (hf : f ∈ symmetricKernels μ p) (hg : g ∈ symmetricKernels μ q) :
    ‖contraction μ r f g‖ ^ 2 =
      ⟪Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : p + p - 2 * (p - r) = r + r)) (contraction μ (p - r) f f),
        Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : q + q - 2 * (q - r) = r + r)) (contraction μ (q - r) g g)⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_contraction_contraction hr hf hf hg hg]

/-- **The contraction inequality.** For `r ≤ min p q` and symmetric `f` and `g`,
`‖f ⊗ᵣ g‖² ≤ ‖f ⊗_{p−r} f‖ ‖g ⊗_{q−r} g‖`. -/
theorem norm_contraction_sq_le {p q r : ℕ} (hr : r ≤ min p q)
    {f : Lp ℝ 2 (kernelMeasure μ p)} {g : Lp ℝ 2 (kernelMeasure μ q)}
    (hf : f ∈ symmetricKernels μ p) (hg : g ∈ symmetricKernels μ q) :
    ‖contraction μ r f g‖ ^ 2 ≤ ‖contraction μ (p - r) f f‖ * ‖contraction μ (q - r) g g‖ := by
  rw [norm_contraction_sq_eq_inner hr hf hg]
  exact (real_inner_le_norm _ _).trans_eq (by simp only [Lp.norm_compMeasurePreserving])

end SigmaFinite

/-! ### The symmetrized contraction -/

variable (μ) in
/-- The **symmetrized contraction** `sym(f ⊗ᵣ g)`: the orthogonal projection of the contraction
`f ⊗ᵣ g` onto the symmetric kernels of order `p + q - 2r`. Like the contraction it is meant for
`r ≤ min p q`. -/
noncomputable def symContraction (r : ℕ) {p q : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p))
    (g : Lp ℝ 2 (kernelMeasure μ q)) : Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  (symmetricKernels μ (p + q - 2 * r)).starProjection (contraction μ r f g)

section

variable {p q r : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q))

theorem symContraction_def :
    symContraction μ r f g =
      (symmetricKernels μ (p + q - 2 * r)).starProjection (contraction μ r f g) :=
  (rfl)

/-- The symmetrized contraction is a symmetric kernel. -/
theorem symContraction_mem_symmetricKernels :
    symContraction μ r f g ∈ symmetricKernels μ (p + q - 2 * r) :=
  Submodule.starProjection_apply_mem _ _

/-- Symmetrization does not increase the norm: `‖sym(f ⊗ᵣ g)‖ ≤ ‖f ⊗ᵣ g‖`. -/
theorem norm_symContraction_le : ‖symContraction μ r f g‖ ≤ ‖contraction μ r f g‖ :=
  Submodule.norm_starProjection_apply_le _ _

variable {f g} in
/-- The symmetrized contraction is the contraction exactly when the latter is symmetric. -/
theorem symContraction_eq_contraction_iff :
    symContraction μ r f g = contraction μ r f g ↔
      contraction μ r f g ∈ symmetricKernels μ (p + q - 2 * r) :=
  Submodule.starProjection_eq_self_iff

end

variable (μ) in
/-- For `r ≤ min p q`, the symmetrized contraction `(f, g) ↦ sym(f ⊗ᵣ g)` as a continuous bilinear
map, of norm at most `1`. -/
noncomputable def symContractionL [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ]
      Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  ContinuousLinearMap.compL ℝ _ _ _ (symmetricKernels μ (p + q - 2 * r)).starProjection ∘L
    contractionL μ hr

/-- The bundled symmetrized contraction applied to `f` and `g` is `sym(f ⊗ᵣ g)`. -/
@[simp]
theorem symContractionL_apply [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    symContractionL μ hr f g = symContraction μ r f g := by
  simp [symContractionL, symContraction_def]

/-- The bundled symmetrized contraction has operator norm at most `1`. -/
theorem norm_symContractionL_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    ‖symContractionL μ hr‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f g ↦ by
    rw [symContractionL_apply, one_mul]
    exact (norm_symContraction_le f g).trans (norm_contraction_le hr f g)

/-- The multiple integral does not see the symmetrization: `I(sym(f ⊗ᵣ g)) = I(f ⊗ᵣ g)`. -/
theorem IsMultipleWienerIntegral.apply_symContraction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Lp ℝ 2 μ → Ω → ℝ}
    {I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P}
    (hI : IsMultipleWienerIntegral μ W P I) (r : ℕ) {p q : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p))
    (g : Lp ℝ 2 (kernelMeasure μ q)) :
    I (p + q - 2 * r) (symContraction μ r f g) = I (p + q - 2 * r) (contraction μ r f g) := by
  rw [symContraction_def, hI.apply_starProjection]

end TauCeti
