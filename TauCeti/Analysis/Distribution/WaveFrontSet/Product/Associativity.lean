/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product
public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.NoZeroSumCovectors
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Associativity of the product of distributions

Let `S`, `T` and `U` be complex distributions on an open set `Ω` of a finite-dimensional real inner
product space `E`. Hörmander's product `S T` (`Distribution.product`) is defined when no frequency
of `WF(S)` is opposite to a frequency of `WF(T)` at the same point. This condition on pairs of
factors is not enough for the products `(S T) U` and `S (T U)` to agree when both are defined: on
the line `(pv (1 / x) · x) · δ₀ = δ₀`, while `pv (1 / x) · (x · δ₀) = 0`. This file proves
`(S T) U = S (T U)` under the joint condition that at every point `x`

`ξ + η + ζ = 0` with `ξ ∈ Σ_x(S) ∪ {0}`, `η ∈ Σ_x(T) ∪ {0}`, `ζ ∈ Σ_x(U) ∪ {0}` only for
`ξ = η = ζ = 0`,

where `Σ_x(S)` is the set of frequencies of `WF(S)` at `x`. This is the joint condition
`Distribution.NoZeroSumCovectors` for the family `S`, `T`, `U`. It implies that all the products in
the associative law are defined.

## The argument

Near a point of `Ω`, for a cutoff `φ` equal to one near the support of the test function `ψ`, both
`((S T) U) ψ` and `(S (T U)) ψ` are iterated integrals, in the two possible orders, of the function

`(η, ζ) ↦ S (φ e_η) T (ψ e_(-η-ζ)) U (φ e_ζ)`

on `E × E`, by the convolution formula for the localized Fourier transform of a product
(`Distribution.localFourier_product`). The three frequencies `η`, `-η-ζ`, `ζ` have zero sum and
vanish together only for `(η, ζ) = 0`, so under the joint condition this function is integrable
(`Distribution.NoZeroSumCovectors.exists_mem_nhds_forall_integrable`), and Fubini's theorem applies.

## Main declarations

* `Distribution.NoZeroSumCovectors.noOppositeCovectorsOn_product_left`,
  `Distribution.NoZeroSumCovectors.noOppositeCovectorsOn_product_right`: under the joint condition
  for `S`, `T`, `U`, the products `(S T) U` and `S (T U)` are defined.
* `Distribution.product_assoc`: associativity of the product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set).
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace MeasureTheory TestFunction
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-! ### The products of three distributions -/

section Triple

variable {S T U : 𝓓'(Ω, ℂ)}

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectorsOn_left (h : NoZeroSumCovectors ![S, T, U])
    (x : E) : NoOppositeCovectorsOn S T {x} :=
  h.noOppositeCovectorsOn (i := 0) (j := 1) (by decide) x

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `T U` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectorsOn_right (h : NoZeroSumCovectors ![S, T, U])
    (x : E) : NoOppositeCovectorsOn T U {x} :=
  h.noOppositeCovectorsOn (i := 1) (j := 2) (by decide) x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` can be multiplied
by `U`: the frequencies of `WF(S T)` are sums of those of `WF(S)` and `WF(T)`. -/
theorem NoZeroSumCovectors.noOppositeCovectorsOn_product_left
    (h : NoZeroSumCovectors ![S, T, U]) (x : E) :
    NoOppositeCovectorsOn (S.product T h.noOppositeCovectorsOn_left) U {x} := by
  refine noOppositeCovectorsOn_singleton_iff.2 fun ζ hζ hU ↦ ?_
  obtain ⟨ξ, hξ, η, hη, rfl⟩ := waveFrontSet_product_subset _ hζ
  have h0 := noZeroSumCovectors_iff.1 h x ![ξ, η, -(ξ + η)] (fun i ↦ by
    fin_cases i
    exacts [hξ, hη, Or.inr hU]) (by simp [Fin.sum_univ_three])
  exact (mem_waveFrontSet_iff.1 hU).2.1 (congrFun h0 2)

/-- If `S`, `T` and `U` have no covectors with zero sum, then `S` can be multiplied by the product
`T U`. -/
theorem NoZeroSumCovectors.noOppositeCovectorsOn_product_right
    (h : NoZeroSumCovectors ![S, T, U]) (x : E) :
    NoOppositeCovectorsOn S (T.product U h.noOppositeCovectorsOn_right) {x} := by
  refine noOppositeCovectorsOn_singleton_iff.2 fun ζ hS hζ ↦ ?_
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset _ hζ
  have h0 := noZeroSumCovectors_iff.1 h x ![ζ, ξ, η] (fun i ↦ by
    fin_cases i
    exacts [Or.inr hS, hξ, hη]) (by
      simp [Fin.sum_univ_three, add_assoc, show ξ + η = -ζ from hξη])
  exact (mem_waveFrontSet_iff.1 hS).2.1 (congrFun h0 0)

end Triple

/-! ### Associativity -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S T U : 𝓓'(Ω, ℂ)}

/-- Under the joint condition, `S (φ e_η) T (ψ e_(-η-ζ)) U (φ e_ζ)` is integrable in `(η, ζ)` when
the cutoffs `φ` and `ψ` are supported near a given point. -/
private theorem NoZeroSumCovectors.exists_mem_nhds_forall_integrable_triple
    (h : NoZeroSumCovectors ![S, T, U]) {x : E} (hx : x ∈ Ω) :
    ∃ W ∈ 𝓝 x, ∀ φ ψ : 𝓓(Ω, ℂ), tsupport φ ⊆ W → tsupport ψ ⊆ W →
      Integrable (fun p : E × E ↦ S.localFourier φ p.1 *
        (U.localFourier φ p.2 * T.localFourier ψ (-p.1 - p.2))) (volume.prod volume) := by
  obtain ⟨W, hW, hint⟩ := h.exists_mem_nhds_forall_integrable hx
    ![.fst ℝ E E, -.fst ℝ E E - .snd ℝ E E, .snd ℝ E E]
    (fun z ↦ by simp [Fin.sum_univ_three, sub_eq_add_neg])
    (fun z hz ↦ Prod.ext (by simpa using hz 0) (by simpa using hz 2)) (volume.prod volume)
  refine ⟨W, hW, fun φ ψ hφ hψ ↦ (hint ![φ, ψ, φ] fun i ↦ ?_).congr (ae_of_all _ fun p ↦ ?_)⟩
  · fin_cases i <;> assumption
  · simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.sub_apply,
      _root_.neg_apply]
    ring

/-- The value of `(S T) U` on a test function `ψ`, as an iterated integral with the frequency `ζ` of
`U` outside. -/
private theorem product_product_apply_eq_integral (hST : ∀ x, NoOppositeCovectorsOn S T {x})
    (hP : ∀ x, NoOppositeCovectorsOn (S.product T hST) U {x}) {φ : 𝓓(Ω, ℂ)}
    (hφST : NoOppositeCovectorsOn S T (tsupport φ))
    (hφP : NoOppositeCovectorsOn (S.product T hST) U (tsupport φ)) {ψ : 𝓓(Ω, ℝ)}
    (hφψ : (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1) :
    (S.product T hST).product U hP ψ = ∫ ζ, ∫ η, S.localFourier φ η *
      (U.localFourier φ ζ * T.localFourier (postcompCLM (𝕜 := ℝ) ofRealCLM ψ) (-η - ζ)) := by
  rw [← product_comm, product_apply_eq_integral _ hφP.symm hφψ]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [localFourier_product hST hφST
      (hφψ.filter_mono (nhdsSet_mono (tsupport_postcompCLM_subset (𝕜 := ℝ) _ ψ))),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [neg_sub_comm ζ η, mul_left_comm]

/-- The value of `S (T U)` on a test function `ψ`, as an iterated integral with the frequency `η` of
`S` outside. -/
private theorem product_apply_product_eq_integral (hTU : ∀ x, NoOppositeCovectorsOn T U {x})
    (hP : ∀ x, NoOppositeCovectorsOn S (T.product U hTU) {x}) {φ : 𝓓(Ω, ℂ)}
    (hφTU : NoOppositeCovectorsOn T U (tsupport φ))
    (hφP : NoOppositeCovectorsOn S (T.product U hTU) (tsupport φ)) {ψ : 𝓓(Ω, ℝ)}
    (hφψ : (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1) :
    S.product (T.product U hTU) hP ψ = ∫ η, ∫ ζ, S.localFourier φ η *
      (U.localFourier φ ζ * T.localFourier (postcompCLM (𝕜 := ℝ) ofRealCLM ψ) (-η - ζ)) := by
  rw [product_apply_eq_integral _ hφP hφψ]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [← product_comm hTU, localFourier_product (fun x ↦ (hTU x).symm) hφTU.symm
      (hφψ.filter_mono (nhdsSet_mono (tsupport_postcompCLM_subset (𝕜 := ℝ) _ ψ))),
    ← integral_const_mul]

/-- **The product of distributions is associative.** Suppose that `S`, `T` and `U` have no covectors
with zero sum: `ξ + η + ζ = 0`, with each of `ξ`, `η`, `ζ` either `0` or a frequency of the wave
front set of `S`, `T`, `U` at the same point, only for `ξ = η = ζ = 0`. Then `(S T) U = S (T U)`.
Hörmander's condition for each of the four products involved does not suffice: on the line
`(pv (1 / x) · x) · δ₀ = δ₀`, while `pv (1 / x) · (x · δ₀) = 0`. -/
theorem product_assoc (h : NoZeroSumCovectors ![S, T, U]) :
    (S.product T h.noOppositeCovectorsOn_left).product U h.noOppositeCovectorsOn_product_left =
      S.product (T.product U h.noOppositeCovectorsOn_right)
        h.noOppositeCovectorsOn_product_right := by
  have hzero := AddMonoidHom.eq_zero_of_locally_vanishing
    (AddMonoidHom.ofClass ((S.product T h.noOppositeCovectorsOn_left).product U
        h.noOppositeCovectorsOn_product_left) -
      AddMonoidHom.ofClass (S.product (T.product U h.noOppositeCovectorsOn_right)
        h.noOppositeCovectorsOn_product_right)) fun x hx ↦ ?_
  · ext ψ
    simpa [sub_eq_zero] using DFunLike.congr_fun hzero ψ
  -- Near `x` all wave front conditions hold over the support of one cutoff `φ`, and the double
  -- integral converges absolutely.
  obtain ⟨W, hW, hint⟩ := h.exists_mem_nhds_forall_integrable_triple hx
  obtain ⟨W₁, hW₁, h₁⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h.noOppositeCovectorsOn_left x))
  obtain ⟨W₂, hW₂, h₂⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h.noOppositeCovectorsOn_right x))
  obtain ⟨W₃, hW₃, h₃⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h.noOppositeCovectorsOn_product_left x))
  obtain ⟨W₄, hW₄, h₄⟩ := exists_mem_nhds_noOppositeCovectorsOn hx
    (noOppositeCovectorsOn_singleton_iff.1 (h.noOppositeCovectorsOn_product_right x))
  obtain ⟨φ, V, hV, hxV, hφV, hφW⟩ := exists_eqOn_one_tsupport_subset (𝕜 := ℂ) (n := ⊤)
    (inter_mem hW (inter_mem (inter_mem hW₁ hW₂) (inter_mem hW₃ hW₄))) hx
  refine ⟨V, hV, hxV, fun ψ hψ ↦ ?_⟩
  have hφψ : (φ : E → ℂ) =ᶠ[𝓝ˢ (tsupport ψ)] 1 :=
    hφV.eventuallyEq_of_mem (hV.mem_nhdsSet.2 hψ)
  have hψW : tsupport (postcompCLM (𝕜 := ℝ) ofRealCLM ψ : 𝓓(Ω, ℂ)) ⊆ W :=
    (tsupport_postcompCLM_subset (𝕜 := ℝ) _ ψ).trans fun y hy ↦ (hφW (subset_tsupport _ (by
      simp [show φ y = 1 from hφψ.self_of_nhdsSet hy]))).1
  -- The two sides are the two iterated integrals of one integrable function.
  have hLR : (S.product T h.noOppositeCovectorsOn_left).product U
        h.noOppositeCovectorsOn_product_left ψ =
      S.product (T.product U h.noOppositeCovectorsOn_right)
        h.noOppositeCovectorsOn_product_right ψ := by
    rw [product_product_apply_eq_integral _ _ (h₁.mono (hφW.trans fun _ hy ↦ hy.2.1.1))
        (h₃.mono (hφW.trans fun _ hy ↦ hy.2.2.1)) hφψ,
      product_apply_product_eq_integral _ _ (h₂.mono (hφW.trans fun _ hy ↦ hy.2.1.2))
        (h₄.mono (hφW.trans fun _ hy ↦ hy.2.2.2)) hφψ]
    exact (integral_integral_swap (hint _ _ (hφW.trans inter_subset_left) hψW)).symm
  simpa [sub_eq_zero] using hLR

end Distribution
