/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Differential
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.OperatorParametrix
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential

/-!
# The local right parametrix of an operator of Laplace type minus a spectral parameter

Let `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` on `ℝⁿ` with smooth
coefficients, of Laplace type on an open set `U` only: at every `x ∈ U` its principal symbol is
`q(x, ξ) • id` with `q(x, ξ) ≥ μ ‖ξ‖²` and `μ > 0`. This is how an operator of Laplace type on a
manifold reads in a chart: its coefficients are defined on the chart target, and ellipticity holds
with a uniform constant only on compact subsets of it. The parameter-dependent calculus needs more:
the right parametrix `Bₙ(z)` of `P - z` (`TauCeti.ParameterSymbol.rightParametrix`) is defined for
a symbol elliptic with parameter at every position, and
`TauCeti.ParameterSymbol.exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter` gives that
ellipticity only when the principal symbol is positive at every `x ∈ ℝⁿ` and the coefficients of
order at most `1` are bounded on `ℝⁿ`.

This file removes those global hypotheses near a compact set `K ⊆ U`. Let `χ` be a smooth cutoff
with values in `[0, 1]`, equal to `1` near `K` and compactly supported in `U`. The operator

`P_χ = χ P - (1 - χ) Δ`,

the blend of `P` with the flat Laplacian `-Δ = -∑ⱼ ∂ⱼ²`, has principal symbol
`(χ q + (1 - χ) ‖ξ‖²) • id ≥ min μ 1 ‖ξ‖²` at every position and lower order coefficients `χ bᵢ`
bounded on `ℝⁿ`, and it agrees with `P` near `K`. So for every `c < 1` there is `R` such that on
every open set `Λ` of spectral parameters with `Re z ≤ c ‖z‖` and `R ≤ ‖z‖` the symbol `a` of
`P_χ - z` is elliptic with parameter, is a polynomial of degree `2` in the frequency, equals the
symbol `p(x, ξ) - z` of `P - z` near `K`, and quantizes to `P - z` on Schwartz functions supported
in `K` (`TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`).

The right parametrix of `a` then inverts `P - z` near `K` up to a remainder of order `-N` bounded
uniformly in `z`: for cutoffs `φ`, `ψ` with `ψ` compactly supported in `U` and equal to `1` near
the support of `φ`, there are symbols `T(z)` of order `-N`, vanishing outside the support of `ψ`,
with every seminorm bounded uniformly in `z ∈ Λ`, such that for every Schwartz function `u`

`(P - z) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u`

(`TauCeti.ParameterSymbol.exists_rightParametrix_eq_add_of_laplaceType`), and the operators
`Op(T(z)) : H^s → H^{s + N}` are bounded uniformly in `z ∈ Λ`
(`ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType`).
These identities only involve `P` near the support of `ψ`, so they apply to the reading of an
operator of Laplace type on a manifold in each chart of a finite atlas, with `φ` running over a
partition of unity subordinate to it. The intended use, not made here, is to sum them over such an
atlas into a right parametrix of the operator minus `z` with a remainder bounded uniformly in `z`,
the input to the comparison of the resolvent with the parametrix in Seeley's construction of the
complex powers.

## Main results

* `TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`: a symbol
  elliptic with parameter which is the symbol of `P - z` near `K`.
* `TauCeti.ParameterSymbol.exists_rightParametrix_eq_add_of_laplaceType`: the local right
  parametrix of `P - z` with a cutoff on the input.
* `ParameterSymbol.exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType`:
  its remainder operators are bounded `H^s → H^{s + N}` uniformly in `z`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9 and §11.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Filter Finset TopologicalSpace
open scoped ContDiff Topology SchwartzMap LineDeriv RealInnerProductSpace

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} {k : ι → ℕ}

/-! ### Blending with the flat Laplacian -/

/-- The orders of the summands of the blend `χ P - (1 - χ) Δ`: those of `P`, and `2` for the `n`
summands `-(1 - χ) ∂ⱼ²` of the flat Laplacian. -/
private abbrev blendOrder (n : ℕ) (k : ι → ℕ) : ι ⊕ Fin n → ℕ :=
  Sum.elim k fun _ => 2

/-- The derivative directions of the summands of the blend `χ P - (1 - χ) Δ`. -/
private def blendDirection (v : ∀ i, Fin (k i) → CoordinateSpace n) :
    ∀ i : ι ⊕ Fin n, Fin (blendOrder n k i) → CoordinateSpace n
  | .inl i => v i
  | .inr j => fun _ => EuclideanSpace.single j 1

/-- The coefficients of the summands of the blend `χ P - (1 - χ) Δ`. -/
private def blendCoeff (χ : CoordinateSpace n → ℝ) (b : ι → CoordinateSpace n → V →L[ℂ] V) :
    ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V :=
  Sum.elim (fun i x => (χ x : ℂ) • b i x)
    fun _ x => -(((1 - χ x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)

/-- The symbol of the blend `χ P - (1 - χ) Δ` is `χ(x) p(x, ξ) + (1 - χ(x)) ‖ξ‖²`. -/
private theorem differentialSymbol_blend (χ : CoordinateSpace n → ℝ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (x ξ : CoordinateSpace n) :
    differentialSymbol (s.disjSum univ) (blendDirection v) (blendCoeff χ b) (x, ξ) =
      (χ x : ℂ) • differentialSymbol s v b (x, ξ) +
        (((1 - χ x) * ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [differentialSymbol_def, sum_disjSum, differentialSymbol_def, smul_sum,
    EuclideanSpace.real_norm_sq_eq, mul_sum, Complex.ofReal_sum, sum_smul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [blendDirection, blendCoeff, Sum.elim_inl]
    exact smul_comm _ _ _
  · refine sum_congr rfl fun j _ => ?_
    simp only [blendDirection]
    rw [prod_const, card_fin]
    simp only [blendOrder, blendCoeff, Sum.elim_inr, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast
    linear_combination (-(1 - (χ x : ℂ)) * (ξ j : ℂ) ^ 2) * Complex.I_sq

/-- The top-order summands of the blend are those of `P` and the flat Laplacian. -/
private theorem filter_disjSum_blendOrder (s : Finset ι) :
    {i ∈ s.disjSum (univ : Finset (Fin n)) | blendOrder n k i = 2} =
      ({i ∈ s | k i = 2}).disjSum univ := by
  ext (i | j) <;> simp

section Blend

variable {s : Finset ι} {v : ∀ i, Fin (k i) → CoordinateSpace n}
  {b : ι → CoordinateSpace n → V →L[ℂ] V} {χ : CoordinateSpace n → ℝ}

/-- The coefficients of the blend are smooth. -/
private theorem contDiff_blendCoeff (hχ : ContDiff ℝ ∞ χ) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) :
    ∀ i ∈ s.disjSum (univ : Finset (Fin n)), ContDiff ℝ ∞ (blendCoeff χ b i) := by
  rintro (i | j) hi
  · exact (Complex.ofRealCLM.contDiff.comp hχ).smul (hb i (inl_mem_disjSum.1 hi))
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ)).smul contDiff_const).neg

/-- The summands of the blend have order at most `2`. -/
private theorem blendOrder_le (hk : ∀ i ∈ s, k i ≤ 2) :
    ∀ i ∈ s.disjSum (univ : Finset (Fin n)), blendOrder n k i ≤ 2 := by
  rintro (i | j) hi
  exacts [hk i (inl_mem_disjSum.1 hi), le_rfl]

/-- For a cutoff `χ` with values in `[0, 1]` supported in `U`, the blend `χ P - (1 - χ) Δ` of an
operator `P` of Laplace type on `U` with constant `μ` is of Laplace type at every position, with
constant `min μ 1`. -/
private theorem exists_differentialSymbol_blend_eq_smul {U : Set (CoordinateSpace n)} {μ : ℝ}
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχU : tsupport χ ⊆ U)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    (x ξ : CoordinateSpace n) : ∃ q : ℝ, min μ 1 * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s.disjSum univ | blendOrder n k i = 2} (blendDirection v)
        (blendCoeff χ b) (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [filter_disjSum_blendOrder, differentialSymbol_blend]
  by_cases hx : χ x = 0
  · exact ⟨‖ξ‖ ^ 2, mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _), by simp [hx]⟩
  obtain ⟨q, hq, hpq⟩ := hprin x (hχU (subset_tsupport _ hx)) ξ
  refine ⟨χ x * q + (1 - χ x) * ‖ξ‖ ^ 2, ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hq (hχ01 x).1
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left μ 1) (sq_nonneg ‖ξ‖)
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right μ 1) (sq_nonneg ‖ξ‖)
    nlinarith [(hχ01 x).1, (hχ01 x).2]
  · rw [hpq, smul_smul, ← add_smul]
    push_cast
    ring_nf

/-- The symbol of the blend minus `z` is a polynomial of degree `2` in the frequency: its frequency
derivatives of order `3` vanish. -/
private theorem coordinateDeriv_blend_sub_spectralParameter_eq_zero {Λ : Opens ℂ}
    (hb' : ∀ i ∈ s.disjSum (univ : Finset (Fin n)), ContDiff ℝ ∞ (blendCoeff χ b i))
    (hk' : ∀ i ∈ s.disjSum (univ : Finset (Fin n)), blendOrder n k i ≤ 2) (x : CoordinateSpace n)
    {z : ℂ} (hz : z ∈ Λ) {w : List (Fin n)} (hw : w.length = 3) :
    coordinateDeriv w (fun η => (ofDifferentialSymbol 2 (s.disjSum univ) (blendDirection v)
      (blendCoeff χ b) hb' hk' - spectralParameter V : ParameterSymbol n Λ V V 2).coefficient
        ((x, η), z)) = 0 := by
  have hslice : (fun η => (ofDifferentialSymbol 2 (s.disjSum univ) (blendDirection v)
      (blendCoeff χ b) hb' hk' - spectralParameter V : ParameterSymbol n Λ V V 2).coefficient
        ((x, η), z)) = (fun η => differentialSymbol (s.disjSum univ) (blendDirection v)
          (blendCoeff χ b) (x, η)) + fun _ => -(z • ContinuousLinearMap.id ℂ V) := by
    funext η
    simp [hz, sub_eq_add_neg]
  have hsmooth : ContDiff ℝ ∞ fun η => differentialSymbol (s.disjSum univ) (blendDirection v)
      (blendCoeff χ b) (x, η) :=
    (contDiff_differentialSymbol _ _ hb').comp (contDiff_const.prodMk contDiff_id)
  rw [hslice, coordinateDeriv_add w (hsmooth.of_le (by exact_mod_cast le_top)) contDiff_const,
    coordinateDeriv_const _ (List.ne_nil_of_length_pos (by omega)), add_zero]
  funext η
  simpa [mixedDeriv_def] using mixedDeriv_nil_differentialSymbol_eq_zero (blendDirection v)
    (blendCoeff χ b) (β := w) (fun i hi => (hk' i hi).trans_lt (by omega)) x η

/-- On Schwartz functions supported in a set `K` where `χ = 1`, the blend minus `z` quantizes to
`P - z`: near `K` the blend is `P`, and away from `K` the input vanishes with all its
derivatives. -/
private theorem quantizeSchwartzValue_blend_sub_spectralParameter [CompleteSpace V] {Λ : Opens ℂ}
    (hb' : ∀ i ∈ s.disjSum (univ : Finset (Fin n)), ContDiff ℝ ∞ (blendCoeff χ b i))
    (hk' : ∀ i ∈ s.disjSum (univ : Finset (Fin n)), blendOrder n k i ≤ 2)
    {K : Set (CoordinateSpace n)} (hχK : ∀ x ∈ K, χ x = 1) {z : ℂ} (hz : z ∈ Λ)
    {u : 𝓢(CoordinateSpace n, V)} (hu : tsupport u ⊆ K) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((ofDifferentialSymbol 2 (s.disjSum univ) (blendDirection v)
      (blendCoeff χ b) hb' hk' - spectralParameter V : ParameterSymbol n Λ V V 2).toSymbol
        z).coefficient u x = ∑ i ∈ s, b i x (∂^{v i} u x) - z • u x := by
  have hP : quantizeSchwartzValue ((ofDifferentialSymbol 2 (s.disjSum univ) (blendDirection v)
      (blendCoeff χ b) hb' hk' : ParameterSymbol n Λ V V 2).toSymbol z).coefficient u x =
      ∑ i ∈ s.disjSum univ, blendCoeff χ b i x (∂^{blendDirection v i} u x) := by
    rw [quantizeSchwartzValue_congr_left (b := differentialSymbol (s.disjSum univ)
      (blendDirection v) (blendCoeff χ b)) (fun ξ => by simp [hz]),
      quantizeSchwartzValue_differentialSymbol]
  have hz' : quantizeSchwartzValue ((spectralParameter V : ParameterSymbol n Λ V V 2).toSymbol
      z).coefficient u x = z • u x := by
    rw [quantizeSchwartzValue_congr_left (b := fun p => (fun _ => z • ContinuousLinearMap.id ℂ V)
      p.1) (fun ξ => by simp [hz])]
    simpa using TauCeti.quantizeSchwartzValue_comp_fst (W := V)
      (fun _ => z • ContinuousLinearMap.id ℂ V) u x
  rw [toSymbol_sub, Symbol.coefficient_sub, Symbol.quantizeSchwartzValue_coefficient_sub, hP, hz',
    sum_disjSum]
  congr 1
  by_cases hx : x ∈ K
  · rw [sum_eq_zero (s := univ) fun j _ => by simp [blendCoeff, hχK x hx], add_zero]
    exact sum_congr rfl fun i _ => by simp [blendCoeff, hχK x hx, blendDirection]
  · have hux {l : ℕ} (w : Fin l → CoordinateSpace n) : (∂^{w} u) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hx (hu (SchwartzMap.tsupport_iteratedLineDerivOp_subset w u h))
    have h₁ : ∑ i ∈ s, blendCoeff χ b (.inl i) x (∂^{blendDirection v (.inl i)} u x) = 0 :=
      sum_eq_zero fun i _ => by rw [hux, map_zero]
    have h₂ : ∑ j, blendCoeff χ b (.inr j) x (∂^{blendDirection v (.inr j)} u x) = 0 :=
      sum_eq_zero fun j _ => by rw [hux, map_zero]
    have h₃ : ∑ i ∈ s, b i x (∂^{v i} u x) = 0 := sum_eq_zero fun i _ => by rw [hux, map_zero]
    rw [h₁, h₂, h₃, add_zero]

end Blend

/-! ### The local right parametrix -/

/-- **A symbol elliptic with parameter which is the symbol of `P - z` near a compact set.** Let
`P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` with smooth coefficients which
is of Laplace type on an open set `U`: at every `x ∈ U` its principal symbol is `q(x, ξ) • id` with
`q(x, ξ) ≥ μ ‖ξ‖²` and `μ > 0`. Let `K ⊆ U` be compact and `c < 1`. Then there is `R` such that on
every open set `Λ` of spectral parameters with `Re z ≤ c ‖z‖` and `R ≤ ‖z‖` there is a symbol `a`
of order `2` which is

* elliptic with parameter,
* a polynomial of degree `2` in the frequency: its frequency derivatives of order `3` vanish,
* equal to the symbol `p(x, ξ) - z` of `P - z` at the positions `x` near `K`, and
* quantized to `P - z` on the Schwartz functions supported in `K`.

The symbol is that of `χ P - (1 - χ) Δ - z` for a cutoff `χ` equal to `1` near `K` and supported in
`U`. Unlike `TauCeti.ParameterSymbol.exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter`,
no hypothesis on `P` outside `U` is needed, as for the reading of an operator on a manifold in a
chart. -/
theorem exists_isElliptic_eq_sub_spectralParameter_of_laplaceType [CompleteSpace V]
    (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] V) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hk : ∀ i ∈ s, k i ≤ 2) {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ a : ParameterSymbol n Λ V V 2, a.IsElliptic ∧
        (∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = 3 →
          coordinateDeriv w (fun η => a.coefficient ((x, η), z)) = 0) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        ∀ z ∈ Λ, ∀ u : 𝓢(CoordinateSpace n, V), tsupport u ⊆ K → ∀ x,
          quantizeSchwartzValue (a.toSymbol z).coefficient u x =
            ∑ i ∈ s, b i x (∂^{v i} u x) - z • u x := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hb' := contDiff_blendCoeff (n := n) hχ hb
  have hk' := blendOrder_le (n := n) hk
  -- The coefficients `χ bᵢ` of order at most `1` are compactly supported, hence bounded.
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖∑ i ∈ s, ‖(χ x : ℂ) • b i x‖‖ ≤ B := by
    refine Continuous.bounded_above_of_compact_support (continuous_finsetSum _ fun i hi =>
      ((Complex.continuous_ofReal.comp hχ.continuous).smul (hb i hi).continuous).norm)
      (hχc.mono fun x hx => ?_)
    contrapose hx
    simp [Function.notMem_support.1 hx]
  have hlow : ∀ i ∈ s.disjSum (univ : Finset (Fin n)), blendOrder n k i < 2 →
      ∀ x, ‖blendCoeff χ b i x‖ ≤ B := by
    rintro (i | j) hi hlt x
    · refine le_trans ?_ ((Real.le_norm_self _).trans (hB x))
      exact single_le_sum (f := fun i => ‖(χ x : ℂ) • b i x‖) (fun _ _ => norm_nonneg _)
        (inl_mem_disjSum.1 hi)
    · exact absurd hlt (lt_irrefl 2)
  obtain ⟨R, hR⟩ := exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter
    (s.disjSum univ) (blendDirection v) (blendCoeff χ b) hb' hk' (lt_min hμ one_pos) hc
    (exists_differentialSymbol_blend_eq_smul (fun x => hχr ⟨x, rfl⟩) hχU hprin) hlow
  refine ⟨R, fun Λ hΛ => ⟨ofDifferentialSymbol 2 (s.disjSum univ) (blendDirection v)
    (blendCoeff χ b) hb' hk' - spectralParameter V, hR Λ hΛ,
    fun x z hz w hw => coordinateDeriv_blend_sub_spectralParameter_eq_zero hb' hk' x hz hw, ?_,
    fun z hz u hu x => quantizeSchwartzValue_blend_sub_spectralParameter hb' hk'
      (fun x hx => (hχ1 x hx).self_of_nhds) hz hu x⟩⟩
  -- Near `K` the cutoff is `1`, so the blend is `P`.
  filter_upwards [eventually_nhdsSet_iff_forall.2 hχ1] with x hx ξ z hz
  simp [hz, differentialSymbol_blend, hx]

/-- The quantization of a symbol `ψ(x) B(x, ξ, z)` vanishes outside the support of `ψ`. -/
private theorem quantizeSchwartzValue_toSymbol_ofSpatial_comp_eq_zero {Λ : Opens ℂ} {m : ℝ}
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (B : ParameterSymbol n Λ V V m) (z : ℂ)
    (f : 𝓢(CoordinateSpace n, V)) {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) :
    quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
      (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient f x = 0 := by
  rw [quantizeSchwartzValue_congr_left (b := 0) (fun ξ => ?_), quantizeSchwartzValue_zero_left]
  by_cases hz : z ∈ Λ
  · simp [hz, image_eq_zero_of_notMem_tsupport hx]
  · rw [Pi.zero_apply, coefficient_toSymbol, coefficient_comp,
      B.coefficient_of_notMem ((x, ξ), z) hz, ContinuousLinearMap.comp_zero]

/-- The output `ψ · Op(B(z)) f` of a cut-off parametrix is supported in the support of `ψ`. -/
private theorem tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp {Λ : Opens ℂ} {m : ℝ}
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (B : ParameterSymbol n Λ V V m) (z : ℂ)
    {f w : 𝓢(CoordinateSpace n, V)}
    (hw : ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
      (hψ.smul contDiff_const)).comp B).toSymbol z).coefficient f) :
    tsupport w ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by_contra fun h => hx (by
    rw [hw, quantizeSchwartzValue_toSymbol_ofSpatial_comp_eq_zero hψ B z f h]))
    (isClosed_tsupport ψ)

variable [CompleteSpace V]

/-- **The local right parametrix of an operator of Laplace type minus a spectral parameter.** Let
`P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` with smooth coefficients which
is of Laplace type on an open set `U`, with principal symbol `q(x, ξ) • id`, `q(x, ξ) ≥ μ ‖ξ‖²`,
at every `x ∈ U`. Let `φ`, `ψ` be compactly supported smooth functions with `ψ` supported in `U`
and equal to `1` near the support of `φ`, let `c < 1` and `N ≠ 0`. Then there is `R` such that on
every open set `Λ` of spectral parameters with `Re z ≤ c ‖z‖` and `R ≤ ‖z‖` there are

* a symbol `a` elliptic with parameter, equal to the symbol `p(x, ξ) - z` of `P - z` near the
  support of `ψ`, whose truncated right parametrix is `Bₙ = a.rightParametrix ha N`, and
* symbols `T(z)` of order `-N`, vanishing outside the support of `ψ`, with every seminorm bounded
  uniformly in `z ∈ Λ`,

such that `(P - z) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u` for every Schwartz function `u`:
if `f = φ u` and `w = ψ · Op(Bₙ(z)) f`, then

`∑ i ∈ s, bᵢ(x) (∂^{vᵢ} w)(x) - z w(x) = f(x) + Op(T(z)) u (x)`.

This is `TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_rightParametrix_eq_add` for the symbol
of `TauCeti.ParameterSymbol.exists_isElliptic_eq_sub_spectralParameter_of_laplaceType`, with `P`
in place of the quantization of that symbol. -/
theorem exists_rightParametrix_eq_add_of_laplaceType (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ParameterSymbol n Λ V V 2) (ha : a.IsElliptic) (T : ℂ → Symbol n V V (-N)),
        (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
        (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
        ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
          ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient f →
          ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
            f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨R, hR⟩ := exists_isElliptic_eq_sub_spectralParameter_of_laplaceType s v b hb hk hU
    hψc.isCompact hψU hμ hc hprin
  refine ⟨R, fun Λ hΛ => ?_⟩
  obtain ⟨a, ha, hd, ha_eq, hop⟩ := hR Λ hΛ
  obtain ⟨T, hTψ, hTb, hT⟩ :=
    exists_quantizeSchwartzValue_rightParametrix_eq_add ha hN hd hφ hφc hψ hψc hφψ
  refine ⟨a, ha, T, ha_eq, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  rw [← hop z hz w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

/-- **The local right parametrix of an operator of Laplace type minus a spectral parameter, on
Sobolev spaces.** In the identity `(P - z) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u` of
`TauCeti.ParameterSymbol.exists_rightParametrix_eq_add_of_laplaceType`, the remainder symbols
`T(z)`, which vanish outside the support of `ψ` and have seminorms bounded uniformly in `z ∈ Λ`,
also give operators `Op(T(z)) : H^r → H^{r + N}` bounded uniformly in `z ∈ Λ`, for every `r`. -/
theorem exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {μ c : ℝ} (hμ : 0 < μ) (hc : c < 1)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ R : ℝ, ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ R ≤ ‖z‖) →
      ∃ (a : ParameterSymbol n Λ V V 2) (ha : a.IsElliptic) (T : ℂ → Symbol n V V (-N)),
        (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
          differentialSymbol s v b (x, ξ) - z • ContinuousLinearMap.id ℂ V) ∧
        (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
        (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
        (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
          ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
        ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
          ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)).comp (a.rightParametrix ha N)).toSymbol z).coefficient f →
          ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
            f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨R, hR⟩ := exists_isElliptic_eq_sub_spectralParameter_of_laplaceType s v b hb hk hU
    hψc.isCompact hψU hμ hc hprin
  refine ⟨R, fun Λ hΛ => ?_⟩
  obtain ⟨a, ha, hd, ha_eq, hop⟩ := hR Λ hΛ
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ :=
    exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add ha hN hd hφ hφc hψ hψc hφψ
  refine ⟨a, ha, T, ha_eq, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  rw [← hop z hz w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end ParameterSymbol

end TauCeti
