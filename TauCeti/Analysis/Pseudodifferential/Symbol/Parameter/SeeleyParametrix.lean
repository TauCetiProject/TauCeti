/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.LaplaceType
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.LocalParametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.OperatorParametrix

/-!
# Seeley's resolvent parametrix as an operator

Let `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` on `ℝⁿ` of Laplace type:
its principal symbol is `q(x, ξ) • id` with `q` real and `q(x, ξ) ≥ μ ‖ξ‖²`, `μ > 0`. Seeley's
construction of the complex powers `P ^ (-σ)` integrates a parametrix of the resolvent
`(P - z)⁻¹` along the closed negative real axis, `z = 0` included. The symbol `q(x, ξ) - z` is not
elliptic with parameter at `(ξ, z) = (0, 0)`, so the parametrix is built from the corrected leading
symbol `q(x, ξ) - z + ψ(ξ, z)`, with a smoothing cutoff `ψ` at the origin
(`TauCeti.ParameterSymbol.originCutoff`). Its terms are those of the formal right inverse of the
cut-off expansion of `P - z` (`TauCeti.ParameterSymbol.cutoffExpansion`), and their sums
`Bₙ = ∑_{j < N} qⱼ` (`TauCeti.ParameterSymbol.expansionRightParametrix`) invert the symbol of
`P - z` from the right up to a symbol `r` of order `-N`, at every spectral parameter of a set `Λ`
on which the corrected leading symbol is elliptic with parameter
(`exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add` in the
namespace `TauCeti.ParameterSymbol`). For an operator of Laplace type such sets include
neighbourhoods of the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`).

This file turns that symbol identity into identities of operators on Schwartz functions, with
remainders controlled uniformly in `z ∈ Λ`, including near `z = 0`. They are the operator form of
the parametrix needed to compare the quantization of Seeley's symbol of `P ^ (-σ)`
(`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`) with the
power of a realization of `P`.

* **A cutoff on the output.** Let `ψ`, `ψ₁` be smooth functions of the position, `ψ₁` compactly
  supported and equal to `1` near the support of `ψ`. For every spectral parameter `z ∈ Λ` and
  every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(z)) u`,

  `ψ · (P - z) w = ψ · u + Op(ψ r(z)) u`

  (`exists_smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add` in the
  namespace `TauCeti.ParameterSymbol`). For compactly supported `ψ` the remainder operators
  `Op(ψ r(z)) : H^s → H^s` have norms at most `C (1 + ‖z‖ ^ (1 / 2)) ^ (-N)` uniformly in
  `z ∈ Λ` (`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`): they are
  bounded near `z = 0` and decay at infinity.
* **A cutoff on the input.** Let `φ`, `ψ` be compactly supported smooth functions of the position,
  `ψ = 1` near the support of `φ`. There are symbols `T(z)` of order `-N`, vanishing outside the
  support of `ψ`, with seminorms bounded uniformly in `z ∈ Λ`, such that for every Schwartz
  function `u`, with `f = φ · u` and `w = ψ · Op(Bₙ(z)) f`,

  `(P - z) w = f + Op(T(z)) u`

  (`exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add` in the namespace
  `TauCeti.ParameterSymbol`), and the operators `Op(T(z)) : H^r → H^{r + N}` are bounded uniformly
  in `z ∈ Λ`, for every `r`
  (`exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add` in the
  namespace `TauCeti.ParameterSymbol`). This form can be summed over a partition of unity `φᵢ`.
* **Laplace type on an open set only.** If `P` is of Laplace type only on an open set `U`, as is
  the reading of an operator of Laplace type on a manifold in a chart, the cutoff `ψ` is supported
  in `U` and Seeley's parametrix is that of an operator `P'` of Laplace type at every position with
  the symbol of `P` near the support of `ψ`, the blend of `P` with the flat Laplacian. The identity
  `(P - z) w = f + Op(T(z)) u` with a cutoff on the input then holds on every open set `Λ` in a half
  plane `Re z ≤ r₀`, `8 r₀ ≤ 1` and `4 r₀ ≤ min μ 1`, with the same uniform bounds
  (`exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType` in the
  namespace `TauCeti.ParameterSymbol`). It is the second identity for `P'`, since `P'` acts as `P`
  on functions supported in the support of `ψ`. Without the bounds on Sobolev spaces it holds for
  every complete normed space of values, such as `ℂ^ι` with its sup norm
  (`exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType` in the namespace
  `TauCeti.ParameterSymbol`).

The first two are instances of the operator identities of a right parametrix with parameter
(`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq` and
`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`), whose only
input is the symbol identity: the symbol of `P - z` is a polynomial of degree `2` in the frequency,
so its composition with `Bₙ` has exactly three terms, and it quantizes to `P - z`
(`quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter` in the namespace
`TauCeti.ParameterSymbol`).

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §§9–11.
-/

public section

open Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap LineDeriv

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : Opens ℂ} {ι : Type*} {k : ι → ℕ}

section Schwartz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (s : Finset ι)
  (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2)

/-- **Seeley's resolvent parametrix of `P - z` as an operator, with a cutoff on the output.** Let
`P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order at most `2` whose cut-off expansion
has a leading term elliptic with parameter on `Λ`, as for an operator of Laplace type on a
neighbourhood of the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and let `N : ℕ`. Then there is a
parameter-dependent symbol `r` of order `-N` such that, for all smooth `ψ`, `ψ₁` with `ψ₁`
compactly supported and equal to `1` near the support of `ψ`, every spectral parameter `z ∈ Λ`
and every Schwartz function `u`, with `w = ψ₁ · Op(Bₙ(z)) u` for the sum `Bₙ` of the first `N`
terms of Seeley's parametrix,

`ψ · (P - z) w = ψ · u + Op(ψ r(z)) u`.

This holds at `z = 0` too when `0 ∈ Λ`. For compactly supported `ψ` the remainder operators
`Op(ψ r(z))` are bounded on every `H^s` by `C (1 + ‖z‖ ^ (1 / 2)) ^ (-N)`, uniformly in `z ∈ Λ`
(`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`). -/
theorem exists_smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) (N : ℕ) :
    ∃ r : ParameterSymbol n Λ V V (-(N : ℝ)), ∀ {ψ ψ₁ : CoordinateSpace n → ℝ}
      (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁), HasCompactSupport ψ₁ →
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) → ∀ z ∈ Λ, ∀ u w : 𝓢(CoordinateSpace n, V),
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
          (hψ₁.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              u →
        ∀ x, (ψ x : ℂ) • (∑ i ∈ s, b i x (∂^{v i} w x) - z • w x) =
          (ψ x : ℂ) • u x + quantizeSchwartzValue
            (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
              r).toSymbol z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  refine ⟨r, fun hψ hψ₁ hψ₁c hψψ₁ z hz u w hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq
    (fun y z _ w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y z (List.ne_nil_of_length_pos (by omega))
        (fun i hi => (hk i hi).trans_lt (by omega))) hr hψ hψ₁ hψ₁c hψψ₁ hz u w hw x

/-- **Seeley's resolvent parametrix of `P - z` as an operator, with a cutoff on the input.** Let
`P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order at most `2` whose cut-off expansion
has a leading term elliptic with parameter on `Λ`, as for an operator of Laplace type on a
neighbourhood of the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and `N ≥ 1`. Let `φ`, `ψ` be
compactly supported smooth functions of the position, `ψ = 1` near the support of `φ`. Then there
are symbols `T(z)` of order `-N`, vanishing at the positions outside the support of `ψ`, with every
seminorm bounded uniformly in `z ∈ Λ`, such that for every spectral parameter `z ∈ Λ` and every
Schwartz function `u`, with `f = φ · u` and `w = ψ · Op(Bₙ(z)) f` for the sum `Bₙ` of the first
`N` terms of Seeley's parametrix,

`(P - z) w = f + Op(T(z)) u`.

This holds at `z = 0` too when `0 ∈ Λ`. -/
theorem exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) {N : ℕ} (hN : N ≠ 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n V V (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              f →
        ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
          f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  obtain ⟨T, hTψ, hTb, hT⟩ := exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hN
    (fun y z _ w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y z (List.ne_nil_of_length_pos (by omega))
        (fun i hi => (hk i hi).trans_lt (by omega))) hr hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact hT z hz u f w hf hw x

include hb hk in
/-- **Seeley's local resolvent parametrix of an operator of Laplace type on an open set, on
Schwartz functions.** Let `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order at most
`2` with smooth coefficients which is of Laplace type on an open set `U` only: at every `x ∈ U` its
principal symbol is `q(x, ξ) • id` with `q(x, ξ) ≥ μ ‖ξ‖²`, `μ > 0`. Let `φ`, `ψ` be compactly
supported smooth functions with `ψ` supported in `U` and equal to `1` near the support of `φ`.
Then there is an operator `P' = ∑ i ∈ s', b'ᵢ(x) ∂^{v'ᵢ}` of Laplace type at every position, with
principal symbol `q'(x, ξ) • id`, `q'(x, ξ) ≥ min μ 1 ‖ξ‖²`, and with the symbol of `P` near the
support of `ψ`, such that on every open set `Λ` of spectral parameters in a half plane `Re z ≤ r₀`
with `8 r₀ ≤ 1` and `4 r₀ ≤ min μ 1` the leading term of the cut-off expansion of `P' - z` is
elliptic with parameter, and for every `N ≥ 1` there are symbols `T(z)` of order `-N`, vanishing
outside the support of `ψ`, with seminorms bounded uniformly in `z ∈ Λ`, such that for every
Schwartz function `u`, with `f = φ · u` and `w = ψ · Op(Bₙ(z)) f` for the sum `Bₙ` of the first `N`
terms of Seeley's parametrix of `P' - z`,

`(P - z) w = f + Op(T(z)) u`.

This is `exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType` (in the
namespace `TauCeti.ParameterSymbol`) without its bounds on Sobolev spaces, for every complete
normed space `V`, such as `ℂ^ι`, the frame coefficients of the sections in the reading of an
operator between bundles in a frame. -/
theorem exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {μ : ℝ} (hμ : 0 < μ)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ (k' : ι ⊕ Fin n → ℕ) (s' : Finset (ι ⊕ Fin n)) (v' : ∀ i, Fin (k' i) → CoordinateSpace n)
      (b' : ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V) (hb' : ∀ i ∈ s', ContDiff ℝ ∞ (b' i))
      (hk' : ∀ i ∈ s', k' i ≤ 2) (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, min μ 1 * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {i ∈ s' | k' i = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = differentialSymbol s v b (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ min μ 1 → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n V V (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
              (hψ.smul contDiff_const)).comp (expansionRightParametrix
                (cutoffExpansion s' v' b' hb' hk') he N)).toSymbol
                  z).coefficient f →
            ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨k', s', v', b', q, -, hb', hk', hq, hpq, -, heq, hop⟩ :=
    exists_differentialSymbol_eq_smul_of_laplaceType s v b hb hk hU hψc.isCompact hψU hprin
  refine ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ => ?_⟩
  have he := isElliptic_cutoffExpansion_zero (Λ := Λ) _ v' b' hb' hk' (lt_min hμ one_pos) hq hpq
    h₁ h₂ hΛ
  refine ⟨he, fun {N} hN => ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ :=
    exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add _ v' b' hb' hk'
      he hN hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  -- `w` is supported in the support of `ψ`, where `P'` acts as `P`.
  rw [← hop w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end Schwartz

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2)

/-- **Seeley's resolvent parametrix of `P - z` as an operator, on Sobolev spaces.** In the identity
`(P - z) (ψ · Op(Bₙ(z)) (φ · u)) = φ · u + Op(T(z)) u` of
`exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add` (namespace
`TauCeti.ParameterSymbol`), the remainder symbols `T(z)`, which vanish outside the support of `ψ`
and have seminorms bounded uniformly in `z ∈ Λ`, also give operators `Op(T(z)) : H^r → H^{r + N}`
bounded uniformly in `z ∈ Λ`, for every `r`. When `Λ` is a neighbourhood of the closed negative
real axis, the bound is uniform down to `z = 0`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) {N : ℕ} (hN : N ≠ 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n V V (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
        ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
      ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              f →
        ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
          f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ := exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq hN
    (fun y z _ w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y z (List.ne_nil_of_length_pos (by omega))
        (fun i hi => (hk i hi).trans_lt (by omega))) hr hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact hT z hz u f w hf hw x

include hb hk in
/-- **Seeley's local resolvent parametrix of an operator of Laplace type on an open set.** Let
`P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order at most `2` with smooth
coefficients which is of Laplace type on an open set `U` only: at every `x ∈ U` its principal
symbol is `q(x, ξ) • id` with `q(x, ξ) ≥ μ ‖ξ‖²`, `μ > 0`, as for the reading of an operator of
Laplace type on a manifold in a chart. Let `φ`, `ψ` be compactly supported smooth functions with
`ψ` supported in `U` and equal to `1` near the support of `φ`. Then there is an
operator `P' = ∑ i ∈ s', b'ᵢ(x) ∂^{v'ᵢ}` of Laplace type at every position, with
principal symbol `q'(x, ξ) • id`, `q'(x, ξ) ≥ min μ 1 ‖ξ‖²`, and with the symbol of `P` near the
support of `ψ` (`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`), such
that Seeley's parametrix of `P' - z` inverts `P - z` near the support of `ψ`. On every open set
`Λ` of spectral parameters in a half plane `Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ min μ 1`, which
for `r₀ > 0` contains a neighbourhood of the closed negative real axis, `0` included, the leading
term of the cut-off expansion of `P' - z` is elliptic with parameter, and for every `N ≥ 1`
there are symbols `T(z)` of order `-N`, vanishing outside the support of `ψ`, with seminorms and
operator norms `H^r → H^{r + N}` bounded uniformly in `z ∈ Λ`, such that for every Schwartz
function `u`, with `f = φ · u` and `w = ψ · Op(Bₙ(z)) f` for the sum `Bₙ` of the first `N` terms of
Seeley's parametrix of `P' - z`,

`(P - z) w = f + Op(T(z)) u`.

The operator `P'` does not depend on `N`, so the same local Seeley parametrix serves every number
of terms.

Unlike the local right parametrix of the symbol of `P - z` itself
(`exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType` in the namespace
`TauCeti.ParameterSymbol`), which exists for large `‖z‖` in a sector, this holds uniformly down to
`z = 0`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {μ : ℝ} (hμ : 0 < μ)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ (k' : ι ⊕ Fin n → ℕ) (s' : Finset (ι ⊕ Fin n)) (v' : ∀ i, Fin (k' i) → CoordinateSpace n)
      (b' : ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V) (hb' : ∀ i ∈ s', ContDiff ℝ ∞ (b' i))
      (hk' : ∀ i ∈ s', k' i ≤ 2) (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, min μ 1 * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {i ∈ s' | k' i = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = differentialSymbol s v b (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ min μ 1 → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n V V (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
            ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
              (hψ.smul contDiff_const)).comp (expansionRightParametrix
                (cutoffExpansion s' v' b' hb' hk') he N)).toSymbol
                  z).coefficient f →
            ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨k', s', v', b', q, -, hb', hk', hq, hpq, -, heq, hop⟩ :=
    exists_differentialSymbol_eq_smul_of_laplaceType s v b hb hk hU hψc.isCompact hψU hprin
  refine ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ => ?_⟩
  have he := isElliptic_cutoffExpansion_zero (Λ := Λ) _ v' b' hb' hk' (lt_min hμ one_pos) hq hpq
    h₁ h₂ hΛ
  refine ⟨he, fun {N} hN => ?_⟩
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add _ v' b'
      hb' hk' he hN hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  -- `w` is supported in the support of `ψ`, where `P'` acts as `P`.
  rw [← hop w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end Sobolev

end ParameterSymbol

end TauCeti
