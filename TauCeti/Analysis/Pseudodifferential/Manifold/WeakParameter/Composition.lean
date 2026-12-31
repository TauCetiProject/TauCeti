/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
import TauCeti.Algebra.Module.LinearMap.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Composition
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Quantization

/-!
# Composition of weakly parametric pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ`, `n ≥ 1`, and `R` an open set of reciprocal spectral
parameters `r = 1 / λ`. This file shows that the weakly parametric pseudodifferential operators on
`M` (`TauCeti.weakParameterPseudodifferentialOperators`) are closed under composition: if the
families `(P(r))` and `(Q(r))` have frequency orders `m'` and `m` and the same anisotropy `d`, then
`(P(r) ∘ Q(r))` has frequency order `m' + m` and anisotropy `d`
(`TauCeti.comp_mem_weakParameterPseudodifferentialOperators`).

This is what the construction of the resolvent of an elliptic operator `P` of order `d` needs. A
right parametrix `G(r)` of `1 - r P` has frequency order `0`, and `r G(r)` has frequency order `-d`.
So the error `G(r) - r P G(r) - 1` is formed inside the calculus, and it has frequency order `0`
uniformly in `r`, although `r P` alone is not uniformly bounded in the calculus when `R` is
unbounded: the factor `r` is absorbed by the parametrix
(`TauCeti.sub_smul_comp_sub_id_mem_weakParameterPseudodifferentialOperators`). Likewise the powers
`(r G(r)) ^ k`, which approximate those of the resolvent up to sign, have frequency order `-k d`
(`TauCeti.pow_mem_weakParameterPseudodifferentialOperators`). On a compact manifold operators of
order less than `-n` are trace class, so traces are taken of these powers with `k d > n`.

## The proof

As for classical operators (`TauCeti.comp_mem_classicalPseudodifferentialOperators`), a chart
compression of `P(r) ∘ Q(r)` is a finite sum of compositions of a compression of `P(r)` with one of
`gᵢ Q(r)` in charts `Eᵢ`
(`TauCeti.IsUniformlyProperlySupported.exists_complexChartCompression_comp_eq_sum`). Since the
family `(Q(r))` is uniformly properly supported, the charts `Eᵢ`, the functions `gᵢ` and the cutoffs
do not depend on `r`. So in the chart `Eᵢ` there are weakly parameter-dependent symbols `aᵢ` and
`bᵢ` of the two factors, and the symbol of the compression of `P(r) ∘ Q(r)` is `∑ᵢ (aᵢ # bᵢ)(r)`,
with `aᵢ # bᵢ` weakly parameter-dependent of frequency order `m' + m`
(`TauCeti.WeakParameterSymbol.sharp`).

## Dimension zero

In dimension `0` the class is not closed under composition. A chart then contains at most one point,
so the definition says nothing about how the entries of `P(r)` between different points depend on
`r`.
On the space with two points, `P(r) = !![0, f(r); 0, 0]` belongs to the class for every function
`f : R → ℂ`, and so does the constant `Q = !![0, 0; 1, 0]`, but `P(r) Q = !![f(r), 0; 0, 0]` belongs
to it only if `f` is holomorphic and bounded. So the results of this file assume `n ≠ 0`.

## Main results

* `TauCeti.comp_mem_weakParameterPseudodifferentialOperators`: the composition of weakly parametric
  pseudodifferential operators of frequency orders `m'` and `m` has frequency order `m' + m`.
* `TauCeti.comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_left`,
  `TauCeti.comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_right`: the families of
  every frequency order absorb composition on either side.
* `TauCeti.mulLeft_comp_comp_sub_comp_mulLeft_comp_mem_weakParameterPseudodifferentialOperators`:
  inserting a function `X` between `f P(r)` and `Q(r)`, equal to `1` near the support of `f`,
  changes the composition by a family of every frequency order.
* `TauCeti.pow_mem_weakParameterPseudodifferentialOperators`: the powers `P(r) ^ k` have frequency
  order `k m`.
* `TauCeti.sub_smul_comp_sub_id_mem_weakParameterPseudodifferentialOperators`: the error of an
  approximate right inverse `G(r)` of `1 - r P` belongs to the class.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  (composition of pseudodifferential operators on `ℝⁿ`) and the discussion after Definition
  18.1.20 (operators on manifolds).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {R : Opens ℂ} {d m m' : ℝ}
  {P Q : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- The weakly parameter-dependent symbol of the chart compressions of a family by `φ` and `ψ` has
compact spatial support, since at every parameter the outputs of the compression are supported in
the compact support of `φ`. -/
theorem WeakParameterSymbol.hasCompactSpatialSupport_of_eq_complexChartCompression
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {b : WeakParameterSymbol n R ℂ ℂ d m}
    (hb : ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (b.toSymbol r.property).coefficient u y =
        e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    b.HasCompactSpatialSupport := by
  refine hasCompactSpatialSupport_iff_exists_tsupport_quantizeSchwartzValue_subset.2
    ⟨tsupport φ, φ.hasCompactSupport.isCompact, fun r hr u _ ↦ closure_mono <|
      Function.support_subset_iff'.2 fun y hy ↦ ?_⟩
  rw [hb ⟨r, hr⟩, OpenPartialHomeomorph.complexChartCompression_apply,
    Function.notMem_support.1 hy, zero_smul]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]

/-- **Composition of weakly parametric pseudodifferential operators.** On a manifold of positive
dimension, if `P` is a weakly parametric pseudodifferential operator of frequency order `m'` and `Q`
one of frequency order `m`, both of anisotropy `d`, then `(P(r) ∘ Q(r))` is one of frequency order
`m' + m` and anisotropy `d`.

In dimension `0` this is false: a chart then contains at most one point, so the entries of `P(r)`
between different points may depend on `r` in an arbitrary way, and they enter the diagonal entries
of `P(r) ∘ Q(r)`. -/
theorem comp_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m')
    (hQ : Q ∈ weakParameterPseudodifferentialOperators R d m) :
    (fun r ↦ P r ∘ₗ Q r) ∈ weakParameterPseudodifferentialOperators R d (m' + m) := by
  have hP' := mem_weakParameterPseudodifferentialOperators_iff.1 hP
  have hQ' := mem_weakParameterPseudodifferentialOperators_iff.1 hQ
  refine mem_weakParameterPseudodifferentialOperators_iff.2 ⟨hP'.1.comp hQ'.1, fun e he φ ψ ↦ ?_⟩
  -- The compression of `P(r) ∘ Q(r)` is a sum of compositions of compressions in charts `Eᵢ`.
  obtain ⟨ι, _, g, E, hE, φ', χ, ψ', hsum⟩ :=
    hQ'.1.exists_complexChartCompression_comp_eq_sum he φ ψ
  choose a ha using fun i ↦ hP'.2 (E i) (hE i) (φ' i) (χ i)
  choose b hb using fun i ↦ (mem_weakParameterPseudodifferentialOperators_iff.1
    (mulLeft_comp_mem_weakParameterPseudodifferentialOperators hQ (g i))).2 (E i) (hE i) (χ i)
      (ψ' i)
  have hbs i := WeakParameterSymbol.hasCompactSpatialSupport_of_eq_complexChartCompression (hE i)
    (hb i)
  refine ⟨∑ i, (a i).sharp (b i) (hbs i), fun r u x ↦ ?_⟩
  simp only [WeakParameterSymbol.toSymbol_sum, WeakParameterSymbol.toSymbol_sharp,
    Symbol.quantizeSchwartzValue_sum_left, Symbol.quantizeSchwartzValue_sharp_eq_apply_apply _
      (ha _ r) (hb _ r), hsum r, LinearMap.sum_apply, LinearMap.comp_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply]

/-- **Families of every frequency order absorb composition on the right.** If `P` has every
frequency order and `Q` has some frequency order `m`, then `(P(r) ∘ Q(r))` has every frequency
order. -/
theorem comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_left
    (hP : ∀ k, P ∈ weakParameterPseudodifferentialOperators R d k)
    (hQ : Q ∈ weakParameterPseudodifferentialOperators R d m) (k : ℝ) :
    (fun r ↦ P r ∘ₗ Q r) ∈ weakParameterPseudodifferentialOperators R d k :=
  sub_add_cancel k m ▸ comp_mem_weakParameterPseudodifferentialOperators (hP (k - m)) hQ

/-- **Families of every frequency order absorb composition on the left.** If `P` has some
frequency order `m'` and `Q` has every frequency order, then `(P(r) ∘ Q(r))` has every frequency
order. -/
theorem comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_right
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m')
    (hQ : ∀ k, Q ∈ weakParameterPseudodifferentialOperators R d k) (k : ℝ) :
    (fun r ↦ P r ∘ₗ Q r) ∈ weakParameterPseudodifferentialOperators R d k :=
  add_sub_cancel m' k ▸ comp_mem_weakParameterPseudodifferentialOperators hP (hQ (k - m'))

/-- **Localizing a composition.** If `X` is a smooth function such that the supports of `f` and
`1 - X` are disjoint, that is, `X = 1` near the support of `f`, then `f P(r) Q(r)` and
`f P(r) X Q(r)` differ by a family of every frequency order: their difference is
`f P(r) (1 - X) Q(r)`, and `f P(r) (1 - X)` has every frequency order by uniform pseudolocality. -/
theorem mulLeft_comp_comp_sub_comp_mulLeft_comp_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m')
    (hQ : Q ∈ weakParameterPseudodifferentialOperators R d m)
    {f X : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfX : Disjoint (tsupport f) (tsupport ⇑(1 - X))) (k : ℝ) :
    (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ Q r -
        LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ X ∘ₗ Q r) ∈
      weakParameterPseudodifferentialOperators R d k := by
  convert comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_left
    (mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators hP hfX) hQ k using 2
      with r
  rw [LinearMap.comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp (P r) (Q r) X,
    LinearMap.comp_add, add_sub_cancel_left]
  rfl

/-- **Powers of weakly parametric pseudodifferential operators.** If `P` is a weakly parametric
pseudodifferential operator of frequency order `m`, then `(P(r) ^ k)` is one of frequency order
`k m`, with the same anisotropy. -/
theorem pow_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) (k : ℕ) :
    P ^ k ∈ weakParameterPseudodifferentialOperators R d (k * m) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact const_mem_weakParameterPseudodifferentialOperators
      id_mem_classicalPseudodifferentialOperators
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ, add_one_mul, add_comm]
    exact comp_mem_weakParameterPseudodifferentialOperators hP ih

/-- **The error of an approximate resolvent belongs to the calculus.** Let `P` be a weakly
parametric pseudodifferential operator of frequency order `m`, such as a classical operator of order
`m`, and let `G` have frequency order `0` and `r G(r)` frequency order `-m`, as for the parametrices
of `1 - r P` when `m = d`. Then the error `G(r) - r P(r) G(r) - 1` of `G(r)` as a right inverse of
`1 - r P(r)` has frequency order `0`. The factor `r` is absorbed by `G(r)`, so this holds also when
the set of parameters is unbounded. -/
theorem sub_smul_comp_sub_id_mem_weakParameterPseudodifferentialOperators
    {G : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (hG : G ∈ weakParameterPseudodifferentialOperators R d 0)
    (hrG : (fun r : R ↦ (r : ℂ) • G r) ∈ weakParameterPseudodifferentialOperators R d (-m)) :
    (fun r : R ↦ G r - (r : ℂ) • P r ∘ₗ G r - LinearMap.id) ∈
      weakParameterPseudodifferentialOperators R d 0 := by
  have hPG := comp_mem_weakParameterPseudodifferentialOperators hP hrG
  simp only [LinearMap.comp_smul, add_neg_cancel] at hPG
  exact sub_mem (sub_mem hG hPG) (const_mem_weakParameterPseudodifferentialOperators
    id_mem_classicalPseudodifferentialOperators)

end TauCeti
