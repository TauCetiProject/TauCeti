/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.ChartQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Quantization

/-!
# Weakly polyhomogeneous pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ` and `R` an open set of reciprocal spectral parameters
`r = 1 / λ`. A weakly parametric pseudodifferential operator `(P(r))`, `r ∈ R`, on `M`
(`TauCeti.weakParameterPseudodifferentialOperators`) is *weakly polyhomogeneous* of degree `μ` if
the symbols of its compressions to the charts of the maximal atlas have weakly homogeneous
expansions in the sense of Grubb and Seeley
(`TauCeti.WeakParameterSymbol.IsPolyhomogeneous`): the `k`-th term has frequency order `m - k` and
is homogeneous of degree `μ - k` under the dilations `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large
frequencies. Here `m` is the frequency order and `d` the anisotropy of the family. These are the
operators whose traces and kernels have complete expansions in powers of the spectral parameter.

The definition quantifies over all charts of the maximal atlas, so it is independent of any choices
and invariant under diffeomorphisms. Operators are constructed in the class by quantizing weakly
polyhomogeneous symbols in finitely many charts, since weakly homogeneous expansions are preserved
by changes of coordinates. The class only depends on the operators modulo families of frequency
order `-∞`.

A classical pseudodifferential operator of order `m`, as a constant family, belongs to the class
with frequency order and degree `m`. In dimension `0` there are no large frequencies, and every
weakly parametric operator is weakly polyhomogeneous of every degree.

## Main definitions

* `TauCeti.weaklyPolyhomogeneousPseudodifferentialOperators`: the weakly polyhomogeneous
  pseudodifferential operators of frequency order `m`, anisotropy `d` and degree `μ`.

## Main results

* `TauCeti.const_mem_weaklyPolyhomogeneousPseudodifferentialOperators`: classical operators of order
  `m` are constant families of order and degree `m`.
* `TauCeti.mulLeft_comp_mem_weaklyPolyhomogeneousPseudodifferentialOperators`,
  `TauCeti.comp_mulLeft_mem_weaklyPolyhomogeneousPseudodifferentialOperators`: multiplication by
  smooth functions on either side.
* `TauCeti.conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff`: invariance under
  diffeomorphisms.
* `TauCeti.patchedSymbolQuantization_mem_weaklyPolyhomogeneousPseudodifferentialOperators`:
  quantizations of weakly polyhomogeneous symbols in finitely many charts.
* `TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_sub_mem`: the class is
  stable under perturbations of frequency order `-∞`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §§1–2.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-- The **weakly polyhomogeneous pseudodifferential operators of frequency order `m`, anisotropy `d`
and degree `μ`** on a manifold `M` modelled on `ℝⁿ`, for an open set `R` of reciprocal spectral
parameters: the uniformly properly supported families `(P(r))`, `r ∈ R`, whose compressions
`u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` to every chart `e` of the maximal smooth atlas, by cutoffs `φ`
and `ψ` with compact supports in the chart target, are the quantizations of one weakly
parameter-dependent symbol of these orders which is weakly polyhomogeneous of degree `μ`. -/
def weaklyPolyhomogeneousPseudodifferentialOperators (R : Opens ℂ) (d m μ : ℝ) :
    Submodule ℂ (R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {P | IsUniformlyProperlySupported P ∧
    ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
      ∃ a : WeakParameterSymbol n R ℂ ℂ d m, a.IsPolyhomogeneous μ ∧
        ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
            e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x}
  zero_mem' := ⟨isProperlySupported_zero.isUniformlyProperlySupported_const, fun _ _ _ _ ↦
    ⟨0, WeakParameterSymbol.isPolyhomogeneous_zero, fun r u x ↦ by
      simp [Symbol.coefficient_zero]⟩⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun e he φ ψ ↦
    let ⟨a, haμ, ha⟩ := hP.2 e he φ ψ
    let ⟨b, hbμ, hb⟩ := hQ.2 e he φ ψ
    ⟨a + b, haμ.add hbμ, fun r u x ↦ by
      rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add, ha, hb, Pi.add_apply, map_add,
        LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]⟩⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun e he φ ψ ↦
    let ⟨a, haμ, ha⟩ := hP.2 e he φ ψ
    ⟨c • a, haμ.smul c, fun r u x ↦ by
      rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, ContMDiffMap.complex_smul_apply, smul_eq_mul]⟩⟩

variable {R : Opens ℂ} {d m m' μ : ℝ}
  {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff :
    P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ ↔
      IsUniformlyProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
        ∃ a : WeakParameterSymbol n R ℂ ℂ d m, a.IsPolyhomogeneous μ ∧
          ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
              e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  Iff.rfl

/-- A weakly polyhomogeneous pseudodifferential operator is a weakly parametric pseudodifferential
operator of the same frequency order and anisotropy. -/
theorem weaklyPolyhomogeneousPseudodifferentialOperators_le :
    weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d m μ ≤
      weakParameterPseudodifferentialOperators R d m :=
  fun _ hP ↦ mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨hP.1, fun e he φ ψ ↦ (hP.2 e he φ ψ).imp fun _ ha ↦ ha.2⟩

/-- **Inclusion of orders.** Raising the frequency order keeps weak polyhomogeneity and its
degree. -/
theorem weaklyPolyhomogeneousPseudodifferentialOperators_mono (hm : m ≤ m') :
    weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d m μ ≤
      weaklyPolyhomogeneousPseudodifferentialOperators R d m' μ :=
  fun _ hP ↦ mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2 ⟨hP.1, fun e he φ ψ ↦
    let ⟨a, haμ, ha⟩ := hP.2 e he φ ψ
    ⟨WeakParameterSymbol.inclusion hm le_rfl a, haμ.inclusion hm, fun r u x ↦ by
      rw [WeakParameterSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion, ha]⟩⟩

/-- In dimension `0` every weakly parametric pseudodifferential operator is weakly polyhomogeneous,
of every degree: there are no large frequencies. -/
theorem weakParameterPseudodifferentialOperators_le_of_dim_eq_zero (hn : n = 0) :
    weakParameterPseudodifferentialOperators (n := n) (M := M) R d m ≤
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  subst hn
  refine fun _ hP ↦ ?_
  rw [mem_weakParameterPseudodifferentialOperators_iff] at hP
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hP.1, fun e he φ ψ ↦ (hP.2 e he φ ψ).imp fun a ha ↦ ⟨?_, ha⟩⟩
  refine WeakParameterSymbol.IsQuasiHomogeneousAbove.isPolyhomogeneous (ρ := 1)
    (WeakParameterSymbol.isQuasiHomogeneousAbove_iff.2 fun x ξ hξ ↦ ?_)
  rw [Subsingleton.elim ξ 0, norm_zero] at hξ
  exact absurd hξ (by norm_num)

/-- **Restricting the parameters.** The restriction of a weakly polyhomogeneous pseudodifferential
operator to a smaller open set of parameters is one, of the same orders and degree. -/
theorem restrict_mem_weaklyPolyhomogeneousPseudodifferentialOperators {R' : Opens ℂ} (h : R' ≤ R)
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ) :
    (fun r : R' ↦ P ⟨r, h r.property⟩) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R' d m μ :=
  mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hP.1.comp_index _, fun e he φ ψ ↦
      let ⟨a, haμ, ha⟩ := hP.2 e he φ ψ
      ⟨a.restrict h, haμ.restrict h, fun r u x ↦ by
        rw [WeakParameterSymbol.toSymbol_restrict, ← ha]⟩⟩

/-- **Classical operators as constant families.** A classical pseudodifferential operator of order
`m`, viewed as a family that does not depend on the parameter, is weakly polyhomogeneous of
frequency order `m` and degree `m`, for every anisotropy. -/
theorem const_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m m := by
  rw [mem_classicalPseudodifferentialOperators_iff] at hP
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hP.1.isUniformlyProperlySupported_const, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 e he φ ψ
  exact ⟨WeakParameterSymbol.ofSymbol a.toSymbol, WeakParameterSymbol.isPolyhomogeneous_ofSymbol a,
    fun r u x ↦ by rw [WeakParameterSymbol.toSymbol_ofSymbol, ha]⟩

/-- **Invariance under diffeomorphisms.** Transporting a weakly polyhomogeneous pseudodifferential
operator on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` with the pullback, gives one on `N`, of the same orders and degree. -/
theorem conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  rw [mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff] at hP ⊢
  refine ⟨hP.1.conj Φ, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, haμ, ha⟩ := hP.2 _ (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he) φ ψ
  exact ⟨a, haμ, fun r u x ↦ (ha r u x).trans (DFunLike.congr_fun
    (LinearMap.congr_fun (e.complexChartCompression_conj he Φ φ ψ (P r)) _) x).symm⟩

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, a family `P` of
operators on `M` is a weakly polyhomogeneous pseudodifferential operator if and only if its
transport `f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` to `N` is one, of the same orders and degree. -/
theorem conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
        weaklyPolyhomogeneousPseudodifferentialOperators R d m μ ↔
      P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  refine ⟨fun h ↦ ?_, conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators Φ⟩
  have h' := conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators Φ.symm h
  simpa only [← Diffeomorph.compRightComplexAlgEquiv_symm, AlgEquiv.toLinearEquiv_symm,
    LinearEquiv.conj_symm_conj] using h'

/-- **Multiplication on the left.** If `P` is a weakly polyhomogeneous pseudodifferential operator,
then so is `u ↦ g · P(r) u` for every complex-valued smooth function `g`, with the same orders and
degree. -/
theorem mulLeft_comp_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hP.1.mulLeft_comp g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, haμ₁, ha₁⟩ := hP.2 e he (chartPartCutoff he g Complex.reCLM φ) ψ
  obtain ⟨a₂, haμ₂, ha₂⟩ := hP.2 e he (chartPartCutoff he g Complex.imCLM φ) ψ
  refine ⟨a₁ + Complex.I • a₂, haμ₁.add (haμ₂.smul _), fun r u x ↦ ?_⟩
  rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add,
    WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_mulLeft_comp]

/-- **Multiplication on the right.** If `P` is a weakly polyhomogeneous pseudodifferential operator,
then so is `u ↦ P(r) (g u)` for every complex-valued smooth function `g`, with the same orders and
degree. -/
theorem comp_mulLeft_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hP.1.comp_mulLeft g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, haμ₁, ha₁⟩ := hP.2 e he φ (chartPartCutoff he g Complex.reCLM ψ)
  obtain ⟨a₂, haμ₂, ha₂⟩ := hP.2 e he φ (chartPartCutoff he g Complex.imCLM ψ)
  refine ⟨a₁ + Complex.I • a₂, haμ₁.add (haμ₂.smul _), fun r u x ↦ ?_⟩
  rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add,
    WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_comp_mulLeft]

/-- **Quantizations in charts are weakly polyhomogeneous.** Let `Aᵢ` be weakly parameter-dependent
symbols of frequency order `m` and anisotropy `d` on open sets `Rᵢ`, weakly polyhomogeneous of
degree `μ`, for finitely many charts `eᵢ` with cutoffs `φᵢ` and `θᵢ`. On every open set of
parameters contained in all the `Rᵢ`, the patched quantization
`u ↦ ∑ᵢ (θᵢ · Op(Aᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` is a weakly polyhomogeneous pseudodifferential
operator of the same orders and degree. -/
theorem patchedSymbolQuantization_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R' : ι → Opens ℂ}
    (hR : ∀ i, R ≤ R' i) {A : ∀ i, WeakParameterSymbol n (R' i) ℂ ℂ d m}
    (hA : ∀ i, (A i).IsPolyhomogeneous μ) :
    (fun r : R ↦ patchedSymbolQuantization he φ θ fun i ↦ (A i).toSymbol (hR i r.property)) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨isUniformlyProperlySupported_patchedSymbolQuantization he φ θ _, fun _ he' φ' ψ' ↦
      (exists_quantizeSchwartzValue_eq_complexChartCompression_patchedSymbolQuantization he φ θ hR A
        he' φ' ψ').imp fun _ hb ↦ ⟨hb.1 μ hA, hb.2⟩⟩

/-- **Weak polyhomogeneity modulo order `-∞`.** If `G` is weakly polyhomogeneous and `P - G` is a
weakly parametric pseudodifferential operator of every frequency order, then `P` is weakly
polyhomogeneous, of the same orders and degree as `G`. -/
theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_sub_mem
    {G : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hG : G ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ)
    (h : ∀ ν : ℝ, P - G ∈ weakParameterPseudodifferentialOperators R d ν) :
    P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  simp only [mem_weakParameterPseudodifferentialOperators_iff] at h
  rw [← add_sub_cancel G P]
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff.2
    ⟨hG.1.add (h m).1, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, haμ, ha⟩ := hG.2 e he φ ψ
  choose c hc using fun ν ↦ (h ν).2 e he φ ψ
  refine ⟨a + c m, haμ.of_forall_exists_coefficient_sub_eq fun ν ↦ ⟨c ν, ?_⟩, fun r u x ↦ ?_⟩
  · -- The symbols of all orders of the compression of `P(r) - G(r)` have the same coefficient.
    rw [WeakParameterSymbol.coefficient_add, add_sub_cancel_left]
    refine funext fun p ↦ funext fun r ↦ ?_
    by_cases hr : r ∈ R
    · simpa using congrFun (Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq
        (a := (c m).toSymbol hr) (b := (c ν).toSymbol hr) fun u _ ↦
          funext fun x ↦ (hc m ⟨r, hr⟩ u x).trans (hc ν ⟨r, hr⟩ u x).symm) p
    · rw [WeakParameterSymbol.coefficient_of_notMem _ p r hr,
        WeakParameterSymbol.coefficient_of_notMem _ p r hr]
  · rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add, ha, hc, Pi.add_apply, map_add,
      LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]

end TauCeti
