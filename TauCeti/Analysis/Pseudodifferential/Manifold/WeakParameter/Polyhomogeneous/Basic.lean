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
frequencies. Here `m` is the frequency order and `d` the anisotropy of the family. For such
operators of sufficiently low order, Grubb and Seeley derive expansions of the traces and of the
kernels on the diagonal in powers of the spectral parameter and powers times its logarithm; these
are not proved here.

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
* `TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_mulLeft_comp_mem`: the
  class is local.
* `TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff_forall_isCompact`: membership is
  decided on the functions supported in compact sets.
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
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  weakParameterPseudodifferentialOperatorsOfSymbols
    (WeakParameterSymbol.polyhomogeneousSubmodule n R ℂ ℂ d m μ)

variable {R : Opens ℂ} {d m m' μ : ℝ}
  {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- The weakly polyhomogeneous pseudodifferential operators are the operators whose chart symbols
lie in the space of weakly polyhomogeneous symbols of degree `μ`. -/
theorem weaklyPolyhomogeneousPseudodifferentialOperators_def :
    weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d m μ =
      weakParameterPseudodifferentialOperatorsOfSymbols
        (WeakParameterSymbol.polyhomogeneousSubmodule n R ℂ ℂ d m μ) :=
  (rfl)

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
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff.trans <| by
    simp only [WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff]

/-- A weakly polyhomogeneous pseudodifferential operator is a weakly parametric pseudodifferential
operator of the same frequency order and anisotropy. -/
theorem
    weaklyPolyhomogeneousPseudodifferentialOperators_le_weakParameterPseudodifferentialOperators :
    weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d m μ ≤
      weakParameterPseudodifferentialOperators R d m :=
  weakParameterPseudodifferentialOperatorsOfSymbols_le_weakParameterPseudodifferentialOperators _

/-- **Inclusion of orders.** Raising the frequency order keeps weak polyhomogeneity and its
degree. -/
theorem weaklyPolyhomogeneousPseudodifferentialOperators_mono (hm : m ≤ m') :
    weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d m μ ≤
      weaklyPolyhomogeneousPseudodifferentialOperators R d m' μ :=
  fun _ hP ↦ restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols le_rfl
    (fun a ha ↦ ⟨WeakParameterSymbol.inclusion hm le_rfl a,
      WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff.2
        ((WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff.1 ha).inclusion hm), fun _ _ ↦ by
        rw [WeakParameterSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion]⟩) hP

/-- In dimension `0` every weakly parametric pseudodifferential operator is weakly polyhomogeneous,
of every degree: there are no large frequencies. -/
theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_dim_eq_zero (hn : n = 0)
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) :
    P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ := by
  subst hn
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
  restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols h
    (fun a ha ↦ ⟨a.restrict h, WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff.2
      ((WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff.1 ha).restrict h), fun _ _ ↦ by
        rw [WeakParameterSymbol.toSymbol_restrict]⟩) hP

/-- **Classical operators as constant families.** A classical pseudodifferential operator of order
`m`, viewed as a family that does not depend on the parameter, is weakly polyhomogeneous of
frequency order `m` and degree `m`, for every anisotropy. -/
theorem const_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m m :=
  const_mem_weakParameterPseudodifferentialOperatorsOfSymbols
    (fun a ↦ WeakParameterSymbol.mem_polyhomogeneousSubmodule_iff.2
      (WeakParameterSymbol.isPolyhomogeneous_ofSymbol a)) hP

/-- **The class is local.** A uniformly properly supported family `P` is a weakly polyhomogeneous
pseudodifferential operator as soon as for every compact set `K` there is a smooth function `g`
equal to `1` on `K` such that `u ↦ g · P(r) u` is one, of the same orders and degree. -/
theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_mulLeft_comp_mem
    (hP : IsUniformlyProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧ (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈
        weaklyPolyhomogeneousPseudodifferentialOperators R d m μ) :
    P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_of_forall_mulLeft_comp_mem hP h

/-- **Membership is decided on compactly supported inputs.** A family `P` is a weakly
polyhomogeneous pseudodifferential operator exactly when it is uniformly properly supported and, for
every compact set `K`, it agrees on the functions supported in `K` with some weakly polyhomogeneous
pseudodifferential operator `Q` of the same orders and degree, which may depend on `K`. -/
theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff_forall_isCompact :
    P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ ↔ IsUniformlyProperlySupported P ∧
      ∀ K : Set M, IsCompact K → ∃ Q ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ,
        ∀ (r : R) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          tsupport f ⊆ K → P r f = Q r f :=
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff_forall_isCompact

/-- **Invariance under diffeomorphisms.** Transporting a weakly polyhomogeneous pseudodifferential
operator on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` with the pullback, gives one on `N`, of the same orders and degree. -/
theorem conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols Φ hP

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, a family `P` of
operators on `M` is a weakly polyhomogeneous pseudodifferential operator if and only if its
transport `f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` to `N` is one, of the same orders and degree. -/
theorem conj_mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
        weaklyPolyhomogeneousPseudodifferentialOperators R d m μ ↔
      P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff Φ

/-- **Multiplication on the left.** If `P` is a weakly polyhomogeneous pseudodifferential operator,
then so is `u ↦ g · P(r) u` for every complex-valued smooth function `g`, with the same orders and
degree. -/
theorem mulLeft_comp_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  mulLeft_comp_mem_weakParameterPseudodifferentialOperatorsOfSymbols hP g

/-- **Multiplication on the right.** If `P` is a weakly polyhomogeneous pseudodifferential operator,
then so is `u ↦ P(r) (g u)` for every complex-valued smooth function `g`, with the same orders and
degree. -/
theorem comp_mulLeft_mem_weaklyPolyhomogeneousPseudodifferentialOperators
    (hP : P ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d m μ)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d m μ :=
  comp_mulLeft_mem_weakParameterPseudodifferentialOperatorsOfSymbols hP g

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
  rw [mem_weaklyPolyhomogeneousPseudodifferentialOperators_iff] at hG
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
