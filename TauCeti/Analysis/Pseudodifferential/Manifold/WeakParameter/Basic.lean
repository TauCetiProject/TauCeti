/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CoordinateChange
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Quantization
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Restrict
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic

/-!
# Weakly parametric pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ` and `R` an open set of reciprocal spectral parameters
`r = 1 / λ`. This file defines the families `(P(r))`, `r ∈ R`, of operators on the complex-valued
smooth functions on `M` which are pseudodifferential in the weakly parametric calculus of Grubb and
Seeley, with frequency order `m` and anisotropy `d`
(`TauCeti.weakParameterPseudodifferentialOperators`). As for the classical pseudodifferential
operators (`TauCeti.classicalPseudodifferentialOperators`), the definition reads the operators in
the charts of the maximal smooth atlas, so it does not depend on any choice of charts, cutoffs or
partitions of unity. It asks that

* the family is uniformly properly supported (`TauCeti.IsUniformlyProperlySupported`): the compact
  sets which control the supports can be chosen independently of `r`;
* for every chart `e` of the maximal atlas and all cutoffs `φ`, `ψ` with compact supports in its
  target, there is one weakly parameter-dependent symbol `a(x, ξ, r)` of frequency order `m` and
  anisotropy `d` (`TauCeti.WeakParameterSymbol`) such that, for every `r ∈ R`, the chart compression
  `u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` is the quantization of `a(·, ·, r)`.

So in every chart the family is holomorphic in `r`, its symbol estimates are uniform in `r ∈ R`, and
each parameter derivative costs at most `d` frequency orders. In the application to the resolvent of
an elliptic operator `P` of order `d`, the approximate inverses of `1 - r P` are such families of
frequency order `0`.

**Uniform pseudolocality.** The maximal atlas contains charts whose source is a union of two distant
coordinate balls, so the definition also controls `P(r)` between distant points. For smooth
functions `f` and `g` with disjoint supports, the family `u ↦ f · P(r) (g u)` has every frequency
order, with the same anisotropy
(`TauCeti.mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators`). In a chart, the
real and imaginary parts of `f` and `g` turn its compressions into compressions of `P(r)` by cutoffs
with disjoint supports, and between such cutoffs every term of the expansion of a quantization
vanishes (`TauCeti.WeakParameterSymbol.exists_coefficient_eq_coordinateChange_of_disjoint`).

The closure properties of the class do not use that all symbols are allowed. They are proved for the
operators whose chart symbols lie in any given space of weakly parameter-dependent symbols
(`TauCeti.weakParameterPseudodifferentialOperatorsOfSymbols`), and hold in particular for the weakly
polyhomogeneous operators.

## Main definitions

* `TauCeti.weakParameterPseudodifferentialOperatorsOfSymbols`: the operators whose symbols in all
  charts lie in a given space of weakly parameter-dependent symbols.
* `TauCeti.weakParameterPseudodifferentialOperators`: the weakly parametric pseudodifferential
  operators on `M`, a submodule of the families of operators indexed by `R`.

## Main results

* `TauCeti.weakParameterPseudodifferentialOperators_mono`: larger frequency orders and anisotropies
  give larger classes.
* `TauCeti.restrict_mem_weakParameterPseudodifferentialOperators`: restriction to a smaller open set
  of parameters.
* `TauCeti.const_mem_weakParameterPseudodifferentialOperators`: a classical pseudodifferential
  operator of order `m` is a constant family of frequency order `m`, for every anisotropy.
* `TauCeti.mulLeft_comp_mem_weakParameterPseudodifferentialOperators` and
  `TauCeti.comp_mulLeft_mem_weakParameterPseudodifferentialOperators`: multiplying by a smooth
  function on either side.
* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem`: the class is
  local.
* `TauCeti.mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact`: membership is decided
  on the functions supported in compact sets.
* `TauCeti.conj_mem_weakParameterPseudodifferentialOperators_iff`: invariance under
  diffeomorphisms.
* `TauCeti.mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators`: uniform
  pseudolocality.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Operators whose chart symbols lie in a given space -/

/-- The **weakly parametric pseudodifferential operators with symbols in `S`**, for a space `S` of
weakly parameter-dependent symbols of frequency order `m` and anisotropy `d`: the uniformly properly
supported families `(P(r))`, `r ∈ R`, of operators on the complex-valued smooth functions on `M`
such that for every chart `e` of the maximal smooth atlas and all cutoffs `φ`, `ψ` with compact
supports in the chart target, there is a symbol `a ∈ S` for which the chart compressions
`u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` agree on Schwartz functions with the quantizations of
`a(·, ·, r)`.

All symbols give `TauCeti.weakParameterPseudodifferentialOperators`. Smaller spaces `S` express
further conditions on the symbols, such as weakly homogeneous expansions. -/
def weakParameterPseudodifferentialOperatorsOfSymbols {R : Opens ℂ} {d m : ℝ}
    (S : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m)) :
    Submodule ℂ (R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {P | IsUniformlyProperlySupported P ∧
    ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a ∈ S,
        ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
            e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x}
  zero_mem' := ⟨isProperlySupported_zero.isUniformlyProperlySupported_const, fun _ _ _ _ ↦
    ⟨0, zero_mem S, fun r u x ↦ by simp [Symbol.coefficient_zero]⟩⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun e he φ ψ ↦
    let ⟨a, haS, ha⟩ := hP.2 e he φ ψ
    let ⟨b, hbS, hb⟩ := hQ.2 e he φ ψ
    ⟨a + b, add_mem haS hbS, fun r u x ↦ by
      rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add, ha, hb, Pi.add_apply, map_add,
        LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]⟩⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun e he φ ψ ↦
    let ⟨a, haS, ha⟩ := hP.2 e he φ ψ
    ⟨c • a, S.smul_mem c haS, fun r u x ↦ by
      rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, ContMDiffMap.complex_smul_apply, smul_eq_mul]⟩⟩

variable {R : Opens ℂ} {d d' m m' : ℝ}
  {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

section OfSymbols

variable {S : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m)}

theorem mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff :
    P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S ↔ IsUniformlyProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a ∈ S,
          ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
              e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  Iff.rfl

/-- **Restricting the parameters and changing the symbol space.** If every symbol in `S` has, at the
parameters in `R' ⊆ R`, the coefficients of a symbol in `S'`, then the restriction to `R'` of an
operator with symbols in `S` has symbols in `S'`. The orders of the two spaces may be different. -/
theorem restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols {R' : Opens ℂ} (hR : R' ≤ R)
    {S' : Submodule ℂ (WeakParameterSymbol n R' ℂ ℂ d' m')}
    (hS : ∀ a ∈ S, ∃ b ∈ S', ∀ (r : ℂ) (hr : r ∈ R'),
      (b.toSymbol hr).coefficient = (a.toSymbol (hR hr)).coefficient)
    (hP : P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S) :
    (fun r : R' ↦ P ⟨r, hR r.property⟩) ∈ weakParameterPseudodifferentialOperatorsOfSymbols S' :=
  ⟨hP.1.comp_index _, fun e he φ ψ ↦
    let ⟨a, haS, ha⟩ := hP.2 e he φ ψ
    let ⟨b, hbS, hb⟩ := hS a haS
    ⟨b, hbS, fun r u x ↦ by rw [hb r r.property, ← ha]⟩⟩

/-- **Monotonicity in the symbol space.** An operator with symbols in `S` has symbols in every
larger space `S'`. -/
theorem weakParameterPseudodifferentialOperatorsOfSymbols_mono
    {S' : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m)} (h : S ≤ S') :
    weakParameterPseudodifferentialOperatorsOfSymbols (M := M) S ≤
      weakParameterPseudodifferentialOperatorsOfSymbols S' :=
  fun _ hP ↦ restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols le_rfl
    (fun a ha ↦ ⟨a, h ha, fun _ _ ↦ rfl⟩) hP

/-- **Classical operators as constant families.** If `S` contains the classical symbols of order
`m`, as symbols that do not depend on the parameter, then a classical pseudodifferential operator of
order `m` is a constant family with symbols in `S`. -/
theorem const_mem_weakParameterPseudodifferentialOperatorsOfSymbols
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hS : ∀ a : ClassicalSymbol n ℂ ℂ m, WeakParameterSymbol.ofSymbol a.toSymbol ∈ S)
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ weakParameterPseudodifferentialOperatorsOfSymbols S := by
  rw [mem_classicalPseudodifferentialOperators_iff] at hP
  refine ⟨hP.1.isUniformlyProperlySupported_const, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 e he φ ψ
  exact ⟨WeakParameterSymbol.ofSymbol a.toSymbol, hS a, fun r u x ↦ by
    rw [WeakParameterSymbol.toSymbol_ofSymbol, ha]⟩

/-- **The class is local.** A uniformly properly supported family `P` has symbols in `S` as soon as
for every compact set `K` there is a smooth function `g` equal to `1` on `K` such that
`u ↦ g · P(r) u` has symbols in `S`. -/
theorem mem_weakParameterPseudodifferentialOperatorsOfSymbols_of_forall_mulLeft_comp_mem
    (hP : IsUniformlyProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧ (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈
        weakParameterPseudodifferentialOperatorsOfSymbols S) :
    P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S := by
  refine ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨g, hg1, hgP⟩ := h _ (e.isCompact_symm_image_tsupport φ)
  obtain ⟨a, haS, ha⟩ := hgP.2 e he φ ψ
  exact ⟨a, haS, fun r u x ↦ by
    rw [ha, e.complexChartCompression_mulLeft_comp_of_eqOn_one he hg1]⟩

/-- **Membership is decided on compactly supported inputs.** A family `P` has symbols in `S` exactly
when it is uniformly properly supported and, for every compact set `K`, it agrees on the functions
supported in `K` with some family `Q` with symbols in `S`, which may depend on `K`. -/
theorem mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff_forall_isCompact :
    P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S ↔ IsUniformlyProperlySupported P ∧
      ∀ K : Set M, IsCompact K → ∃ Q ∈ weakParameterPseudodifferentialOperatorsOfSymbols S,
        ∀ (r : R) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          tsupport f ⊆ K → P r f = Q r f := by
  refine ⟨fun hP ↦ ⟨hP.1, fun _ _ ↦ ⟨P, hP, fun _ _ _ ↦ rfl⟩⟩, fun ⟨hP, h⟩ ↦ ?_⟩
  refine ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h _ (e.isCompact_symm_image_tsupport ψ)
  obtain ⟨a, haS, ha⟩ := hQ.2 e he φ ψ
  refine ⟨a, haS, fun r u x ↦ ?_⟩
  rw [ha, e.complexChartCompression_apply, e.complexChartCompression_apply,
    hPQ r _ (e.tsupport_complexCutoffPullback_subset he ψ _)]

/-- **Invariance under diffeomorphisms.** Transporting an operator on `M` with symbols in `S` to `N`
along a diffeomorphism `Φ : N → M`, by conjugation `f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` with the pullback,
gives one on `N`. -/
theorem conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (hP : P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
      weakParameterPseudodifferentialOperatorsOfSymbols S := by
  refine ⟨hP.1.conj Φ, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, haS, ha⟩ := hP.2 _ (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he) φ ψ
  exact ⟨a, haS, fun r u x ↦ (ha r u x).trans (DFunLike.congr_fun
    (LinearMap.congr_fun (e.complexChartCompression_conj he Φ φ ψ (P r)) _) x).symm⟩

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, a family `P` of
operators on `M` has symbols in `S` if and only if its transport `f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` to `N`
does. -/
theorem conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
        weakParameterPseudodifferentialOperatorsOfSymbols S ↔
      P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S := by
  refine ⟨fun h ↦ ?_, conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols Φ⟩
  have h' := conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols Φ.symm h
  simpa only [← Diffeomorph.compRightComplexAlgEquiv_symm, AlgEquiv.toLinearEquiv_symm,
    LinearEquiv.conj_symm_conj] using h'

/-- **Multiplication on the left.** If `P` has symbols in `S`, then so does `u ↦ g · P(r) u` for
every complex-valued smooth function `g`. -/
theorem mulLeft_comp_mem_weakParameterPseudodifferentialOperatorsOfSymbols
    (hP : P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈
      weakParameterPseudodifferentialOperatorsOfSymbols S := by
  refine ⟨hP.1.mulLeft_comp g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, haS₁, ha₁⟩ := hP.2 e he (chartPartCutoff he g Complex.reCLM φ) ψ
  obtain ⟨a₂, haS₂, ha₂⟩ := hP.2 e he (chartPartCutoff he g Complex.imCLM φ) ψ
  refine ⟨a₁ + Complex.I • a₂, add_mem haS₁ (S.smul_mem _ haS₂), fun r u x ↦ ?_⟩
  rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add,
    WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_mulLeft_comp]

/-- **Multiplication on the right.** If `P` has symbols in `S`, then so does `u ↦ P(r) (g u)` for
every complex-valued smooth function `g`. -/
theorem comp_mulLeft_mem_weakParameterPseudodifferentialOperatorsOfSymbols
    (hP : P ∈ weakParameterPseudodifferentialOperatorsOfSymbols S)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weakParameterPseudodifferentialOperatorsOfSymbols S := by
  refine ⟨hP.1.comp_mulLeft g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, haS₁, ha₁⟩ := hP.2 e he φ (chartPartCutoff he g Complex.reCLM ψ)
  obtain ⟨a₂, haS₂, ha₂⟩ := hP.2 e he φ (chartPartCutoff he g Complex.imCLM ψ)
  refine ⟨a₁ + Complex.I • a₂, add_mem haS₁ (S.smul_mem _ haS₂), fun r u x ↦ ?_⟩
  rw [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add,
    WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_comp_mulLeft]

end OfSymbols

/-! ### Weakly parametric pseudodifferential operators -/

/-- The **weakly parametric pseudodifferential operators of frequency order `m` and anisotropy
`d`** on a manifold `M` modelled on `ℝⁿ`, for an open set `R` of reciprocal spectral parameters: the
families `(P(r))`, `r ∈ R`, of complex-linear operators on the complex-valued smooth functions on
`M` such that

* the family is uniformly properly supported (`TauCeti.IsUniformlyProperlySupported`);
* for every chart `e` of the maximal smooth atlas and all cutoffs `φ`, `ψ` with compact supports in
  the chart target, there is a weakly parameter-dependent symbol `a` of frequency order `m` and
  anisotropy `d` such that for every `r ∈ R` the chart compression
  `u ↦ φ · (P(r) ((ψ u) ∘ e)) ∘ e⁻¹` agrees on Schwartz functions with the quantization of
  `a(·, ·, r)`. -/
def weakParameterPseudodifferentialOperators (R : Opens ℂ) (d m : ℝ) :
    Submodule ℂ (R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  weakParameterPseudodifferentialOperatorsOfSymbols
    (⊤ : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m))

/-- The weakly parametric pseudodifferential operators are the operators whose chart symbols may be
any weakly parameter-dependent symbols of the same orders. -/
theorem weakParameterPseudodifferentialOperators_def :
    weakParameterPseudodifferentialOperators (n := n) (M := M) R d m =
      weakParameterPseudodifferentialOperatorsOfSymbols
        (⊤ : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m)) :=
  (rfl)

theorem mem_weakParameterPseudodifferentialOperators_iff :
    P ∈ weakParameterPseudodifferentialOperators R d m ↔ IsUniformlyProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : WeakParameterSymbol n R ℂ ℂ d m,
          ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
              e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff.trans (by simp)

/-- An operator with symbols in a space `S` of weakly parameter-dependent symbols is a weakly
parametric pseudodifferential operator of the same orders. -/
theorem
    weakParameterPseudodifferentialOperatorsOfSymbols_le_weakParameterPseudodifferentialOperators
    (S : Submodule ℂ (WeakParameterSymbol n R ℂ ℂ d m)) :
    weakParameterPseudodifferentialOperatorsOfSymbols (M := M) S ≤
      weakParameterPseudodifferentialOperators R d m :=
  (weakParameterPseudodifferentialOperatorsOfSymbols_mono le_top).trans_eq
    weakParameterPseudodifferentialOperators_def.symm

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

/-- **Inclusion of orders.** A weakly parametric pseudodifferential operator of frequency order `m`
and anisotropy `d` has every frequency order `m' ≥ m` and every anisotropy `d' ≥ d`. -/
theorem weakParameterPseudodifferentialOperators_mono (hd : d ≤ d') (hm : m ≤ m') :
    weakParameterPseudodifferentialOperators (n := n) (M := M) R d m ≤
      weakParameterPseudodifferentialOperators R d' m' :=
  fun _ hP ↦ restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols le_rfl
    (fun a _ ↦ ⟨WeakParameterSymbol.inclusion hm hd a, Submodule.mem_top, fun _ _ ↦ by
      rw [WeakParameterSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion]⟩) hP

/-- **Restricting the parameters.** The restriction of a weakly parametric pseudodifferential
operator to a smaller open set of parameters is one, of the same orders. -/
theorem restrict_mem_weakParameterPseudodifferentialOperators {R' : Opens ℂ} (h : R' ≤ R)
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) :
    (fun r : R' ↦ P ⟨r, h r.property⟩) ∈ weakParameterPseudodifferentialOperators R' d m :=
  restrict_mem_weakParameterPseudodifferentialOperatorsOfSymbols h
    (fun a _ ↦ ⟨a.restrict h, Submodule.mem_top, fun _ _ ↦ by
      rw [WeakParameterSymbol.toSymbol_restrict]⟩) hP

/-- **Classical operators as constant families.** A classical pseudodifferential operator of order
`m`, viewed as a family that does not depend on the parameter, is a weakly parametric
pseudodifferential operator of frequency order `m`, for every anisotropy. -/
theorem const_mem_weakParameterPseudodifferentialOperators
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ weakParameterPseudodifferentialOperators R d m :=
  const_mem_weakParameterPseudodifferentialOperatorsOfSymbols (fun _ ↦ Submodule.mem_top) hP

/-- **The class is local.** A uniformly properly supported family `P` is a weakly parametric
pseudodifferential operator as soon as for every compact set `K` there is a smooth function `g`
equal to `1` on `K` such that `u ↦ g · P(r) u` is one. -/
theorem mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem
    (hP : IsUniformlyProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧
        (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈ weakParameterPseudodifferentialOperators R d m) :
    P ∈ weakParameterPseudodifferentialOperators R d m :=
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_of_forall_mulLeft_comp_mem hP h

/-- **Membership is decided on compactly supported inputs.** A family `P` is a weakly parametric
pseudodifferential operator exactly when it is uniformly properly supported and, for every compact
set `K`, it agrees on the functions supported in `K` with some weakly parametric pseudodifferential
operator `Q` of the same orders, which may depend on `K`. This is
`TauCeti.mem_classicalPseudodifferentialOperators_iff_forall_isCompact` for families. -/
theorem mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact :
    P ∈ weakParameterPseudodifferentialOperators R d m ↔ IsUniformlyProperlySupported P ∧
      ∀ K : Set M, IsCompact K → ∃ Q ∈ weakParameterPseudodifferentialOperators R d m,
        ∀ (r : R) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          tsupport f ⊆ K → P r f = Q r f :=
  mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff_forall_isCompact

/-! ### Invariance under diffeomorphisms -/

section Diffeomorph

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]

/-- **Invariance under diffeomorphisms.** Transporting a weakly parametric pseudodifferential
operator on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` with the pullback, gives one on `N`, of the same orders. -/
theorem conj_mem_weakParameterPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
      weakParameterPseudodifferentialOperators R d m :=
  conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols Φ hP

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, a family `P` of
operators on `M` is a weakly parametric pseudodifferential operator if and only if its transport
`f ↦ (P(r) (f ∘ Φ⁻¹)) ∘ Φ` to `N` is one. -/
theorem conj_mem_weakParameterPseudodifferentialOperators_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    (fun r ↦ Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P r)) ∈
        weakParameterPseudodifferentialOperators R d m ↔
      P ∈ weakParameterPseudodifferentialOperators R d m :=
  conj_mem_weakParameterPseudodifferentialOperatorsOfSymbols_iff Φ

end Diffeomorph

/-! ### Multiplication by smooth functions -/

/-- **Multiplication on the left.** If `P` is a weakly parametric pseudodifferential operator, then
so is `u ↦ g · P(r) u` for every complex-valued smooth function `g`, with the same orders. -/
theorem mulLeft_comp_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ LinearMap.mulLeft ℂ g ∘ₗ P r) ∈ weakParameterPseudodifferentialOperators R d m :=
  mulLeft_comp_mem_weakParameterPseudodifferentialOperatorsOfSymbols hP g

/-- **Multiplication on the right.** If `P` is a weakly parametric pseudodifferential operator, then
so is `u ↦ P(r) (g u)` for every complex-valued smooth function `g`, with the same orders. -/
theorem comp_mulLeft_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈ weakParameterPseudodifferentialOperators R d m :=
  comp_mulLeft_mem_weakParameterPseudodifferentialOperatorsOfSymbols hP g

/-! ### Uniform pseudolocality -/

/-- In a chart, the compression of a weakly parametric pseudodifferential operator by two cutoffs
with disjoint supports is the quantization of weakly parameter-dependent symbols of every frequency
order: it is `φ Op(a(r)) ψ` for the symbol `a` of the compression by larger cutoffs. -/
private theorem exists_quantizeSchwartzValue_eq_complexChartCompression_of_disjoint
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : Disjoint (tsupport φ) (tsupport ψ)) (m' : ℝ) :
    ∃ b : WeakParameterSymbol n R ℂ ℂ d m',
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient u x =
          e.complexChartCompression he φ ψ (P r) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨χ, hχ⟩ := TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) φ ψ
  obtain ⟨a, ha⟩ := (mem_weakParameterPseudodifferentialOperators_iff.1 hP).2 e he χ χ
  -- The symbol of `φ Op(a(r)) ψ` has every frequency order.
  obtain ⟨b, hb⟩ := WeakParameterSymbol.exists_quantizeSchwartzValue_eq_smul_of_disjoint hφψ a m'
  refine ⟨b, fun r u x ↦ ?_⟩
  rw [← WeakParameterSymbol.eval_eq_toSymbol b r.property,
    hb r (SchwartzMap.smulLeftCLM_apply_apply
      (ψ.hasCompactSupport.hasTemperateGrowth ψ.contDiff) u),
    WeakParameterSymbol.eval_eq_toSymbol a r.property, ha,
    e.smul_complexChartCompression_smulLeftCLM he
      (fun y hy ↦ hχ.self_of_nhdsSet y (Or.inl hy)) fun y hy ↦ hχ.self_of_nhdsSet y (Or.inr hy)]

/-- **Uniform pseudolocality.** If `P` is a weakly parametric pseudodifferential operator and `f`,
`g` are smooth functions with disjoint supports, then the family `u ↦ f · P(r) (g u)` is a weakly
parametric pseudodifferential operator of every frequency order `m'`, with the same anisotropy. -/
theorem mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) (m' : ℝ) :
    (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weakParameterPseudodifferentialOperators R d m' := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨(hP.1.comp_mulLeft g).mulLeft_comp f, fun e he φ ψ ↦ ?_⟩
  have hdisj (L L' : ℂ →L[ℝ] ℝ) : Disjoint (tsupport (chartPartCutoff he f L φ))
      (tsupport (chartPartCutoff he g L' ψ)) :=
    disjoint_left.2 fun y hy hy' ↦ disjoint_left.1 hfg
      (tsupport_chartPartCutoff_subset he f L φ hy).2
      (tsupport_chartPartCutoff_subset he g L' ψ hy').2
  choose b hb using fun L L' ↦
    exists_quantizeSchwartzValue_eq_complexChartCompression_of_disjoint hP he (hdisj L L') m'
  refine ⟨(b Complex.reCLM Complex.reCLM + Complex.I • b Complex.reCLM Complex.imCLM) +
    Complex.I • (b Complex.imCLM Complex.reCLM + Complex.I • b Complex.imCLM Complex.imCLM),
    fun r u x ↦ ?_⟩
  simp only [WeakParameterSymbol.quantizeSchwartzValue_toSymbol_add,
    WeakParameterSymbol.quantizeSchwartzValue_toSymbol_smul, smul_eq_mul, hb,
    complexChartCompression_mulLeft_comp, complexChartCompression_comp_mulLeft]

end TauCeti
