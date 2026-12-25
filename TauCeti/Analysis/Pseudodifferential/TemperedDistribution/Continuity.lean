/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Barrelled
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Adjoint.Continuity
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Continuity in the symbol of operators on tempered distributions

Let `t ↦ a t` be a continuous family of scalar symbols of order `m`, for the Fréchet topology of
the symbol class, all vanishing at positions outside one compact set `K`. This file proves that

* for a Schwartz function `φ`, the transposes `t ↦ Op(a t)ᵗ φ` form a continuous family in Schwartz
  space (`TauCeti.Symbol.continuous_transposeUniformCLM_apply`);
* for a tempered distribution `T`, the distributions `t ↦ Op(a t) T` form a continuous family
  (`TauCeti.Symbol.continuous_quantizeTempered_apply`);
* if `Op(ψ a)`, for a cutoff `ψ ∈ C_c^∞`, restricts for every symbol `a` to a bounded operator
  `X → Y` from a normed space to a Banach space of tempered distributions, then `a ↦ Op(ψ a)` is
  continuous into the bounded operators `X → Y` with the operator norm
  (`TauCeti.Symbol.continuous_of_comp_eq_quantizeTempered_smulLeft`).

The last statement turns a mapping property, proved for one symbol at a time, into an estimate by
finitely many seminorms of the symbol. By the closed graph theorem `a ↦ Op(ψ a) u` is continuous
into `Y` for each `u`, since it is continuous into the tempered distributions, and by the
Banach–Steinhaus theorem this holds uniformly for `u` in the unit ball. Both theorems apply since
the symbols of order `m` form a Fréchet space.

The first statement also uses that this space is barrelled: it reduces the continuity into Schwartz
space to the continuity of each value `∂^w (Op(a t)ᵗ φ) (x)`. The transpose is, up to conjugations,
the quantization of the adjoint symbol, whose values are continuous in the symbol, and its
derivatives are given by the commutator formula
`∂_v (Op(a)ᵗ φ) = Op(a)ᵗ (∂_v φ) + Op(∂_{x, v} a)ᵗ φ`
(`TauCeti.Symbol.lineDerivOp_transposeUniformCLM`).

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §§1–2.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open Filter Topology
open scoped SchwartzMap LineDeriv ContDiff ComplexConjugate

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### The transpose -/

section Transpose

/-- The directional derivative `a ↦ ∂_{x, v} a` in the position is continuous. -/
@[fun_prop]
theorem continuous_lineSpatialDeriv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (v : CoordinateSpace n) :
    Continuous (lineSpatialDeriv v : Symbol n V W m → Symbol n V W m) := by
  simp only [funext (lineSpatialDeriv_apply v)]
  exact continuous_finsetSum _ fun j _ ↦
    (continuous_spatialDeriv j).const_smul ((v j : ℝ) : ℂ)

/-- For a symbol `a` with compact spatial support, `Op(a)ᵗ φ = conj (Op(a*) (conj φ))`, with the
adjoint symbol `a*`. -/
theorem HasCompactSpatialSupport.transposeUniformCLM_apply_eq_conj {a : Symbol n ℂ ℂ m}
    (ha : a.HasCompactSpatialSupport) (φ : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    transposeUniformCLM a ha.isUniform φ x =
      conj (quantizeSchwartzValue (adjoint a ha).coefficient (SchwartzMap.conjCLM φ) x) := by
  rw [Symbol.transposeUniformCLM_apply, ← quantizeUniformCLM_adjoint a ha, quantizeUniformCLM_apply]

variable {X : Type*} [TopologicalSpace X] {a : X → Symbol n ℂ ℂ m} {K : Set (CoordinateSpace n)}

/-- The derivatives `∂^w (Op(a t)ᵗ φ) (x)` at one point depend continuously on `t`, for a continuous
family of symbols vanishing outside one compact set. -/
private theorem continuous_iteratedLineDerivOp_transposeUniformCLM_apply (l : ℕ)
    (w : Fin l → CoordinateSpace n) (ha : Continuous a) (hK : IsCompact K)
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) (φ : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    Continuous fun t ↦ ∂^{w} (transposeUniformCLM (a t)
      (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩).isUniform φ) x := by
  induction l generalizing a φ with
  | zero =>
    simp only [LineDeriv.iteratedLineDerivOp_fin_zero,
      (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK _⟩).transposeUniformCLM_apply_eq_conj]
    exact Complex.continuous_conj.comp ((continuous_quantizeSchwartzValue_apply _ x).comp
      (ha.symbol_adjoint hK haK))
  | succ l ih =>
    simp only [LineDeriv.iteratedLineDerivOp_succ_right, lineDerivOp_transposeUniformCLM,
      LineDeriv.iteratedLineDerivOp_add, add_apply]
    exact (ih _ ha haK _).add (ih _ ((continuous_lineSpatialDeriv _).comp ha)
      (fun t ↦ coefficient_lineSpatialDeriv_eq_zero hK.isClosed (haK t) _) φ)

/-- For a compact set `K` of positions there is a smooth compactly supported cutoff `ψ` such that
`ψ a = a` for every symbol `a` vanishing at positions outside `K`. -/
theorem exists_smulLeft_eq_self {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (hK : IsCompact K) :
    ∃ (ψ : CoordinateSpace n → ℂ) (hψ : ContDiff ℝ ∞ ψ), HasCompactSupport ψ ∧
      ∀ a : Symbol n V W m, (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → smulLeft hψ a = a := by
  obtain ⟨ψ, hψ, -, h1, hc, -⟩ := hK.exists_contDiff_cutoff isOpen_univ (Set.subset_univ K)
  refine ⟨Complex.ofRealCLM ∘ ψ, Complex.ofRealCLM.contDiff.comp hψ,
    hc.comp_left Complex.ofReal_zero, fun a haK ↦ Symbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_)⟩
  rw [coefficient_smulLeft_ofReal]
  by_cases hx : x ∈ K
  · simp [show ψ x = 1 from interior_subset (h1 hx)]
  · simp [haK x hx ξ]

/-- For a cutoff `ψ ∈ C_c^∞`, the function `Op(ψ a)ᵗ φ ∈ 𝓢` depends continuously on the symbol
`a` of order `m`. -/
private theorem continuous_transposeUniformCLM_smulLeft_apply {ψ : CoordinateSpace n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    Continuous fun a : Symbol n ℂ ℂ m ↦ transposeUniformCLM (smulLeft hψ a)
      (hasCompactSpatialSupport_smulLeft hψ hψc a).isUniform φ := by
  have hu (a : Symbol n ℂ ℂ m) := (hasCompactSpatialSupport_smulLeft hψ hψc a).isUniform
  let L : Symbol n ℂ ℂ m →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ) :=
    { toFun a := transposeUniformCLM (smulLeft hψ a) (hu a) φ
      map_add' a b := by
        rw [← add_apply, ← transposeUniformCLM_add (hu a) (hu b)]
        exact congr($(transposeUniformCLM_congr _ _ (by ext; simp [smul_add])) φ)
      map_smul' c a := by
        rw [RingHom.id_apply, ← smul_apply, ← transposeUniformCLM_smul (hu a)]
        exact congr($(transposeUniformCLM_congr _ _ (by ext; simp [mul_left_comm])) φ) }
  exact L.continuous_of_forall_continuous_iteratedLineDerivOp fun l w x ↦
    continuous_iteratedLineDerivOp_transposeUniformCLM_apply l w (continuous_smulLeft hψ) hψc
      (fun a y hy ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) φ x

/-- **The transpose depends continuously on the symbol.** If `t ↦ a t` is a continuous family of
symbols of order `m`, all vanishing at positions outside one compact set, then for each Schwartz
function `φ` the Schwartz functions `Op(a t)ᵗ φ` depend continuously on `t`. -/
theorem continuous_transposeUniformCLM_apply (ha : Continuous a) (hK : IsCompact K)
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    Continuous fun t ↦ transposeUniformCLM (a t)
      (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩).isUniform φ := by
  obtain ⟨ψ, hψ, hψc, h⟩ := exists_smulLeft_eq_self (V := ℂ) (W := ℂ) hK
  refine ((continuous_transposeUniformCLM_smulLeft_apply hψ hψc φ).comp ha).congr fun t ↦ ?_
  exact congr($(transposeUniformCLM_congr _ _ (by rw [h _ (haK t)])) φ)

end Transpose

/-! ### Tempered distributions -/

section Tempered

/-- **The action on tempered distributions depends continuously on the symbol.** If `t ↦ a t` is a
continuous family of symbols of order `m`, all vanishing at positions outside one compact set, then
for each tempered distribution `T` the tempered distributions `Op(a t) T` depend continuously on
`t`. -/
theorem continuous_quantizeTempered_apply {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] {X : Type*}
    [TopologicalSpace X] {a : X → Symbol n ℂ ℂ m} (ha : Continuous a) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0)
    (T : 𝓢'(CoordinateSpace n, F)) :
    Continuous fun t ↦ quantizeTempered F (a t)
      (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩).isUniform T :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦
    (T.continuous.comp (continuous_transposeUniformCLM_apply ha hK haK φ)).congr fun _ ↦
      (quantizeTempered_apply_apply _ _ T φ).symm

/-- **Mapping properties are continuous in the symbol.** Let `X` be a normed space and `Y` a Banach
space, both of tempered distributions, through a map `j : X → 𝓢'` and a continuous injection
`i : Y → 𝓢'`. Suppose that for a cutoff `ψ ∈ C_c^∞` and every symbol `a` of order `m` the operator
`Op(ψ a)` restricts to a bounded operator `B a : X → Y`. Then `B a` depends continuously on `a` in
the operator norm. By the closed graph and Banach–Steinhaus theorems no estimate of `B a` in terms
of `a` has to be known. -/
theorem continuous_of_comp_eq_quantizeTempered_smulLeft {F X Y : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (j : X → 𝓢'(CoordinateSpace n, F))
    (i : Y →L[ℂ] 𝓢'(CoordinateSpace n, F)) (hi : Function.Injective i)
    (B : Symbol n ℂ ℂ m →ₗ[ℂ] X →L[ℂ] Y)
    (hB : ∀ a u, i (B a u) = quantizeTempered F (smulLeft hψ a)
      (hasCompactSpatialSupport_smulLeft hψ hψc a).isUniform (j u)) : Continuous B := by
  refine B.continuous_of_barrelledSpace fun u ↦ ?_
  -- The graph of `a ↦ Op(ψ a) u` is closed, by continuity into the tempered distributions.
  have hc : Continuous fun a ↦ i (B a u) := by
    simp only [hB]
    exact continuous_quantizeTempered_apply (continuous_smulLeft hψ) hψc
      (fun a y hy ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) (j u)
  refine ((ContinuousLinearMap.apply ℂ Y u).toLinearMap ∘ₗ B)
    |>.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun a a₀ y ha hy ↦ hi ?_
  exact tendsto_nhds_unique ((i.continuous.tendsto y).comp hy) ((hc.tendsto a₀).comp ha)

end Tempered

end Symbol

end TauCeti
