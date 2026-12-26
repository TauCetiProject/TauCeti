/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Complete
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The classical symbols form a Fréchet space

For a frequency cutoff `χ`, a classical symbol `a ∼ ∑ⱼ χ(ξ) a_{m-j}` of order `m` is described by
its homogeneous terms `a_{m-j}` and its remainders `a - ∑_{j<N} χ(ξ) a_{m-j}` of order `m - N`
(`TauCeti.ClassicalSymbol.termsRemaindersCLM`). The topology of the classical symbols is induced by
this map into a countable product of spaces of homogeneous symbols and of symbols
(`TauCeti.ClassicalSymbol.isInducing_termsRemaindersCLM`). Its range is closed: terms `t j` and
symbols `r N` come from a classical symbol exactly when

`r_N(x, ξ) = r_0(x, ξ) - ∑_{j<N} χ(ξ) t_j(x, ξ)` for all `N`, `x` and `ξ`

(`TauCeti.ClassicalSymbol.mem_range_termsRemaindersCLM_iff`). Hence the classical symbols of order
`m` are first countable, and complete when the target `W` of their values `V →L[ℂ] W` is
(`TauCeti.ClassicalSymbol.instFirstCountableTopology`,
`TauCeti.ClassicalSymbol.instCompleteSpace`). They form a Fréchet space, to which the closed graph
theorem applies. For instance, applying a continuous real-linear map to the values of classical
symbols is continuous, since it is continuous on the full symbols
(`TauCeti.ClassicalSymbol.continuous_map`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5.
-/

public section

noncomputable section

open Topology

namespace TauCeti.ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

variable (n V W m) in
/-- The homogeneous terms `a_{m-j}` and the remainders `a - ∑_{j<N} χ(ξ) a_{m-j}`, for a fixed
frequency cutoff `χ`, of a classical symbol `a` of order `m`, as a continuous linear map into the
product of the spaces of homogeneous symbols of degree `m - j` and of symbols of order `m - N`. -/
def termsRemaindersCLM (χ : FrequencyCutoff (CoordinateSpace n)) :
    ClassicalSymbol n V W m →L[ℂ]
      ((j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j)) ×
        ((N : ℕ) → Symbol n V W (m - N)) :=
  (ContinuousLinearMap.pi (termCLM n V W m)).prod
    (ContinuousLinearMap.pi (remainderCLM n V W m χ))

variable (χ : FrequencyCutoff (CoordinateSpace n))

@[simp]
theorem termsRemaindersCLM_apply (a : ClassicalSymbol n V W m) :
    termsRemaindersCLM n V W m χ a = (a.term, a.remainder χ) := by
  simp [termsRemaindersCLM]

/-- The topology of the classical symbols is induced by the homogeneous terms and the remainders
for one frequency cutoff. -/
theorem isInducing_termsRemaindersCLM : IsInducing (termsRemaindersCLM n V W m χ) := by
  refine ⟨le_antisymm (termsRemaindersCLM n V W m χ).continuous.le_induced
    (continuous_id_iff_le.1 ?_)⟩
  -- For the induced topology the terms and remainders are continuous families by definition.
  let := TopologicalSpace.induced (termsRemaindersCLM n V W m χ) inferInstance
  have h : Continuous (termsRemaindersCLM n V W m χ) := continuous_induced_dom
  simp only [funext (termsRemaindersCLM_apply χ), continuous_prodMk, continuous_pi_iff] at h
  exact (continuous_iff_of_cutoff χ).2 h

/-- **The expansions of classical symbols.** Homogeneous symbols `t j` of degree `m - j` and symbols
`r N` of order `m - N` are the terms and the remainders of a classical symbol of order `m` exactly
when `r_N = r_0 - ∑_{j<N} χ(ξ) t_j` for every `N`. -/
theorem mem_range_termsRemaindersCLM_iff
    {p : ((j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j)) ×
      ((N : ℕ) → Symbol n V W (m - N))} :
    p ∈ Set.range (termsRemaindersCLM n V W m χ) ↔ ∀ N q, (p.2 N).coefficient q =
      (p.2 0).coefficient q - ∑ j ∈ Finset.range N, (cutoffSymbol χ (p.1 j)).coefficient q := by
  constructor
  · rintro ⟨a, rfl⟩ N q
    simp
  · intro h
    let a : ClassicalSymbol n V W m := ⟨Symbol.inclusion (by simp) (p.2 0), p.1,
      χ, fun N ↦ ⟨p.2 N, fun q ↦ by simpa using h N q⟩⟩
    refine ⟨a, ?_⟩
    rw [termsRemaindersCLM_apply]
    exact Prod.ext rfl (funext fun N ↦ Symbol.ext <| funext fun q ↦ by simp [a, h N q])

/-- The terms and remainders of the classical symbols form a closed subspace. -/
theorem isClosed_range_termsRemaindersCLM :
    IsClosed (Set.range (termsRemaindersCLM n V W m χ)) := by
  have hrange : Set.range (termsRemaindersCLM n V W m χ) = {p | ∀ N q, (p.2 N).coefficient q =
      (p.2 0).coefficient q - ∑ j ∈ Finset.range N, (cutoffSymbol χ (p.1 j)).coefficient q} :=
    Set.ext fun p ↦ mem_range_termsRemaindersCLM_iff χ
  simp only [hrange, Set.ofPred_forall]
  refine isClosed_iInter fun N ↦ isClosed_iInter fun q ↦ isClosed_eq
    ((Symbol.continuous_coefficient_apply q).comp ((continuous_apply N).comp continuous_snd)) ?_
  exact Continuous.sub
    ((Symbol.continuous_coefficient_apply q).comp ((continuous_apply 0).comp continuous_snd))
    (continuous_finsetSum _ fun j _ ↦ (Symbol.continuous_coefficient_apply q).comp
      ((continuous_cutoffSymbol V W _ χ).comp ((continuous_apply j).comp continuous_fst)))

instance instFirstCountableTopology : FirstCountableTopology (ClassicalSymbol n V W m) :=
  (isInducing_termsRemaindersCLM (default : FrequencyCutoff (CoordinateSpace n)))
    |>.firstCountableTopology

/-- **The classical symbols are complete.** For a complete `W`, the classical symbols of order `m`
with values in `V →L[ℂ] W` form a complete space for the coefficient and remainder seminorms, hence
a Fréchet space. -/
instance instCompleteSpace [CompleteSpace W] : CompleteSpace (ClassicalSymbol n V W m) :=
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  (completeSpace_iff_isComplete_range (AddMonoidHom.isUniformInducing_of_isInducing
    (isInducing_termsRemaindersCLM χ))).2 (isClosed_range_termsRemaindersCLM χ).isComplete

/-- **Coefficient maps are continuous on classical symbols.** For complete `W` and `W'`, the image
`a ↦ a.map Φ` of classical symbols of order `m` under a continuous real-linear map `Φ` of the
coefficient spaces is continuous. This is the closed graph theorem: the full symbols of the images
converge to the image of the limit. -/
theorem continuous_map [CompleteSpace W] {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [CompleteSpace W']
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) :
    Continuous fun a : ClassicalSymbol n V W m ↦ a.map Φ := by
  let L : ClassicalSymbol n V W m →ₗ[ℝ] ClassicalSymbol n V' W' m :=
    { toFun a := a.map Φ
      map_add' a b := ClassicalSymbol.ext <| Symbol.ext <| funext fun z ↦ by simp
      map_smul' c a := ClassicalSymbol.ext <| Symbol.ext <| funext fun z ↦ by
        simpa [← Complex.coe_smul] using Φ.map_smul c (a.toSymbol.coefficient z) }
  refine L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun a a₀ b ha hb ↦ ?_
  refine ClassicalSymbol.ext (tendsto_nhds_unique ((continuous_toSymbol.tendsto b).comp hb) ?_)
  simpa only [L, Function.comp_def, LinearMap.coe_mk, AddHom.coe_mk, toSymbol_map]
    using (((Symbol.continuous_map Φ).comp continuous_toSymbol).tendsto a₀).comp ha

end TauCeti.ClassicalSymbol
