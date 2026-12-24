/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Topology
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete

/-!
# The homogeneous symbols form a Fréchet space

The homogeneous symbols of degree `m` on `ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W` carry the `C^∞`
seminorms on compact sets of positions times the unit sphere
(`TauCeti.HomogeneousSymbol.withSeminorms`). Multiplication by a frequency cutoff `χ` identifies
them, as a topological vector space, with a subspace of the symbols of order `m`
(`TauCeti.HomogeneousSymbol.isInducing_cutoffSymbol`). The subspace is closed: a symbol `b` has the
form `χ(ξ) a(x, ξ)` with `a` homogeneous of degree `m` exactly when it satisfies the pointwise
equations `b(x, ξ) = χ(ξ) (‖ξ‖ / 2)^m b(x, 2 ξ / ‖ξ‖)`
(`TauCeti.HomogeneousSymbol.mem_range_cutoffSymbol_iff`), since `χ = 1` at the frequencies of norm
`2`. Hence the homogeneous symbols are first countable, and complete when `W` is
(`TauCeti.HomogeneousSymbol.instFirstCountableTopology`,
`TauCeti.HomogeneousSymbol.instCompleteSpace`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2: the identification
  of homogeneous symbols with symbols through a frequency cutoff.
-/

public section

noncomputable section

open Topology
open scoped ContDiff

namespace TauCeti.HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

instance instUniformSpace :
    UniformSpace (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :=
  fast_instance% (seminormFamily n V W m).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup :
    IsUniformAddGroup (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isUniformAddGroup

variable (χ : FrequencyCutoff (CoordinateSpace n))

/-- The topology of the homogeneous symbols of degree `m` is induced from the symbols of order `m`
by the cut-off terms `a ↦ χ(ξ) a(x, ξ)`. -/
theorem isInducing_cutoffSymbol :
    IsInducing (cutoffSymbol χ :
      HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m → Symbol n V W m) := by
  refine ⟨le_antisymm (continuous_cutoffSymbol V W m χ).le_induced (continuous_id_iff_le.1 ?_)⟩
  -- For the induced topology the cut-off terms are a continuous family by definition.
  let := TopologicalSpace.induced (cutoffSymbol χ :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m → Symbol n V W m) inferInstance
  exact continuous_of_coefficient_eq continuous_induced_dom fun a x ξ hξ ↦
    coefficient_cutoffSymbol_of_two_le_norm χ a hξ.le

/-- **The cut-off terms of homogeneous symbols.** A symbol `b` of order `m` has the form
`χ(ξ) a(x, ξ)` for a homogeneous symbol `a` of degree `m` exactly when it is determined by its
values at the frequencies of norm `2` as `b(x, ξ) = χ(ξ) ‖ξ‖^m 2^(-m) b(x, 2 ξ / ‖ξ‖)`. -/
theorem mem_range_cutoffSymbol_iff {b : Symbol n V W m} :
    b ∈ Set.range (cutoffSymbol χ :
        HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m → Symbol n V W m) ↔
      ∀ x ξ, b.coefficient (x, ξ) =
        χ ξ • ‖ξ‖ ^ m • (2 : ℝ) ^ (-m) • b.coefficient (x, (2 : ℝ) • ‖ξ‖⁻¹ • ξ) := by
  have hχ0 : χ (0 : CoordinateSpace n) = 0 := χ.apply_eq_zero_of_norm_le_one (by simp)
  constructor
  · rintro ⟨a, rfl⟩ x ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hχ0]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [coefficient_cutoffSymbol, coefficient_cutoffSymbol_of_two_le_norm χ a
      (by simp [norm_smul, hn.ne']), a.homogeneous _ _ _ two_pos,
      a.homogeneous _ _ _ (inv_pos.2 hn), smul_smul ((2 : ℝ) ^ (-m)),
      ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_smul, smul_smul (‖ξ‖ ^ m),
      ← Real.mul_rpow hn.le (inv_pos.2 hn).le, mul_inv_cancel₀ hn.ne', Real.one_rpow, one_smul]
  · intro h
    refine ⟨ofSphere m (fun p ↦ (2 : ℝ) ^ (-m) • b.coefficient (p.1, (2 : ℝ) • p.2))
      ((b.contDiff_coefficient.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).const_smul
        _).contDiffOn, Symbol.ext <| funext fun ⟨x, ξ⟩ ↦ ?_⟩
    rw [coefficient_cutoffSymbol, h x ξ]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hχ0]
    · rw [coefficient_ofSphere_of_ne_zero _ _ hξ]

/-- The cut-off terms `χ(ξ) a(x, ξ)` of homogeneous symbols form a closed subspace of the symbols of
order `m`. -/
theorem isClosed_range_cutoffSymbol :
    IsClosed (Set.range (cutoffSymbol χ :
      HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m → Symbol n V W m)) := by
  have hev (x ξ : CoordinateSpace n) :
      Continuous fun b : Symbol n V W m ↦ b.coefficient (x, ξ) := by
    simpa using Symbol.continuous_mixedDeriv (V := V) (W := W) (m := m) [] [] x ξ
  have hrange : Set.range (cutoffSymbol χ :
      HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m → Symbol n V W m) =
      {b | ∀ x ξ, b.coefficient (x, ξ) =
        χ ξ • ‖ξ‖ ^ m • (2 : ℝ) ^ (-m) • b.coefficient (x, (2 : ℝ) • ‖ξ‖⁻¹ • ξ)} :=
    Set.ext fun b ↦ mem_range_cutoffSymbol_iff χ
  simp only [hrange, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun ξ ↦ isClosed_eq (hev x ξ)
    (by fun_prop)

instance instFirstCountableTopology :
    FirstCountableTopology (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :=
  (isInducing_cutoffSymbol
    (default : FrequencyCutoff (CoordinateSpace n))).firstCountableTopology

/-- **The homogeneous symbols are complete.** For a complete `W`, the homogeneous symbols of degree
`m` with values in `V →L[ℂ] W` form a complete space for the `C^∞` seminorms on compact sets of
positions times the unit sphere, hence a Fréchet space. -/
instance instCompleteSpace [CompleteSpace W] :
    CompleteSpace (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :=
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  (completeSpace_iff_isComplete_range (AddMonoidHom.isUniformInducing_of_isInducing
    (isInducing_cutoffSymbol χ))).2 (isClosed_range_cutoffSymbol χ).isComplete

end TauCeti.HomogeneousSymbol
