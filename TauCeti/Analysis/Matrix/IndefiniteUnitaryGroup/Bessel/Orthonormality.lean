/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Orthonormality of Bessel functions on `U \ G`

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`, `U` its unipotent
Bessel group and `ι = TauCeti.splitInclusion ϱ N` the embedding of `U(κ)`. Let `ν` be a measure on
`U`, invariant under inversion and under conjugation by `ι(U(κ))`, for which the action of `U` on
`G` by left multiplication has an orbit cutoff, and let `μ` be a left invariant measure on `G`.
Then `ν.cutoffMeasure μ` computes integrals over `U \ G` of left `U`-invariant functions.

Let `W : G → E` be a Bessel function (`TauCeti.IsBesselFunction`) whose type `π` is irreducible,
with `E` a finite-dimensional complex inner product space. As a unitary continuous representation,
`π` is `TauCeti.StrongUnitary.toContRepresentation` of the composite of `π` with
`TauCeti.StrongUnitary.linearIsometryEquiv.symm`. The phase `ψ(σ(n))` by which `W` transforms
under `n ∈ U` (`TauCeti.besselPhase`) has norm one, so `y ↦ W(y) ⊗ W(y)^*` is left `U`-invariant,
and its integral over `U \ G` commutes with `π`. By Schur's lemma it is the scalar
`‖W‖₂² / dim E`. Hence:

* `TauCeti.IsBesselFunction.integral_inner_basis_mul_inner_eq_ite`: if `‖W‖₂² = dim E`, then for
  any orthonormal basis `b` of `E`, the Gram matrix `∫ ⟪b i, W⟫ ⟪W, b j⟫` over `U \ G` is the
  identity. The coordinates `⟪b i, W⟫` themselves change by the phase `ψ(σ(n))` under `n ∈ U`, so
  only their products are functions on `U \ G`;
* `TauCeti.IsBesselFunction.exists_integral_rankOne_eq_smul_id`: if `‖W‖₂² ≤ dim E`, then
  `∫ W ⊗ W^*` over `U \ G` is `c` times the identity for some `c ∈ [0, 1]`;
* `TauCeti.IsBesselFunction.integral_norm_inner_sq_le`: if `‖W‖₂² ≤ dim E`, then
  `∫ |⟪v, W⟫|² ≤ ‖v‖²` over `U \ G` for every `v ∈ E`.

These are the generic statements of
`TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality` for Bessel functions:
`U(κ)` acts on `G` by left multiplication through `ι`, and on `U` by conjugation through `ι`
(`Subgroup.semidirectGraphAction`), since `ι(U(κ))` normalises `U`
(`TauCeti.splitInclusion_mem_normalizer_besselU`).

The measure `ν` on `U` is a parameter: the results hold for any measure satisfying the invariance
and cutoff hypotheses above.

The statements assume `CompleteSpace E` alongside `FiniteDimensional ℂ E`, because
`TauCeti.StrongUnitary` is defined for complete spaces and Mathlib's
`FiniteDimensional.completeSpace` is not an instance.

## References

* The statements and the Schur lemma argument follow the Lean project grh-lean, in the
  community repository https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`, file
  `src/New/Spanning/Bessel/Orthonormality.lean`, declarations
  `New.IsBesselFunction.integral_mul_conj_eq`, `New.IsCutPair.exists_integral_cut_mul_conj_eq`,
  `New.IsCutPair.lintegral_sq_inner_cut_le` and `New.BesselSystem.orthonormal`. There the
  statements are about the full function and the cut of a cut pair, with values in `ℂ^I`, and the
  measure on `U \ G₁` is a fixed one; here they are about any Bessel function with values in a
  finite-dimensional inner product space, for any measures with the invariance properties above.
-/

public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace TauCeti.IsBesselFunction

open ContRepresentation

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  [MeasurableSpace (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : Matrix.unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- A Bessel function of type `π` transforms under `ι(U(κ))` by the continuous representation
attached to `π`. -/
private theorem apply_splitInclusion_mul_toContRepresentation (hW : IsBesselFunction ϱ N π W)
    (h : Matrix.unitaryGroup κ ℂ) (y : Matrix.unitaryGroupOf (splitGram ϱ (middleGram N))) :
    W (splitInclusion ϱ N h * y) =
      StrongUnitary.toContRepresentation (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)
        h (W y) := by
  rw [StrongUnitary.toContRepresentation_apply_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, StrongUnitary.linearIsometryEquiv_symm_apply,
    hW.apply_splitInclusion_mul]

variable [MeasurableMul (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableInv (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableSMul₂ (besselU ϱ (middleGram (κ := κ) N))
    (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {ν : Measure (besselU ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsInvInvariant]
  [HasOrbitCutoff ν (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {μ : Measure (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))} [SFinite μ]
  [μ.IsMulLeftInvariant] [FiniteDimensional ℂ E]

/-- **The second moment of a Bessel function of irreducible type over `U \ G` is scalar.** Let
`W` be a Bessel function whose type `π` is irreducible, `ν` a measure on `U` invariant under
inversion and under conjugation by `ι(U(κ))` with an orbit cutoff, and `μ` a left invariant
measure on `G`. Then `∫ W ⊗ W^*` over `U \ G` is `‖W‖₂² / dim E` times the identity.

No integrability is assumed. If `‖W‖²` is not integrable, then neither is `W ⊗ W^*`, whose
operator norm is `‖W‖²`, and both Bochner integrals are `0`, so the identity holds trivially. -/
theorem integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν) :
    (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) =
      ((↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) / Module.finrank ℂ E) •
        ContinuousLinearMap.id ℂ E :=
  IsUnitary.integral_rankOne_cutoffMeasure_eq_smul_id
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable

/-- **Normalised Bessel functions of irreducible type have orthonormal coordinates.** Let `W` be a
Bessel function whose type `π` is irreducible, with `‖W‖₂² = dim E` over `U \ G`, for a measure
`ν` on `U` invariant under inversion and under conjugation by `ι(U(κ))` with an orbit cutoff and a
left invariant measure `μ` on `G`. Then for every orthonormal basis `b` of `E`, the integral of
`⟪b i, W⟫ ⟪W, b j⟫` over `U \ G` is `1` if `i = j` and `0` otherwise. -/
theorem integral_inner_basis_mul_inner_eq_ite (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) (i j : ι)
    (hnorm : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) = Module.finrank ℂ E) :
    (∫ y, ⟪b i, W y⟫_ℂ * ⟪W y, b j⟫_ℂ ∂ν.cutoffMeasure μ) = if i = j then 1 else 0 :=
  IsUnitary.integral_inner_basis_mul_inner_eq_ite_cutoffMeasure
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable b i j hnorm

/-- **The second moment of a Bessel function with `‖W‖₂² ≤ dim E` is a contraction.** Let `W` be a
Bessel function whose type `π` is irreducible, with `‖W‖₂² ≤ dim E` over `U \ G`, for a measure
`ν` on `U` invariant under inversion and under conjugation by `ι(U(κ))` with an orbit cutoff and a
left invariant measure `μ` on `G`. Then `∫ W ⊗ W^*` over `U \ G` is `c` times the identity for
some `c ∈ [0, 1]`. This is the case used for the cut of a Bessel function.

No integrability is assumed: if `‖W‖²` is not integrable, both Bochner integrals are `0`, the
bound `‖W‖₂² ≤ dim E` holds trivially and the conclusion holds with `c = 0`. -/
theorem exists_integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) = (c : ℂ) • ContinuousLinearMap.id ℂ E :=
  IsUnitary.exists_integral_rankOne_cutoffMeasure_eq_smul_id
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable hle

/-- **Testing a Bessel function with `‖W‖₂² ≤ dim E` against a vector is an `L²` contraction.**
Let `W` be a Bessel function whose type `π` is irreducible, with `‖W‖²` integrable and
`‖W‖₂² ≤ dim E` over `U \ G`, for a measure `ν` on `U` invariant under inversion and under
conjugation by `ι(U(κ))` with an orbit cutoff and a left invariant measure `μ` on `G`. Then the
integral of `|⟪v, W⟫|²` over `U \ G` is at most `‖v‖²` for every `v ∈ E`. This is the case used
for the cut of a Bessel function. -/
theorem integral_norm_inner_sq_le (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hL2 : Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ)) (v : E)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    (∫ y, ‖⟪v, W y⟫_ℂ‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ ‖v‖ ^ 2 :=
  IsUnitary.integral_norm_inner_sq_cutoffMeasure_le
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable hL2 v hle

end TauCeti.IsBesselFunction
