/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence

/-!
# Ultraweakly continuous functionals are normal and completely additive

Let `M` be a concrete von Neumann algebra on a complex Hilbert space `H`. This file proves the easy
half of the comparison between ultraweak continuity and normality of linear functionals on `M`, and
the complete additivity of normal functionals on orthogonal families of projections.

A monotone net of operators converging strongly converges ultraweakly
(`TauCeti.ContinuousLinearMapUltraweak.tendsto_ofCLM_of_monotone`). Hence a linear functional on
`M` that agrees on `M` with a function on `B(H)` that is ultraweakly continuous on `M` is normal
(`VonNeumannAlgebra.isNormalFunctional_of_continuousOn`); in particular so is every
square-summable vector functional `x ↦ ∑ₙ ⟪ηₙ, x ξₙ⟫`
(`VonNeumannAlgebra.isNormalFunctional_of_eq_tsum_inner`).

The join of finitely many pairwise orthogonal projections is their sum
(`VonNeumannAlgebra.Projection.mk_finset_sup_of_pairwise`), and these finite joins increase
strongly to the join of the whole family
(`VonNeumannAlgebra.Projection.tendsto_toPointwiseConvergenceCLM_finset_sup_sSup`). Normality
therefore turns finite additivity into **complete additivity**: for every set `S` of pairwise
orthogonal projections of `M` and every normal functional `τ`, the family `τ p`, `p ∈ S`, is
summable with sum `τ (sSup S)` (`VonNeumannAlgebra.IsNormalFunctional.hasSum_sSup`), and
likewise for indexed families (`VonNeumannAlgebra.IsNormalFunctional.hasSum_iSup`). No positivity
is needed. The converse, that a completely additive positive functional is ultraweakly continuous,
is the hard direction of the normality criterion and is not proved here.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Definition 2.5.1 and
  Theorem 2.5.5.
* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 4, §2.
-/

public section

open Filter Topology
open scoped InnerProductSpace lp

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-! ### Ultraweakly continuous functionals are normal -/

/-- **Ultraweak continuity implies normality.** A linear functional on `M` that agrees on `M` with
a function on the operators of `H` that is ultraweakly continuous on `M` is normal. -/
theorem isNormalFunctional_of_continuousOn {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    {φ : TauCeti.ContinuousLinearMapUltraweak ℂ H H → ℂ}
    (hφ : ContinuousOn φ
      (Set.range fun x : M.toStarSubalgebra ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H)))
    (hτ : ∀ x : M.toStarSubalgebra, τ x = φ (.ofCLM x)) : M.IsNormalFunctional τ := by
  rw [isNormalFunctional_def]
  intro ι _ _ _ x y hmono hlim
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at hlim
  simp only [hτ]
  exact (hφ _ ⟨y, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨TauCeti.ContinuousLinearMapUltraweak.tendsto_ofCLM_of_monotone hmono hlim,
      .of_forall fun i ↦ ⟨x i, rfl⟩⟩)

/-- **Square-summable vector functionals are normal.** If `τ x = ∑ₙ ⟪ηₙ, x ξₙ⟫` on `M` for
square-summable sequences `ξ` and `η` of vectors, then `τ` is normal. -/
theorem isNormalFunctional_of_eq_tsum_inner {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (ξ η : ℓ²(ℕ, H)) (hτ : ∀ x : M.toStarSubalgebra, τ x = ∑' n, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ) :
    M.IsNormalFunctional τ :=
  isNormalFunctional_of_continuousOn
    (TauCeti.ContinuousLinearMapUltraweak.continuous_tsum_inner_apply ξ η).continuousOn hτ

/-! ### Complete additivity on orthogonal projections -/

/-- **Complete additivity of normal functionals.** A normal functional `τ` is summable over every
set `S` of pairwise orthogonal projections of `M`, with sum `τ (sSup S)`. -/
theorem IsNormalFunctional.hasSum_sSup {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsNormalFunctional τ) {S : Set M.Projection}
    (hS : S.Pairwise fun p q ↦ (p : H →L[ℂ] H) * q = 0) :
    HasSum (fun p : S ↦ τ ⟨p, (p : M.Projection).coe_mem⟩)
      (τ ⟨(sSup S : M.Projection), (sSup S).coe_mem⟩) := by
  -- The finite joins of `S` increase strongly to `sSup S`, and on them `τ` is additive.
  classical
  let g (t : Finset S) : M.Projection := t.sup Subtype.val
  have hsum (t : Finset S) :
      τ ⟨g t, (g t).coe_mem⟩ = ∑ p ∈ t, τ ⟨p, (p : M.Projection).coe_mem⟩ := by
    rw [← map_sum, ← Projection.mk_finset_sup_of_pairwise fun p _ q _ hpq ↦
      hS p.property q.property (Subtype.coe_injective.ne hpq)]
  have hlim := hτ.tendsto (x := fun t ↦ ⟨g t, (g t).coe_mem⟩)
    (y := ⟨(sSup S : M.Projection), (sSup S).coe_mem⟩)
    (fun _ _ hst ↦ Projection.coe_le_coe.2 (Finset.sup_mono hst))
    (Projection.tendsto_toPointwiseConvergenceCLM_finset_sup_sSup S)
  rw [HasSum, SummationFilter.unconditional_filter]
  simpa only [hsum] using hlim

/-- **Complete additivity of normal functionals**, indexed form: if the projections `p i` of `M`
are pairwise orthogonal, then `∑ i, τ (p i) = τ (⨆ i, p i)` for every normal functional `τ`. -/
theorem IsNormalFunctional.hasSum_iSup {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsNormalFunctional τ) {ι : Type*} {p : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) :
    HasSum (fun i ↦ τ ⟨p i, (p i).coe_mem⟩)
      (τ ⟨(⨆ i, p i : M.Projection), (⨆ i, p i).coe_mem⟩) := by
  -- Discard the indices where `p i = ⊥`: on the others `p` is injective, so the sum is the sum
  -- over the set of nonzero values of `p`.
  let s : Set ι := {i | p i ≠ ⊥}
  have hinj : Set.InjOn p s := Projection.injOn_of_pairwise_mul_eq_zero hp
  have hS : (p '' s).Pairwise fun q r ↦ (q : H →L[ℂ] H) * r = 0 := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
    exact hp fun h ↦ hne (congrArg p h)
  have hsup : sSup (p '' s) = ⨆ i, p i := by
    rw [sSup_image]
    refine le_antisymm (iSup₂_le fun i _ ↦ le_iSup p i) (iSup_le fun i ↦ ?_)
    by_cases hi : p i = ⊥
    · simp [hi]
    · exact le_iSup₂_of_le (f := fun i (_ : i ∈ s) ↦ p i) i hi le_rfl
  have hsupp : Function.support (fun i ↦ τ ⟨p i, (p i).coe_mem⟩) ⊆ s := fun i hi hpi ↦ hi <| by
    have h0 : (⟨p i, (p i).coe_mem⟩ : M.toStarSubalgebra) = 0 := Subtype.ext (by simp [hpi])
    dsimp only
    rw [h0, map_zero]
  have h := (Equiv.Set.imageOfInjOn p s hinj).hasSum_iff.2 (hτ.hasSum_sSup hS)
  rw [hsup] at h
  exact (hasSum_subtype_iff_of_support_subset hsupp).1 h

end VonNeumannAlgebra
