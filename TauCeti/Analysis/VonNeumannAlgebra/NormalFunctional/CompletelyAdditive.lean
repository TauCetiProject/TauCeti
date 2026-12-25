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
`M` that is the restriction of an ultraweakly continuous function on `B(H)` is normal
(`VonNeumannAlgebra.isNormalFunctional_of_continuous`); in particular so is every square-summable
vector functional `x ↦ ∑ₙ ⟪ηₙ, x ξₙ⟫`
(`VonNeumannAlgebra.isNormalFunctional_of_eq_tsum_inner`). Since every ultraweakly continuous
functional on `M` extends by Hahn–Banach to an ultraweakly continuous functional on `B(H)`, the
first statement applies to every element of the predual `M_*`.

The join of finitely many pairwise orthogonal projections is their sum
(`VonNeumannAlgebra.Projection.coe_finset_sup_of_pairwise`,
`VonNeumannAlgebra.Projection.mk_finset_sup_of_pairwise`), and these finite joins increase
strongly to the join of the whole family. Normality therefore turns finite additivity
into **complete additivity**: for every set `S` of pairwise orthogonal projections of `M` and every
normal functional `τ`, the family `τ p`, `p ∈ S`, is summable with sum `τ (sSup S)`
(`VonNeumannAlgebra.IsNormalFunctional.hasSum_sSup`), and likewise for indexed families
(`VonNeumannAlgebra.IsNormalFunctional.hasSum_iSup`). No positivity is needed. The converse, that
a completely additive positive functional is ultraweakly continuous, is the hard direction of the
normality criterion and is not proved here.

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
an ultraweakly continuous function on the operators of `H` is normal. -/
theorem isNormalFunctional_of_continuous {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    {φ : TauCeti.ContinuousLinearMapUltraweak ℂ H H → ℂ} (hφ : Continuous φ)
    (hτ : ∀ x : M.toStarSubalgebra, τ x = φ (.ofCLM x)) : M.IsNormalFunctional τ := by
  rw [isNormalFunctional_def]
  intro ι _ _ _ x y hmono hlim
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at hlim
  simp only [hτ]
  exact (hφ.tendsto _).comp
    (TauCeti.ContinuousLinearMapUltraweak.tendsto_ofCLM_of_monotone hmono hlim)

/-- **Square-summable vector functionals are normal.** If `τ x = ∑ₙ ⟪ηₙ, x ξₙ⟫` on `M` for
square-summable sequences `ξ` and `η` of vectors, then `τ` is normal. -/
theorem isNormalFunctional_of_eq_tsum_inner {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (ξ η : ℓ²(ℕ, H)) (hτ : ∀ x : M.toStarSubalgebra, τ x = ∑' n, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ) :
    M.IsNormalFunctional τ :=
  isNormalFunctional_of_continuous
    (TauCeti.ContinuousLinearMapUltraweak.continuous_tsum_inner_apply ξ η) hτ

/-! ### Finite and complete additivity on orthogonal projections -/

/-- The join of finitely many pairwise orthogonal projections is their sum. -/
theorem Projection.coe_finset_sup_of_pairwise {ι : Type*} {p : ι → M.Projection} {t : Finset ι}
    (hp : (t : Set ι).Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) :
    ((t.sup p : M.Projection) : H →L[ℂ] H) = ∑ i ∈ t, (p i : H →L[ℂ] H) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hle : t.sup p ≤ (p a)ᶜ := Finset.sup_le fun i hi ↦ le_compl_iff_mul_eq_zero.2 <|
      hp (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi ha)
    rw [Finset.sup_insert, Finset.sum_insert ha,
      coe_sup_of_mul_eq_zero (mul_eq_zero_comm.1 (le_compl_iff_mul_eq_zero.1 hle)),
      ih (hp.mono (by simp))]

/-- The join of finitely many pairwise orthogonal projections is their sum, as elements of `M`. So
every linear functional is additive on finite orthogonal families of projections. -/
theorem Projection.mk_finset_sup_of_pairwise {ι : Type*} {p : ι → M.Projection} {t : Finset ι}
    (hp : (t : Set ι).Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) :
    (⟨(t.sup p : M.Projection), (t.sup p).coe_mem⟩ : M.toStarSubalgebra) =
      ∑ i ∈ t, ⟨p i, (p i).coe_mem⟩ :=
  Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact coe_finset_sup_of_pairwise hp

/-- A family of pairwise orthogonal projections is injective on the indices of its nonzero
members, since a projection orthogonal to itself is zero. -/
theorem Projection.injOn_of_pairwise_mul_eq_zero {ι : Type*} {p : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) : Set.InjOn p {i | p i ≠ ⊥} :=
  fun i hi j _ hij ↦ by
    by_contra hne
    refine hi (coe_injective ?_)
    rw [coe_bot, ← (p i).mul_self]
    nth_rewrite 2 [hij]
    exact hp hne

/-- **Complete additivity of normal functionals.** A normal functional `τ` is summable over every
set `S` of pairwise orthogonal projections of `M`, with sum `τ (sSup S)`. The finite joins of `S`
increase strongly to `sSup S`, and on them `τ` is additive. -/
theorem IsNormalFunctional.hasSum_sSup {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsNormalFunctional τ) {S : Set M.Projection}
    (hS : S.Pairwise fun p q ↦ (p : H →L[ℂ] H) * q = 0) :
    HasSum (fun p : S ↦ τ ⟨p, (p : M.Projection).coe_mem⟩)
      (τ ⟨(sSup S : M.Projection), (sSup S).coe_mem⟩) := by
  classical
  let g (t : Finset S) : M.Projection := t.sup Subtype.val
  have hg : Monotone g := fun _ _ hst ↦ Finset.sup_mono hst
  have hsup : ⨆ t, g t = sSup S := by
    rw [sSup_eq_iSup', iSup_eq_iSup_finset fun p : S ↦ (p : M.Projection)]
    simp only [g, Finset.sup_eq_iSup]
  have hsum (t : Finset S) :
      τ ⟨g t, (g t).coe_mem⟩ = ∑ p ∈ t, τ ⟨p, (p : M.Projection).coe_mem⟩ := by
    rw [← map_sum, ← Projection.mk_finset_sup_of_pairwise fun p _ q _ hpq ↦
      hS p.property q.property (Subtype.coe_injective.ne hpq)]
  have hlim := hτ.tendsto (x := fun t ↦ ⟨g t, (g t).coe_mem⟩)
    (y := ⟨(sSup S : M.Projection), (sSup S).coe_mem⟩)
    (fun _ _ hst ↦ Projection.coe_le_coe.2 (hg hst))
    (by simpa only [hsup] using Projection.tendsto_toPointwiseConvergenceCLM_iSup_of_monotone hg)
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
    simp only [hpi, Projection.coe_bot]
    exact map_zero τ
  have h := (Equiv.Set.imageOfInjOn p s hinj).hasSum_iff.2 (hτ.hasSum_sSup hS)
  rw [hsup] at h
  exact (hasSum_subtype_iff_of_support_subset hsupp).1 h

end VonNeumannAlgebra
