/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.PositiveDefinite.FinitelyAtomic
import TauCeti.Analysis.PositiveDefinite.Inner

/-!
# The truncated trigonometric moment problem

Let `φ : ℤ → ℂ` and `N : ℕ`. The Toeplitz section `toeplitzSection φ N`, with entry `φ (j - k)`
in row `j` and column `k`, is positive semidefinite exactly when the values `φ k`, `|k| < N`, are
the moments `∑_{z ∈ s} w z zᵏ` of positive weights at `r` distinct points of the circle, where
`r` is the rank of the section (the Carathéodory–Fejér theorem). Equivalently, they are the
moments `∫ zᵏ dμ(z)` of some finite measure `μ` on the circle (the Carathéodory–Toeplitz
theorem).

The proof extends the data to a positive-definite sequence on all of `ℤ`. Its first step follows
the proof of Theorem 1 of Yang and Xie (pp. 4–5). Write the transposed section as the Gram matrix
of vectors `v₀, …, v_{N-1}` of an `N`-dimensional complex inner product space `H`, so that
`⟪vⱼ, vₖ⟫ = φ (k - j)`. The Toeplitz structure says that the families `v₀, …, v_{N-2}` and
`v₁, …, v_{N-1}` have the same Gram matrix, so a unitary `U` of `H` maps each `vⱼ` to `vⱼ₊₁`
(`TauCeti.exists_linearIsometryEquiv_of_inner_eq`). Then `vⱼ = Uʲ v₀`, and
`ψ t = ⟪v₀, Uᵗ v₀⟫` is a positive-definite sequence that agrees with `φ` on `|k| < N`. Its section
of size `N + 1` is the Gram matrix of `N + 1` vectors in the `N`-dimensional space `H`, so it is
not positive definite. Herglotz's theorem and the finitely atomic case
(`TauCeti.exists_finset_of_not_posDef_toeplitzSection`) then represent `ψ` by at most `N`
positive point masses, whose number is the rank of the section of size `N`.

Here the proof departs from Yang and Xie, who diagonalise `U` and treat the full-rank case
separately: Herglotz's theorem supplies the representing measure instead, and the rank formula for
atomic moment sequences counts its atoms.

## Main results

* `TauCeti.exists_isPositiveDefiniteSub_of_posSemidef_toeplitzSection`: a positive semidefinite
  Toeplitz section of size `N` is the section of a positive-definite sequence on `ℤ` whose section
  of size `N + 1` is not positive definite.
* `TauCeti.posSemidef_toeplitzSection_iff_exists_finset`: the Carathéodory–Fejér decomposition.
* `TauCeti.posSemidef_toeplitzSection_iff_exists_measure`: the Carathéodory–Toeplitz theorem.

## References

* Zai Yang and Lihua Xie, *Frequency-selective Vandermonde decomposition of Toeplitz matrices
  with applications*, arXiv:1605.02431, Theorem 1, p. 4, and its proof, pp. 4–5 (the
  Carathéodory–Fejér decomposition of a positive semidefinite Toeplitz matrix, with as many atoms
  as its rank; the Gram factorization and unitary shift used here).
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

/-- If a stationary family lies in a complex inner product space `H` of dimension at most `N`, the
Toeplitz section of size `N + 1` of its lag function is not positive definite: it is the
transposed Gram matrix of `N + 1` vectors of `H`. -/
private theorem IsInnerStationary.not_posDef_toeplitzSection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {X : ℤ → H} (hX : IsInnerStationary ℂ X)
    {N : ℕ} (hN : Module.finrank ℂ H ≤ N) :
    ¬(toeplitzSection (fun t ↦ ⟪X 0, X t⟫_ℂ) (N + 1)).PosDef := by
  intro hpos
  have heq : toeplitzSection (fun t ↦ ⟪X 0, X t⟫_ℂ) (N + 1) =
      (Matrix.gram ℂ fun i : Fin (N + 1) ↦ X i).transpose := by
    ext i j
    simp only [toeplitzSection_apply, Matrix.transpose_apply, Matrix.gram_apply]
    exact (isInnerStationary_iff.mp hX j i).symm
  rw [heq] at hpos
  have := (Matrix.linearIndependent_of_posDef_gram hpos.transpose).fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- The orbit `t ↦ Uᵗ x` of a vector under a unitary `U` is inner-stationary. -/
private theorem isInnerStationary_zpow_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    IsInnerStationary ℂ fun t : ℤ ↦ (U ^ t) x :=
  isInnerStationary_iff.mpr fun s t ↦ by
    have hst : U ^ t = U ^ s * U ^ (t - s) := by rw [← zpow_add, add_sub_cancel]
    simp [hst, LinearIsometryEquiv.inner_map_map]

/-- **Positive-definite extension of a Toeplitz section.** If the Toeplitz section of size `N` of
`φ : ℤ → ℂ` is positive semidefinite, some positive-definite sequence `ψ` on `ℤ` agrees with `φ`
on `|k| < N` and has a section of size `N + 1` that is not positive definite. -/
theorem exists_isPositiveDefiniteSub_of_posSemidef_toeplitzSection {φ : ℤ → ℂ} {N : ℕ}
    (h : (toeplitzSection φ N).PosSemidef) :
    ∃ ψ : ℤ → ℂ, IsPositiveDefiniteSub ψ ∧ (∀ k : ℤ, |k| < N → ψ k = φ k) ∧
      ¬(toeplitzSection ψ (N + 1)).PosDef := by
  rcases N with _ | n
  · -- the zero sequence, the lag function of the zero family in the zero space
    have hX : IsInnerStationary ℂ (0 : ℤ → EuclideanSpace ℂ (Fin 0)) :=
      isInnerStationary_iff.mpr fun _ _ ↦ by simp
    exact ⟨_, hX.isPositiveDefiniteSub, fun k hk ↦ absurd hk (by simp),
      hX.not_posDef_toeplitzSection (by simp)⟩
  -- Gram vectors of the transposed section: `⟪vⱼ, vₖ⟫ = φ (k - j)`
  obtain ⟨v, hv⟩ := Matrix.posSemidef_iff_exists_eq_gram.mp h.transpose
  have hinner (j k : Fin (n + 1)) : ⟪v j, v k⟫_ℂ = φ ((k : ℤ) - (j : ℤ)) := by
    rw [← Matrix.gram_apply, ← hv, Matrix.transpose_apply, toeplitzSection_apply]
  -- a unitary shifts each `vⱼ` to `vⱼ₊₁`
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℂ)
    (v := fun i : Fin n ↦ v i.castSucc) (w := fun i ↦ v i.succ) fun i j ↦ by
      simp only [hinner, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        add_sub_add_right_eq_sub]
  set X : ℤ → EuclideanSpace ℂ (Fin (n + 1)) := fun t ↦ (U ^ t) (v 0)
  have hX : IsInnerStationary ℂ X := isInnerStationary_zpow_apply U (v 0)
  have hXv (j : Fin (n + 1)) : X j = v j := by
    induction j using Fin.induction with
    | zero => simp [X]
    | succ i ih =>
      have h1 : ((i.succ : Fin (n + 1)) : ℤ) = 1 + (i.castSucc : Fin (n + 1)) := by
        simp [add_comm]
      simp only [X] at ih ⊢
      simp only [h1, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hU]
  refine ⟨_, hX.isPositiveDefiniteSub, (toeplitzSection_eq_iff _ φ (n + 1)).mp ?_,
    hX.not_posDef_toeplitzSection (by simp)⟩
  ext i j
  rw [toeplitzSection_apply, toeplitzSection_apply, ← isInnerStationary_iff.mp hX j i, hXv, hXv,
    hinner]

/-- **The Carathéodory–Fejér decomposition.** The Toeplitz section of size `N` of `φ : ℤ → ℂ` is
positive semidefinite if and only if there are a set `s` of points of the circle, with exactly as
many points as the rank of the section, and weights `w` positive on `s`, with
`φ k = ∑_{z ∈ s} w z zᵏ` for every `|k| < N`. -/
theorem posSemidef_toeplitzSection_iff_exists_finset (φ : ℤ → ℂ) (N : ℕ) :
    (toeplitzSection φ N).PosSemidef ↔
      ∃ (s : Finset Circle) (w : Circle → ℝ), s.card = (toeplitzSection φ N).rank ∧
        (∀ z ∈ s, 0 < w z) ∧ ∀ k : ℤ, |k| < N → φ k = ∑ z ∈ s, (w z : ℂ) * (z : ℂ) ^ k := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hψφ, hsing⟩ := exists_isPositiveDefiniteSub_of_posSemidef_toeplitzSection h
    obtain ⟨s, w, hcard, hw, hrep, hrank⟩ := exists_finset_of_not_posDef_toeplitzSection hψ hsing
    refine ⟨s, w, ?_, hw, fun k hk ↦ (hψφ k hk).symm.trans (hrep k)⟩
    rw [← (toeplitzSection_eq_iff ψ φ N).mpr hψφ, hrank N, min_eq_right hcard]
  · rintro ⟨s, w, -, hw, hrep⟩
    rw [(toeplitzSection_eq_iff φ (circleMoment (∑ z ∈ s, ENNReal.ofReal (w z) • dirac z)) N).mpr
      fun k hk ↦ by rw [circleMoment_finsetSum_smul_dirac s (fun z hz ↦ (hw z hz).le), hrep k hk]]
    exact posSemidef_toeplitzSection_circleMoment _ N

/-- **The Carathéodory–Toeplitz theorem.** The Toeplitz section of size `N` of `φ : ℤ → ℂ` is
positive semidefinite if and only if some finite measure `μ` on the circle has the moments
`circleMoment μ k = φ k` for every `|k| < N`. -/
theorem posSemidef_toeplitzSection_iff_exists_measure (φ : ℤ → ℂ) (N : ℕ) :
    (toeplitzSection φ N).PosSemidef ↔
      ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ ∀ k : ℤ, |k| < N → circleMoment μ k = φ k := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hψφ, -⟩ := exists_isPositiveDefiniteSub_of_posSemidef_toeplitzSection h
    obtain ⟨μ, hfin, hμ⟩ := exists_isFiniteMeasure_integral_zpow_eq ψ hψ
    exact ⟨μ, hfin, fun k hk ↦ ((circleMoment_def μ k).trans (hμ k).symm).trans (hψφ k hk)⟩
  · rintro ⟨μ, -, hμ⟩
    rw [← (toeplitzSection_eq_iff _ φ N).mpr hμ]
    exact posSemidef_toeplitzSection_circleMoment μ N

end TauCeti
