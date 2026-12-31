/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.SectorialSolution
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Stokes matrices

Let `z^(r+1) Y′ = A(z, u) Y` be a holomorphic family of linear systems with an irregular singular
point at `z = 0`, let `(T, Λ)` be its formal normal form, and let `E = z^L exp Q` be the exponential
part of the formal fundamental solution (`TauCeti.formalExponential`). Two families `F₁`, `F₂` of
sectorial solutions on overlapping sectors give two fundamental solutions `F₁ E` and `F₂ E` of the
system on the overlap. They differ by a matrix `S(u)` that does not depend on `z`,

`F₂ E = F₁ E S(u)`,

the **Stokes matrix** from `F₁` to `F₂` (`TauCeti.IsStokesMatrix`). The term is used here for any
two overlapping sectors; some authors reserve it for the two solutions adjacent to an anti-Stokes
direction.

The Stokes matrix exists and is unique on the parameter set, it is holomorphic in `u`, it has unit
diagonal and determinant `1`, and its entry `(i, j)`, `i ≠ j`, vanishes unless `E i i / E j j` is
flat at every direction of the overlap (`TauCeti.existsUnique_stokesMatrix`).

The matrix at a single parameter is that of
`TauCeti.IsSectorialSolution.exists_mul_formalExponential_eq`. For the dependence on `u`, the
uniformity of the asymptotic expansion gives one point `ζ` of the overlap at which `F₁(ζ, u)` is
invertible for all `u`, and there `S = (F₁ E)⁻¹ (F₂ E)`.

## Main definitions

* `TauCeti.IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S`: `S(u)` is the Stokes matrix from `F₁(u)`
  to `F₂(u)`, for every `u ∈ U`.

## Main results

* `TauCeti.IsStokesMatrix.eq_inv_mul`: `S = (F₁ E)⁻¹ (F₂ E)` at a point where `F₁` is invertible.
* `TauCeti.IsStokesMatrix.inv`: the Stokes matrix from `F₂` to `F₁` is the inverse.
* `TauCeti.existsUnique_stokesMatrix`: existence, uniqueness, holomorphy in the parameter, unit
  diagonal, determinant `1` and zero pattern.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: (3.15)-(3.16), p. 99,
  Proposition 3.5.8, p. 100, and Theorem 3.5.14 with the remark after it, p. 106.
-/

public section

open Complex Matrix Polynomial PowerSeries Set

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B P : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]

/-- `S(u)` is the **Stokes matrix** from `F₁(u)` to `F₂(u)` for every `u ∈ U`:
`F₂ E = F₁ E S(u)` on the common part of the sectors `logSector a₁ b₁ R` and `logSector a₂ b₂ R`,
where `E = z^L exp Q` is `TauCeti.formalExponential r (Λ u)`. If the two sectors are disjoint, every
`S` satisfies this. -/
def IsStokesMatrix (r : ℕ) (U : Set P) (Λ : P → ι → B[X]) (a₁ b₁ a₂ b₂ R : ℝ)
    (F₁ F₂ : ℂ → P → Matrix ι ι B) (S : P → Matrix ι ι B) : Prop :=
  ∀ u ∈ U, ∀ ζ ∈ logSector a₁ b₁ R ∩ logSector a₂ b₂ R,
    F₂ ζ u * formalExponential r (Λ u) ζ = F₁ ζ u * formalExponential r (Λ u) ζ * S u

variable {r : ℕ} {U V : Set P} {Λ : P → ι → B[X]} {a₁ b₁ a₂ b₂ R : ℝ}
  {F F₁ F₂ : ℂ → P → Matrix ι ι B} {S S' : P → Matrix ι ι B}

/-- The defining property of `TauCeti.IsStokesMatrix`. -/
theorem isStokesMatrix_iff : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S ↔
    ∀ u ∈ U, ∀ ζ ∈ logSector a₁ b₁ R ∩ logSector a₂ b₂ R,
      F₂ ζ u * formalExponential r (Λ u) ζ = F₁ ζ u * formalExponential r (Λ u) ζ * S u := Iff.rfl

/-- The Stokes matrix from a family to itself is `1`. -/
theorem isStokesMatrix_self (r : ℕ) (U : Set P) (Λ : P → ι → B[X]) (a₁ b₁ a₂ b₂ R : ℝ)
    (F : ℂ → P → Matrix ι ι B) : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F F fun _ ↦ 1 :=
  fun _ _ _ _ ↦ (Matrix.mul_one _).symm

/-- A Stokes matrix restricts to smaller parameter sets. -/
theorem IsStokesMatrix.mono (h : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S) (hV : V ⊆ U) :
    IsStokesMatrix r V Λ a₁ b₁ a₂ b₂ R F₁ F₂ S :=
  fun u hu ↦ h u (hV hu)

/-- If the matrices `S(u)` are invertible, the Stokes matrix from `F₂` to `F₁` is the inverse of the
one from `F₁` to `F₂`. -/
theorem IsStokesMatrix.inv (h : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S)
    (hS : ∀ u ∈ U, IsUnit (S u)) :
    IsStokesMatrix r U Λ a₂ b₂ a₁ b₁ R F₂ F₁ fun u ↦ (S u)⁻¹ := fun u hu ζ hζ ↦ by
  rw [h u hu ζ hζ.symm, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (hS u hu))]

section Complete

variable [CompleteSpace B]

/-- At a point of the overlap where `F₁` is invertible, the Stokes matrix is `(F₁ E)⁻¹ (F₂ E)`. -/
theorem IsStokesMatrix.eq_inv_mul (h : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S) {u : P}
    (hu : u ∈ U) {ζ : ℂ} (hζ : ζ ∈ logSector a₁ b₁ R ∩ logSector a₂ b₂ R)
    (hF : IsUnit (F₁ ζ u)) :
    S u = (F₁ ζ u * formalExponential r (Λ u) ζ)⁻¹ * (F₂ ζ u * formalExponential r (Λ u) ζ) := by
  rw [h u hu ζ hζ, nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (hF.mul (isUnit_formalExponential r (Λ u) ζ)))]

variable [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- If the coefficients of the diagonal polynomials are holomorphic in the parameter, and `F₁`, `F₂`
are holomorphic in it at a point `ζ` of the overlap where `F₁(ζ, u)` is invertible for all `u`,
then the Stokes matrix is holomorphic in the parameter. -/
theorem IsStokesMatrix.differentiableOn (h : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S)
    (hΛ : ∀ j, ∀ k ≤ r, DifferentiableOn ℂ (fun u ↦ (Λ u j).coeff k) U) {ζ : ℂ}
    (hζ : ζ ∈ logSector a₁ b₁ R ∩ logSector a₂ b₂ R)
    (hF₁ : ∀ i j, DifferentiableOn ℂ (fun u ↦ F₁ ζ u i j) U)
    (hF₂ : ∀ i j, DifferentiableOn ℂ (fun u ↦ F₂ ζ u i j) U)
    (hunit : ∀ u ∈ U, IsUnit (F₁ ζ u)) (i j : ι) : DifferentiableOn ℂ (fun u ↦ S u i j) U := by
  have hE := differentiableOn_formalExponential_apply hΛ ζ
  have hM := differentiableOn_matrix_mul_apply hF₁ hE
  have hdet (u : P) (hu : u ∈ U) : IsUnit (F₁ ζ u * formalExponential r (Λ u) ζ).det :=
    (isUnit_iff_isUnit_det _).1 ((hunit u hu).mul (isUnit_formalExponential r (Λ u) ζ))
  -- the inverse is the inverse of the determinant times the adjugate
  have hinv (k l : ι) : DifferentiableOn ℂ
      (fun u ↦ (F₁ ζ u * formalExponential r (Λ u) ζ)⁻¹ k l) U := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    exact ((differentiableOn_matrix_det hM).inverse hdet).mul
      (differentiableOn_matrix_adjugate_apply hM k l)
  refine (differentiableOn_matrix_mul_apply hinv (differentiableOn_matrix_mul_apply hF₂ hE)
    i j).congr fun u hu ↦ ?_
  rw [h.eq_inv_mul hu hζ (hunit u hu)]

end Complete

variable [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **Stokes matrices.** Let `F₁`, `F₂` be families of sectorial solutions over `U` on overlapping
sectors of the same radius `R`, for a family of systems with normal form `(T, Λ)`. There is
exactly one family `S(u)`, `u ∈ U`, of Stokes matrices from `F₁` to `F₂`. It is holomorphic in `u`,
has unit diagonal and determinant `1`, and an off-diagonal entry `S u i j` can be nonzero only if
`re ((evᵢ - evⱼ) exp (-i r φ)) > 0` at every direction `φ` of the overlap, where
`evᵢ = χ (A(0, u)ᵢᵢ)` are the leading eigenvalues. -/
theorem existsUnique_stokesMatrix [FiniteDimensional ℂ B] [IsLocalRing B] [FiniteDimensional ℂ P]
    {ρ : ℝ} {χ : B →ₐ[ℂ] ℂ} {A : ℂ → P → Matrix ι ι B} {T : P → Matrix ι ι B⟦X⟧}
    (hA : IsNormalFormFamily r ρ U χ A T Λ) (hover : max a₁ a₂ < min b₁ b₂)
    (h₁ : IsSectorialSolution r U A Λ T a₁ b₁ R F₁)
    (h₂ : IsSectorialSolution r U A Λ T a₂ b₂ R F₂) :
    ∃ S : P → Matrix ι ι B, IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S ∧
      (∀ S' : P → Matrix ι ι B, IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S' →
        ∀ u ∈ U, S' u = S u) ∧
      (∀ i j, DifferentiableOn ℂ (fun u ↦ S u i j) U) ∧
      ∀ u ∈ U, (∀ i, S u i i = 1) ∧ (S u).det = 1 ∧
        ∀ i j, i ≠ j → S u i j ≠ 0 → ∀ φ ∈ Ioo (max a₁ a₂) (min b₁ b₂),
          0 < ((χ (A 0 u i i) - χ (A 0 u j j)) * cexp (-(r * φ * I))).re := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have h₁' := h₁.mono_arc subset_rfl (le_max_left a₁ a₂) (min_le_left b₁ b₂)
  have h₂' := h₂.mono_arc subset_rfl (le_max_right a₁ a₂) (min_le_right b₁ b₂)
  choose! S hS hdiag hoff using fun u (hu : u ∈ U) ↦
    h₁'.exists_mul_formalExponential_eq hA h₂' hu hu
  -- one point of the overlap at which `F₁` is invertible for every parameter
  obtain ⟨m, ham, hmb⟩ := exists_between hover
  have := logSubsectorFilter_neBot (le_refl m)
  obtain ⟨ζ, hζ, hunit⟩ := ((eventually_mem_logSector ham hmb R).and
    (h₁'.eventually_forall_isUnit subset_rfl hA.gauge_zero ham hmb)).exists
  rw [← logSector_inter_logSector] at hS hζ
  have hhol {a b : ℝ} {F : ℂ → P → Matrix ι ι B} (h : IsSectorialSolution r U A Λ T a b R F)
      (hζ : ζ ∈ logSector a b R) (i j : ι) : DifferentiableOn ℂ (fun u ↦ F ζ u i j) U :=
    (h.differentiableOn i j).comp (f := fun u ↦ (ζ, u))
      ((differentiableOn_const ζ).prodMk differentiableOn_id) fun u hu ↦ ⟨hζ, hu⟩
  have hStokes : IsStokesMatrix r U Λ a₁ b₁ a₂ b₂ R F₁ F₂ S := hS
  refine ⟨S, hStokes, fun S' hS' u hu ↦ ?_, hStokes.differentiableOn
    (fun j k _ ↦ hA.differentiableOn_coeff.2 j k) hζ (hhol h₁ hζ.1) (hhol h₂ hζ.2) hunit,
    fun u hu ↦ ⟨hdiag u hu, ?_, hoff u hu⟩⟩
  · rw [hS'.eq_inv_mul hu hζ (hunit u hu), hStokes.eq_inv_mul hu hζ (hunit u hu)]
  · -- order the indices by the real parts of the leading eigenvalues in the direction `m`
    refine det_eq_one_of_apply_eq_ite_of_le
      (fun i ↦ (χ (A 0 u i i) * cexp (-(r * m * I))).re) fun i j hij ↦ ?_
    rcases eq_or_ne i j with rfl | hne
    · rw [hdiag u hu, ite_eq_left rfl]
    · rw [ite_eq_right hne]
      by_contra h
      have := hoff u hu i j hne h m ⟨ham, hmb⟩
      rw [sub_mul, sub_re] at this
      linarith

end TauCeti
