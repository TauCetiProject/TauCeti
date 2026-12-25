/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.Parameters
public import TauCeti.Analysis.Analytic.TaylorSeries
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Formal normal forms of holomorphic families of systems

Consider `z^(r+1) Y′ = A(z, u) Y` on a disc about the origin, with parameter `u ∈ U`.
For coefficients in a local complex algebra, a character to `ℂ` detects the units.
Thus separation of the leading eigenvalues after applying the character suffices to
normalize every member of the family, even in the presence of nilpotents.

`TauCeti.IsNormalFormFamily` records the analytic hypotheses and the pointwise normal
form of the Taylor matrix. The gauge and polynomial coefficients are then holomorphic
in the parameter by `TauCeti.differentiableOn_coeff_formalNormalForm`. In particular,
the formal gauge supplies bounded holomorphic coefficients on relatively compact
parameter balls for the construction of sectorial solutions.
-/

public noncomputable section

namespace TauCeti

open Matrix PowerSeries Metric
open scoped Polynomial

variable {ι κ : Type*}

section Taylor

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]

/-- The matrix of entrywise Taylor series at the origin. -/
def taylorMatrix (A : 𝕜 → Matrix ι κ B) : Matrix ι κ B⟦X⟧ :=
  Matrix.of fun i j ↦ taylorSeries (fun z ↦ A z i j) 0

/-- The Taylor matrix is obtained by taking a Taylor series in each entry. -/
theorem taylorMatrix_def (A : 𝕜 → Matrix ι κ B) :
    taylorMatrix A = Matrix.of fun i j ↦ taylorSeries (fun z ↦ A z i j) 0 := (rfl)

/-- The entries of the Taylor matrix are scalar-variable Taylor series. -/
@[simp]
theorem taylorMatrix_apply (A : 𝕜 → Matrix ι κ B) (i : ι) (j : κ) :
    taylorMatrix A i j = taylorSeries (fun z ↦ A z i j) 0 := by
  rw [taylorMatrix_def, of_apply]

/-- The leading term of the Taylor matrix is the value at the origin. -/
@[simp]
theorem map_constantCoeff_taylorMatrix (A : 𝕜 → Matrix ι κ B) :
    (taylorMatrix A).map constantCoeff = A 0 := by
  ext i j
  simp

/-- The Taylor matrix of a constant system is constant. -/
@[simp]
theorem taylorMatrix_const (A : Matrix ι κ B) :
    taylorMatrix (fun _ : 𝕜 ↦ A) = A.map C := by
  ext i j
  simp

end Taylor

variable [Fintype ι] [DecidableEq ι]
variable {B P : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- A holomorphic family of irregular systems with separated leading eigenvalues and its
pointwise normalized formal gauges `T` and diagonal polynomials `Λ`. Only values on `U`
are constrained. Diagonality at zero follows from the normalized gauge equation. -/
structure IsNormalFormFamily (r : ℕ) (ρ : ℝ) (U : Set P) (χ : B →ₐ[ℂ] ℂ)
    (A : ℂ → P → Matrix ι ι B) (T : P → Matrix ι ι B⟦X⟧) (Λ : P → ι → B[X]) : Prop where
  /-- The singularity has positive Poincaré rank. -/
  one_le_rank : 1 ≤ r
  /-- The disc has positive radius. -/
  radius_pos : 0 < ρ
  /-- The parameter domain is open. -/
  isOpen : IsOpen U
  /-- The system depends holomorphically on both variables. -/
  differentiableOn : ∀ i j,
    DifferentiableOn ℂ (fun p : ℂ × P ↦ A p.1 p.2 i j) (ball 0 ρ ×ˢ U)
  /-- The diagonal entries at zero have distinct images under the character. -/
  distinct : ∀ u ∈ U, ∀ i j, i ≠ j → χ (A 0 u i i) ≠ χ (A 0 u j j)
  /-- The formal gauge is tangent to the identity. -/
  gauge_zero : ∀ u ∈ U, (T u).map constantCoeff = 1
  /-- The diagonal entries of the normal form have degree at most the rank. -/
  degree_le : ∀ u ∈ U, ∀ i, (Λ u i).natDegree ≤ r
  /-- The gauge carries the diagonal system to the Taylor matrix of the family. -/
  isFormalGauge : ∀ u ∈ U,
    IsFormalGauge r (taylorMatrix fun z ↦ A z u) (normalFormMatrix (Λ u)) (T u)

variable {r : ℕ} {ρ : ℝ} {U : Set P} {χ : B →ₐ[ℂ] ℂ} {A : ℂ → P → Matrix ι ι B}
  {T T' : P → Matrix ι ι B⟦X⟧} {Λ Λ' : P → ι → B[X]}

/-- The constant terms of the diagonal polynomials recover the entire leading matrix. -/
theorem IsNormalFormFamily.diagonal_eq (h : IsNormalFormFamily r ρ U χ A T Λ)
    {u : P} (hu : u ∈ U) : Matrix.diagonal (fun i ↦ (Λ u i).coeff 0) = A 0 u := by
  simpa only [map_constantCoeff_normalFormMatrix, map_constantCoeff_taylorMatrix] using
    (h.isFormalGauge u hu).map_constantCoeff_eq (h.gauge_zero u hu)

/-- A system admitting the normalized formal gauges has diagonal leading term. -/
theorem IsNormalFormFamily.diagonal (h : IsNormalFormFamily r ρ U χ A T Λ) :
    ∀ u ∈ U, ∀ i j, i ≠ j → A 0 u i j = 0 := by
  intro u hu i j hij
  rw [← h.diagonal_eq hu, diagonal_apply_ne _ hij]

/-- Restrict a normal form family to a smaller open set of parameters. -/
theorem IsNormalFormFamily.mono (h : IsNormalFormFamily r ρ U χ A T Λ)
    {V : Set P} (hV : IsOpen V) (hVU : V ⊆ U) : IsNormalFormFamily r ρ V χ A T Λ where
  one_le_rank := h.one_le_rank
  radius_pos := h.radius_pos
  isOpen := hV
  differentiableOn i j := (h.differentiableOn i j).mono (Set.prod_mono_right hVU)
  distinct u hu := h.distinct u (hVU hu)
  gauge_zero u hu := h.gauge_zero u (hVU hu)
  degree_le u hu := h.degree_le u (hVU hu)
  isFormalGauge u hu := h.isFormalGauge u (hVU hu)

/-- Over a nonempty parameter domain, a constant family amounts to a single holomorphic
system with separated leading entries and a normalized formal gauge to a polynomial
diagonal system. -/
theorem isNormalFormFamily_const_iff (hU : U.Nonempty) {M : ℂ → Matrix ι ι B}
    {G : Matrix ι ι B⟦X⟧} {L : ι → B[X]} :
    IsNormalFormFamily r ρ U χ (fun z _ ↦ M z) (fun _ ↦ G) (fun _ ↦ L) ↔
      1 ≤ r ∧ 0 < ρ ∧ IsOpen U ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) (ball 0 ρ)) ∧
      (∀ i j, i ≠ j → χ (M 0 i i) ≠ χ (M 0 j j)) ∧ G.map constantCoeff = 1 ∧
      (∀ i, (L i).natDegree ≤ r) ∧ IsFormalGauge r (taylorMatrix M) (normalFormMatrix L) G := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := hU
    refine ⟨h.one_le_rank, h.radius_pos, h.isOpen, ?_, h.distinct u hu, h.gauge_zero u hu,
      h.degree_le u hu, h.isFormalGauge u hu⟩
    exact fun i j ↦ (h.differentiableOn i j).comp
      (differentiableOn_id.prodMk (differentiableOn_const u)) (fun _ hz ↦ ⟨hz, hu⟩)
  · rintro ⟨hr, hρ, ho, hM, hd, hG, hL, hg⟩
    refine ⟨hr, hρ, ho, ?_, fun _ _ ↦ hd, fun _ _ ↦ hG, fun _ _ ↦ hL, fun _ _ ↦ hg⟩
    exact fun i j ↦ (hM i j).comp differentiableOn_fst fun _ hp ↦ hp.1

variable [IsLocalRing B]

omit [Fintype ι] [DecidableEq ι] in
private theorem isUnit_sub_constantCoeff_taylorMatrix {M : ℂ → Matrix ι ι B}
    (hd : ∀ i j, i ≠ j → χ (M 0 i i) ≠ χ (M 0 j j)) :
    Pairwise fun i j ↦ IsUnit (constantCoeff (taylorMatrix M i i) -
      constantCoeff (taylorMatrix M j j)) := by
  have : IsLocalHom χ.toRingHom := .of_surjective _ χ.augmentation_surjective
  intro i j hij
  apply IsUnit.of_map χ.toRingHom
  rw [map_sub, isUnit_iff_ne_zero, sub_ne_zero]
  simp only [taylorMatrix_apply, constantCoeff_taylorSeries]
  exact hd i j hij

private theorem existsUnique_formalNormalForm_taylorMatrix {M : ℂ → Matrix ι ι B}
    (hr : 1 ≤ r) (hdiag : ∀ i j, i ≠ j → M 0 i j = 0)
    (hd : ∀ i j, i ≠ j → χ (M 0 i i) ≠ χ (M 0 j j)) :
    ∃! F : Matrix ι ι B⟦X⟧ × (ι → B[X]),
      F.1.map constantCoeff = 1 ∧ (∀ i, (F.2 i).natDegree ≤ r) ∧
      IsFormalGauge r (taylorMatrix M) (normalFormMatrix F.2) F.1 := by
  let : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ ℂ)
  exact existsUnique_formalNormalForm (Nat.ne_of_gt hr) _
    (by simpa only [taylorMatrix_apply, constantCoeff_taylorSeries] using hdiag)
    (isUnit_sub_constantCoeff_taylorMatrix hd)

/-- A holomorphic family with separated leading diagonal entries admits normalized formal
gauges exactly when its leading matrix is diagonal throughout the parameter domain. -/
theorem exists_isNormalFormFamily_iff (hr : 1 ≤ r) (hρ : 0 < ρ) (hU : IsOpen U)
    (hA : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × P ↦ A p.1 p.2 i j) (ball 0 ρ ×ˢ U))
    (hd : ∀ u ∈ U, ∀ i j, i ≠ j → χ (A 0 u i i) ≠ χ (A 0 u j j)) :
    (∃ T Λ, IsNormalFormFamily r ρ U χ A T Λ) ↔ ∀ u ∈ U, ∀ i j, i ≠ j → A 0 u i j = 0 := by
  refine ⟨fun ⟨_, _, h⟩ ↦ h.diagonal, fun hdiag ↦ ?_⟩
  choose! F hF using fun u (hu : u ∈ U) ↦
    (existsUnique_formalNormalForm_taylorMatrix (M := fun z ↦ A z u) hr
      (hdiag u hu) (hd u hu)).exists
  exact ⟨fun u ↦ (F u).1, fun u ↦ (F u).2, hr, hρ, hU, hA, hd,
    fun u hu ↦ (hF u hu).1, fun u hu ↦ (hF u hu).2.1, fun u hu ↦ (hF u hu).2.2⟩

/-- Normalized formal gauges and polynomials are unique on the parameter domain. -/
theorem IsNormalFormFamily.eqOn (h : IsNormalFormFamily r ρ U χ A T Λ)
    (h' : IsNormalFormFamily r ρ U χ A T' Λ') : U.EqOn T T' ∧ U.EqOn Λ Λ' := by
  have he (u : P) (hu : u ∈ U) : T u = T' u ∧ Λ u = Λ' u := by
    have uniq := existsUnique_formalNormalForm_taylorMatrix (M := fun z ↦ A z u)
      h.one_le_rank (h.diagonal u hu) (h.distinct u hu)
    exact Prod.mk.inj (uniq.unique (y₁ := (T u, Λ u)) (y₂ := (T' u, Λ' u))
      ⟨h.gauge_zero u hu, h.degree_le u hu, h.isFormalGauge u hu⟩
      ⟨h'.gauge_zero u hu, h'.degree_le u hu, h'.isFormalGauge u hu⟩)
  exact ⟨fun u hu ↦ (he u hu).1, fun u hu ↦ (he u hu).2⟩

variable [FiniteDimensional ℂ P] [CompleteSpace B]

/-- Both the gauge and the diagonal polynomials of the family have holomorphic
coefficients throughout the parameter domain. -/
theorem IsNormalFormFamily.differentiableOn_coeff (h : IsNormalFormFamily r ρ U χ A T Λ) :
    (∀ i j n, DifferentiableOn ℂ (fun u ↦ coeff n (T u i j)) U) ∧
    (∀ i n, DifferentiableOn ℂ (fun u ↦ (Λ u i).coeff n) U) := by
  refine differentiableOn_coeff_formalNormalForm (Nat.ne_of_gt h.one_le_rank) ?_
    (fun u hu ↦ isUnit_sub_constantCoeff_taylorMatrix (h.distinct u hu))
    h.gauge_zero h.degree_le h.isFormalGauge
  intro i j n u hu
  have ha := (h.differentiableOn i j).analyticOnNhd_of_finiteDimensional
    (isOpen_ball.prod h.isOpen) (0, u) ⟨mem_ball_self h.radius_pos, hu⟩
  have hs : AnalyticAt ℂ (fun p : P × ℂ ↦ A p.2 p.1 i j) (u, 0) :=
    ha.comp (f := fun p : P × ℂ ↦ (p.2, p.1)) (x := (u, 0)) (analyticAt_snd.prod analyticAt_fst)
  simp only [taylorMatrix_apply]
  exact (hs.curry_left_coeff_taylorSeries_snd n).differentiableAt.differentiableWithinAt

/-- A single parameter ball works for every order of the formal gauge. On its closure each
coefficient is bounded, with the bound allowed to depend on the entry and order. -/
theorem IsNormalFormFamily.exists_closedBall_norm_coeff_le
    (h : IsNormalFormFamily r ρ U χ A T Λ) {u : P} (hu : u ∈ U) :
    ∃ δ > 0, closedBall u δ ⊆ U ∧ ∀ i j n, ∃ C : ℝ,
      ∀ v ∈ closedBall u δ, ‖coeff n (T v i j)‖ ≤ C := by
  have := FiniteDimensional.proper ℂ P
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (h.isOpen.mem_nhds hu)
  refine ⟨δ, hδ, hsub, fun i j n ↦ ?_⟩
  exact (isCompact_closedBall u δ).exists_bound_of_continuousOn
    ((h.differentiableOn_coeff.1 i j n).continuousOn.mono hsub)

end TauCeti
