/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.ExponentialFlatness
public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.Family
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.Complex.System

/-!
# Sectorial solutions at an irregular singular point and their uniqueness

Let `z^(r+1) Y′ = A(z, u) Y` be a holomorphic family of linear systems of Poincaré rank `r ≥ 1`
whose leading matrix is diagonal with separated eigenvalues, and let `(T, Λ)` be its formal normal
form. The formal gauge `T` usually diverges. A family of sectorial solutions on a sector
`a < arg z < b` is a holomorphic family of matrices `F(z, u)` that solves the gauge equation of
`T` there and is asymptotic to `T` as `z → 0`, uniformly in `u`
(`TauCeti.IsSectorialSolution`). In the logarithmic coordinate `z = exp ζ` the gauge equation is
`dF/dζ = exp(-r ζ) (A F - F Λ)`, and `F` times `E = z^L exp Q` solves the system itself.

Two families of sectorial solutions on the same sector differ by a constant matrix:
`F₂ E = F₁ E C`. The matrix `C` has ones on the diagonal, and its entry `(i, j)`, `i ≠ j`, can be
nonzero only if `E i i / E j j` is flat at every direction of the sector
(`TauCeti.IsSectorialSolution.exists_mul_formalExponential_eq`). Applied to the common part of two
overlapping sectors, this is how Stokes matrices arise. No quotient `E i i / E j j` is flat on a
sector of opening larger than `π / r`, so on such a sector the family of sectorial solutions is
unique (`TauCeti.sectorialSolution_unique`). The bound on the opening is sharp: for `r = 1` and the
constant diagonal system with entries `-1` and `0`, both `1` and the matrix with rows
`(1, exp (1 / z))` and `(0, 1)` are sectorial solutions on `π / 2 < arg z < 3 π / 2`.

## Main definitions

* `TauCeti.IsSectorialSolution r U A Λ T a b R F`: `F` is a family of sectorial solutions over the
  parameter set `U` on the sector `TauCeti.logSector a b R`.

## Main results

* `TauCeti.IsSectorialSolution.mono`: restriction to smaller sectors and parameter sets.
* `TauCeti.isSectorialSolution_one`: for a diagonal polynomial system, the identity is a family of
  sectorial solutions on every sector.
* `TauCeti.IsSectorialSolution.hasDerivAt_mul_formalExponential`: `F z^L exp Q` solves the system.
* `TauCeti.IsSectorialSolution.tendsto`, `TauCeti.IsSectorialSolution.eventually_isUnit`: the limit
  at `z = 0` on closed proper subsectors, and invertibility near `z = 0`.
* `TauCeti.IsSectorialSolution.exists_mul_formalExponential_eq`: two families of sectorial
  solutions differ by a constant matrix with ones on the diagonal and a prescribed zero pattern.
* `TauCeti.sectorialSolution_unique`: uniqueness on sectors of opening larger than `π / r`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: Section 3.5, in particular
  (3.15)-(3.16), p. 99, and p. 103.
-/

public section

open Asymptotics Complex Filter Matrix Polynomial PowerSeries Set
open scoped Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B P : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- `F` is a **family of sectorial solutions** over the parameter set `U` on the sector
`a < arg z < b`, `0 < |z| < R`, in the coordinate `z = exp ζ`: it is holomorphic in `(ζ, u)`, solves
the gauge equation `dF/dζ = exp(-r ζ) (A(exp ζ, u) F - F diag(Λ(u)(exp ζ)))` at every `u ∈ U`, and
its entries are asymptotic to those of the formal gauge `T u`, uniformly in `u ∈ U`. Only the values
of `F` on the sector and over `U` are constrained. -/
structure IsSectorialSolution (r : ℕ) (U : Set P) (A : ℂ → P → Matrix ι ι B) (Λ : P → ι → B[X])
    (T : P → Matrix ι ι B⟦X⟧) (a b R : ℝ) (F : ℂ → P → Matrix ι ι B) : Prop where
  /-- `F` is holomorphic in both variables. -/
  differentiableOn : ∀ i j,
    DifferentiableOn ℂ (fun p : ℂ × P ↦ F p.1 p.2 i j) (logSector a b R ×ˢ U)
  /-- `F` solves the gauge equation at every parameter. -/
  hasDerivAt : ∀ u ∈ U, ∀ ζ ∈ logSector a b R, ∀ i j, HasDerivAt (fun ξ ↦ F ξ u i j)
    ((cexp (-(r * ζ)) • (A (cexp ζ) u * F ζ u -
      F ζ u * diagonal fun k ↦ (Λ u k).eval (algebraMap ℂ B (cexp ζ)))) i j) ζ
  /-- `F` is asymptotic to the formal gauge, uniformly in the parameter. -/
  hasSectorialExpansion : ∀ i j,
    HasSectorialExpansion a b U (fun n u ↦ coeff n (T u i j)) fun ζ u ↦ F ζ u i j

variable {r : ℕ} {ρ : ℝ} {U V : Set P} {χ : B →ₐ[ℂ] ℂ} {A : ℂ → P → Matrix ι ι B}
  {T : P → Matrix ι ι B⟦X⟧} {Λ : P → ι → B[X]} {a b R : ℝ} {F F₁ F₂ : ℂ → P → Matrix ι ι B}

/-- A family of sectorial solutions restricts to smaller sectors of positive radius and to smaller
parameter sets. -/
theorem IsSectorialSolution.mono (h : IsSectorialSolution r U A Λ T a b R F) {a₁ b₁ R₁ : ℝ}
    (hV : V ⊆ U) (ha : a ≤ a₁) (hb : b₁ ≤ b) (hR₁ : 0 < R₁) (hR : R₁ ≤ R) :
    IsSectorialSolution r V A Λ T a₁ b₁ R₁ F where
  differentiableOn i j := (h.differentiableOn i j).mono
    (prod_mono (logSector_subset_logSector ha hb hR₁ hR) hV)
  hasDerivAt u hu ζ hζ := h.hasDerivAt u (hV hu) ζ (logSector_subset_logSector ha hb hR₁ hR hζ)
  hasSectorialExpansion i j := (h.hasSectorialExpansion i j).mono ha hb hV

/-- For the diagonal system with matrix `diag(Λ(u)(z))`, whose formal gauge is `1`, the constant
family `1` is a family of sectorial solutions on every sector. -/
theorem isSectorialSolution_one (r : ℕ) (U : Set P) (Λ : P → ι → B[X]) (a b R : ℝ) :
    IsSectorialSolution r U (fun z u ↦ diagonal fun k ↦ (Λ u k).eval (algebraMap ℂ B z)) Λ
      (fun _ ↦ 1) a b R (fun _ _ ↦ 1) where
  differentiableOn i j := differentiableOn_const _
  hasDerivAt u _ ζ _ i j := by simpa using hasDerivAt_const ζ ((1 : Matrix ι ι B) i j)
  hasSectorialExpansion i j := hasSectorialExpansion_iff.2 fun a' b' _ _ N ↦ by
    have hc (n : ℕ) : coeff n ((1 : Matrix ι ι B⟦X⟧) i j) =
        if n = 0 then (1 : Matrix ι ι B) i j else 0 := by
      rcases eq_or_ne i j with rfl | hij
      · simp [PowerSeries.coeff_one]
      · simp [hij]
    rcases N.eq_zero_or_pos with rfl | hN
    · simpa using isBigO_const_const ((1 : Matrix ι ι B) i j) (one_ne_zero (α := ℂ)) _
    · simpa [hc, smul_ite, Finset.sum_ite_eq', hN] using isBigO_zero _ _

/-- If `F` is a family of sectorial solutions and `Λ u` has degree at most `r`, then
`F z^L exp Q` solves the system `dW/dζ = exp(-r ζ) A(exp ζ, u) W` on the sector. -/
theorem IsSectorialSolution.hasDerivAt_mul_formalExponential [CompleteSpace B]
    (h : IsSectorialSolution r U A Λ T a b R F) {u : P} (hu : u ∈ U)
    (hΛ : ∀ j, (Λ u j).natDegree ≤ r) {ζ : ℂ} (hζ : ζ ∈ logSector a b R) (i j : ι) :
    HasDerivAt (fun ξ ↦ (F ξ u * formalExponential r (Λ u) ξ) i j)
      ((cexp (-(r * ζ)) • (A (cexp ζ) u * (F ζ u * formalExponential r (Λ u) ζ))) i j) ζ :=
  (hasDerivAt_mul_formalExponential_iff hΛ).2 (h.hasDerivAt u hu ζ hζ) i j

/-- A family of sectorial solutions tends to the constant term of the formal gauge as `z → 0` in
every closed proper subsector. -/
theorem IsSectorialSolution.tendsto (h : IsSectorialSolution r U A Λ T a b R F) {u : P}
    (hu : u ∈ U) {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    Tendsto (fun ζ ↦ F ζ u) (logSubsectorFilter a' b') (𝓝 ((T u).map constantCoeff)) :=
  tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
    simpa using (h.hasSectorialExpansion i j).tendsto hu ha hb

section Comparison

variable [FiniteDimensional ℂ B]

/-- A sectorial solution whose formal gauge has constant term `1` is invertible near the vertex of
every closed proper subsector. -/
theorem IsSectorialSolution.eventually_isUnit (h : IsSectorialSolution r U A Λ T a b R F) {u : P}
    (hu : u ∈ U) (hT : (T u).map constantCoeff = 1) {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    ∀ᶠ ζ in logSubsectorFilter a' b', IsUnit (F ζ u) :=
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  (hT ▸ h.tendsto hu ha hb).eventually
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds isUnit_one)

/-- If two sectorial solutions have the same formal gauge, with constant term `1`, the entries of
`F₁⁻¹ F₂ - 1` are flat on closed proper subsectors. -/
private lemma IsSectorialSolution.isBigO_inv_mul_sub_one
    (h₁ : IsSectorialSolution r U A Λ T a b R F₁) (h₂ : IsSectorialSolution r U A Λ T a b R F₂)
    {u : P} (hu : u ∈ U) (hT : (T u).map constantCoeff = 1) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) (N : ℕ) (i j : ι) :
    (fun ζ ↦ ((F₁ ζ u)⁻¹ * F₂ ζ u - 1) i j) =O[logSubsectorFilter a' b'] fun ζ ↦ cexp (N * ζ) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have hlim : Tendsto (fun ζ ↦ F₁ ζ u) (logSubsectorFilter a' b') (𝓝 1) :=
    hT ▸ h₁.tendsto hu ha hb
  have hinv : Tendsto (fun ζ ↦ (F₁ ζ u)⁻¹) (logSubsectorFilter a' b') (𝓝 1) := by
    have hc : ContinuousAt Ring.inverse (1 : Matrix ι ι B).det := by
      simpa using NormedRing.inverse_continuousAt (1 : Bˣ)
    simpa [Function.comp_def] using (continuousAt_matrix_inv _ hc).tendsto.comp hlim
  have hentry (k : ι) : Tendsto (fun ζ ↦ (F₁ ζ u)⁻¹ i k) (logSubsectorFilter a' b')
      (𝓝 ((1 : Matrix ι ι B) i k)) := ((continuous_apply_apply i k).tendsto _).comp hinv
  have hdiff (k : ι) : (fun ζ ↦ F₂ ζ u k j - F₁ ζ u k j)
      =O[logSubsectorFilter a' b'] fun ζ ↦ cexp (N * ζ) := by
    simpa using (((h₂.hasSectorialExpansion k j).hasAsymptoticExpansion hu ha hb).sub
      ((h₁.hasSectorialExpansion k j).hasAsymptoticExpansion hu ha hb)).isBigO N
  refine (IsBigO.fun_sum (s := Finset.univ) fun k _ ↦
    ((hentry k).isBigO_one ℂ).mul (hdiff k)).congr' ?_ (.of_forall fun ζ ↦ one_mul _)
  filter_upwards [h₁.eventually_isUnit hu hT ha hb] with ζ hζ
  rw [← nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hζ), ← Matrix.mul_sub, Matrix.mul_apply]
  simp only [Matrix.sub_apply]

open scoped Matrix.Norms.Operator in
/-- `F₁ z^L exp Q` and `F₂ z^L exp Q` solve the same linear system, so they differ by a constant
right factor. -/
private lemma IsSectorialSolution.exists_eq_mul_const
    (h₁ : IsSectorialSolution r U A Λ T a b R F₁) (h₂ : IsSectorialSolution r U A Λ T a b R F₂)
    {u : P} (hu : u ∈ U) (hT : (T u).map constantCoeff = 1) (hΛ : ∀ j, (Λ u j).natDegree ≤ r)
    (hab : a < b) :
    ∃ C : Matrix ι ι B, ∀ ζ ∈ logSector a b R, F₂ ζ u * formalExponential r (Λ u) ζ =
      F₁ ζ u * formalExponential r (Λ u) ζ * C := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  -- `F₁` is invertible at some point of the sector
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have := logSubsectorFilter_neBot (le_refl m)
  obtain ⟨ζ₀, hζ₀, hunit⟩ :=
    ((eventually_mem_logSector ham hmb R).and (h₁.eventually_isUnit hu hT ham hmb)).exists
  have hsol {F : ℂ → P → Matrix ι ι B} (h : IsSectorialSolution r U A Λ T a b R F) (ζ : ℂ)
      (hζ : ζ ∈ logSector a b R) :
      HasDerivAt (fun ξ ↦ F ξ u * formalExponential r (Λ u) ξ)
        ((cexp (-(r * ζ)) • A (cexp ζ) u) * (F ζ u * formalExponential r (Λ u) ζ)) ζ := by
    -- read the matrix curve as a curve in the product space of its entries
    have hentry : HasDerivAt (fun ξ ↦ of.symm (F ξ u * formalExponential r (Λ u) ξ))
        (of.symm (cexp (-(r * ζ)) • (A (cexp ζ) u * (F ζ u * formalExponential r (Λ u) ζ)))) ζ :=
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦
        h.hasDerivAt_mul_formalExponential hu hΛ hζ i j
    have hmatrix := (ofContinuousLinearEquiv ℂ).hasFDerivAt.comp_hasDerivAt ζ hentry
    simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, coe_ofContinuousLinearEquiv,
      Equiv.apply_symm_apply] at hmatrix
    rw [Matrix.smul_mul]
    -- the operator norm induces the entrywise topology (`Matrix.linftyOpTopologicalSpace_eq`)
    exact hmatrix
  exact isOpen_logSector.exists_eq_mul_const_of_hasDerivAt_mul convex_logSector.isPreconnected
    (hsol h₁) (hsol h₂) hζ₀ (hunit.mul (isUnit_formalExponential r (Λ u) ζ₀))

/-- If `F₂ E = F₁ E C` with `E = z^L exp Q`, the entries of `E C E⁻¹ - 1 = F₁⁻¹ F₂ - 1` are flat. -/
private lemma IsSectorialSolution.isBigO_exp_mul_sub_one
    (h₁ : IsSectorialSolution r U A Λ T a b R F₁) (h₂ : IsSectorialSolution r U A Λ T a b R F₂)
    {u : P} (hu : u ∈ U) (hT : (T u).map constantCoeff = 1) {C : Matrix ι ι B}
    (hC : ∀ ζ ∈ logSector a b R, F₂ ζ u * formalExponential r (Λ u) ζ =
      F₁ ζ u * formalExponential r (Λ u) ζ * C)
    (i j : ι) {a' b' : ℝ} (ha : a < a') (hb : b' < b) (N : ℕ) :
    (fun ζ ↦ NormedSpace.exp (irregularExponent r (Λ u i - Λ u j) ζ) * C i j -
      (1 : Matrix ι ι B) i j) =O[logSubsectorFilter a' b'] fun ζ ↦ cexp (N * ζ) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  refine (h₁.isBigO_inv_mul_sub_one h₂ hu hT ha hb N i j).congr' ?_ .rfl
  filter_upwards [eventually_mem_logSector ha hb R, h₁.eventually_isUnit hu hT ha hb]
    with ζ hζ hunit
  have h : (F₁ ζ u)⁻¹ * F₂ ζ u =
      formalExponential r (Λ u) ζ * C * formalExponential r (-Λ u) ζ := by
    calc (F₁ ζ u)⁻¹ * F₂ ζ u
        = (F₁ ζ u)⁻¹ * (F₂ ζ u * formalExponential r (Λ u) ζ) *
            formalExponential r (-Λ u) ζ := by simp [Matrix.mul_assoc]
      _ = _ := by
        rw [hC ζ hζ, Matrix.mul_assoc (F₁ ζ u),
          nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hunit)]
  rw [Matrix.sub_apply, h, irregularExponent_sub, sub_eq_add_neg (irregularExponent _ _ _),
    NormedSpace.exp_add]
  simp only [formalExponential_def, mul_diagonal, diagonal_mul, Pi.neg_apply,
    irregularExponent_neg]
  ring

variable [IsLocalRing B]

/-- **Two families of sectorial solutions differ by a constant matrix.** Let `F₁` and `F₂` be
families of sectorial solutions on the same sector `a < arg z < b`, for a family of systems with
normal form `(T, Λ)`. At each parameter `u` there is a constant matrix `C` with
`F₂ z^L exp Q = F₁ z^L exp Q C`. Its diagonal entries are `1`, and an off-diagonal entry `C i j` can
be nonzero only if `re ((evᵢ - evⱼ) exp (-i r φ)) > 0` at every direction `φ` of the sector, where
`evᵢ = χ (A(0, u)ᵢᵢ)` are the leading eigenvalues. -/
theorem IsSectorialSolution.exists_mul_formalExponential_eq
    (hA : IsNormalFormFamily r ρ U χ A T Λ)
    (h₁ : IsSectorialSolution r V A Λ T a b R F₁) (h₂ : IsSectorialSolution r V A Λ T a b R F₂)
    {u : P} (hu : u ∈ V) (huU : u ∈ U) :
    ∃ C : Matrix ι ι B,
      (∀ ζ ∈ logSector a b R, F₂ ζ u * formalExponential r (Λ u) ζ =
        F₁ ζ u * formalExponential r (Λ u) ζ * C) ∧
      (∀ i, C i i = 1) ∧
      ∀ i j, i ≠ j → C i j ≠ 0 →
        ∀ φ ∈ Ioo a b, 0 < ((χ (A 0 u i i) - χ (A 0 u j j)) * cexp (-(r * φ * I))).re := by
  have hT := hA.gauge_zero u huU
  rcases le_or_gt b a with hba | hab
  · refine ⟨1, fun ζ hζ ↦ ?_, fun i ↦ by simp, fun i j hij hC ↦ absurd (one_apply_ne hij) hC⟩
    simp [logSector_eq_empty hba] at hζ
  obtain ⟨C, hC⟩ := h₁.exists_eq_mul_const h₂ hu hT (hA.degree_le u huU) hab
  refine ⟨C, hC, fun i ↦ ?_, fun i j hij hCij ↦ ?_⟩
  · obtain ⟨m, ham, hmb⟩ := exists_between hab
    have := logSubsectorFilter_neBot (le_refl m)
    have hO := h₁.isBigO_exp_mul_sub_one h₂ hu hT hC i i ham hmb 1
    simp only [sub_self, irregularExponent_zero_right, NormedSpace.exp_zero, one_apply_eq,
      Nat.cast_one, one_mul] at hO
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds
      (hO.trans_tendsto (tendsto_cexp_logSubsectorFilter m m)))
  · have hcoeff (k : ι) : (Λ u k).coeff 0 = A 0 u k k := by
      rw [← hA.diagonal_eq huU, diagonal_apply_eq]
    have hχ : χ ((Λ u i - Λ u j).coeff 0) = χ (A 0 u i i) - χ (A 0 u j j) := by
      rw [Polynomial.coeff_sub, map_sub, hcoeff, hcoeff]
    rw [← hχ]
    refine ((isFlat_exp_irregularExponent_mul_iff (Nat.ne_of_gt hA.one_le_rank)
      (by rw [hχ]; exact sub_ne_zero.2 (hA.distinct u huU i j hij)) a b (C i j)).1
        fun a' b' ha hb N ↦ ?_).resolve_left hCij
    simpa only [one_apply_ne hij, sub_zero] using h₁.isBigO_exp_mul_sub_one h₂ hu hT hC i j ha hb N

/-- **Uniqueness of sectorial solutions on wide sectors.** On a sector of opening larger than
`π / r`, two families of sectorial solutions over a set `V` of parameters, which may be a single
point, coincide. -/
theorem sectorialSolution_unique (hA : IsNormalFormFamily r ρ U χ A T Λ) (hV : V ⊆ U)
    (hab : π / r < b - a) (h₁ : IsSectorialSolution r V A Λ T a b R F₁)
    (h₂ : IsSectorialSolution r V A Λ T a b R F₂) :
    ∀ u ∈ V, ∀ ζ ∈ logSector a b R, F₁ ζ u = F₂ ζ u := by
  intro u hu ζ hζ
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  obtain ⟨C, hC, hdiag, hoff⟩ := h₁.exists_mul_formalExponential_eq hA h₂ hu (hV hu)
  have hone : C = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag, one_apply_eq]
    · rw [one_apply_ne hij]
      by_contra hne
      exact hab.not_ge (sub_le_pi_div_of_forall_re_mul_cexp_pos (Nat.ne_of_gt hA.one_le_rank)
        (hoff i j hij hne))
  have h := hC ζ hζ
  rw [hone, Matrix.mul_one] at h
  exact ((isUnit_formalExponential r (Λ u) ζ).mul_left_injective h).symm

end Comparison

end TauCeti
