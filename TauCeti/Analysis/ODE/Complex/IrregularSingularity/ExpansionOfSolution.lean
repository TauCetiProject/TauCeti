/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Sectorial
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.Family
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Asymptotics.Expansion.DerivativeExp
import TauCeti.Analysis.Asymptotics.Expansion.NormedAlgebra
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare

/-!
# Expansions of solutions are formal solutions

Let `z^(r+1) Y′ = A(z, u) Y` be a holomorphic family of linear systems with an irregular singular
point at `z = 0` and formal normal form `(T, Λ)`. In the coordinate `z = exp ζ` a solution of the
gauge equation is a matrix function `F` with `dF/dζ = exp(-r ζ) (A F - F Λ)`. This file shows that
an asymptotic expansion of `F` can only be the formal gauge `T`.

* `TauCeti.isFormalGauge_of_hasAsymptoticExpansion`: along a single ray, for coefficient matrices
  that are only assumed to have asymptotic expansions, the expansion of a solution solves the formal
  gauge equation.
* `TauCeti.sectorialExpansion_eq_formalNormalForm`: a family of solutions on a sector of positive
  opening with an expansion whose constant term is `1` has the coefficients of `T(u)`.

The expansion of `dF/dζ` follows from the equation, so termwise differentiation needs no Cauchy
estimate (`Asymptotics.HasAsymptoticExpansion.coeff_eq_of_hasDerivAt`), and one interior ray of the
sector is enough. The second result then is the uniqueness of the normal form
(`TauCeti.IsNormalFormFamily.eqOn`).

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: Proposition 1.1.9, p. 11 (the
  Taylor map is a morphism of differential algebras).
-/

public section

open Asymptotics Complex Filter Matrix PowerSeries Set
open scoped Polynomial Topology

namespace TauCeti

/-- **Expansions of solutions along a ray are formal solutions.** Let `z = z₀ eˣ`, `z₀ ≠ 0`, run
along a ray to the origin as `x → -∞`, let `A` and `D` be matrix functions on the ray with
asymptotic expansions `P` and `Q`, and let `F` solve the gauge equation `z ^ r dF/dx = A F - F D`,
that is, `z ^ (r + 1) dF/dz = A F - F D`. If `F` has the asymptotic expansion `T`, then `T` is a
formal gauge transformation from `Q` to `P`. -/
theorem isFormalGauge_of_hasAsymptoticExpansion {m n B : Type*} [Fintype m] [Fintype n]
    [NormedCommRing B] [NormedAlgebra ℂ B] {r : ℕ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    {A : ℝ → Matrix m m B} {D : ℝ → Matrix n n B} {F : ℝ → Matrix m n B}
    {P : Matrix m m B⟦X⟧} {Q : Matrix n n B⟦X⟧} {T : Matrix m n B⟦X⟧}
    (hA : ∀ i j, HasAsymptoticExpansion atBot (fun k x ↦ (z₀ * cexp (x : ℝ)) ^ k)
      (fun k ↦ coeff k (P i j)) fun x ↦ A x i j)
    (hD : ∀ i j, HasAsymptoticExpansion atBot (fun k x ↦ (z₀ * cexp (x : ℝ)) ^ k)
      (fun k ↦ coeff k (Q i j)) fun x ↦ D x i j)
    (hF : ∀ i j, ∀ᶠ x : ℝ in atBot, HasDerivAt (fun y ↦ F y i j)
      ((((z₀ * cexp x) ^ r)⁻¹ • (A x * F x - F x * D x)) i j) x)
    (hT : ∀ i j, HasAsymptoticExpansion atBot (fun k x ↦ (z₀ * cexp (x : ℝ)) ^ k)
      (fun k ↦ coeff k (T i j)) fun x ↦ F x i j) :
    IsFormalGauge r P Q T := by
  refine isFormalGauge_iff_coeff.2 fun k ↦ Matrix.ext fun i j ↦ ?_
  have h := HasAsymptoticExpansion.coeff_eq_of_hasDerivAt (r := r) hz₀ (hF i j) (hT i j)
    (((HasAsymptoticExpansion.sum Finset.univ fun l _ ↦ (hA i l).mul_pow (hT l j)).sub
      (HasAsymptoticExpansion.sum Finset.univ fun l _ ↦ (hT i l).mul_pow (hD l j))).congr'
        (.of_forall fun x ↦ by
          have hx : (z₀ * cexp x) ^ r ≠ 0 := pow_ne_zero _ (mul_ne_zero hz₀ (exp_ne_zero _))
          simp only [Matrix.smul_apply, smul_inv_smul₀ hx, Matrix.sub_apply, Matrix.mul_apply,
            Pi.sub_apply, Finset.sum_apply])) k
  rw [Matrix.sum_apply]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal k)]
  simp only [Pi.sub_apply, Finset.sum_apply] at h
  rw [h]
  rcases lt_trichotomy r k with hk | rfl | hk
  · simp [hk, hk.le]
  · simp
  · simp [hk.not_gt, hk.not_ge]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B P : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [IsLocalRing B]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The expansion of a solution on a sector is the formal gauge.** Let `(T, Λ)` be the normal form
of a family of systems over `U`. If a family `F` of solutions of the gauge equation on a sector of
positive opening has an asymptotic expansion with constant term `1`, its coefficients are those of
`T(u)`, at every `u ∈ U`. For the empty sector, `b ≤ a`, nothing is assumed on `c n u`, `n ≥ 1`. -/
theorem sectorialExpansion_eq_formalNormalForm {r : ℕ} {ρ : ℝ} {U : Set P} {χ : B →ₐ[ℂ] ℂ}
    {A : ℂ → P → Matrix ι ι B} {T : P → Matrix ι ι B⟦X⟧} {Λ : P → ι → B[X]}
    (hA : IsNormalFormFamily r ρ U χ A T Λ) {a b R : ℝ} (hab : a < b)
    {F : ℂ → P → Matrix ι ι B} {c : ℕ → P → Matrix ι ι B} (hc₀ : ∀ u ∈ U, c 0 u = 1)
    (hF : ∀ u ∈ U, ∀ ζ ∈ logSector a b R, ∀ i j, HasDerivAt (fun ξ ↦ F ξ u i j)
      ((cexp (-(r * ζ)) • (A (cexp ζ) u * F ζ u -
        F ζ u * diagonal fun k ↦ (Λ u k).eval (algebraMap ℂ B (cexp ζ)))) i j) ζ)
    (hexp : ∀ i j, HasSectorialExpansion a b U (fun n u ↦ c n u i j) fun ζ u ↦ F ζ u i j) :
    ∀ u ∈ U, ∀ n i j, c n u i j = coeff n (T u i j) := by
  obtain ⟨φ, haφ, hφb⟩ := exists_between hab
  have hray := tendsto_ofReal_add_mul_I_logSubsectorFilter (left_mem_Icc.2 (le_refl φ))
  have hz (x : ℝ) : cexp (φ * I) * cexp x = cexp (x + φ * I) := by rw [exp_add, mul_comm]
  have hz₀ : Tendsto (fun x : ℝ ↦ cexp (φ * I) * cexp x) atBot (𝓝 0) := by
    simpa only [hz, Function.comp_def] using (tendsto_cexp_logSubsectorFilter φ φ).comp hray
  let T' (u : P) : Matrix ι ι B⟦X⟧ := Matrix.of fun i j ↦ PowerSeries.mk fun n ↦ c n u i j
  have hT' (u : P) (hu : u ∈ U) :
      IsFormalGauge r (taylorMatrix (fun z ↦ A z u) 0) (normalFormMatrix (Λ u)) (T' u) := by
    refine isFormalGauge_of_hasAsymptoticExpansion (exp_ne_zero (φ * I))
      (A := fun x ↦ A (cexp (x + φ * I)) u) (F := fun x ↦ F (x + φ * I) u)
      (D := fun x ↦ diagonal fun k ↦ (Λ u k).eval (algebraMap ℂ B (cexp (x + φ * I))))
      (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) fun i j ↦ ?_
    · have hd : DifferentiableOn ℂ (fun z ↦ A z u i j) (Metric.ball 0 ρ) :=
        (hA.differentiableOn i j).comp (f := fun z ↦ (z, u))
          (differentiableOn_id.prodMk (differentiableOn_const u)) fun z hz ↦ ⟨hz, hu⟩
      obtain ⟨p, hp⟩ := DifferentiableOn.analyticAt hd (Metric.ball_mem_nhds 0 hA.radius_pos)
      simp only [taylorMatrix_apply, hp.coeff_taylorSeries]
      simpa only [Function.comp_def, hz] using hp.hasAsymptoticExpansion_zero.comp_tendsto hz₀
    · rcases eq_or_ne i j with rfl | hij
      · simpa [hz] using hasAsymptoticExpansion_pow_eval_algebraMap hz₀ (Λ u i)
      · simp only [normalFormMatrix_apply_ne _ hij, diagonal_apply_ne _ hij, map_zero]
        exact hasAsymptoticExpansion_zero
    · filter_upwards [hray.eventually (eventually_mem_logSector haφ hφb R)] with x hx
      have h := (hF u hu _ hx i j).scomp x ((hasDerivAt_id x).ofReal_comp.add_const (φ * I))
      rw [ofReal_one, one_smul, exp_neg, exp_natCast_mul] at h
      rw [hz]
      exact h
    · simp only [T', Matrix.of_apply, coeff_mk, hz, ← exp_natCast_mul]
      exact ((hexp i j).hasAsymptoticExpansion hu haφ hφb).comp_tendsto hray
  have hfam : IsNormalFormFamily r ρ U χ A T' Λ :=
    { hA with
      gauge_zero := fun u hu ↦ by ext i j; simp [T', hc₀ u hu]
      isFormalGauge := hT' }
  intro u hu n i j
  rw [(hA.eqOn hfam).1 hu]
  simp [T']

end TauCeti
