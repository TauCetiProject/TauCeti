/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import TauCeti.Analysis.Sobolev.FiniteMeasure

/-!
# The Dirichlet problem on domains contained in a slab or a ball

Consider a uniformly elliptic operator with bounded coefficients, nonnegative potential and
drift bounded by `β`. If the domain lies in a slab of width `P` or a ball of diameter `P`, the
Poincaré inequality gives coercivity when `β P < λ`, where `λ` is the lower ellipticity constant.
Lax–Milgram then gives the unique zero-boundary solution, and on a ball-contained domain it
also gives the solution with prescribed Sobolev boundary values.

## The Poisson problem

Specialising to `a = 1`, `b = 0`, `c = 0` on a domain contained in a ball gives
`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`: the Poisson problem
`-Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a unique weak solution whenever `Ω` is contained in a
ball. Unfolded through `TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the variational
equation reads `∫_Ω ∇v · ∇u = ∫_Ω f v`, the classical weak form of Poisson's equation.

## Main results

All names below are relative to `TauCeti.PDE`.

* `UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball` gives coercivity on `H¹₀(Ω)`
  when `Ω ⊆ B(z, R)` and `2βR < λ`.
* `UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_slab` and
  `UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball` give the unique
  zero-boundary weak solution for square-integrable forcing on the respective domains.
* `UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`
  gives the unique solution with prescribed Sobolev boundary values and `H⁻¹` forcing on a domain
  contained in a ball.
* `UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded`
  solves `-div(a ∇u) + c u = f - div G` on a bounded domain in dimension `d` with `c ≥ 0`,
  `f ∈ L^r(Ω)` for an exponent `r ≥ 1` with `r > 2d/(d + 2)`, square-integrable `G`, and
  prescribed boundary values `u - g ∈ H¹₀(Ω)`.
* `existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball` gives the unique weak solution
  to the zero-boundary Poisson problem on a domain contained in a ball.
* `exists_energyFormH1_eq_integral_of_subset_ball` gives the Poisson solution in integral form,
  tested against every `v ∈ H¹₀(Ω)`.
* `exists_isCoercive_laplacian_of_isBounded` gives coercivity of the Laplacian energy form on
  `H¹₀(Ω)` for every bounded `Ω`.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2.2 (existence of weak solutions);
D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Existence on a slab- or ball-contained domain -/

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- **Existence and uniqueness for a domain trapped in a slab.** If `Ω ⊆ ℝ^{n+1}` lies between
the hyperplanes `xᵢ = s` and `xᵢ = t`, the principal part is uniformly elliptic with constants
`λ ≤ Λ`, the drift is bounded by `β`, the mass coefficient is bounded by `γ` and nonnegative,
and the drift is small in the sense `β(t - s) < λ`, then the Dirichlet problem has exactly one
weak solution for every `f ∈ L²(Ω)`. The Poincaré constant of the slab is its width, and the
domain need not be bounded: boundedness in one direction is enough. Neither `0 ≤ β` nor `s ≤ t`
is assumed, since either failing forces `Ω` to be empty. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_slab
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {i : Fin (n + 1)} {s t : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc s t)
    (hsmall : beta * (t - s) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  -- Run the argument with the drift bound `max β 0` and the slab `Icc s (max s t)`.
  have hsmall' : max beta 0 * (max s t - s) < lam := by
    have := max_mul_max_lt_of_mul_lt h.pos hsmall
    have e : max (t - s) 0 = max s t - s := by
      rcases le_total s t with hst | hst <;> simp [hst]
    rwa [e] at this
  exact existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (energyFormH1_poincare_constant_pos (le_max_right beta 0)
      (sub_nonneg.2 (le_max_left s t)) hsmall')
    (fun w => mul_norm_sq_le_energyFormH1_self_of_subset_slab h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (fun x hx => Icc_subset_Icc_right (le_max_right s t) (hslab x hx)) w.property) f

/-- **Coercivity on a domain inside a ball.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` with a uniformly
elliptic principal part, a drift bounded by `β`, a bounded nonnegative mass coefficient and the
smallness condition `2βR < λ`, the energy form is coercive on `H¹₀(Ω)`. The Poincaré constant
used is the diameter bound `2R`, not the sharp one, so the smallness condition is not sharp
either. Neither `0 ≤ β` nor `0 ≤ R` is assumed, since either failing forces `Ω` to be empty. -/
theorem isCoercive_energyFormH1L0_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  -- Run the argument with the drift bound `max β 0` and the radius `max R 0`.
  have hsmall' : max beta 0 * (2 * max R 0) < lam := by
    exact max_mul_two_mul_max_lt_of_mul_two_mul_lt h.pos hsmall
  exact isCoercive_energyFormH1L0 hcoeff
    (energyFormH1_poincare_constant_pos (le_max_right beta 0) (by positivity) hsmall')
    fun w => mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (hball.trans (Metric.ball_subset_ball (le_max_left R 0))) w.property

/-- **Existence and uniqueness for a domain inside a ball.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` with a
uniformly elliptic principal part, a drift bounded by `β`, a bounded nonnegative mass
coefficient and the smallness condition `2βR < λ`, the Dirichlet problem has exactly one weak
solution for every `f ∈ L²(Ω)`. The energy form is coercive by
`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball`. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_isWeakSolutionDirichlet hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) f

/-- **The Dirichlet problem with boundary values in `H¹(Ω)`, for a domain inside a ball.** Under
the hypotheses of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, for every
`ℓ ∈ H⁻¹(Ω)` and every `g ∈ H¹(Ω)` there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and
`a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`: the weak solution of `L u = ℓ` in `Ω`, `u = g` on
`∂Ω`. For `f ∈ L²(Ω)` the forcing `v ↦ ∫_Ω f v` is `TauCeti.PDE.dirichletForcing f`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) g ℓ

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- On a bounded `Ω ⊆ ℝ^d`, `d = n + 1`, the pairing `v ↦ ∫_Ω f v` with `f ∈ L^r(Ω)` is a continuous
linear functional on `H¹₀(Ω)` when `r ≥ 1` and `r > 2d/(d + 2)`. This is
`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp` with `r = ∞` allowed. -/
private theorem exists_strongDual_apply_eq_setIntegral_of_memLp
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hrn : 2 * ((n : ℝ≥0∞) + 1) < r * (n + 3))
    (hf : MemLp f r (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ ℓ : StrongDual ℝ (W1p0 volume Omega 2), ∀ v : W1p0 volume Omega 2,
      ℓ v = ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  have hfin := hOmega.measure_lt_top (μ := volume).ne
  rcases eq_or_ne r ⊤ with rfl | hrt
  · have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isFiniteMeasure_restrict.2 hfin
    exact W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hfin (r := 2) one_le_two
      (by simp) (hf.mono_exponent le_top)
  lift r to ℝ≥0 using hrt
  refine W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hfin (by exact_mod_cast hr) ?_ hf
  have hrn' : 2 * ((n : ℝ) + 1) < r * (n + 3) := by exact_mod_cast hrn
  rw [finrank_euclideanSpace_fin]
  push_cast
  linarith

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- **Weak solvability of the Dirichlet problem with a nonnegative zero-order term on a bounded
domain.** The Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `Ω`, `u = g` on `∂Ω`, with `a`
uniformly elliptic and measurable on `Ω`, `c` measurable with `0 ≤ c ≤ γ`, `G ∈ L²(Ω; ℝ^{n+1})` and
`f ∈ L^r(Ω)`, where `r ≥ 1` and `r > 2d/(d + 2)` in dimension `d = n + 1`, has exactly one weak
solution on a bounded `Ω`: exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and
`∫_Ω ⟨a ∇u, ∇v⟩ + ∫_Ω c u v = ∫_Ω ⟨G, ∇v⟩ + ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. The condition on `r`
holds for `r = 2` in every dimension and for `r = 1` in dimension one; it makes `v ↦ ∫_Ω f v`
continuous on `H¹₀(Ω)`, by Sobolev's inequality
(`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`). The energy form is coercive on
`H¹₀(Ω)` since `Ω` lies in a ball, and Lax–Milgram applies, by
`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hrn : 2 * ((n : ℝ≥0∞) + 1) < r * (n + 3))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    (hf : MemLp f r (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 c u (v : W1p volume Omega 2) =
        (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
          ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  -- The right-hand side as a functional on `H¹₀(Ω)`.
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_strongDual_apply_eq_setIntegral_of_memLp hOmega hr hrn hf
  set ℓ := ℓ₁ - divergenceForcing (hG.toLp G)
  have hℓ : ∀ v : W1p0 volume Omega 2, ℓ v =
      (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := fun v => by
    rw [sub_apply, divergenceForcing_toLp_apply hG, hℓ₁, sub_neg_eq_add, add_comm]
  obtain ⟨R, hR⟩ := hOmega.subset_ball 0
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (b := 0) (beta := 0) ha aestronglyMeasurable_const hc (fun _ _ => by simp) hc_bound
      hc_nonneg hR (by simpa using h.pos) ℓ g
  exact ⟨u, ⟨hu0, fun v => (hu v).trans (hℓ v)⟩,
    fun u' hu' => huniq u' ⟨hu'.1, fun v => (hu'.2 v).trans (hℓ v).symm⟩⟩

end UniformlyEllipticOn

/-! ### The Poisson problem -/

/-- **The Poisson problem on a ball-contained domain.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` and every
`f ∈ L²(Ω)` there is exactly one `u ∈ H¹₀(Ω)` solving `-Δu = f` in `Ω`, `u = 0` on `∂Ω`,
weakly. This is the constant-coefficient case `a = 1`, `b = 0`, `c = 0` of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, where the
drift smallness condition is vacuous; unfolded through
`TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the equation reads
`∫_Ω ∇v · ∇u = ∫_Ω f v`. -/
theorem existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u :=
  UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (fun _ _ => by simp) (gamma := 0)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hball (by simp) f

/-- **The energy form of `-Δ` is coercive on a bounded domain.** On a bounded open
`Ω ⊆ ℝ^{n+1}` the coefficients of `-Δ` satisfy the integrability condition of the energy form, and
the form is coercive on `H¹₀(Ω)` by the Poincaré inequality on a ball containing `Ω`. -/
theorem exists_isCoercive_laplacian_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      IsCoercive (energyFormH1L0 hcoeff) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact ⟨hcoeff, UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball
    (by simp) hcoeff⟩

/-- The weak solution in `H¹₀(Ω)` of `-Δw = h`, for a domain `Ω` contained in a ball and a
right-hand side `h` in `L²(Ω)`, tested against `H¹₀(Ω)`. -/
theorem exists_energyFormH1_eq_integral_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : MemLp h 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, h x * W1p.value (v : W1p volume Omega 2) x := by
  obtain ⟨u, hu, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball
    (hh.toLp h)
  refine ⟨u, fun v => ?_⟩
  have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu v
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx]

end PDE

end TauCeti
