/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Hamiltonians whose vector field near the origin is a prescribed loop of linear maps

Let `(V, ω)` be a finite-dimensional symplectic vector space and `S : ℝ → V →L[ℝ] V` a
one-periodic `Cⁿ` loop, with `2 ≤ n`, of infinitesimally symplectic maps,
`ω(S_t v, w) + ω(v, S_t w) = 0`. The
quadratic Hamiltonian `Q_t(y) = ω(S_t y, y) / 2` has the linear Hamiltonian vector field
`y ↦ S_t y` (`TauCeti.SymplecticForm.hamiltonianVectorField_apply_apply_div_two`, with the
convention `ι_{X_H} ω = dH`),
but its suspended vector field `(t, y) ↦ (1, S_t y)` is not globally Lipschitz unless `S` is
constant, so the global time-dependent evolution
`TauCeti.SymplecticForm.timeDependentHamiltonianFlow` does not apply to it. Cutting `Q_t` off by a
smooth bump function `χ` on `V`, equal to `1` on the closed unit ball and supported in the ball of
radius `2`, gives the Hamiltonian `H_t(y) = χ(y) Q_t(y)`. It has the following properties
(`TauCeti.SymplecticForm.exists_periodic_hamiltonianVectorField_eq_apply_of_mem_ball`):

* it is as smooth as `S`, jointly in `(t, y)`, and one-periodic in `t`;
* on the unit ball its Hamiltonian vector field is `y ↦ S_t y`;
* its suspended vector field is globally Lipschitz, since it is `C¹`, one-periodic in time and
  vanishes outside the compact ball of radius `2`
  (`Function.Periodic.exists_lipschitzWith_of_isCompact`).

So the origin is a one-periodic orbit of `H` whose linearized Hamiltonian equation is
`ζ' = S_t ζ`: every one-periodic `C²` loop of infinitesimally symplectic maps is the linearized
Hamiltonian vector field along a constant orbit of a Hamiltonian with a global flow. In Floer
theory, this realizes every asymptotic operator `J (d/dt - S_t)` of a real Cauchy–Riemann operator
on a cylindrical end whose loop `S` is one-periodic and `C²` as the asymptotic operator at a
constant orbit of an end Hamiltonian.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the loops `S_t` of the asymptotic operators and their
  Conley–Zehnder indices.
-/

public section

open Function Metric Set
open scoped NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A Hamiltonian realizing a loop of infinitesimally symplectic maps near the origin.** Let
`S` be a one-periodic `Cⁿ` loop of linear maps of `V` with `2 ≤ n`, each infinitesimally
symplectic: `ω(S_t v, w) + ω(v, S_t w) = 0`. Then there is a jointly `Cⁿ`, one-periodic
time-dependent Hamiltonian `H` whose suspended vector field is globally Lipschitz and whose
Hamiltonian vector field on the unit ball is `y ↦ S_t y`. One can take
`H_t(y) = χ(y) ω(S_t y, y) / 2` for a smooth bump function `χ` equal to `1` on the closed unit
ball. -/
theorem exists_periodic_hamiltonianVectorField_eq_apply_of_mem_ball (ω : SymplecticForm V)
    {n : ℕ∞} {S : ℝ → V →L[ℝ] V} (hS : ContDiff ℝ n S) (hn : 2 ≤ n)
    (hSp : Periodic S 1) (hSω : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) :
    ∃ H : ℝ → V → ℝ, ContDiff ℝ n (uncurry H) ∧ Periodic H 1 ∧
      (∃ K : ℝ≥0, LipschitzWith K (ω.timeDependentHamiltonianSuspension H)) ∧
      ∀ t, ∀ y ∈ ball (0 : V) 1, ω.hamiltonianVectorField (H t) y = S t y := by
  let χ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set H : ℝ → V → ℝ := fun t y ↦ χ y * (ω (S t y) y / 2) with hHdef
  -- `H` is jointly as smooth as `S`.
  have hH : ContDiff ℝ n (uncurry H) := by
    have hB : ContDiff ℝ n fun p : ℝ × V ↦
        ω.toBilinForm.toContinuousBilinearMap (S p.1 p.2) p.2 :=
      (ω.toBilinForm.toContinuousBilinearMap.contDiff.comp
        ((hS.comp contDiff_fst).clm_apply contDiff_snd)).clm_apply contDiff_snd
    have hQ : ContDiff ℝ n fun p : ℝ × V ↦ ω (S p.1 p.2) p.2 / 2 := by
      simpa using hB.div_const 2
    exact (χ.contDiff.comp contDiff_snd).mul hQ
  have hHp : Periodic H 1 := fun t ↦ by simp only [hHdef, hSp t]
  -- On the unit ball, `H_t` agrees near every point with the quadratic Hamiltonian of `S_t`.
  have hball (t : ℝ) (y : V) (hy : y ∈ ball (0 : V) 1) :
      ω.hamiltonianVectorField (H t) y = S t y := by
    rw [← ω.hamiltonianVectorField_apply_apply_div_two (hSω t) y]
    refine ω.hamiltonianVectorField_congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    simp only [hHdef, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  refine ⟨H, hH, hHp, ?_, hball⟩
  -- The vector field is `C¹`, periodic in time and supported in `ℝ × closedBall 0 2`.
  set X : ℝ × V → V := fun p ↦ ω.hamiltonianVectorField (H p.1) p.2
  have hX : ContDiff ℝ 1 X :=
    ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
      (hH.of_le (by rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 hn))
  have hXp : Periodic X ((1 : ℝ), (0 : V)) := fun p ↦ by
    simp only [X, Prod.fst_add, Prod.snd_add, add_zero, hHp p.1]
  have hsupp : tsupport X ⊆ univ ×ˢ closedBall (0 : V) 2 := by
    refine closure_minimal (fun p hp ↦ ⟨mem_univ _, ?_⟩) (isClosed_univ.prod isClosed_closedBall)
    by_contra hy
    refine hp (ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun hy' ↦ hy ?_)
    have h := tsupport_mul_subset_left (f := ⇑χ) (g := fun y ↦ ω (S p.1 y) y / 2) hy'
    rwa [χ.tsupport_eq] at h
  obtain ⟨K, hK⟩ := hXp.exists_lipschitzWith_of_isCompact hX
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : V) 2))
    fun p hp ↦ ⟨-⌊p.1⌋, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [← sub_eq_add_neg]
      · simpa [← sub_eq_add_neg] using (Int.fract_lt_one p.1).le
      · simpa using (hsupp hp).2⟩
  exact ⟨K, by
    rw [timeDependentHamiltonianSuspension_eq]
    exact lipschitzWith_timeDependentSuspension hK⟩

end TauCeti.SymplecticForm
