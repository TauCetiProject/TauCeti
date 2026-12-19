/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Basic
public import TauCeti.Dynamics.ClosedOrbitReturns
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Polynomial.Recurrence

/-!
# Polynomial identities on stabilizers

Consider a trajectory in a locally closed subgroup orbit with dense forward tails.
Suppose the inverse trajectory has polynomial entries in a continuous real
representation. Then every polynomial identity on the image of the stabilizer
holds on the image of the whole subgroup.

For each lift of a return, an inverse translate belongs to the stabilizer.
The resulting polynomials have roots at arbitrarily large times near every
parameter. Passing to the limit lowers the common degree bound by one.

## References

N. A. Shah, *Unipotent flows on homogeneous spaces*, TIFR thesis (1994),
Theorem 2.4(3) and Proposition 2.12, pp. 18–22. Shah uses exterior powers
and recurrence in projective space. Here we prove the polynomial identity
directly from the loss of degree at escaping roots. The use of polynomial
divergence also occurs in the work of Dani and Margulis on unipotent flows.
-/

public section

open Filter Set MulAction Polynomial
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [SigmaCompactSpace G] [LocallyCompactSpace X] [T2Space X]
  {H : Subgroup G} {x : X} {u : ℝ → G}
  (hd : orbit H x ⊆ omegaLimit atTop (fun t y ↦ u t • y) {x})
  (hH : IsClosed (H : Set G)) (ho : IsLocallyClosed (orbit H x)) (hu : ∀ t, u t ∈ H)

include hd hH ho hu

/-- A continuous function that vanishes on the stabilizer vanishes on the
subgroup if its inverse translates along the trajectory are polynomials
of uniformly bounded degree. -/
theorem eq_zero_of_orbit_subset_omegaLimit_of_polynomial_translates
    {F : H → ℝ} (hc : Continuous F)
    {d : ℕ} (hp : ∀ a : H, ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t : ℝ, p.eval t = F ((⟨u t, hu t⟩ : H)⁻¹ * a))
    (hz : ∀ a ∈ stabilizer H x, F a = 0) (a : H) : F a = 0 := by
  choose p hdeg he using hp
  have hcont (s : ℝ) : Continuous (fun b ↦ (p b).eval s) := by
    simp_rw [he]
    exact hc.comp (continuous_const.mul continuous_id)
  have hroot (b : H) :
      ∃ᶠ z in 𝓝 b ×ˢ (atTop : Filter ℝ), (p z.1).eval z.2 = 0 := by
    apply (frequently_smul_eq_of_orbit_subset_omegaLimit hd hH ho hu b).mono
    rintro ⟨c, t⟩ h
    rw [he]
    apply hz
    simp [mem_stabilizer_iff, mul_smul, h, Subgroup.smul_def]
  have h := he (⟨u 0, hu 0⟩ * a) 0
  rw [eq_zero_of_frequently_eval_eq_zero hdeg hcont hroot, eval_zero, inv_mul_cancel_left] at h
  exact h.symm

open TauCeti.Polynomial

/-- Polynomial identities on the stabilizer extend to all subgroup
elements in any coordinates with a uniform bound on the translate degrees. -/
theorem eval_eq_zero_of_stabilizer_of_orbit_subset_omegaLimit
    {ι : Type*} {c : H → ι → ℝ} (hc : Continuous c) {d : ℕ}
    (hp : ∀ a : H, IsPolynomialPath d (fun t ↦ c ((⟨u t, hu t⟩ : H)⁻¹ * a)))
    {P : MvPolynomial ι ℝ} (hz : ∀ a ∈ stabilizer H x, MvPolynomial.eval (c a) P = 0)
    (a : H) : MvPolynomial.eval (c a) P = 0 := by
  exact eq_zero_of_orbit_subset_omegaLimit_of_polynomial_translates hd hH ho hu
    (P.continuous_eval.comp hc)
    (d := P.totalDegree * d) (fun b ↦ (hp b).exists_polynomial_mvPolynomial_eval P) hz a

/-- In a continuous real matrix representation with polynomial entries
along the inverse trajectory, the stabilizer image is Zariski dense
in the image of the subgroup. -/
theorem eval_matrix_eq_zero_of_stabilizer_of_orbit_subset_omegaLimit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : H →* Matrix.GeneralLinearGroup ι ℝ}
    (hρ : Continuous ρ)
    (hp : ∀ i j, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (ρ (⟨u t, hu t⟩ : H)⁻¹).val i j)
    {P : MvPolynomial (ι × ι) ℝ}
    (hz : ∀ a ∈ stabilizer H x, MvPolynomial.eval (Function.uncurry (ρ a).val) P = 0)
    (a : H) : MvPolynomial.eval (Function.uncurry (ρ a).val) P = 0 := by
  choose p he using hp
  let D (ij : ι × ι) := (p ij.1 ij.2).natDegree
  have hm : IsPolynomialPath (Finset.univ.sup D)
      (fun t ↦ Function.uncurry (ρ (⟨u t, hu t⟩ : H)⁻¹).val) :=
    ⟨fun ⟨i, j⟩ ↦ ⟨p i j, Finset.le_sup (f := D) (Finset.mem_univ (i, j)), he i j⟩⟩
  refine eval_eq_zero_of_stabilizer_of_orbit_subset_omegaLimit hd hH ho hu
    (c := fun b ↦ Function.uncurry (ρ b).val) ?_ (d := Finset.univ.sup D) ?_ hz a
  · exact continuous_pi fun ij ↦ (Units.continuous_val.comp hρ).matrix_elem ij.1 ij.2
  · intro b
    simp only [map_mul, Matrix.GeneralLinearGroup.coe_mul]
    exact hm.matrix_mul (N := fun _ ↦ (ρ b).val) (IsPolynomialPath.const _)

end TauCeti
