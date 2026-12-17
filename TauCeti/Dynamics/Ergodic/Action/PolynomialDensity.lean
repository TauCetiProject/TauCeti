/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.MatrixPath
public import TauCeti.Dynamics.Ergodic.Action.DenseTails
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.Topology.Algebra.Polynomial.Convergence

/-!
# Polynomial identities on stabilizers

Consider a trajectory in a closed subgroup orbit with dense forward tails.
Suppose the inverse trajectory has polynomial entries in a continuous real
representation. Then every polynomial identity on the image of the stabilizer
holds on the image of the whole subgroup.

For each lift of a return, an inverse translate belongs to the stabilizer.
The resulting polynomials have roots at arbitrarily large times near every
parameter. Passing to the limit lowers the common degree bound by one.
-/

public section

open Filter Set MulAction Polynomial
open scoped Topology

namespace TauCeti

/-- A family of polynomials of bounded degree vanishes if each parameter
can be approximated by parameters with arbitrarily large positive roots.
Only pointwise continuity in the parameter is required. -/
theorem eq_zero_of_frequently_eval_eq_zero {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    {p : Y → ℝ[X]} (hp : ∀ a, (p a).natDegree ≤ d)
    (hc : ∀ s, Continuous fun a ↦ (p a).eval s)
    (hz : ∀ a, ∃ᶠ z in 𝓝 a ×ˢ (atTop : Filter ℝ), (p z.1).eval z.2 = 0) :
    ∀ a, p a = 0 := by
  have drop (k : ℕ) (hk : ∀ a, (p a).natDegree ≤ k) (a : Y) :
      (p a).degree < (k : WithBot ℕ) := by
    let Z := {z : Y × ℝ | (p z.1).eval z.2 = 0}
    let l := (𝓝 a ×ˢ (atTop : Filter ℝ)) ⊓ 𝓟 Z
    have : l.NeBot := frequently_mem_iff_neBot.mp (hz a)
    have ht : Tendsto Prod.snd l atTop := tendsto_snd.mono_left inf_le_left
    have hf : Tendsto Prod.fst l (𝓝 a) := tendsto_fst.mono_left inf_le_left
    exact degree_lt_of_tendsto_of_escaping_root (p := fun z : Y × ℝ ↦ p z.1)
      (t := Prod.snd) (.of_forall fun z ↦ hk z.1) (fun s ↦ ((hc s).tendsto a).comp hf)
      ht.inv_tendsto_atTop (ht.eventually_ne_atTop 0)
      ((show l ≤ 𝓟 Z from inf_le_right) (mem_principal_self Z))
  induction d with
  | zero =>
    intro a
    ext i
    rw [coeff_zero]
    exact (degree_lt_iff_coeff_zero _ 0).mp (drop 0 hp a) i (Nat.zero_le _)
  | succ d ih =>
    exact ih fun a ↦ mem_degreeLT_succ_iff_natDegree_le.mp (mem_degreeLT.mpr (drop _ hp a))

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [LocallyCompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace X] [T2Space X]
  {H : Subgroup G} {x : X} {u : ℝ → G} (hd : HasDenseTails u H x)
  (hH : IsClosed (H : Set G)) (ho : IsClosed (orbit H x)) (hu : ∀ t, u t ∈ H)

include hd hH ho hu

/-- A continuous function that vanishes on the stabilizer vanishes on the
subgroup if its inverse translates along the trajectory are polynomials
of uniformly bounded degree. -/
theorem HasDenseTails.eq_zero_of_polynomial_translates {F : H → ℝ} (hc : Continuous F)
    {d : ℕ} (hp : ∀ a : H, ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t : ℝ, p.eval t = F ((⟨u t, hu t⟩ : H)⁻¹ * a))
    (hz : ∀ a ∈ stabilizer H x, F a = 0) (a : H) : F a = 0 := by
  choose p hdeg he using hp
  have hcont (s : ℝ) : Continuous (fun b ↦ (p b).eval s) := by
    simp_rw [he]
    exact hc.comp (continuous_const.mul continuous_id)
  have hroot (b : H) :
      ∃ᶠ z in 𝓝 b ×ˢ (atTop : Filter ℝ), (p z.1).eval z.2 = 0 := by
    apply (hd.frequently_smul_eq hH ho hu b).mono
    rintro ⟨c, t⟩ h
    rw [he]
    apply hz
    rw [mem_stabilizer_iff, mul_smul, h]
    exact inv_smul_smul (⟨u t, hu t⟩ : H) x
  have h := he (⟨u 0, hu 0⟩ * a) 0
  rw [eq_zero_of_frequently_eval_eq_zero hdeg hcont hroot, eval_zero, inv_mul_cancel_left] at h
  exact h.symm

open TauCeti.Polynomial

/-- Polynomial identities on the stabilizer extend to all subgroup
elements in any coordinates with a uniform bound on the translate degrees. -/
theorem HasDenseTails.eval_eq_zero_of_stabilizer {ι : Type*} {c : H → ι → ℝ}
    (hc : Continuous c) {d : ℕ}
    (hp : ∀ a : H, IsPolynomialPath d (fun t ↦ c ((⟨u t, hu t⟩ : H)⁻¹ * a)))
    {P : MvPolynomial ι ℝ} (hz : ∀ a ∈ stabilizer H x, MvPolynomial.eval (c a) P = 0)
    (a : H) : MvPolynomial.eval (c a) P = 0 := by
  obtain ⟨k, hk⟩ := MvPolynomial.exists_degree_bound_eval d P
  exact hd.eq_zero_of_polynomial_translates hH ho hu (P.continuous_eval.comp hc)
    (d := k) (fun b ↦ hk _ (hp b)) hz a

/-- In a continuous real matrix representation with polynomial entries
along the inverse trajectory, the stabilizer image is Zariski dense
in the image of the subgroup. -/
theorem HasDenseTails.eval_matrix_eq_zero_of_stabilizer {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : H →* Matrix.GeneralLinearGroup ι ℝ} (hρ : Continuous ρ)
    (hp : ∀ i j, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (ρ (⟨u t, hu t⟩ : H)⁻¹).val i j)
    {P : MvPolynomial (ι × ι) ℝ}
    (hz : ∀ a ∈ stabilizer H x, MvPolynomial.eval (Function.uncurry (ρ a).val) P = 0)
    (a : H) : MvPolynomial.eval (Function.uncurry (ρ a).val) P = 0 := by
  choose p he using hp
  let D (ij : ι × ι) := (p ij.1 ij.2).natDegree
  have hm : IsPolynomialPath (Finset.univ.sup D)
      (fun t ↦ Function.uncurry (ρ (⟨u t, hu t⟩ : H)⁻¹).val) :=
    ⟨fun ⟨i, j⟩ ↦ ⟨p i j, Finset.le_sup (f := D) (Finset.mem_univ (i, j)), he i j⟩⟩
  refine hd.eval_eq_zero_of_stabilizer hH ho hu (c := fun b ↦ Function.uncurry (ρ b).val)
    ?_ (d := Finset.univ.sup D + 0) ?_ hz a
  · exact continuous_pi fun ij ↦ (Units.continuous_val.comp hρ).matrix_elem ij.1 ij.2
  · intro b
    simp only [map_mul, Matrix.GeneralLinearGroup.coe_mul]
    exact hm.matrix_mul (N := fun _ ↦ (ρ b).val) (isPolynomialPath_const _)

end TauCeti
