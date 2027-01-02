/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

/-!
# The principal Dirichlet eigenvalue of a network

Let `B` be a set of vertices of a finite electrical network with conductances `c(x, y)` and weights
`c(x) = ∑ y, c(x, y)`. The **principal Dirichlet eigenvalue** `λ_B` is the infimum of the Dirichlet
energy over the potentials `f` that vanish on `B` and satisfy `∑ x, c(x) f(x)² = 1`.

If some vertex outside `B` has positive weight, then the infimum is attained. If moreover every
vertex outside `B` has positive weight, then `λ_B` is the least `λ` for which a nonzero potential
`f` vanishing on `B` solves the eigenvalue equation `∑ y, c(x, y) (f x - f y) = λ c(x) f x` at every
`x ∉ B`. In terms of the random walk with transition operator `P`, this equation is
`(1 - P) f = λ f` outside `B`. So `λ_B` is the least eigenvalue of the Dirichlet compression of
`1 - P` to the complement of `B`: extend a function on the complement by zero, apply `1 - P` and
restrict the result to the complement.

If some vertex outside `B` has positive weight, the admissible potentials that vanish at the
vertices of weight zero form a nonempty compact set. The values at those vertices do not enter the
energy, so a minimizer exists. For every potential `g` vanishing on `B` the energy inequality
`λ_B * ∑ x, c(x) (f + t g)(x)² ≤ E(f + t g)`, an equality at `t = 0`, makes the linear term in `t`
vanish, which is the eigenvalue equation.

## Main definitions

* `TauCeti.ElectricalNetwork.dirichletEigenvalue`: the principal Dirichlet eigenvalue `λ_B`.

## Main results

* `TauCeti.ElectricalNetwork.dirichletEigenvalue_mul_le`: the Poincaré inequality
  `λ_B * ∑ x, c(x) f(x)² ≤ E(f)` for the potentials `f` vanishing on `B`.
* `TauCeti.ElectricalNetwork.exists_dirichletEnergy_eq_dirichletEigenvalue`: the infimum is
  attained if some vertex outside `B` has positive weight.
* `TauCeti.ElectricalNetwork.isLeast_dirichletEigenvalue` and
  `TauCeti.ElectricalNetwork.isLeast_dirichletEigenvalue_walk`: if some vertex lies outside `B` and
  every such vertex has positive weight, `λ_B` is the least eigenvalue, in terms of the conductances
  and of the random walk. The forms
  `TauCeti.ElectricalNetwork.isLeast_dirichletEigenvalue_of_sum_pos` and
  `TauCeti.ElectricalNetwork.isLeast_dirichletEigenvalue_walk_of_sum_pos` allow vertices of weight
  zero outside `B`.
* `TauCeti.ElectricalNetwork.exists_eigenfunction_of_weight_eq_zero`: with a vertex of weight zero
  outside `B` every real number is an eigenvalue of the equation in the conductances. For the walk,
  which stays at such a vertex, the indicator of the vertex has only the eigenvalue `0`.
* `TauCeti.ElectricalNetwork.dirichletEigenvalue_mono`: `λ_B` grows with `B`, as long as
  some vertex outside `B` has positive weight.
* `TauCeti.ElectricalNetwork.dirichletEigenvalue_pos`: `λ_B` is positive if every vertex of positive
  weight is joined to `B` and such a vertex lies outside `B`, and only then
  (`TauCeti.ElectricalNetwork.dirichletEigenvalue_pos_iff`). On a preconnected network it is enough
  that `B` is neither empty nor everything
  (`TauCeti.ElectricalNetwork.dirichletEigenvalue_pos_of_preconnected`).

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in reversible
  Markov chains*, Comm. Math. Phys. 228 (2002), 219–255; arXiv:math/0007160v1, (4.1), where `λ_B` is
  the least eigenvalue of the matrix `1 - P` with Dirichlet conditions on `B`.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V) {B B' : Finset V} {f g : V → ℝ}

/-- The **principal Dirichlet eigenvalue** `λ_B`: the infimum of the Dirichlet energy over the
potentials `f` that vanish on `B` and satisfy `∑ x, c(x) f(x)² = 1`. It is the junk value `0` if
there is no such potential. -/
noncomputable def dirichletEigenvalue (B : Finset V) : ℝ :=
  sInf (N.dirichletEnergy '' {f | (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1})

/-- The defining formula of the principal Dirichlet eigenvalue. -/
theorem dirichletEigenvalue_def (B : Finset V) : N.dirichletEigenvalue B =
    sInf (N.dirichletEnergy '' {f | (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1}) := (rfl)

/-- The principal Dirichlet eigenvalue is nonnegative. -/
theorem dirichletEigenvalue_nonneg (B : Finset V) : 0 ≤ N.dirichletEigenvalue B :=
  Real.sInf_nonneg <| by
    rintro _ ⟨f, -, rfl⟩
    exact N.dirichletEnergy_nonneg f

private theorem sum_weight_mul_sq_nonneg (f : V → ℝ) : 0 ≤ ∑ x, N.weight x * f x ^ 2 :=
  sum_nonneg fun x _ => mul_nonneg (N.weight_nonneg x) (sq_nonneg _)

variable {N} in
/-- If the weights outside `B` are positive, a potential vanishing on `B` is nonzero exactly when
its weighted sum of squares is positive. -/
private theorem sum_weight_mul_sq_pos_iff (hpos : ∀ x ∉ B, 0 < N.weight x)
    (hf : ∀ y ∈ B, f y = 0) : f ≠ 0 ↔ 0 < ∑ x, N.weight x * f x ^ 2 := by
  refine ⟨fun h0 => ?_, fun h h0 => by simp [h0] at h⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact sum_pos' (fun x _ => mul_nonneg (N.weight_nonneg x) (sq_nonneg _))
    ⟨x, mem_univ x, mul_pos (hpos x fun hxB => hx (hf x hxB)) (sq_pos_of_ne_zero hx)⟩

/-- A potential whose weighted sum of squares is positive can be normalized. -/
private theorem normalize_mem (hf : ∀ y ∈ B, f y = 0) (h : 0 < ∑ x, N.weight x * f x ^ 2) :
    (√(∑ x, N.weight x * f x ^ 2))⁻¹ • f ∈
      {f : V → ℝ | (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1} := by
  refine ⟨fun y hy => by simp [hf y hy], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt h.le,
    mul_left_comm (N.weight _), ← mul_sum]
  exact inv_mul_cancel₀ h.ne'

/-- If some vertex outside `B` has positive weight, a multiple of its indicator is admissible. -/
private theorem nonempty_admissible (hB : ∃ x ∉ B, 0 < N.weight x) :
    {f : V → ℝ | (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1}.Nonempty := by
  classical
  obtain ⟨x, hx, hw⟩ := hB
  exact ⟨_, N.normalize_mem (f := Pi.single x 1)
    (fun _ hy => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hy hx) 1)
    (by simpa [Pi.single_apply, ite_pow] using hw)⟩

/-- **Poincaré inequality**: `λ_B * ∑ x, c(x) f(x)² ≤ E(f)` for every potential `f` vanishing on
`B`. -/
theorem dirichletEigenvalue_mul_le (hf : ∀ y ∈ B, f y = 0) :
    N.dirichletEigenvalue B * ∑ x, N.weight x * f x ^ 2 ≤ N.dirichletEnergy f := by
  rcases (N.sum_weight_mul_sq_nonneg f).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact N.dirichletEnergy_nonneg f
  · have hle : N.dirichletEigenvalue B ≤ _ :=
      csInf_le ⟨0, by rintro _ ⟨g, -, rfl⟩; exact N.dirichletEnergy_nonneg g⟩
        (Set.mem_image_of_mem _ (N.normalize_mem hf h))
    rwa [dirichletEnergy_smul, inv_pow, Real.sq_sqrt h.le, ← div_eq_inv_mul, le_div_iff₀ h] at hle

/-- Cutting off a potential at the vertices of weight zero changes neither its weighted
sum of squares nor its energy. -/
private theorem exists_eq_zero_of_weight_eq_zero (f : V → ℝ) :
    ∃ g : V → ℝ, (∀ x, g x = 0 ∨ g x = f x) ∧ (∀ x, N.weight x = 0 → g x = 0) ∧
      ∑ x, N.weight x * g x ^ 2 = ∑ x, N.weight x * f x ^ 2 ∧
      N.dirichletEnergy g = N.dirichletEnergy f := by
  classical
  refine ⟨fun x => if N.weight x = 0 then 0 else f x, fun x => ?_, fun x hx => by simp [hx],
    sum_congr rfl fun x _ => ?_, ?_⟩
  · by_cases hx : N.weight x = 0 <;> simp [hx]
  · by_cases hx : N.weight x = 0 <;> simp [hx]
  · simp only [dirichletEnergy_def]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : N.weight x = 0
    · simp [N.weight_eq_zero_iff.1 hx y]
    by_cases hy : N.weight y = 0
    · simp [N.symm x y, N.weight_eq_zero_iff.1 hy x]
    simp [hx, hy]

variable {N}

/-- If some vertex outside `B` has positive weight, the infimum is attained at a potential that
vanishes at the vertices of weight zero. -/
private theorem exists_minimizer_eq_zero_of_weight_eq_zero (hB : ∃ x ∉ B, 0 < N.weight x) :
    ∃ f : V → ℝ, (∀ y, y ∈ B ∨ N.weight y = 0 → f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1 ∧
      N.dirichletEnergy f = N.dirichletEigenvalue B := by
  classical
  -- The values at vertices of weight zero do not matter, so we may prescribe the value `0` there.
  set K : Set (V → ℝ) :=
    {f | (∀ y, y ∈ B ∨ N.weight y = 0 → f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun x => isCompact_Icc
      (a := -√(N.weight x)⁻¹) (b := √(N.weight x)⁻¹)).of_isClosed_subset ?_ fun f hf x _ => ?_
    · simp only [K, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply y) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const)
    · refine abs_le.1 (Real.abs_le_sqrt ?_)
      rcases (N.weight_nonneg x).eq_or_lt with hx | hx
      · simp [hf.1 x (.inr hx.symm), ← hx]
      · rw [← one_div, le_div_iff₀' hx, ← hf.2]
        exact single_le_sum (f := fun x => N.weight x * f x ^ 2)
          (fun x _ => mul_nonneg (N.weight_nonneg x) (sq_nonneg _)) (mem_univ x)
  have hcut (f : V → ℝ) (hf : (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1) :
      ∃ g ∈ K, N.dirichletEnergy g = N.dirichletEnergy f := by
    obtain ⟨g, hg, hg0, hsum, hE⟩ := N.exists_eq_zero_of_weight_eq_zero f
    exact ⟨g, ⟨fun y hy => hy.elim (fun hy => (hg y).elim id fun h => h.trans (hf.1 y hy)) (hg0 y),
      hsum.trans hf.2⟩, hE⟩
  obtain ⟨g₀, hg₀, -⟩ := hcut _ (N.nonempty_admissible hB).some_mem
  obtain ⟨f, hf, hmin⟩ := hK.exists_isMinOn ⟨g₀, hg₀⟩ N.continuous_dirichletEnergy.continuousOn
  have hfB : ∀ y ∈ B, f y = 0 := fun y hy => hf.1 y (.inl hy)
  refine ⟨f, hf.1, hf.2, le_antisymm ?_ ?_⟩
  · refine le_csInf (.image _ ⟨f, hfB, hf.2⟩) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g', hg', h⟩ := hcut g hg
    exact h ▸ hmin hg'
  · simpa [hf.2] using N.dirichletEigenvalue_mul_le hfB

/-- If some vertex outside `B` has positive weight, the infimum that defines the principal Dirichlet
eigenvalue is attained. -/
theorem exists_dirichletEnergy_eq_dirichletEigenvalue (hB : ∃ x ∉ B, 0 < N.weight x) :
    ∃ f : V → ℝ, (∀ y ∈ B, f y = 0) ∧ ∑ x, N.weight x * f x ^ 2 = 1 ∧
      N.dirichletEnergy f = N.dirichletEigenvalue B :=
  (exists_minimizer_eq_zero_of_weight_eq_zero hB).imp fun _ hf =>
    ⟨fun y hy => hf.1 y (.inl hy), hf.2⟩

/-- Every potential at which the infimum is attained solves the eigenvalue equation outside `B`. -/
theorem laplacian_mulVec_apply_eq_of_dirichletEnergy_eq [DecidableEq V] (hf : ∀ y ∈ B, f y = 0)
    (h1 : ∑ x, N.weight x * f x ^ 2 = 1) (hE : N.dirichletEnergy f = N.dirichletEigenvalue B)
    {x : V} (hx : x ∉ B) :
    (N.laplacian *ᵥ f) x = N.dirichletEigenvalue B * N.weight x * f x := by
  -- Perturb the minimizer `f` at the vertex `x`.
  set g : V → ℝ := Pi.single x 1 with hg
  have hsum (t : ℝ) : ∑ y, N.weight y * (f + t • g) y ^ 2 =
      1 + 2 * t * (N.weight x * f x) + t ^ 2 * N.weight x := by
    have hq (h : V → ℝ) : h ⬝ᵥ diagonal N.weight *ᵥ h = ∑ y, N.weight y * h y ^ 2 :=
      sum_congr rfl fun y _ => by rw [mulVec_diagonal]; ring
    have h := (isSymm_diagonal N.weight).dotProduct_mulVec_add_smul f g t
    rwa [hq, hq, h1, hg, single_one_dotProduct, single_one_dotProduct, mulVec_diagonal,
      mulVec_diagonal, Pi.single_eq_same, mul_one] at h
  have hquad (t : ℝ) :
      0 ≤ (N.dirichletEnergy g - N.dirichletEigenvalue B * N.weight x) * (t * t) +
      2 * ((N.laplacian *ᵥ f) x - N.dirichletEigenvalue B * N.weight x * f x) * t + 0 := by
    have h := N.dirichletEigenvalue_mul_le (B := B) (f := f + t • g) fun y hy => by
      simp [hf y hy, hg, ne_of_mem_of_not_mem hy hx]
    have hgf : g ⬝ᵥ N.laplacian *ᵥ f = (N.laplacian *ᵥ f) x := single_one_dotProduct _ _
    rw [hsum, dirichletEnergy_add, dirichletEnergy_smul, hE, smul_dotProduct, hgf,
      smul_eq_mul] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim, mul_zero, sub_zero] at hd
  have h0 := pow_eq_zero_iff two_ne_zero |>.1 (hd.antisymm (sq_nonneg _))
  linarith

/-- A potential that vanishes on `B`, has a positive weighted sum of squares and solves the
eigenvalue equation for `l` outside `B` gives the bound `λ_B ≤ l`. -/
private theorem dirichletEigenvalue_le_of_eigenfunction {l : ℝ} (hf : ∀ y ∈ B, f y = 0)
    (h0 : 0 < ∑ x, N.weight x * f x ^ 2)
    (h : ∀ x ∉ B, ∑ y, N.cond x y * (f x - f y) = l * N.weight x * f x) :
    N.dirichletEigenvalue B ≤ l := by
  classical
  have hE : N.dirichletEnergy f = l * ∑ x, N.weight x * f x ^ 2 := by
    rw [dirichletEnergy_eq_dotProduct, dotProduct, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B
    · simp [hf x hx]
    · rw [laplacian_mulVec_apply, h x hx]
      ring
  exact le_of_mul_le_mul_right (hE ▸ N.dirichletEigenvalue_mul_le hf) h0

/-- If some vertex outside `B` has positive weight, the principal Dirichlet eigenvalue is the least
`λ` for which a potential `f` vanishing on `B`, whose weighted sum of squares `∑ x, c(x) f(x)²` is
positive, solves `∑ y, c(x, y) (f x - f y) = λ c(x) f x` at every `x ∉ B`. -/
theorem isLeast_dirichletEigenvalue_of_sum_pos (hB : ∃ x ∉ B, 0 < N.weight x) :
    IsLeast {l : ℝ | ∃ f : V → ℝ, 0 < ∑ x, N.weight x * f x ^ 2 ∧ (∀ y ∈ B, f y = 0) ∧
        ∀ x ∉ B, ∑ y, N.cond x y * (f x - f y) = l * N.weight x * f x}
      (N.dirichletEigenvalue B) := by
  classical
  refine ⟨?_, fun l ⟨f, h0, hf, h⟩ => dirichletEigenvalue_le_of_eigenfunction hf h0 h⟩
  obtain ⟨f, hf, h1, hE⟩ := exists_dirichletEnergy_eq_dirichletEigenvalue hB
  exact ⟨f, h1 ▸ one_pos, hf, fun x hx => (N.laplacian_mulVec_apply f x).symm.trans
    (laplacian_mulVec_apply_eq_of_dirichletEnergy_eq hf h1 hE hx)⟩

/-- If some vertex lies outside `B` and every such vertex has positive weight, **the principal
Dirichlet eigenvalue** is the least `λ` for which a nonzero potential `f` vanishing on `B` solves
`∑ y, c(x, y) (f x - f y) = λ c(x) f x` at every `x ∉ B`. The weights have to be positive outside
`B`, see `exists_eigenfunction_of_weight_eq_zero`. -/
theorem isLeast_dirichletEigenvalue (hB : ∃ x, x ∉ B) (hpos : ∀ x ∉ B, 0 < N.weight x) :
    IsLeast {l : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ (∀ y ∈ B, f y = 0) ∧
        ∀ x ∉ B, ∑ y, N.cond x y * (f x - f y) = l * N.weight x * f x}
      (N.dirichletEigenvalue B) := by
  convert isLeast_dirichletEigenvalue_of_sum_pos (hB.imp fun x hx => ⟨hx, hpos x hx⟩) using 1
  exact Set.ext fun l => exists_congr fun f => and_congr_left fun h =>
    sum_weight_mul_sq_pos_iff hpos h.1

/-- If a vertex outside `B` has weight zero, then its indicator solves the eigenvalue equation of
the network for every `l`, so there is no least eigenvalue. -/
theorem exists_eigenfunction_of_weight_eq_zero {x₀ : V} (hx₀ : x₀ ∉ B) (h0 : N.weight x₀ = 0)
    (l : ℝ) : ∃ f : V → ℝ, f ≠ 0 ∧ (∀ y ∈ B, f y = 0) ∧
      ∀ x ∉ B, ∑ y, N.cond x y * (f x - f y) = l * N.weight x * f x := by
  classical
  refine ⟨Pi.single x₀ 1, by simp, fun y hy => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hy hx₀) 1,
    fun x _ => ?_⟩
  rcases eq_or_ne x x₀ with rfl | hx
  · simp [h0, N.weight_eq_zero_iff.1 h0]
  · refine (sum_eq_zero fun y _ => ?_).trans (by simp [hx])
    rcases eq_or_ne y x₀ with rfl | hy
    · simp [N.symm x y, N.weight_eq_zero_iff.1 h0 x]
    · simp [hx, hy]

/-- If some vertex outside `B` has positive weight, the principal Dirichlet eigenvalue is the least
`λ` for which a potential `f` vanishing on `B`, whose weighted sum of squares `∑ x, c(x) f(x)²` is
positive, satisfies `f - P f = λ f` outside `B`, where `P` is the transition operator of the walk.
-/
theorem isLeast_dirichletEigenvalue_walk_of_sum_pos [MeasurableSpace V]
    [MeasurableSingletonClass V] (hB : ∃ x ∉ B, 0 < N.weight x) :
    IsLeast {l : ℝ | ∃ f : V → ℝ, 0 < ∑ x, N.weight x * f x ^ 2 ∧ (∀ y ∈ B, f y = 0) ∧
        ∀ x ∉ B, f x - ∫ y, f y ∂N.walk x = l * f x}
      (N.dirichletEigenvalue B) := by
  classical
  constructor
  · -- The walk stays at the vertices of weight zero, so the minimizer has to vanish there.
    obtain ⟨f, hf, h1, hE⟩ := exists_minimizer_eq_zero_of_weight_eq_zero hB
    have hfB (y : V) (hy : y ∈ B) : f y = 0 := hf y (.inl hy)
    refine ⟨f, h1 ▸ one_pos, hfB, fun x hx => ?_⟩
    rcases (N.weight_nonneg x).eq_or_lt with hw | hw
    · rw [N.integral_walk_of_weight_eq_zero f hw.symm, hf x (.inr hw.symm), sub_self, mul_zero]
    · rw [N.sub_integral_walk_eq_iff hw, tsum_fintype, ← laplacian_mulVec_apply]
      exact laplacian_mulVec_apply_eq_of_dirichletEnergy_eq hfB h1 hE hx
  · rintro l ⟨f, h0, hf, h⟩
    refine dirichletEigenvalue_le_of_eigenfunction hf h0 fun x hx => ?_
    rcases (N.weight_nonneg x).eq_or_lt with hw | hw
    · simp [← hw, N.weight_eq_zero_iff.1 hw.symm]
    · rw [← tsum_fintype (L := .unconditional _)]
      exact (N.sub_integral_walk_eq_iff hw l).1 (h x hx)

/-- **The principal Dirichlet eigenvalue of the random walk**: if some vertex lies outside `B` and
every such vertex has positive weight, `λ_B` is the least `λ` for which a nonzero potential `f`
vanishing on `B` satisfies `f - P f = λ f` outside `B`, where `P` is the transition operator of the
walk. -/
theorem isLeast_dirichletEigenvalue_walk [MeasurableSpace V] [MeasurableSingletonClass V]
    (hB : ∃ x, x ∉ B) (hpos : ∀ x ∉ B, 0 < N.weight x) :
    IsLeast {l : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ (∀ y ∈ B, f y = 0) ∧
        ∀ x ∉ B, f x - ∫ y, f y ∂N.walk x = l * f x}
      (N.dirichletEigenvalue B) := by
  convert isLeast_dirichletEigenvalue_walk_of_sum_pos
    (hB.imp fun x hx => ⟨hx, hpos x hx⟩) using 1
  exact Set.ext fun l => exists_congr fun f => and_congr_left fun h =>
    sum_weight_mul_sq_pos_iff hpos h.1

/-- The principal Dirichlet eigenvalue grows with the set `B`, as long as some vertex outside the
larger set has positive weight. -/
theorem dirichletEigenvalue_mono (h : B ⊆ B') (hB' : ∃ x ∉ B', 0 < N.weight x) :
    N.dirichletEigenvalue B ≤ N.dirichletEigenvalue B' := by
  refine csInf_le_csInf ⟨0, ?_⟩ ((N.nonempty_admissible hB').image _)
    (Set.image_mono fun f hf => ⟨fun y hy => hf.1 y (h hy), hf.2⟩)
  rintro _ ⟨g, -, rfl⟩
  exact N.dirichletEnergy_nonneg g

/-- The principal Dirichlet eigenvalue is positive if every vertex of positive weight is joined to
`B` by a walk in the graph of the network, and some vertex outside `B` has positive weight. -/
theorem dirichletEigenvalue_pos (hB : ∃ x ∉ B, 0 < N.weight x)
    (hreach : ∀ x, 0 < N.weight x → ∃ b ∈ B, N.graph.Reachable x b) :
    0 < N.dirichletEigenvalue B := by
  obtain ⟨f, hf, h1, hE⟩ := exists_dirichletEnergy_eq_dirichletEigenvalue hB
  refine (N.dirichletEigenvalue_nonneg B).lt_of_ne fun h => ?_
  refine zero_ne_one ((sum_eq_zero fun x _ => ?_).symm.trans h1)
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul]
  · obtain ⟨b, hb, hxb⟩ := hreach x hx
    simp [apply_eq_of_dirichletEnergy_eq_zero (hE.trans h.symm) hxb, hf b hb]

/-- **Positivity**: if some vertex outside `B` has positive weight, then the principal Dirichlet
eigenvalue is positive exactly when every vertex of positive weight is joined to `B`. -/
theorem dirichletEigenvalue_pos_iff (hB : ∃ x ∉ B, 0 < N.weight x) :
    0 < N.dirichletEigenvalue B ↔ ∀ x, 0 < N.weight x → ∃ b ∈ B, N.graph.Reachable x b := by
  classical
  refine ⟨fun h x hx => ?_, dirichletEigenvalue_pos hB⟩
  by_contra! hxB
  -- The indicator of the component of `x` has energy zero.
  set f : V → ℝ := fun y => if N.graph.Reachable x y then 1 else 0 with hf
  have hE : N.dirichletEnergy f = 0 := N.dirichletEnergy_indicator_reachable x
  have hpos : 0 < ∑ y, N.weight y * f y ^ 2 :=
    sum_pos' (fun y _ => mul_nonneg (N.weight_nonneg y) (sq_nonneg _))
      ⟨x, mem_univ x, by simpa [hf] using hx⟩
  have := N.dirichletEigenvalue_mul_le (B := B) (f := f) fun b hb => by simp [hf, hxB b hb]
  rw [hE] at this
  exact (mul_pos h hpos).not_ge this

/-- On a preconnected network the principal Dirichlet eigenvalue is positive if `B` is nonempty and
some vertex lies outside `B`. -/
theorem dirichletEigenvalue_pos_of_preconnected (hN : N.graph.Preconnected) (hne : B.Nonempty)
    (hB : ∃ x, x ∉ B) : 0 < N.dirichletEigenvalue B := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨x, hx⟩ := hB
  have : Nontrivial V := ⟨b, x, ne_of_mem_of_not_mem hb hx⟩
  exact dirichletEigenvalue_pos ⟨x, hx, N.weight_pos_of_preconnected hN x⟩
    fun y _ => ⟨b, hb, hN y b⟩

/-- If every vertex outside `B` has weight zero, no potential is admissible, and the principal
Dirichlet eigenvalue is the junk value `0`. -/
theorem dirichletEigenvalue_eq_zero_of_forall_weight_eq_zero (hB : ∀ x ∉ B, N.weight x = 0) :
    N.dirichletEigenvalue B = 0 := by
  rw [dirichletEigenvalue_def, Set.eq_empty_of_forall_notMem (s := {f : V → ℝ | _ ∧ _}),
    Set.image_empty, Real.sInf_empty]
  rintro f ⟨hf, h1⟩
  refine zero_ne_one ((sum_eq_zero fun x _ => ?_).symm.trans h1)
  by_cases hx : x ∈ B
  · simp [hf x hx]
  · simp [hB x hx]

/-- Without boundary the principal Dirichlet eigenvalue is `0`. -/
@[simp]
theorem dirichletEigenvalue_empty : N.dirichletEigenvalue ∅ = 0 := by
  rcases N.totalWeight_nonneg.eq_or_lt with h0 | h0
  · exact dirichletEigenvalue_eq_zero_of_forall_weight_eq_zero fun x _ =>
      N.totalWeight_eq_zero_iff.1 h0.symm x
  · refine le_antisymm ?_ (N.dirichletEigenvalue_nonneg ∅)
    have h := N.dirichletEigenvalue_mul_le (B := ∅) (f := fun _ => 1) (by simp)
    simp only [dirichletEnergy_const, one_pow, mul_one, ← N.totalWeight_def] at h
    exact nonpos_of_mul_nonpos_left h h0

/-- With every vertex in the boundary the principal Dirichlet eigenvalue is the junk value `0`. -/
@[simp]
theorem dirichletEigenvalue_univ : N.dirichletEigenvalue univ = 0 :=
  dirichletEigenvalue_eq_zero_of_forall_weight_eq_zero fun x hx => (hx (mem_univ x)).elim

end TauCeti.ElectricalNetwork
