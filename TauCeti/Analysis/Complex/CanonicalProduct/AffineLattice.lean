/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Complex.CanonicalProduct.FiniteRank
import TauCeti.Analysis.LocallyConvex.SeparatingDual

/-!
# Entire interpolation on affine lattices

Let `E` be a complex normed space, `b : ι → E` a finite complex-linearly independent family,
`a : E` a base point and `A ⊆ E` a finite set. This file constructs an entire function
`ν : E → ℂ` of order at most `2`, namely `‖ν z‖ ≤ exp (C * (1 + ‖z‖) ^ 2)`, which vanishes at
every point `a + ∑ i, m i • b i` (`m : ι → ℤ`) of the affine lattice outside `A` and at no point
of `A` (`LinearIndependent.exists_affine_lattice_interpolation`). The points of `A` need not lie
on the lattice, and the family may be empty, in which case the lattice is the single point `a`.

Such functions are the lattice interpolants of Beuzart-Plessis, Liu, Zhang and Zhu: multiplying
one by a damping factor `exp (∑ j, z j ^ (2 q))` with `q` odd and large makes it rapidly
decreasing on vertical strips, and the resulting functions are used to build symbols which vanish
on all but finitely many translates of a real-form lattice.

## Main results

* `LinearIndependent.exists_affine_lattice_interpolation`: an entire function of order at most
  `2` vanishing on an affine lattice outside a finite set `A` and nowhere on `A`.

## Implementation notes

The construction follows Beuzart-Plessis, Liu, Zhang and Zhu. Continuous coordinate
functionals `ℓ i` with `ℓ i (∑ j, c j • b j) = c i` exist because `E` has a separating dual.
For each `i` the genus-one canonical product over the integers, with the finitely many values
`ℓ i (x - a)` for `x ∈ A` removed, is entire with zeros exactly at the remaining integers;
composing it with `z ↦ ℓ i (z - a)` and multiplying over `i` kills every lattice point with some
coordinate outside the removed values, and no point of `A`. Only finitely many lattice points
survive, and each one outside `A` is removed by an affine factor `L z - L p` with `L x ≠ L p` for
all `x ∈ A`.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Corollaries 2.5
  and 2.6.
-/

public section

open Set

/-- Exponential bounds `‖x k‖ ≤ exp (K k * t)` multiply over a finite product, adding the
constants. -/
private theorem norm_prod_le_exp_mul {κ : Type*} (s : Finset κ) {x : κ → ℂ} {K : κ → ℝ} {t : ℝ}
    (h : ∀ k ∈ s, ‖x k‖ ≤ Real.exp (K k * t)) :
    ‖∏ k ∈ s, x k‖ ≤ Real.exp ((∑ k ∈ s, K k) * t) := by
  rw [norm_prod, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An exponential bound of order `2` on `g : ℂ → ℂ` passes to `z ↦ g (L z + c)` for a
continuous functional `L`, with the constant multiplied by `((1 + ‖L‖) * (1 + ‖c‖)) ^ 2`. -/
private theorem norm_comp_add_le_exp {g : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ w, ‖g w‖ ≤ Real.exp (K * (1 + ‖w‖) ^ 2)) (L : StrongDual ℂ E) (c : ℂ) (z : E) :
    ‖g (L z + c)‖ ≤ Real.exp (K * ((1 + ‖L‖) * (1 + ‖c‖)) ^ 2 * (1 + ‖z‖) ^ 2) := by
  refine (hg _).trans (Real.exp_le_exp.2 ?_)
  have hle : 1 + ‖L z + c‖ ≤ (1 + ‖L‖) * (1 + ‖c‖) * (1 + ‖z‖) := by
    have hLz := L.le_opNorm z
    have hadd := norm_add_le (L z) c
    have h0 : 0 ≤ ‖L‖ * ‖c‖ * ‖z‖ := by positivity
    nlinarith [norm_nonneg L, norm_nonneg c, norm_nonneg z]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hK

/-- For a finite set `s ⊆ ℂ`, some entire function of order at most `2` vanishes exactly at the
integers outside `s`: the genus-one canonical product over those integers. -/
private theorem exists_eq_zero_iff_intCast_notMem (s : Finset ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, g w = 0 ↔ w ∈ range ((↑) : ℤ → ℂ) ∧ w ∉ s) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ w, ‖g w‖ ≤ Real.exp (K * (1 + ‖w‖) ^ 2) := by
  have hΛ : (range ((↑) : ℤ → ℂ) \ ↑s).HasRankBound 1 :=
    (Set.hasRankBound_range_intCast_iff.2 one_pos).subset sdiff_subset
  refine ⟨_, hΛ.differentiable_canonicalProduct, fun w ↦ hΛ.canonicalProduct_eq_zero_iff, _, ?_,
    hΛ.norm_canonicalProduct_le_exp⟩
  have : 0 ≤ ∑' w : ↥((range ((↑) : ℤ → ℂ) \ ↑s) \ {0}), (‖(w : ℂ)‖ ^ (1 + 1))⁻¹ :=
    tsum_nonneg fun _ ↦ by positivity
  positivity

/-- For finite disjoint sets `F` and `A` in `E`, some finite product of affine functions
`z ↦ L z - c` vanishes on `F` and nowhere on `A`. -/
private theorem exists_affine_prod (F A : Finset E) (hFA : Disjoint F A) :
    ∃ (L : E → StrongDual ℂ E) (c : E → ℂ), (∀ p ∈ F, ∏ q ∈ F, (L q p - c q) = 0) ∧
      ∀ x ∈ A, ∏ q ∈ F, (L q x - c q) ≠ 0 := by
  have hL (p : E) : ∃ L : StrongDual ℂ E, p ∈ F → ∀ x ∈ A, L x ≠ L p := by
    by_cases hp : p ∈ F
    · obtain ⟨L, hL⟩ := SeparatingDual.exists_forall_apply_ne_zero (𝕜 := ℂ)
        (fun x : A ↦ (x : E) - p) fun x ↦ sub_ne_zero.2 fun h ↦
          Finset.disjoint_left.1 hFA hp (h ▸ x.property)
      exact ⟨L, fun _ x hx ↦ sub_ne_zero.1 (by simpa using hL ⟨x, hx⟩)⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose L hL using hL
  refine ⟨L, fun q ↦ L q q, fun p hp ↦ Finset.prod_eq_zero hp (sub_self _), fun x hx ↦ ?_⟩
  exact Finset.prod_ne_zero_iff.2 fun q hq ↦ sub_ne_zero.2 (hL q hq x hx)

/-- The lattice points of `a + ∑ i, m i • b i` whose integer coordinates lie in prescribed finite
sets `V i ⊆ ℂ` form a finite set. -/
private theorem finite_image_lattice {ι : Type*} [Fintype ι] (a : E) (b : ι → E)
    (V : ι → Finset ℂ) :
    ((fun m : ι → ℤ ↦ a + ∑ i, (m i : ℂ) • b i) ''
      Set.pi univ fun i ↦ (↑) ⁻¹' (V i : Set ℂ)).Finite :=
  (Set.Finite.pi fun i ↦ (V i).finite_toSet.preimage Int.cast_injective.injOn).image _

/-- **Entire interpolation on an affine lattice.** For a finite complex-linearly independent
family `b`, a base point `a` and a finite set `A`, some entire function `ν` of order at most `2`
vanishes at every lattice point `a + ∑ i, m i • b i` (`m : ι → ℤ`) outside `A` and at no point
of `A`. The points of `A` need not lie on the lattice. -/
theorem LinearIndependent.exists_affine_lattice_interpolation {ι : Type*} [Fintype ι]
    {b : ι → E} (hb : LinearIndependent ℂ b) (a : E) (A : Finset E) :
    ∃ ν : E → ℂ, Differentiable ℂ ν ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z, ‖ν z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ 2)) ∧
      (∀ m : ι → ℤ, a + ∑ i, (m i : ℂ) • b i ∉ A → ν (a + ∑ i, (m i : ℂ) • b i) = 0) ∧
      ∀ z ∈ A, ν z ≠ 0 := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hb.exists_strongDual_apply_sum_smul_eq
  -- The coordinate values of the points of `A`, and the functions killing all other integers.
  set V : ι → Finset ℂ := fun i ↦ A.image fun x ↦ ℓ i (x - a)
  choose g hgd hg0 K hK hgK using fun i ↦ exists_eq_zero_iff_intCast_notMem (V i)
  -- The finitely many lattice points that survive the coordinate factors, minus `A`.
  set F := (finite_image_lattice a b V).toFinset \ A
  obtain ⟨L, c, hF, hA⟩ := exists_affine_prod F A Finset.sdiff_disjoint
  refine ⟨fun z ↦ (∏ i, g i (ℓ i z + -ℓ i a)) * ∏ q ∈ F, (L q z - c q), ?_, ?_, ?_, ?_⟩
  · refine Differentiable.mul (fun z ↦ (HasFDerivAt.finsetProd fun i _ ↦
      (((hgd i).comp ((ℓ i).differentiable.add_const _)) z).hasFDerivAt).differentiableAt)
      fun z ↦ (HasFDerivAt.finsetProd fun q _ ↦
        ((L q).differentiable.sub_const _ z).hasFDerivAt).differentiableAt
  · have hcoord (i : ι) (z : E) := norm_comp_add_le_exp (hK i) (hgK i) (ℓ i) (-ℓ i a) z
    have haff (q : E) (z : E) : ‖L q z + -c q‖ ≤
        Real.exp (1 * ((1 + ‖L q‖) * (1 + ‖-c q‖)) ^ 2 * (1 + ‖z‖) ^ 2) :=
      norm_comp_add_le_exp (g := id) zero_le_one (fun w ↦ by
        have : ‖w‖ ≤ 1 * (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
        exact this.trans (Real.add_one_le_exp _ |>.trans' (by linarith))) (L q) (-c q) z
    refine ⟨1 + ((∑ i, K i * ((1 + ‖ℓ i‖) * (1 + ‖-ℓ i a‖)) ^ 2) +
      ∑ q ∈ F, 1 * ((1 + ‖L q‖) * (1 + ‖-c q‖)) ^ 2), add_pos_of_pos_of_nonneg one_pos
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK i) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)), fun z ↦ ?_⟩
    rw [norm_mul]
    refine le_trans ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity)))
    rw [add_mul, Real.exp_add]
    refine mul_le_mul (norm_prod_le_exp_mul _ fun i _ ↦ hcoord i z) ?_ (norm_nonneg _)
      (Real.exp_pos _).le
    simpa only [sub_eq_add_neg] using norm_prod_le_exp_mul F fun q _ ↦ haff q z
  · intro m hm
    by_cases hmV : ∀ i, (m i : ℂ) ∈ V i
    · refine mul_eq_zero_of_right _ (hF _ ?_)
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset]
      exact ⟨⟨m, fun i _ ↦ hmV i, rfl⟩, hm⟩
    · push Not at hmV
      obtain ⟨i, hi⟩ := hmV
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ((hg0 i _).2 ?_)) _
      rw [← sub_eq_add_neg, ← map_sub, add_sub_cancel_left, hℓ]
      exact ⟨⟨m i, rfl⟩, hi⟩
  · intro x hx
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ hzero ↦ ?_) (hA x hx)
    rw [hg0, ← sub_eq_add_neg, ← map_sub] at hzero
    exact hzero.2 (Finset.mem_image_of_mem _ hx)
