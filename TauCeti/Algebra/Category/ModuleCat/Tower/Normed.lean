/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Towers of complete normed groups with dense transitions have vanishing `lim¹`

Let `V₀ ← V₁ ← V₂ ← ⋯` be a tower of complete normed abelian groups, for instance Banach spaces
over a complete valued field, whose transitions `tₙ : Vₙ₊₁ → Vₙ` are continuous homomorphisms with
dense range. Then the shift map `∏ₙ Vₙ → ∏ₙ Vₙ`, `(xₙ) ↦ (xₙ - tₙ(xₙ₊₁))`, is surjective, so the
algebraic `lim¹` of the tower vanishes. The transitions need not be surjective: restriction of
analytic functions from a closed disc to a strictly smaller one has dense, but not full, range.
This is the analytic input to Kiehl's Theorem B on quasi-Stein spaces, where `Vₙ` are the Banach
spaces of sections of a coherent sheaf over an increasing exhaustion by affinoids
(Kiehl, proof of Satz 2.4).

## Implementation notes

Write `S` for the endomorphism `(xₙ) ↦ (tₙ(xₙ₊₁))` of `∏ₙ Vₙ`, so that the shift is `1 - S`. The
`n`-th coordinate of `Sʲ x` only depends on `x (n + j)`, through a continuous homomorphism
`V_{n + j} → Vₙ`. For each `k` this gives a neighbourhood `Uₖ` of zero in `Vₖ` such that, whenever
`eₖ ∈ Uₖ` for every `k`, `‖(Sʲ e)ₙ‖ ≤ 2⁻ʲ` for all `n` and `j`. Then `z = ∑ⱼ Sʲ e` converges
coordinatewise and `(1 - S) z = e` by telescoping. Every `y` is the image under the shift of
some `x` up to an error `e` of this kind: choose `xₖ₊₁` inductively, by density of the range of
`tₖ`, so that `yₖ - (xₖ - tₖ(xₖ₊₁)) ∈ Uₖ`. Then `x + z` is a preimage of `y`.

## Main results

* `TauCeti.CompactCoefficients.Tower.shift_surjective_of_denseRange`: the shift map of a tower of
  complete normed groups with continuous transitions of dense range is surjective.
* `TauCeti.CompactCoefficients.Tower.subsingleton_limOne_of_denseRange`: such a tower has
  `lim¹ = 0`.

## References

* R. Kiehl, *Theorem A und Theorem B in der nichtarchimedischen Funktionentheorie*, Invent. Math.
  2 (1967), 256–273, proof of Satz 2.4.
* N. Bourbaki, *General Topology*, Chapter II, §3.5 (the Mittag-Leffler theorem).
-/

public section

noncomputable section

namespace TauCeti

namespace CompactCoefficients

namespace Tower

open Filter Topology

universe u

variable {V : ℕ → Type u} [∀ n, NormedAddCommGroup (V n)] (t : ∀ n, V (n + 1) →+ V n)

/-- The endomorphism `(xₙ) ↦ (tₙ(xₙ₊₁))` of `∏ₙ Vₙ`; the shift map is its difference from the
identity. -/
private def succMap : AddMonoid.End (∀ n, V n) :=
  AddMonoidHom.pi fun n ↦ (t n).comp (Pi.evalAddMonoidHom V (n + 1))

private theorem succMap_apply (x : ∀ n, V n) (n : ℕ) : succMap t x n = t n (x (n + 1)) :=
  (rfl)

private theorem shift_mk_apply (x : ∀ n, V n) (n : ℕ) :
    (Tower.mk V t).shift x n = x n - succMap t x n := by
  rw [shift_apply, succMap_apply]

/-- The `n`-th coordinate of `Sʲ x` vanishes when the `(n + j)`-th coordinate of `x` does. -/
private theorem succMap_pow_apply_eq_zero {j n : ℕ} {x : ∀ n, V n} (hx : x (n + j) = 0) :
    (succMap t ^ j) x n = 0 := by
  induction j generalizing n x with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply]
    refine ih ?_
    rw [succMap_apply]
    -- `n + j + 1` and `n + (j + 1)` are the same index
    exact (congrArg (t (n + j)) hx).trans (map_zero _)

/-- The `n`-th coordinate of `Sʲ x` is that of `Sʲ` applied to the `(n + j)`-th coordinate of
`x` alone. -/
private theorem succMap_pow_apply_eq_single (j n : ℕ) (x : ∀ n, V n) :
    (succMap t ^ j) x n = (succMap t ^ j) (Pi.single (n + j) (x (n + j))) n := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact succMap_pow_apply_eq_zero t (by simp)

private theorem continuous_succMap_pow (hcont : ∀ n, Continuous (t n)) (j : ℕ) :
    Continuous (succMap t ^ j) := by
  rw [AddMonoid.End.coe_pow]
  exact (continuous_pi fun n ↦ (hcont n).comp (continuous_apply (n + 1))).iterate j

/-- For every `k`, the elements `v` of `Vₖ` for which `(Sᵏ⁻ⁿ v)ₙ` has norm less than `2⁻⁽ᵏ⁻ⁿ⁾` for
all `n ≤ k` form a neighbourhood of zero. -/
private theorem eventually_norm_succMap_pow_single_lt (hcont : ∀ n, Continuous (t n)) (k : ℕ) :
    ∀ᶠ v in 𝓝 (0 : V k), ∀ n ∈ {n | n ≤ k},
      ‖(succMap t ^ (k - n)) (Pi.single k v) n‖ < (1 / 2 : ℝ) ^ (k - n) := by
  refine (eventually_all_finite (Set.finite_le_nat k)).2 fun n _ ↦ ?_
  have hg : Continuous fun v : V k ↦ (succMap t ^ (k - n)) (Pi.single k v) n :=
    (continuous_apply n).comp ((continuous_succMap_pow t hcont _).comp (continuous_single k))
  have hg0 : (succMap t ^ (k - n)) (Pi.single k (0 : V k)) n = 0 := by simp
  have := hg.continuousAt (x := 0)
  rw [ContinuousAt, hg0] at this
  exact this.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))

/-- Every family is the image under the shift map of some family, up to an error whose `k`-th
term lies in a prescribed neighbourhood `Uₖ` of zero. -/
private theorem exists_forall_sub_shift_mem (hdense : ∀ n, DenseRange (t n))
    {U : ∀ k, Set (V k)} (hU : ∀ k, U k ∈ 𝓝 0) (y : ∀ n, V n) :
    ∃ x : ∀ n, V n, ∀ k, y k - (Tower.mk V t).shift x k ∈ U k := by
  -- Given `xₖ`, density of the range of `tₖ` provides `xₖ₊₁` with `yₖ - (xₖ - tₖ(xₖ₊₁)) ∈ Uₖ`.
  have hstep (k : ℕ) (a : V k) : ∃ w : V (k + 1), y k - (a - t k w) ∈ U k := by
    have hcont : Continuous fun w' : V k ↦ y k - (a - w') :=
      continuous_const.sub (continuous_const.sub continuous_id)
    have hmem : {w' : V k | y k - (a - w') ∈ U k} ∈ 𝓝 (a - y k) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU k)
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hdense k).inter_nhds_nonempty hmem
    exact ⟨w, hw⟩
  choose g hg using hstep
  let x : ∀ n, V n := fun n ↦ Nat.rec (motive := V) 0 (fun k a ↦ g k a) n
  refine ⟨x, fun k ↦ ?_⟩
  rw [shift_apply]
  -- `x (k + 1)` is `g k (x k)` by construction
  exact hg k (x k)

/-- A family `e` whose `k`-th term lies, for every `k`, in the neighbourhood of zero of
`eventually_norm_succMap_pow_single_lt` is in the range of the shift map: it is the image of
`∑ⱼ Sʲ e`. -/
private theorem exists_shift_eq [∀ n, CompleteSpace (V n)] (hcont : ∀ n, Continuous (t n))
    {e : ∀ n, V n}
    (he : ∀ k, ∀ n ≤ k, ‖(succMap t ^ (k - n)) (Pi.single k (e k)) n‖ < (1 / 2 : ℝ) ^ (k - n)) :
    ∃ z : ∀ n, V n, (Tower.mk V t).shift z = e := by
  have hsum (n : ℕ) : Summable fun j ↦ (succMap t ^ j) e n := by
    refine Summable.of_norm_bounded summable_geometric_two fun j ↦ ?_
    have := he (n + j) n (Nat.le_add_right n j)
    rw [Nat.add_sub_cancel_left] at this
    rw [succMap_pow_apply_eq_single]
    exact this.le
  refine ⟨fun n ↦ ∑' j, (succMap t ^ j) e n, funext fun n ↦ ?_⟩
  -- `∑ⱼ (Sʲ e)ₙ - tₙ(∑ⱼ (Sʲ e)ₙ₊₁) = ∑ⱼ (Sʲ e)ₙ - ∑ⱼ (Sʲ⁺¹ e)ₙ = e n`.
  have hmap : t n (∑' j, (succMap t ^ j) e (n + 1)) = ∑' j, (succMap t ^ (j + 1)) e n := by
    rw [(hsum (n + 1)).map_tsum (t n) (hcont n)]
    simp only [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, succMap_apply]
  rw [shift_mk_apply, succMap_apply, hmap, (hsum n).tsum_eq_zero_add, pow_zero,
    AddMonoid.End.coe_one, id_eq, add_sub_cancel_right]

/-- **The shift map of a tower of complete normed groups with dense transitions is surjective.**
If the terms `Vₙ` of a tower are complete normed abelian groups and the transitions
`tₙ : Vₙ₊₁ → Vₙ` are continuous with dense range, then every family `(yₙ)` is of the form
`(xₙ - tₙ(xₙ₊₁))`. The transitions need not be surjective. -/
theorem shift_surjective_of_denseRange [∀ n, CompleteSpace (V n)]
    (hcont : ∀ n, Continuous (t n)) (hdense : ∀ n, DenseRange (t n)) :
    Function.Surjective (Tower.mk V t).shift := by
  intro y
  obtain ⟨x, hx⟩ := exists_forall_sub_shift_mem t hdense
    (eventually_norm_succMap_pow_single_lt t hcont) y
  obtain ⟨z, hz⟩ := exists_shift_eq t hcont (e := y - (Tower.mk V t).shift x) hx
  exact ⟨x + z, by rw [map_add, hz, add_sub_cancel]⟩

/-- **Towers of complete normed groups with dense transitions have vanishing `lim¹`.** If the
terms `Vₙ` of a tower are complete normed abelian groups and the transitions are continuous with
dense range, then `lim¹ V = 0`, whether or not the transitions are surjective. -/
theorem subsingleton_limOne_of_denseRange [∀ n, CompleteSpace (V n)]
    (hcont : ∀ n, Continuous (t n)) (hdense : ∀ n, DenseRange (t n)) :
    Subsingleton (Tower.mk V t).limOne :=
  (Tower.mk V t).subsingleton_limOne_iff.2 (shift_surjective_of_denseRange t hcont hdense)

end Tower

end CompactCoefficients

end TauCeti
