/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Polynomial.Order

/-!
# Zero charges of discs along which a function is a polynomial

The zero charge `ContinuousMap.zeroCharge` of a disc `σ` for a function `f` counts the zeros of
`f ∘ σ` with their topological multiplicities. When `f ∘ σ` is a polynomial on the unit disc, this
file identifies it with the number of roots of the polynomial in the disc, counted with
multiplicity, by the orders of vanishing of holomorphic functions
(`ContinuousMap.zeroCharge_eq_sum_analyticOrderNatAt`).

## Main results

* `ContinuousMap.zeroCharge_eq_card_filter_roots`: if `f ∘ σ` is the polynomial `q` on the unit
  disc, the zero charge of `σ` is the number of roots of `q` in the unit disc.
* `ContinuousMap.zeroCharge_eq_card_filter_roots_ball`: the same for a round disc
  `z ↦ a + ρ z`, counting the roots in the ball `B(a, ρ)`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (the local ring of `ℂⁿ` and the Weierstrass polynomial of a divisor).
-/

public section

open Polynomial Metric
open scoped Complex.UnitDisc

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y]

/-- **The zero charge of a polynomial disc.** If `f ∘ σ` is the polynomial `q` on the unit disc,
the zero charge of `σ` is the number of roots of `q` in the unit disc, counted with multiplicity.
For `q = 0` both sides vanish: the zeros of `f ∘ σ` fill the noncompact disc. -/
theorem zeroCharge_eq_card_filter_roots {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {q : ℂ[X]}
    (hfq : ∀ z : 𝔻, f (σ z) = q.eval (z : ℂ)) :
    f.zeroCharge σ = (q.roots.filter fun w ↦ ‖w‖ < 1).card := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · rw [roots_zero, Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero]
    refine zeroCharge_of_not_isCompact ?_
    have huniv : σ ⁻¹' (f ⁻¹' {0}) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ by simp [hfq]
    rw [huniv]
    exact noncompact_univ 𝔻
  set S := (q.roots.filter fun w ↦ ‖w‖ < 1).toFinset
  -- The zeros of `f ∘ σ` are the points of the disc at the roots of `q`.
  set s : Finset 𝔻 := S.preimage ((↑) : 𝔻 → ℂ) Complex.UnitDisc.coe_injective.injOn
  have hs : ∀ z, f (σ z) = 0 ↔ z ∈ s := fun z ↦ by
    simp [s, S, hfq, mem_roots hq, z.norm_lt_one]
  rw [zeroCharge_eq_sum_analyticOrderNatAt (φ := fun w ↦ q.eval w) (fun z ↦ (hfq z).symm)
    q.differentiable.differentiableOn s hs]
  -- Each order of vanishing is the multiplicity of the root, a root in the disc.
  have horder (z : 𝔻) : analyticOrderNatAt (fun w ↦ q.eval w) z =
      (q.roots.filter fun w ↦ ‖w‖ < 1).count (z : ℂ) := by
    rw [analyticOrderNatAt, analyticOrderAt_eval hq, ENat.toNat_natCast,
      Multiset.count_filter_of_pos (p := fun w : ℂ ↦ ‖w‖ < 1) z.norm_lt_one, count_roots]
  -- Every root in the disc is a point of the disc.
  have hrange (w : ℂ) (hw : w ∈ S) : w ∈ Set.range ((↑) : 𝔻 → ℂ) :=
    ⟨⟨w, by simpa [S] using (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hw)).2⟩, rfl⟩
  simp_rw [horder]
  rw [Finset.sum_preimage ((↑) : 𝔻 → ℂ) S _
    (fun w ↦ (((q.roots.filter fun w ↦ ‖w‖ < 1).count w : ℕ) : ℤ))
    fun w hw hw' ↦ (hw' (hrange w hw)).elim, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

open scoped Classical in
/-- **The zero charge of a round polynomial disc.** If `f ∘ σ` is `z ↦ p (a + ρ z)` for a
polynomial `p` and `ρ > 0`, the zero charge of `σ` is the number of roots of `p` in the disc
`B(a, ρ)`, counted with multiplicity. -/
theorem zeroCharge_eq_card_filter_roots_ball {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {p : ℂ[X]} {a : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hfp : ∀ z : 𝔻, f (σ z) = p.eval (a + ρ * z)) :
    f.zeroCharge σ = (p.roots.filter (· ∈ ball a ρ)).card := by
  classical
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  rw [zeroCharge_eq_card_filter_roots (q := p.comp (Polynomial.C (ρ : ℂ) * X + Polynomial.C a))
    fun z ↦ by simp [hfp, add_comm],
    roots_comp_C_mul_X_add_C p _ a (isUnit_iff_ne_zero.2 hρ'), Multiset.filter_map,
    Multiset.card_map]
  rw [Multiset.filter_congr (q := (· ∈ ball a ρ)) fun w _ ↦ ?_]
  simp [Ring.inverse_eq_inv', mem_ball, dist_eq_norm, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]

end ContinuousMap
