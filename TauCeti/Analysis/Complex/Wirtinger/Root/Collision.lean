/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
public import TauCeti.Analysis.Complex.Wirtinger.Root.Branch
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Subdiscriminant
import TauCeti.Analysis.Complex.Wirtinger.Root.Multiple
import TauCeti.Analysis.Polynomial.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Collisions of the roots of the Newton coefficient equation are isolated

Let `b₁, …, b_m` be complex functions on an open set `U`, and let `R(y)` be the multiset of the `m`
roots of `P_y(W) = Wᵐ - b₁(y) W^(m-1) + ⋯ + (-1)ᵐ b_m(y)`, so that `b_j(y) = e_j(R(y))`. Suppose
the `b_j` solve the equation of the elementary symmetric functions of `m` solutions of a real
Cauchy–Riemann operator `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

the equation that `TauCeti.conjWirtingerDeriv_add_esymm_erase_eq_of_newton` derives, up to a
remainder, for the Newton coefficients of the normal moments of a current concentrating along a
pseudoholomorphic curve. Where the roots are simple, they are the values of root branches solving
`D_C v = 0` (`TauCeti.exists_root_branch_conjWirtingerDeriv_add_add_eq_zero`). This file controls
the *collisions*, the points where two roots coincide.

The collisions are the points where `R(y)` has fewer distinct points than nearby. When the
roots are simple somewhere, these are the zeros of the discriminant `Δ(y)` of `P_y`
(`Multiset.discr_prod_X_sub_C_ne_zero_iff`). Along a multiply covered component two roots coincide
on a whole open set, and the discriminant vanishes identically. The file therefore works with the
subdiscriminants `Δ_d(y) = subdiscr d (R(y))` (`Multiset.subdiscr`), the sums of the discriminants
of the `d`-element sub-multisets of `R(y)`. If no `R(y)` has more than `d` distinct points, then
`Δ_d(y) ≠ 0` exactly where `R(y)` has `d` distinct points (`Multiset.subdiscr_ne_zero_iff`); for
`d = m` this is the discriminant (`Multiset.subdiscr_card`).

Near a point `x` where `R(x)` has the locally maximal number `d` of distinct points, the roots are
the values of `d` root branches `v` solving `D_C v = 0`, with constant multiplicities
(`TauCeti.exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le`), and `Δ_d`
is the product of these multiplicities times the discriminant of the branches
(`Multiset.subdiscr_map_card_toFinset`). Up to sign, that discriminant is the product of the
differences `v - v'` of distinct branches
(`Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr`). The equation `D_C` is real
linear, so these differences solve it as well, and each satisfies
`|\bar∂ (v - v')| ≤ (‖ν‖ + ‖μ‖) |v - v'|`
(`TauCeti.norm_conjWirtingerDeriv_discr_prod_le`). Hence

`‖\bar∂ Δ_d‖ ≤ d (d - 1) (‖ν‖ + ‖μ‖) |Δ_d|`

at such a point (`TauCeti.norm_conjWirtingerDeriv_subdiscr_le_of_card_toFinset_le`). The
subdiscriminant is a polynomial in the `b_j`, so it is `C¹` when they are
(`TauCeti.contDiffOn_subdiscr`), and the inequality extends by continuity to the collisions, where
both sides vanish (`TauCeti.norm_conjWirtingerDeriv_subdiscr_le`).

On a domain of the plane, a `C¹` function with `|\bar∂ Δ_d| ≤ C |Δ_d|` solves a linear
Cauchy–Riemann equation with a bounded coefficient, so by the similarity principle its zeros are
isolated unless it vanishes identically
(`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_norm_conjWirtingerDeriv_le`). Therefore, **if `d`
is the largest number of distinct roots over a connected open set `U ⊆ ℂ`, then the roots have `d`
distinct values off a discrete subset of `U`**
(`TauCeti.setOf_card_toFinset_eq_mem_codiscreteWithin`), repeated roots included. In particular,
if the roots are simple at one point of `U`, they are simple off a discrete subset of `U`
(`TauCeti.setOf_nodup_mem_codiscreteWithin`). Away from that discrete set the root multigraph of
`P` is a union of graphs of solutions of `D_C`, with constant multiplicities, and the remaining
collisions are isolated points across which the branches are to be normalized.

## Main results

* `TauCeti.norm_conjWirtingerDeriv_discr_prod_le`: the differential inequality for the
  discriminant of finitely many solutions of `D_C`.
* `TauCeti.norm_conjWirtingerDeriv_subdiscr_le_of_card_toFinset_le`,
  `TauCeti.norm_conjWirtingerDeriv_subdiscr_le`: the differential inequality for the
  subdiscriminant.
* `TauCeti.norm_conjWirtingerDeriv_discr_le_of_nodup`,
  `TauCeti.norm_conjWirtingerDeriv_discr_le`: its case `d = m`, for the discriminant.
* `TauCeti.setOf_card_toFinset_eq_mem_codiscreteWithin`: the collisions are isolated, repeated
  roots included.
* `TauCeti.setOf_nodup_mem_codiscreteWithin`: the collisions are isolated when the roots are simple
  somewhere.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 2.3.5 (the Carleman similarity principle).
-/

public section

open Finset Filter Topology ComplexConjugate Polynomial MeasureTheory

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The differential inequality for the discriminant -/

/-- A difference of two solutions of `\bar∂ v + v ν + \bar v μ = 0` at `x` satisfies
`‖\bar∂ (v - v')(x)‖ ≤ (‖ν‖ + ‖μ‖) |v(x) - v'(x)|`. -/
private theorem norm_conjWirtingerDeriv_sub_le {v v' : V → ℂ} {x : V}
    (hv : DifferentiableAt ℝ v x) (hv' : DifferentiableAt ℝ v' x) (ν μ : V →L⋆[ℂ] ℂ)
    (hD : conjWirtingerDeriv v x + v x • ν + conj (v x) • μ = 0)
    (hD' : conjWirtingerDeriv v' x + v' x • ν + conj (v' x) • μ = 0) :
    ‖conjWirtingerDeriv (fun y ↦ v y - v' y) x‖ ≤ (‖ν‖ + ‖μ‖) * ‖v x - v' x‖ := by
  have h : conjWirtingerDeriv (fun y ↦ v y - v' y) x =
      -((v x - v' x) • ν + conj (v x - v' x) • μ) := by
    rw [conjWirtingerDeriv_fun_sub hv hv', map_sub]
    linear_combination (norm := module) hD - hD'
  rw [h, norm_neg]
  calc ‖(v x - v' x) • ν + conj (v x - v' x) • μ‖
      ≤ ‖v x - v' x‖ * ‖ν‖ + ‖v x - v' x‖ * ‖μ‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_conj]
    _ = (‖ν‖ + ‖μ‖) * ‖v x - v' x‖ := by ring

/-- **The discriminant of solutions of `D_C`.** Let `v_i`, `i ∈ s`, be differentiable at `x` and
solve `\bar∂ v_i + v_i ν + \bar v_i μ = 0` there. Then the discriminant
`Δ(y) = discr ∏_{i ∈ s} (X - v_i(y))` satisfies

`‖\bar∂ Δ(x)‖ ≤ #s (#s - 1) (‖ν‖ + ‖μ‖) |Δ(x)|`.

Up to sign, `Δ` is the product of the differences `v_i - v_j`, `i ≠ j`, each of which solves the
real linear equation `D_C` as well. -/
theorem norm_conjWirtingerDeriv_discr_prod_le {ι : Type*} {s : Finset ι} {v : ι → V → ℂ} {x : V}
    (hv : ∀ i ∈ s, DifferentiableAt ℝ (v i) x) (ν μ : V →L⋆[ℂ] ℂ)
    (hD : ∀ i ∈ s, conjWirtingerDeriv (v i) x + v i x • ν + conj (v i x) • μ = 0) :
    ‖conjWirtingerDeriv (fun y ↦ (∏ i ∈ s, (X - C (v i y))).discr) x‖ ≤
      ((#s * (#s - 1) : ℕ) * (‖ν‖ + ‖μ‖)) * ‖(∏ i ∈ s, (X - C (v i x))).discr‖ := by
  classical
  -- The discriminant is, up to the sign `σ`, the product `F` of the differences of the `v_i`.
  set σ : ℂ := (-1) ^ (#s * (#s - 1) / 2) with hσ
  set F : V → ℂ := fun y ↦ ∏ i ∈ s, ∏ j ∈ s.erase i, (v i y - v j y)
  have hΔ : ∀ y, (∏ i ∈ s, (X - C (v i y))).discr = σ * F y := fun y ↦ by
    simp only [F]
    rw [Finset.prod_prod_erase_sub_eq_neg_one_pow_mul_discr s fun i ↦ v i y, hσ, ← mul_assoc,
      ← mul_pow]
    simp
  have hσn : ‖σ‖ = 1 := by rw [hσ, norm_pow, norm_neg, norm_one, one_pow]
  have hdiff : ∀ i ∈ s, ∀ j ∈ s.erase i, DifferentiableAt ℝ (fun y ↦ v i y - v j y) x :=
    fun i hi j hj ↦ (hv i hi).sub (hv j (Finset.mem_of_mem_erase hj))
  have hinner : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ ∏ j ∈ s.erase i, (v i y - v j y)) x :=
    fun i hi ↦ (HasFDerivAt.finsetProd fun j hj ↦ (hdiff i hi j hj).hasFDerivAt).differentiableAt
  -- Each difference `v_i - v_j` solves `D_C`, so the logarithmic derivative bound applies.
  set K : ℝ := ‖ν‖ + ‖μ‖
  have hinnerb : ∀ i ∈ s,
      ‖conjWirtingerDeriv (fun y ↦ ∏ j ∈ s.erase i, (v i y - v j y)) x‖ ≤
        ((#s - 1 : ℕ) * K) * ‖∏ j ∈ s.erase i, (v i x - v j x)‖ := by
    intro i hi
    rw [← Finset.card_erase_of_mem hi]
    exact norm_conjWirtingerDeriv_finsetProd_le (hdiff i hi) fun j hj ↦
      norm_conjWirtingerDeriv_sub_le (hv i hi) (hv j (Finset.mem_of_mem_erase hj)) ν μ (hD i hi)
        (hD j (Finset.mem_of_mem_erase hj))
  have hFb : ‖conjWirtingerDeriv F x‖ ≤ (#s * ((#s - 1 : ℕ) * K)) * ‖F x‖ :=
    norm_conjWirtingerDeriv_finsetProd_le hinner hinnerb
  have hfun : (fun y ↦ (∏ i ∈ s, (X - C (v i y))).discr) = σ • F := funext hΔ
  rw [hfun, conjWirtingerDeriv_const_smul, norm_smul, hσn, one_mul, hΔ, norm_mul, hσn, one_mul]
  calc ‖conjWirtingerDeriv F x‖ ≤ (#s * ((#s - 1 : ℕ) * K)) * ‖F x‖ := hFb
    _ = ((#s * (#s - 1) : ℕ) * K) * ‖F x‖ := by push_cast; ring

/-- **The differential inequality for the subdiscriminant where the number of distinct roots is
locally maximal.** Let `b₁, …, b_m` be `C¹` at `x`, with `b_j(y) = e_j(R(y))` for multisets `R(y)`
of `m` points near `x`, and suppose that near `x` the `b_j` solve the equation of the elementary
symmetric functions of `m` solutions of `D_C = \bar∂ + ν W + μ \bar W`. If no `R(y)`, `y` near
`x`, has more than the `d` distinct points of `R(x)`, then the `d`-th subdiscriminant
`Δ_d(y) = subdiscr d (R(y))` satisfies

`‖\bar∂ Δ_d(x)‖ ≤ d (d - 1) (‖ν(x)‖ + ‖μ(x)‖) |Δ_d(x)|`.

Near `x` the roots are the values of `d` branches solving `D_C`, with constant multiplicities, and
`Δ_d` is a fixed multiple of the discriminant of the branches. -/
theorem norm_conjWirtingerDeriv_subdiscr_le_of_card_toFinset_le [CompleteSpace V] {m : ℕ}
    {b : ℕ → V → ℂ} {R : V → Multiset ℂ} {x : V} (hb : ∀ j ∈ Icc 1 m, ContDiffAt ℝ 1 (b j) x)
    (hR : ∀ᶠ y in 𝓝 x, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ᶠ y in 𝓝 x, (R y).toFinset.card ≤ (R x).toFinset.card) (ν μ : V → V →L⋆[ℂ] ℂ)
    (heq : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ‖conjWirtingerDeriv (fun y ↦ (R y).subdiscr (R x).toFinset.card) x‖ ≤
      ((#(R x).toFinset * (#(R x).toFinset - 1) : ℕ) * (‖ν x‖ + ‖μ x‖)) *
        ‖(R x).subdiscr (R x).toFinset.card‖ := by
  obtain ⟨v, hv, hRv⟩ := exists_root_branches_conjWirtingerDeriv_add_add_eq_zero_of_card_toFinset_le
    one_ne_zero hb hR hcard ν μ heq
  set s : Finset ℂ := (R x).toFinset
  set N : ℂ := ((∏ w ∈ s, (R x).count w : ℕ) : ℂ)
  -- Near `x`, the subdiscriminant is `N` times the discriminant of the branches through the
  -- distinct roots of `R(x)`.
  have hΔ : (fun y ↦ (R y).subdiscr #s) =ᶠ[𝓝 x]
      N • fun y ↦ (∏ w ∈ s, (X - C (v w y))).discr := by
    filter_upwards [hRv] with y hRy
    rw [hRy, Multiset.subdiscr_map_card_toFinset, Pi.smul_apply, smul_eq_mul]
  have hΔx : (R x).subdiscr #s = N * (∏ w ∈ s, (X - C (v w x))).discr := hΔ.self_of_nhds
  have hG := norm_conjWirtingerDeriv_discr_prod_le
    (fun w hw ↦ ((hv w (Multiset.mem_toFinset.1 hw)).2.1).differentiableAt one_ne_zero) (ν x) (μ x)
    fun w hw ↦ (hv w (Multiset.mem_toFinset.1 hw)).2.2.self_of_nhds
  rw [hΔ.conjWirtingerDeriv_eq, conjWirtingerDeriv_const_smul, norm_smul, hΔx, norm_mul,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hG (norm_nonneg N)

/-- **The differential inequality for the discriminant at simple roots.** Let `b₁, …, b_m` be `C¹`
at `x`, with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points near `x`, and suppose that
near `x` the `b_j` solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`. If the roots `R(x)` are simple, the discriminant
`Δ(y) = discr ∏_{w ∈ R(y)} (X - w)` satisfies

`‖\bar∂ Δ(x)‖ ≤ m (m - 1) (‖ν(x)‖ + ‖μ(x)‖) |Δ(x)|`. -/
theorem norm_conjWirtingerDeriv_discr_le_of_nodup [CompleteSpace V] {m : ℕ} {b : ℕ → V → ℂ}
    {R : V → Multiset ℂ} {x : V} (hb : ∀ j ∈ Icc 1 m, ContDiffAt ℝ 1 (b j) x)
    (hR : ∀ᶠ y in 𝓝 x, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hx : (R x).Nodup) (ν μ : V → V →L⋆[ℂ] ℂ)
    (heq : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ‖conjWirtingerDeriv (fun y ↦ ((R y).map fun w ↦ X - C w).prod.discr) x‖ ≤
      ((m * (m - 1) : ℕ) * (‖ν x‖ + ‖μ x‖)) * ‖((R x).map fun w ↦ X - C w).prod.discr‖ := by
  classical
  -- With simple roots at `x`, the discriminant is the subdiscriminant at `m = #R(x)`, and no
  -- nearby `R(y)` has more than `m` distinct points.
  have hm : (R x).toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hx, hR.self_of_nhds.1]
  have hcard : ∀ᶠ y in 𝓝 x, (R y).toFinset.card ≤ (R x).toFinset.card := by
    filter_upwards [hR] with y hy
    rw [hm, ← hy.1]
    exact Multiset.toFinset_card_le _
  have hΔ : (fun y ↦ (R y).subdiscr (R x).toFinset.card) =ᶠ[𝓝 x]
      fun y ↦ ((R y).map fun w ↦ X - C w).prod.discr := by
    filter_upwards [hR] with y hy
    rw [hm, ← hy.1, Multiset.subdiscr_card]
  have hΔx : (R x).subdiscr (R x).toFinset.card = ((R x).map fun w ↦ X - C w).prod.discr :=
    hΔ.self_of_nhds
  have h := norm_conjWirtingerDeriv_subdiscr_le_of_card_toFinset_le hb hR hcard ν μ heq
  rwa [hΔ.conjWirtingerDeriv_eq, hΔx, hm] at h

/-- **The differential inequality for the subdiscriminant.** Let `U` be open, let `b₁, …, b_m` be
`C¹` on `U` with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points, and suppose that on `U`
the `b_j` solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`, with `ν` and `μ` locally bounded. If no `R(y)`, `y ∈ U`, has more
than `d` distinct points, then at every point `x` of `U` the `d`-th subdiscriminant
`Δ_d(y) = subdiscr d (R(y))` satisfies

`‖\bar∂ Δ_d(x)‖ ≤ d (d - 1) (‖ν(x)‖ + ‖μ(x)‖) |Δ_d(x)|`.

Where `R(x)` has fewer than `d` distinct points both sides vanish: `\bar∂ Δ_d` is continuous and
is bounded by a multiple of `|Δ_d|` at the nearby points with `d` distinct roots. -/
theorem norm_conjWirtingerDeriv_subdiscr_le [CompleteSpace V] {U : Set V} (hU : IsOpen U) {m d : ℕ}
    {b : ℕ → V → ℂ} {R : V → Multiset ℂ} (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hd : ∀ y ∈ U, (R y).toFinset.card ≤ d)
    {ν μ : V → V →L⋆[ℂ] ℂ} (hν : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖ν w‖ ≤ M)
    (hμ : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖μ w‖ ≤ M)
    (heq : ∀ y ∈ U, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {x : V} (hx : x ∈ U) :
    ‖conjWirtingerDeriv (fun y ↦ (R y).subdiscr d) x‖ ≤
      ((d * (d - 1) : ℕ) * (‖ν x‖ + ‖μ x‖)) * ‖(R x).subdiscr d‖ := by
  classical
  set Δ : V → ℂ := fun y ↦ (R y).subdiscr d
  have hpt : ∀ y ∈ U, (R y).toFinset.card = d → ‖conjWirtingerDeriv Δ y‖ ≤
      ((d * (d - 1) : ℕ) * (‖ν y‖ + ‖μ y‖)) * ‖Δ y‖ := fun y hy hyd ↦ by
    subst hyd
    refine norm_conjWirtingerDeriv_subdiscr_le_of_card_toFinset_le
      (fun j hj ↦ (hb j hj).contDiffAt (hU.mem_nhds hy)) (eventually_of_mem (hU.mem_nhds hy) hR)
      ?_ ν μ (eventually_of_mem (hU.mem_nhds hy) heq)
    exact eventually_of_mem (hU.mem_nhds hy) hd
  by_cases hxd : (R x).toFinset.card = d
  · exact hpt x hx hxd
  -- At a point with fewer than `d` distinct roots `Δ(x) = 0`, and `\bar∂ Δ(x) = 0`.
  have hΔ0 : ∀ y ∈ U, (R y).toFinset.card ≠ d → Δ y = 0 := fun y hy hyd ↦
    Multiset.subdiscr_eq_zero_of_card_toFinset_lt ((hd y hy).lt_of_ne hyd)
  suffices h0 : conjWirtingerDeriv Δ x = 0 by
    rw [h0, norm_zero]
    positivity
  by_cases hloc : ∀ᶠ y in 𝓝 x, (R y).toFinset.card ≠ d
  · have hΔe : Δ =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) :=
      (hloc.and (hU.eventually_mem hx)).mono fun y hy ↦ hΔ0 y hy.2 hy.1
    rw [hΔe.conjWirtingerDeriv_eq]
    exact (differentiableAt_const _).conjWirtingerDeriv_eq_zero
  -- Otherwise points with `d` distinct roots accumulate at `x`, where `\bar∂ Δ = O(|Δ|)`.
  rw [not_eventually] at hloc
  simp only [not_not] at hloc
  obtain ⟨M₁, hM₁⟩ := hν x hx
  obtain ⟨M₂, hM₂⟩ := hμ x hx
  have hΔc : ContDiffOn ℝ 1 Δ U := contDiffOn_subdiscr hb hR d
  ext v
  by_contra hv
  set N : ℝ := (d * (d - 1) : ℕ) * (M₁ + M₂)
  have hcont : ContinuousAt (fun y ↦ ‖conjWirtingerDeriv Δ y v‖) x :=
    ((hΔc.conjWirtingerDeriv_apply_of_isOpen hU (m := 0) (by simp) v).continuousOn.continuousAt
      (hU.mem_nhds hx)).norm
  have hcontΔ : ContinuousAt (fun y ↦ N * ‖Δ y‖ * ‖v‖) x :=
    ((continuous_const.mul continuous_norm).continuousAt.comp
      (hΔc.continuousOn.continuousAt (hU.mem_nhds hx))).mul continuousAt_const
  have hlt : N * ‖Δ x‖ * ‖v‖ < ‖conjWirtingerDeriv Δ x v‖ := by
    rw [hΔ0 x hx hxd, norm_zero, mul_zero, zero_mul]
    exact norm_pos_iff.2 hv
  obtain ⟨y, hy, hylt, hyU, hy₁, hy₂⟩ :=
    (hloc.and_eventually ((hcontΔ.eventually_lt hcont hlt).and
      ((hU.eventually_mem hx).and (hM₁.and hM₂)))).exists
  have hle : ‖conjWirtingerDeriv Δ y v‖ ≤ N * ‖Δ y‖ * ‖v‖ :=
    calc ‖conjWirtingerDeriv Δ y v‖ ≤ ‖conjWirtingerDeriv Δ y‖ * ‖v‖ :=
          (conjWirtingerDeriv Δ y).le_opNorm v
      _ ≤ (((d * (d - 1) : ℕ) * (‖ν y‖ + ‖μ y‖)) * ‖Δ y‖) * ‖v‖ := by
          gcongr; exact hpt y hyU hy
      _ ≤ N * ‖Δ y‖ * ‖v‖ := by
          gcongr
          exact mul_le_mul_of_nonneg_left (add_le_add hy₁ hy₂) (Nat.cast_nonneg _)
  exact (hylt.trans_le hle).false

/-- **The differential inequality for the discriminant.** Let `U` be open, let `b₁, …, b_m` be
`C¹` on `U` with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points, and suppose that on `U`
the `b_j` solve the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`, with `ν` and `μ` locally bounded. Then at every point `x` of `U`
the discriminant `Δ(y) = discr ∏_{w ∈ R(y)} (X - w)` satisfies

`‖\bar∂ Δ(x)‖ ≤ m (m - 1) (‖ν(x)‖ + ‖μ(x)‖) |Δ(x)|`.

This is the case `d = m` of `TauCeti.norm_conjWirtingerDeriv_subdiscr_le`. -/
theorem norm_conjWirtingerDeriv_discr_le [CompleteSpace V] {U : Set V} (hU : IsOpen U) {m : ℕ}
    {b : ℕ → V → ℂ} {R : V → Multiset ℂ} (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {ν μ : V → V →L⋆[ℂ] ℂ} (hν : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖ν w‖ ≤ M)
    (hμ : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖μ w‖ ≤ M)
    (heq : ∀ y ∈ U, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {x : V} (hx : x ∈ U) :
    ‖conjWirtingerDeriv (fun y ↦ ((R y).map fun w ↦ X - C w).prod.discr) x‖ ≤
      ((m * (m - 1) : ℕ) * (‖ν x‖ + ‖μ x‖)) * ‖((R x).map fun w ↦ X - C w).prod.discr‖ := by
  classical
  -- On `U` the discriminant is the subdiscriminant at `m = #R(y)`.
  have hΔ : (fun y ↦ (R y).subdiscr m) =ᶠ[𝓝 x]
      fun y ↦ ((R y).map fun w ↦ X - C w).prod.discr := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← (hR y hy).1, Multiset.subdiscr_card]
  have hΔx : (R x).subdiscr m = ((R x).map fun w ↦ X - C w).prod.discr := hΔ.self_of_nhds
  have h := norm_conjWirtingerDeriv_subdiscr_le hU hb hR
    (fun y hy ↦ (hR y hy).1 ▸ Multiset.toFinset_card_le _) hν hμ heq hx
  rwa [hΔ.conjWirtingerDeriv_eq, hΔx] at h

/-- **Collisions of roots are isolated, with repeated roots allowed.** Let `U ⊆ ℂ` be a connected
open set, let `b₁, …, b_m` be `C¹` on `U` with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m`
points, and suppose that on `U` the `b_j` solve the equation of the elementary symmetric functions
of `m` solutions of `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

with `ν` and `μ` locally bounded. If no `R(y)`, `y ∈ U`, has more than `d` distinct points, and
some `R(y₀)` has exactly `d`, then `R(y)` has exactly `d` distinct points at every point of `U`
outside a discrete subset. -/
theorem setOf_card_toFinset_eq_mem_codiscreteWithin {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) {m d : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ}
    (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hd : ∀ y ∈ U, (R y).toFinset.card ≤ d)
    {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ} (hν : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖ν w‖ ≤ M)
    (hμ : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖μ w‖ ≤ M)
    (heq : ∀ y ∈ U, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hne : ∃ y ∈ U, (R y).toFinset.card = d) :
    {y | (R y).toFinset.card = d} ∈ codiscreteWithin U := by
  classical
  obtain ⟨y₀, hy₀, hy₀d⟩ := hne
  have hiso := setOf_ne_zero_mem_codiscreteWithin_of_norm_conjWirtingerDeriv_le hU hUc
    (contDiffOn_subdiscr hb hR d) (K := fun z ↦ (d * (d - 1) : ℕ) * (‖ν z‖ + ‖μ z‖))
    (fun z hz ↦ ?_) (fun z hz ↦ norm_conjWirtingerDeriv_subdiscr_le hU hb hR hd hν hμ heq hz)
    ⟨y₀, hy₀, (Multiset.subdiscr_ne_zero_iff (hd y₀ hy₀)).2 hy₀d⟩
  · filter_upwards [hiso, self_mem_codiscreteWithin U] with y hy hyU
    exact (Multiset.subdiscr_ne_zero_iff (hd y hyU)).1 hy
  obtain ⟨M₁, hM₁⟩ := hν z hz
  obtain ⟨M₂, hM₂⟩ := hμ z hz
  exact ⟨(d * (d - 1) : ℕ) * (M₁ + M₂), (hM₁.and hM₂).mono fun w hw ↦
    mul_le_mul_of_nonneg_left (add_le_add hw.1 hw.2) (Nat.cast_nonneg _)⟩

/-- **Collisions of roots are isolated.** Let `U ⊆ ℂ` be a connected open set, let
`b₁, …, b_m` be `C¹` on `U` with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points, and
suppose that on `U` the `b_j` solve the equation of the elementary symmetric functions of `m`
solutions of `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

with `ν` and `μ` locally bounded. If the roots `R(y₀)` are simple at one point `y₀ ∈ U`, then
they are simple at every point of `U` outside a discrete subset. This is the case `d = m` of
`TauCeti.setOf_card_toFinset_eq_mem_codiscreteWithin`. -/
theorem setOf_nodup_mem_codiscreteWithin {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {m : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ} (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ} (hν : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖ν w‖ ≤ M)
    (hμ : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖μ w‖ ≤ M)
    (heq : ∀ y ∈ U, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hne : ∃ y ∈ U, (R y).Nodup) :
    {y | (R y).Nodup} ∈ codiscreteWithin U := by
  classical
  -- A multiset of `m` points is simple exactly when it has `m` distinct points.
  have hiff : ∀ y ∈ U, (R y).toFinset.card = m ↔ (R y).Nodup := fun y hy ↦ by
    rw [← (hR y hy).1, Multiset.toFinset_card_eq_card_iff_nodup]
  obtain ⟨y₀, hy₀, hnd⟩ := hne
  filter_upwards [setOf_card_toFinset_eq_mem_codiscreteWithin hU hUc hb hR
    (fun y hy ↦ (hR y hy).1 ▸ Multiset.toFinset_card_le _) hν hμ heq
    ⟨y₀, hy₀, (hiff y₀ hy₀).2 hnd⟩, self_mem_codiscreteWithin U] with y hy hyU
  exact (hiff y hyU).1 hy

end TauCeti
