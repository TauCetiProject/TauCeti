/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Meromorphic.TrailingCoefficient

/-!
# Even elliptic functions with poles on the period lattice

An even elliptic function with poles only on its period lattice, of order at most `2 * n`,
is a polynomial of degree at most `n` in the Weierstrass `℘` function. This supplies the
polynomial coordinate for quotients of even theta sections. Values of meromorphic functions
at removable singularities on the lattice are not used in the representation.

The pole cancellation argument is classical; see Ahlfors, *Complex Analysis*, 3rd ed.,
Chapter 7 (Elliptic Functions). The theta quotient application is the polynomial step of
`New.CMLattice.exists_rescale_theta_eq_pow_mul_aeval` in
`New/Derivatives/FormalGroup/FrobeniusCongruence` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

open Filter Polynomial
open scoped Topology

public section

namespace PeriodPair

variable (L : PeriodPair)

/-- A meromorphic function with periods in the lattice is constant off the lattice if it is
analytic there and its singularity at zero is removable. -/
theorem exists_eqOn_const_of_periodic {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ) (h₀ : MeromorphicAt f 0)
    (hper : ∀ l : L.lattice, Set.EqOn (fun z ↦ f (z + l)) f (L.lattice : Set ℂ)ᶜ)
    (hord : 0 ≤ meromorphicOrderAt f 0) :
    ∃ c : ℂ, Set.EqOn f (fun _ ↦ c) (L.lattice : Set ℂ)ᶜ := by
  obtain ⟨a, ha₀, hfa⟩ := (h₀.meromorphicOrderAt_nonneg_iff).mp hord
  classical
  let g : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then a 0 else f z
  have hga : Set.EqOn g f (L.lattice : Set ℂ)ᶜ := fun _ hz ↦ ite_eq_right hz
  have hgp (l : L.lattice) : Function.Periodic g l := by
    intro z
    by_cases hz : z ∈ L.lattice
    · simp [g, add_mem hz l.property, hz]
    · simp only [g, L.lattice.add_mem_iff_left l.property, ite_eq_right hz, hper l hz]
  have hg₀ : DifferentiableAt ℂ g 0 := by
    apply (ha₀.congr ?_).differentiableAt
    rw [← nhdsNE_sup_pure]
    refine eventually_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [hfa, nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with z hza hz hz₀
      exact hza.symm.trans (hga (fun h ↦ hz ⟨h, hz₀⟩)).symm
    · simp [g]
  have hg : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hshift : (fun w : ℂ ↦ g (w - z)) = g := by
        funext w
        simpa [sub_add_cancel] using (hgp ⟨z, hz⟩ (w - z)).symm
      have h : DifferentiableAt ℂ g (z - z) := by simpa only [sub_self] using hg₀
      have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - z) z := by fun_prop
      simpa only [Function.comp_def, hshift] using h.comp (f := fun w : ℂ ↦ w - z) z hsub
    · exact (ha z hz).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.mono (L.isClosed_lattice.isOpen_compl.mem_nhds hz) hga)
  obtain ⟨a, h⟩ := hg.exists_eq_const_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice g hg.continuous
      fun z l hl ↦ hgp ⟨l, hl⟩ z).isBounded
  exact ⟨a, fun z hz ↦ (hga hz).symm.trans (congrFun h z)⟩

/-- Subtracting a suitable multiple of `℘^(n+1)` reduces the allowed pole order of an even
meromorphic function at zero from `2(n+1)` to `2n`. -/
private theorem exists_meromorphicOrderAt_sub_weierstrassP_pow_ge {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (he : ∀ᶠ z in 𝓝[≠] 0, f (-z) = f z) {n : ℕ}
    (hn : (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ c : ℂ, (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ f z - c * L.weierstrassP z ^ (n + 1)) 0 := by
  let W : ℂ → ℂ := fun z ↦ L.weierstrassP z ^ (n + 1)
  have hW : MeromorphicAt W 0 := (L.meromorphic_weierstrassP 0).fun_pow (n + 1)
  have hord : meromorphicOrderAt W 0 = (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) := by
    dsimp only [W]
    rw [← Pi.pow_def, meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
      L.order_weierstrassP 0 (zero_mem L.lattice)]
    rw [← WithTop.coe_natCast, ← WithTop.coe_ofNat (α := ℤ) 2,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_mul,
      WithTop.coe_inj, Nat.cast_succ, mul_comm]
  have hW' : meromorphicOrderAt W 0 ≠ ⊤ := hord.trans_ne WithTop.coe_ne_top
  have hdiv := hf.fun_div hW
  have hn' : 0 ≤ meromorphicOrderAt (fun z ↦ f z / W z) 0 := by
    rw [← Pi.div_def, meromorphicOrderAt_div hf hW,
      ← LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top hW']
    exact (LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top hW').mpr (hord.symm ▸ hn)
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hdiv hn'
  refine ⟨c, ?_⟩
  have hd : 0 < meromorphicOrderAt (fun z ↦ f z / W z - c) 0 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hdiv.fun_sub analyticAt_const.meromorphicAt)).mp
      (by simpa using hc.sub_const c)
  have hEq : (fun z ↦ f z - c * W z) =ᶠ[𝓝[≠] 0] fun z ↦ (f z / W z - c) * W z := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hW).mp hW'] with z hz
    rw [sub_mul, div_mul_cancel₀ _ hz]
  have hgt : (↑(-2 * (n + 1 : ℤ)) : WithTop ℤ) <
      meromorphicOrderAt (fun z ↦ f z - c * W z) 0 := by
    rw [meromorphicOrderAt_congr hEq,
      ← Pi.mul_def, meromorphicOrderAt_mul (hdiv.fun_sub analyticAt_const.meromorphicAt) hW, hord]
    simpa only [zero_add] using WithTop.add_lt_add_right WithTop.coe_ne_top hd
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) - c * W (-z) = f z - c * W z :=
    he.mono fun z hz ↦ by simp [W, hz, L.weierstrassP_neg]
  have hm := hf.fun_sub
    (analyticAt_const.meromorphicAt.fun_mul hW : MeromorphicAt (fun z ↦ c * W z) 0)
  cases hcase : meromorphicOrderAt (fun z ↦ f z - c * W z) 0 with
  | top => simp
  | coe k =>
    obtain ⟨j, hj⟩ := hm.even_of_meromorphicOrderAt_eq_of_even he' hcase
    rw [hcase, WithTop.coe_lt_coe] at hgt
    exact WithTop.coe_le_coe.mpr (by omega)

/-- A function analytic and periodic off `L.lattice` whose meromorphic germ at zero is even
and has pole order at most `2 * n` is a polynomial in `℘` of degree at most `n` off the lattice. -/
theorem exists_eval_weierstrassP_of_even {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ) (h₀ : MeromorphicAt f 0)
    (hper : ∀ l : L.lattice, Set.EqOn (fun z ↦ f (z + l)) f (L.lattice : Set ℂ)ᶜ)
    (he : ∀ᶠ z in 𝓝[≠] 0, f (-z) = f z) {n : ℕ}
    (hn : (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ Set.EqOn f (fun z ↦ P.eval (L.weierstrassP z))
      (L.lattice : Set ℂ)ᶜ := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := L.exists_eqOn_const_of_periodic ha h₀ hper (by simpa using hn)
    exact ⟨C c, by simp, fun z hz ↦ (hc hz).trans (eval_C.symm)⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := L.exists_meromorphicOrderAt_sub_weierstrassP_pow_ge h₀ he
      (by simpa only [Nat.cast_succ] using hn)
    let g : ℂ → ℂ := fun z ↦ f z - c * L.weierstrassP z ^ (n + 1)
    have hga : AnalyticOnNhd ℂ g (L.lattice : Set ℂ)ᶜ := fun z hz ↦
      (ha z hz).sub (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow _))
    have hgm : MeromorphicAt g 0 :=
      h₀.fun_sub (analyticAt_const.meromorphicAt.fun_mul ((L.meromorphic_weierstrassP 0).fun_pow _))
    have hgp (l : L.lattice) : Set.EqOn (fun z ↦ g (z + l)) g (L.lattice : Set ℂ)ᶜ :=
      fun z hz ↦ by simp [g, hper l hz]
    have hge : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g (-z) = g z :=
      he.mono fun z hz ↦ by simp [g, hz, L.weierstrassP_neg]
    obtain ⟨P, hP, hp⟩ := ih hga hgm hgp hge hc
    refine ⟨P + C c * X ^ (n + 1), ?_, fun z hz ↦ ?_⟩
    · exact natDegree_add_le_of_degree_le (hP.trans (Nat.le_succ n))
        (natDegree_C_mul_X_pow_le c _)
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have h := hp hz
      exact (sub_eq_iff_eq_add).mp h

end PeriodPair
