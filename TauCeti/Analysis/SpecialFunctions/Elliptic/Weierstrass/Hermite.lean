/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Elliptic.Order

/-!
# Hermite's decomposition of elliptic functions

The Weierstrass function `ζ` of a period pair `L` is meromorphic and quasi-periodic,
`ζ(z + l) = ζ(z) + η(l)` for `l` in the lattice `Λ`, as functions of `z`. Its derivatives of
order `j ≥ 1` are therefore `Λ`-periodic, and a combination

`z ↦ C + ∑_{u ∈ s} ∑_{j < n} c(u, j) ζ^{(j)}(z - u)`

changes under `z ↦ z + l` only by `η(l) ∑_{u ∈ s} c(u, 0)`. When the coefficients of the
undifferentiated terms add up to zero, the combination is an elliptic function. The meromorphy and
periodicity of the derivatives of `ζ` are `PeriodPair.meromorphic_iteratedDeriv_weierstrassZeta`
and `PeriodPair.periodic_iteratedDeriv_weierstrassZeta` in `Weierstrass/Zeta.lean`.

**Hermite's decomposition** says that every elliptic function is of this form off a discrete set
(Whittaker–Watson §20.52). Since `ζ^{(j)}(z - u)` has a pole of order exactly `j + 1` at `u`, with
residue `1` for `j = 0` and `0` for `j ≥ 1`, the principal part of an elliptic function `f` at each
of its poles `u` in a period parallelogram is that of such a combination at `u`, whose coefficient
`c(u, 0)` is the residue of `f` at `u`. These residues add up to zero by Liouville's second
theorem, so the combination over the poles is elliptic, and `f` minus it is an elliptic function
without poles, hence constant by Liouville's first theorem. The decomposition is unique when the
points `u` lie in one period parallelogram: they are then pairwise incongruent modulo `Λ`, so the
principal part of the combination at `u` comes from the terms at `u` alone.

## Main results

* `PeriodPair.isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta`: a constant plus a
  combination of translates of `ζ` and its derivatives whose `ζ`-coefficients add up to zero is
  elliptic.
* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_add_sum_iteratedDeriv_weierstrassZeta`:
  **Hermite's decomposition**, every elliptic function is such a combination off a discrete set,
  over its poles in a period parallelogram, with its residues as the `ζ`-coefficients.
* `PeriodPair.eq_zero_of_add_sum_iteratedDeriv_weierstrassZeta_eventuallyEq_zero`: the
  decomposition is unique.
* `PeriodPair.residue_weierstrassZeta_zero`,
  `PeriodPair.meromorphicTrailingCoeffAt_weierstrassZeta_zero`,
  `PeriodPair.residue_iteratedDeriv_weierstrassZeta_zero`: the residue of `ζ^{(j)}` at `0` is `1`
  for `j = 0` and `0` for `j ≥ 1`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press (1927), §20.52, pp. 449–450.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer (1989), §8.11, pp. 230–231,
  (8.11.4) and (8.11.6).
-/

public section

open Filter Topology

namespace PeriodPair

variable (L : PeriodPair)

/-- **Elliptic functions from `ζ`**: for a constant `C`, a finite set `s` of points and
coefficients `c u j`, the function `z ↦ C + ∑_{u ∈ s} ∑_{j < n} c u j ζ^{(j)}(z - u)` is elliptic
when the coefficients of the undifferentiated terms add up to zero, `∑_{u ∈ s} c u 0 = 0`
(Whittaker–Watson §20.52; Lawden (8.11.4)). For `n = 0` it is the constant `C`. -/
theorem isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta (C : ℂ) (s : Finset ℂ) (n : ℕ)
    (c : ℂ → ℕ → ℂ) (hres : ∑ u ∈ s, c u 0 = 0) :
    L.IsEllipticFunction fun z ↦
      C + ∑ u ∈ s, ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
  refine ⟨fun x ↦ (MeromorphicAt.const C x).add (MeromorphicAt.fun_sum fun u _ ↦
    MeromorphicAt.fun_sum fun j _ ↦ (MeromorphicAt.const (c u j) x).mul
      (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2
        (L.meromorphic_iteratedDeriv_weierstrassZeta j _))), fun l hl z ↦ ?_⟩
  cases n with
  | zero => simp
  | succ k =>
    -- Only the terms with `j = 0` change, by `c u 0 η(l)`.
    have key (u : ℂ) :
        ∑ j ∈ Finset.range (k + 1), c u j * iteratedDeriv j L.weierstrassZeta (z + l - u) =
          ∑ j ∈ Finset.range (k + 1), c u j * iteratedDeriv j L.weierstrassZeta (z - u) +
            c u 0 * L.quasiPeriod ⟨l, hl⟩ := by
      have h0 := L.weierstrassZeta_add_coe (z - u) ⟨l, hl⟩
      have hj (j : ℕ) := L.periodic_iteratedDeriv_weierstrassZeta j.succ_pos ⟨l, hl⟩ (z - u)
      rw [Finset.sum_range_succ', Finset.sum_range_succ', add_sub_right_comm]
      simp only [iteratedDeriv_zero, h0, hj]
      ring
    simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hres, zero_mul, add_zero]

/-- The residue of `ζ` at `0` is `1`, since `ζ(z) - 1 / z` is holomorphic at `0`. As `ζ` has a
simple pole at `0`, `simp` rewrites this residue to the leading Laurent coefficient
`meromorphicTrailingCoeffAt L.weierstrassZeta 0`, which
`PeriodPair.meromorphicTrailingCoeffAt_weierstrassZeta_zero` evaluates. -/
theorem residue_weierstrassZeta_zero : TauCeti.Contour.residue L.weierstrassZeta 0 = 1 := by
  have ha := L.analyticAt_weierstrassZeta_sub_inv_zero
  have h : L.weierstrassZeta = (fun z : ℂ ↦ 1 / (z - 0) ^ (0 + 1)) +
      fun z ↦ L.weierstrassZeta z - z⁻¹ := by
    ext z
    simp
  have hinv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (z - 0) ^ (0 + 1)) z :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ by
      simpa using differentiableAt_inv (by simpa using hz)
  rw [h, TauCeti.Contour.residue_add hinv
    (nhdsWithin_le_nhds (ha.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)),
    TauCeti.Contour.residue_const_div_sub_pow, TauCeti.Contour.residue_eq_zero_of_analyticAt ha]
  simp

/-- The leading Laurent coefficient of `ζ` at its simple pole `0` is `1`. -/
@[simp]
theorem meromorphicTrailingCoeffAt_weierstrassZeta_zero :
    meromorphicTrailingCoeffAt L.weierstrassZeta 0 = 1 := by
  rw [← TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one (by simp),
    residue_weierstrassZeta_zero]

/-- The residue of the `j`-th derivative of `ζ` at `0` is `1` for `j = 0`, since `ζ(z) - 1 / z`
is holomorphic at `0`, and `0` for `j ≥ 1`, since a derivative has no residue. -/
@[simp]
theorem residue_iteratedDeriv_weierstrassZeta_zero (j : ℕ) :
    TauCeti.Contour.residue (iteratedDeriv j L.weierstrassZeta) 0 = if j = 0 then 1 else 0 := by
  cases j with
  | succ j => simp [iteratedDeriv_succ]
  | zero => simp

/-- The translate `z ↦ ζ^{(j)}(z - u)` has a pole of order exactly `j + 1` at `u`. -/
private theorem meromorphicOrderAt_iteratedDeriv_weierstrassZeta_sub_self (j : ℕ) (u : ℂ) :
    meromorphicOrderAt (fun z ↦ iteratedDeriv j L.weierstrassZeta (z - u)) u =
      ((-(j + 1) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt, sub_self,
    L.meromorphicOrderAt_iteratedDeriv_weierstrassZeta_zero]

/-- A combination of the translates `z ↦ ζ^{(j)}(z - v)` is meromorphic. -/
private theorem meromorphic_sum_mul_iteratedDeriv_weierstrassZeta_sub (n : ℕ) (c : ℕ → ℂ)
    (v : ℂ) :
    Meromorphic fun z ↦ ∑ j ∈ Finset.range n, c j * iteratedDeriv j L.weierstrassZeta (z - v) :=
  fun z ↦ MeromorphicAt.fun_sum fun j _ ↦ (MeromorphicAt.const _ z).fun_mul
    (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2
      (L.meromorphic_iteratedDeriv_weierstrassZeta j _))

/-- A combination of the translates `z ↦ ζ^{(j)}(z - v)` is holomorphic at every `u` with
`u - v ∉ Λ`. -/
private theorem analyticAt_sum_mul_iteratedDeriv_weierstrassZeta_sub (n : ℕ) (c : ℕ → ℂ)
    {u v : ℂ} (huv : u - v ∉ L.lattice) :
    AnalyticAt ℂ (fun z ↦ ∑ j ∈ Finset.range n, c j * iteratedDeriv j L.weierstrassZeta (z - v))
      u :=
  Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul <|
    (L.analyticAt_iteratedDeriv_weierstrassZeta j huv).comp (f := fun z ↦ z - v) (by fun_prop)

/-- **Uniqueness in Hermite's decomposition.** If a constant plus a combination
`∑_{u ∈ s} ∑_{j < n} c u j ζ^{(j)}(z - u)` over the points of a finite subset `s` of one period
parallelogram vanishes off a discrete set, then the constant and every coefficient are `0`. The
points of `s` are pairwise incongruent modulo `Λ`, so the principal part at `u ∈ s` comes from the
terms at `u` alone. -/
theorem eq_zero_of_add_sum_iteratedDeriv_weierstrassZeta_eventuallyEq_zero (a C : ℂ)
    (s : Finset ℂ) (n : ℕ) (c : ℂ → ℕ → ℂ) (hs : (s : Set ℂ) ⊆ L.periodParallelogram a)
    (h : (fun z ↦ C + ∑ u ∈ s, ∑ j ∈ Finset.range n,
      c u j * iteratedDeriv j L.weierstrassZeta (z - u)) =ᶠ[codiscrete ℂ] 0) :
    C = 0 ∧ ∀ u ∈ s, ∀ j < n, c u j = 0 := by
  classical
  have hloc := eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.1 h
  have hc (u : ℂ) (hu : u ∈ s) (j : ℕ) (hj : j < n) : c u j = 0 := by
    refine TauCeti.eq_zero_of_meromorphicOrderAt_sum_mul_nonneg
      (fun j _ ↦ L.meromorphicOrderAt_iteratedDeriv_weierstrassZeta_sub_self j u) ?_ j hj
    -- Otherwise the whole combination, which vanishes near `u`, would have a pole at `u`: the
    -- terms at the other points of `s` are holomorphic at `u`.
    by_contra! hneg
    have hR : AnalyticAt ℂ (fun z ↦ C + ∑ v ∈ s.erase u, ∑ j ∈ Finset.range n,
        c v j * iteratedDeriv j L.weierstrassZeta (z - v)) u :=
      analyticAt_const.add <| Finset.analyticAt_fun_sum _ fun v hv ↦
        L.analyticAt_sum_mul_iteratedDeriv_weierstrassZeta_sub n (c v) fun h ↦
          Finset.ne_of_mem_erase hv
            (L.eq_of_mem_periodParallelogram_of_sub_mem_lattice (hs hu) (hs
              (Finset.mem_of_mem_erase hv)) h).symm
    have hsub : (fun z ↦ (C + ∑ u ∈ s, ∑ j ∈ Finset.range n,
          c u j * iteratedDeriv j L.weierstrassZeta (z - u)) - (C + ∑ v ∈ s.erase u,
          ∑ j ∈ Finset.range n, c v j * iteratedDeriv j L.weierstrassZeta (z - v))) =
        fun z ↦ ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
      funext z
      rw [← Finset.add_sum_erase s _ hu]
      ring
    have hord := hR.meromorphicOrderAt_eq_sub_of_neg (hsub ▸ hneg)
    rw [hsub, meromorphicOrderAt_congr (hloc u),
      meromorphicOrderAt_eq_top_iff.2 (by simp)] at hord
    rw [← hord] at hneg
    exact not_top_lt hneg
  refine ⟨?_, hc⟩
  obtain ⟨z, hz⟩ := (hloc 0).exists
  dsimp only at hz
  rwa [Pi.zero_apply, Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun j hj ↦ by
    rw [hc u hu j (Finset.mem_range.1 hj), zero_mul], add_zero] at hz

/-- The residue at `u` of a combination `∑_{j < n} c j ζ^{(j)}(z - u)` with `n > 0` is the
coefficient `c 0` of `ζ(z - u)`. -/
private theorem residue_sum_mul_iteratedDeriv_weierstrassZeta_sub_self {n : ℕ} (hn : 0 < n)
    (c : ℕ → ℂ) (u : ℂ) :
    TauCeti.Contour.residue
      (fun z ↦ ∑ j ∈ Finset.range n, c j * iteratedDeriv j L.weierstrassZeta (z - u)) u = c 0 := by
  have htr (j : ℕ) : TauCeti.Contour.residue
      (fun z ↦ iteratedDeriv j L.weierstrassZeta (z - u)) u = if j = 0 then 1 else 0 := by
    simp_rw [sub_eq_add_neg]
    rw [TauCeti.Contour.residue_comp_add_const, add_neg_cancel,
      L.residue_iteratedDeriv_weierstrassZeta_zero]
  rw [← Finset.sum_fn, TauCeti.Contour.residue_sum _ fun j _ ↦
    ((MeromorphicAt.const _ u).fun_mul (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2
      (L.meromorphic_iteratedDeriv_weierstrassZeta j _))).eventually_analyticAt.mono
        fun _ h ↦ h.differentiableAt]
  simp [htr, hn]

/-- If the principal part of `f` at `u` is that of `∑_{j < n} c j ζ^{(j)}(z - u)`, with `n > 0`,
then the residue of `f` at `u` is `c 0`. -/
private theorem residue_eq_of_meromorphicOrderAt_sub_sum_nonneg {f : ℂ → ℂ} {u : ℂ}
    (hf : MeromorphicAt f u) {n : ℕ} (hn : 0 < n) {c : ℕ → ℂ} (hc : 0 ≤ meromorphicOrderAt
      (fun z ↦ f z - ∑ j ∈ Finset.range n, c j * iteratedDeriv j L.weierstrassZeta (z - u)) u) :
    TauCeti.Contour.residue f u = c 0 := by
  have hT := L.meromorphic_sum_mul_iteratedDeriv_weierstrassZeta_sub n c u u
  have hF : MeromorphicAt (fun z ↦ f z - ∑ j ∈ Finset.range n,
      c j * iteratedDeriv j L.weierstrassZeta (z - u)) u := hf.sub hT
  have hsplit : f = (fun z ↦ f z - ∑ j ∈ Finset.range n,
      c j * iteratedDeriv j L.weierstrassZeta (z - u)) +
        fun z ↦ ∑ j ∈ Finset.range n, c j * iteratedDeriv j L.weierstrassZeta (z - u) := by
    ext z
    simp
  rw [hsplit, TauCeti.Contour.residue_add
    (hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hT.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt),
    TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hF hc, zero_add,
    L.residue_sum_mul_iteratedDeriv_weierstrassZeta_sub_self hn]

namespace IsEllipticFunction

variable {L} {f : ℂ → ℂ}

/-- Assembly of Hermite's decomposition: if a finite subset `s` of a period parallelogram contains
the poles of `f` there, the principal part of `f` at each `u ∈ s` is that of the combination
`∑_{j < n} c u j ζ^{(j)}(z - u)`, and the coefficients `c u 0` add up to `0`, then `f` is a constant
plus the sum of these combinations, by Liouville's first theorem. -/
private theorem exists_eventuallyEq_add_sum_of_meromorphicOrderAt_sub_nonneg
    (hf : L.IsEllipticFunction f) {a : ℂ} {s : Finset ℂ}
    (hs : (s : Set ℂ) ⊆ L.periodParallelogram a)
    (hpole : ∀ u ∈ L.periodParallelogram a, meromorphicOrderAt f u < 0 → u ∈ s) {n : ℕ}
    {c : ℂ → ℕ → ℂ} (hc : ∀ u ∈ s, 0 ≤ meromorphicOrderAt
      (fun z ↦ f z - ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u)) u)
    (hres : ∑ u ∈ s, c u 0 = 0) :
    ∃ C : ℂ, f =ᶠ[codiscrete ℂ] fun z ↦
      C + ∑ u ∈ s, ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
  classical
  set T : ℂ → ℂ → ℂ :=
    fun u z ↦ ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) with hT
  -- `T v` is holomorphic at the points of the parallelogram other than `v`.
  have hTa {u v : ℂ} (hu : u ∈ L.periodParallelogram a) (hv : v ∈ s) (huv : u ≠ v) :
      AnalyticAt ℂ (T v) u :=
    L.analyticAt_sum_mul_iteratedDeriv_weierstrassZeta_sub n (c v) fun h ↦
      huv (L.eq_of_mem_periodParallelogram_of_sub_mem_lattice hu (hs hv) h)
  have hcomb : L.IsEllipticFunction fun z ↦ ∑ u ∈ s, T u z := by
    simpa [hT] using L.isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta 0 s n c hres
  -- `f` minus the combination has no poles.
  have hnn (z : ℂ) : 0 ≤ meromorphicOrderAt (f - fun z ↦ ∑ u ∈ s, T u z) z := by
    -- By periodicity, it suffices to look at the representative `u = z + l` of `z`.
    obtain ⟨l, hl, -⟩ := L.existsUnique_add_mem_periodParallelogram a z
    rw [← ((hf.sub hcomb).periodic l l.property).meromorphicOrderAt_add z]
    set u := z + l
    by_cases hus : u ∈ s
    · -- Near `u`, only the term `T u` has a pole, and it cancels that of `f`.
      have ha : AnalyticAt ℂ (fun z ↦ -∑ v ∈ s.erase u, T v z) u :=
        (Finset.analyticAt_fun_sum _ fun v hv ↦ hTa hl (Finset.mem_of_mem_erase hv)
          (Finset.ne_of_mem_erase hv).symm).neg
      have heq : (f - fun z ↦ ∑ v ∈ s, T v z) =
          (fun z ↦ f z - T u z) + fun z ↦ -∑ v ∈ s.erase u, T v z := by
        ext w
        simp only [Pi.sub_apply, Pi.add_apply, ← Finset.add_sum_erase s _ hus]
        ring
      rw [heq]
      exact (le_min (hc u hus) ha.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add ((hf.meromorphic u).sub
          (L.meromorphic_sum_mul_iteratedDeriv_weierstrassZeta_sub n (c u) u u)) ha.meromorphicAt)
    · -- `f` has no pole at `u`, and every term is holomorphic there.
      have ha : AnalyticAt ℂ (fun z ↦ -∑ v ∈ s, T v z) u :=
        (Finset.analyticAt_fun_sum _ fun v hv ↦ hTa hl hv fun h ↦ hus (h ▸ hv)).neg
      rw [sub_eq_add_neg]
      exact (le_min (not_lt.1 fun h ↦ hus (hpole u hl h)) ha.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hf.meromorphic u) ha.meromorphicAt)
  obtain ⟨C, hC⟩ := hf.exists_eventuallyEq_add_const hcomb hnn
  refine ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  rw [hz, add_comm]

/-- **Hermite's decomposition.** Every elliptic function `f` is, off a discrete set, a constant
plus a combination `∑_{u ∈ s} ∑_{j < n} c u j ζ^{(j)}(z - u)` of translates of `ζ` and its
derivatives, where `s` is a finite subset of the period parallelogram with corner `0` containing
every pole of `f` there and the coefficient `c u 0` of `ζ(z - u)` is the residue of `f` at `u`
(Whittaker–Watson §20.52; Lawden (8.11.6)). -/
theorem exists_eventuallyEq_add_sum_iteratedDeriv_weierstrassZeta (hf : L.IsEllipticFunction f) :
    ∃ (C : ℂ) (s : Finset ℂ) (n : ℕ) (c : ℂ → ℕ → ℂ),
      (s : Set ℂ) ⊆ L.periodParallelogram 0 ∧
      (∀ u ∈ L.periodParallelogram 0, meromorphicOrderAt f u < 0 → u ∈ s) ∧
      (∀ u ∈ s, c u 0 = TauCeti.Contour.residue f u) ∧
      f =ᶠ[codiscrete ℂ] fun z ↦
        C + ∑ u ∈ s, ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
  classical
  -- The poles of `f` have negative divisor.
  have hdivneg {u : ℂ} (hneg : meromorphicOrderAt f u < 0) :
      MeromorphicOn.divisor f Set.univ u < 0 := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (Set.mem_univ u)]
    cases h : meromorphicOrderAt f u with
    | top => simp [h] at hneg
    | coe k =>
      rw [h] at hneg
      rw [WithTop.untop₀_coe]
      exact_mod_cast hneg
  -- `s` is the finite set of poles of `f` in the period parallelogram `P`.
  set P := L.periodParallelogram 0
  have hfin : {u | u ∈ P ∧ meromorphicOrderAt f u < 0}.Finite :=
    (L.finite_support_divisor_inter_periodParallelogram f 0).subset fun u ⟨hu, hneg⟩ ↦
      ⟨(hdivneg hneg).ne, hu⟩
  set s := hfin.toFinset with hs
  have hmem {u : ℂ} : u ∈ s ↔ u ∈ P ∧ meromorphicOrderAt f u < 0 := by simp [hs]
  -- At each point `u`, the principal part of `f` is that of a combination of the translates of
  -- the derivatives of `ζ` by `u`, up to the order of `f`, which bounds the order of every pole.
  choose c hc using fun u ↦ TauCeti.exists_meromorphicOrderAt_sub_sum_mul_nonneg
    (fun j _ ↦ L.meromorphicOrderAt_iteratedDeriv_weierstrassZeta_sub_self j u)
    (hf.neg_ellipticOrder_le_meromorphicOrderAt u)
  -- The coefficient of `ζ(z - u)` is the residue of `f` at `u`; `L.ellipticOrder f > 0`, since
  -- `f` has a pole at `u`.
  have hres (u : ℂ) (hu : u ∈ s) : c u 0 = TauCeti.Contour.residue f u := by
    have := hdivneg (hmem.1 hu).2
    exact (L.residue_eq_of_meromorphicOrderAt_sub_sum_nonneg (hf.meromorphic u)
      (lt_of_lt_of_le (by omega) (L.toNat_neg_divisor_le_ellipticOrder f (hmem.1 hu).1))
      (hc u)).symm
  -- The residues of `f` in `P`, hence the coefficients `c u 0`, add up to `0`.
  have hsum : ∑ u ∈ s, c u 0 = 0 := by
    rw [Finset.sum_congr rfl hres, ← hf.finsum_residue_eq_zero 0]
    refine (finsum_mem_eq_sum_of_subset _ (fun u ⟨hu, hr⟩ ↦ hmem.2 ⟨hu, ?_⟩)
      fun u hu ↦ (hmem.1 hu).1).symm
    by_contra! h
    exact hr (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hf.meromorphic u) h)
  obtain ⟨C, hC⟩ := hf.exists_eventuallyEq_add_sum_of_meromorphicOrderAt_sub_nonneg
    (fun u hu ↦ (hmem.1 hu).1) (fun u hu h ↦ hmem.2 ⟨hu, h⟩)
    (fun u _ ↦ hc u) hsum
  exact ⟨C, s, _, c, fun u hu ↦ (hmem.1 hu).1, fun u hu h ↦ hmem.2 ⟨hu, h⟩, hres, hC⟩

end IsEllipticFunction

end PeriodPair
