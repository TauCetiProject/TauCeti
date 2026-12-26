/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MomentProblem.RichterTchakaloff
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Adapted
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The truncated moment problem on a compact set

Let `K ⊆ ℝᵈ` be compact, `m` a natural number and `L` a linear functional on the real
polynomials in `d` variables. The **truncated `K`-moment problem** (Schmüdgen, Theorems 17.3
and 17.6) is solved as follows: `L` is nonnegative on every polynomial of total degree at most
`m` that is nonnegative on `K` exactly when, on the polynomials of total degree at most `m`,
`L` is a positive combination of at most `C(m + d, d)` point evaluations at points of `K`.
This includes `K = ∅`, where both sides say that `L` vanishes on the polynomials of total degree
at most `m`, and `d = 0`. The classical statement is the case `m = 2n`.

The first step, a representing measure carried by `K`, holds for countably many variables.

## Main results

* `TauCeti.exists_measure_of_truncated_nonneg`: a functional nonnegative on the polynomials of
  total degree at most `m` that are nonnegative on the compact set `K` is, on these polynomials,
  integration against a measure carried by `K`.
* `TauCeti.truncated_compact_iff`: the solution of the truncated `K`-moment problem.

## Implementation notes

A polynomial of total degree at most `m` vanishing on `K` is killed by `L`, so `L` factors
through the restrictions of these polynomials to `K`. They form a subspace of `C(K, ℝ)`
containing the constants, which is adapted in the sense of `TauCeti.IsAdapted` because `K` is
compact. The representation theorem on adapted spaces,
`TauCeti.nonneg_iff_exists_measure_of_isAdapted`, gives a representing measure on `K`, and the
Richter–Tchakaloff theorem `MeasureTheory.Measure.exists_finset_integral_eq_sum` replaces it by
at most `C(m + d, d)` atoms, the dimension `TauCeti.finrank_restrictTotalDegree` of the
polynomials of total degree at most `m`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorems 17.3 and 17.6 (pp. 418–419).
-/

public section

open MeasureTheory MvPolynomial Module

namespace TauCeti

variable {ι : Type*}

/-- Evaluation of real polynomials on a set `K`, as continuous functions on `K`. -/
private noncomputable def evalOn (K : Set (ι → ℝ)) : MvPolynomial ι ℝ →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x ↦ eval (x : ι → ℝ) p, (continuous_eval p).comp continuous_subtypeVal⟩
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

/-- The value of `evalOn K p` at `x ∈ K` is `p(x)`. -/
private theorem evalOn_apply (K : Set (ι → ℝ)) (p : MvPolynomial ι ℝ) (x : K) :
    evalOn K p x = eval (x : ι → ℝ) p :=
  rfl

/-- **Representing measures for the truncated `K`-moment problem** (Schmüdgen, Theorem 17.3).
Let `ι` be countable, `K ⊆ ℝ^ι` compact and `L` a linear functional on the real polynomials in
the variables `ι` that is nonnegative on every polynomial of total degree at most `m` that is
nonnegative on `K`. Then some measure `μ` carried by `K` makes every polynomial `p` of total
degree at most `m` integrable with `∫ p dμ = L p`. -/
theorem exists_measure_of_truncated_nonneg [Countable ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (m : ℕ)
    (hL : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) :
    ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m →
      Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set P := restrictTotalDegree ι ℝ m
  have hP (p : P) : (p : MvPolynomial ι ℝ).totalDegree ≤ m :=
    (mem_restrictTotalDegree ι m _).1 p.property
  -- The restrictions to `K` of the polynomials of total degree at most `m`.
  set res : P →ₗ[ℝ] C(K, ℝ) := (evalOn K).domRestrict P
  have hres (p : P) : ⇑(res p) = fun x : K ↦ eval (x : ι → ℝ) p :=
    funext (evalOn_apply K p)
  -- `L` vanishes on the polynomials in `P` that vanish on `K`.
  have hker : LinearMap.ker res ≤ LinearMap.ker (L.domRestrict P) := by
    intro p hp
    have h0 (x : ι → ℝ) (hx : x ∈ K) : eval x (p : MvPolynomial ι ℝ) = 0 := by
      simpa [hres] using congrArg (· ⟨x, hx⟩) (LinearMap.mem_ker.1 hp)
    refine LinearMap.mem_ker.2 (le_antisymm ?_ (hL _ (hP p) fun x hx ↦ (h0 x hx).ge))
    simpa using hL (-p) (by simpa [totalDegree_neg] using hP p) fun x hx ↦ by simp [h0 x hx]
  -- The functional induced by `L` on the restrictions.
  set L' : LinearMap.range res →ₗ[ℝ] ℝ :=
    (LinearMap.ker res).liftQ (L.domRestrict P) hker ∘ₗ res.quotKerEquivRange.symm.toLinearMap
  have hL' (p : P) : L' ⟨res p, LinearMap.mem_range_self res p⟩ = L p := by
    simp [L', LinearMap.quotKerEquivRange_symm_apply_image]
  have hconst (c : ℝ) : ContinuousMap.const K c ∈ LinearMap.range res :=
    ⟨⟨C c, (mem_restrictTotalDegree ι _ _).2 (by simp)⟩, by ext; simp [hres]⟩
  have hE : IsAdapted (LinearMap.range res) :=
    { exists_eq_sub := fun f hf ↦
        ⟨f + ContinuousMap.const K ‖f‖, add_mem hf (hconst _), ContinuousMap.const K ‖f‖,
          hconst _, fun x ↦ by
            simpa using neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (f.norm_coe_le_norm x)),
          fun _ ↦ norm_nonneg f, by simp⟩
      exists_pos := fun _ ↦ ⟨ContinuousMap.const K 1, hconst 1, fun _ ↦ zero_le_one, one_pos⟩
      exists_dominating := fun f hfE hf ↦ ⟨f, hfE, hf, fun _ _ ↦
        ⟨Set.univ, isCompact_univ, fun _ hx ↦ (hx (Set.mem_univ _)).elim⟩⟩ }
  -- A representing measure on `K`, pushed forward to `ℝ^ι`.
  obtain ⟨μ, -, hμ⟩ := (nonneg_iff_exists_measure_of_isAdapted hE L').1 fun f hf ↦ by
    obtain ⟨p, hp⟩ := f.property
    obtain rfl : f = ⟨res p, LinearMap.mem_range_self res p⟩ := Subtype.ext hp.symm
    rw [hL']
    exact hL _ (hP p) fun x hx ↦ by simpa [hres] using hf ⟨x, hx⟩
  have he := MeasurableEmbedding.subtypeVal hK.measurableSet
  refine ⟨μ.map (↑), by simp [he.map_apply], fun p hp ↦ ?_⟩
  obtain ⟨hi, hint⟩ := hμ ⟨res ⟨p, (mem_restrictTotalDegree ι _ _).2 hp⟩,
    LinearMap.mem_range_self res _⟩
  rw [hL', hres] at hint
  rw [hres] at hi
  exact ⟨he.integrable_map_iff.2 hi, (he.integral_map _).trans hint⟩

/-- **The truncated `K`-moment problem** (Schmüdgen, Theorems 17.3 and 17.6). For a compact set
`K ⊆ ℝᵈ`, a linear functional `L` on the real polynomials is nonnegative on every polynomial of
total degree at most `m` that is nonnegative on `K` exactly when there are at most
`C(m + d, d)` points `x ∈ K` and weights `w x > 0` with `L p = ∑ₓ w x p(x)` for every polynomial
`p` of total degree at most `m`. -/
theorem truncated_compact_iff [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (m : ℕ) :
    (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) ↔
      ∃ s : Finset (ι → ℝ), (s : Set (ι → ℝ)) ⊆ K ∧
        s.card ≤ (m + Fintype.card ι).choose (Fintype.card ι) ∧
        ∃ w : (ι → ℝ) → ℝ, (∀ x ∈ s, 0 < w x) ∧
          ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → L p = ∑ x ∈ s, w x * eval x p := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  swap
  · rintro ⟨s, hsK, -, w, hw, hLw⟩ p hp hpK
    exact (hLw p hp).symm ▸ Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx).le (hpK x (hsK hx))
  obtain ⟨μ, hμK, hμ⟩ := exists_measure_of_truncated_nonneg hK L m hL
  -- Richter–Tchakaloff for the polynomial functions of total degree at most `m`.
  set P := restrictTotalDegree ι ℝ m
  set ev : MvPolynomial ι ℝ →ₗ[ℝ] (ι → ℝ) → ℝ := LinearMap.pi fun x ↦ (aeval x).toLinearMap
  have hev (p : MvPolynomial ι ℝ) : ev p = fun x ↦ eval x p := funext fun x ↦ by simp [ev]
  obtain ⟨s, hsK, hcard, w, hw, hint⟩ := μ.exists_finset_integral_eq_sum (P.map ev)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact hev p ▸ (hμ p ((mem_restrictTotalDegree ι _ _).1 hp)).1) hμK
  refine ⟨s, hsK, ?_, w, hw, fun p hp ↦ ?_⟩
  · calc s.card ≤ finrank ℝ (P.map ev) := hcard
      _ ≤ finrank ℝ P := Submodule.finrank_map_le ev P
      _ = _ := finrank_restrictTotalDegree ι ℝ m
  · simpa [hev, (hμ p hp).2] using hint _ ⟨p, (mem_restrictTotalDegree ι _ _).2 hp, rfl⟩

end TauCeti
