/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Data.ZMod.CappedValuation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Finset.Card
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Ideal
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Hensel lifting at a fixed gradient valuation

For a prime `p`, a polynomial `F ∈ ℤ[t_i : i ∈ σ]` in `s = #σ` variables, a target value `A ∈ ℤ`, a
centre `a ∈ ℤ^σ` and exponents `δ, ℓ`, consider the residues `t` modulo `p ^ m` with

* `F(t) ≡ A mod p ^ m`,
* gradient `∇F(t)` of capped valuation exactly `δ` (`TauCeti.ZMod.cappedValuation`), and
* `t ≡ a mod p ^ ℓ`.

This is the finite set `FormDensity.gradientValuationSolutions p m F A δ a ℓ`, written
`R_δ(p ^ m, A; p ^ ℓ)` below. When `m ≥ 2δ + 1` and `ℓ + δ ≤ m`, the first-order Taylor expansion
of `F` shows that `R_δ(p ^ m, A; p ^ ℓ)` is a union of cosets modulo `p ^ (m - δ)`
(`FormDensity.add_smul_mem_gradientValuationSolutions`), and that over each such coset the
condition `F ≡ A + k p ^ m mod p ^ (m + 1)` is a nonzero affine condition modulo `p` on the lift.
Hence the normalized count `#R_δ(p ^ m, A; p ^ ℓ) / p ^ (m (s - 1))` does not depend on `m`
(`FormDensity.card_gradientValuationSolutions_succ`, iterated in
`FormDensity.pow_mul_card_gradientValuationSolutions_add`). For `δ = 0` this is the total count
implied by the classical statement that every nonsingular solution modulo `p ^ m` has `p ^ (s - 1)`
lifts modulo `p ^ (m + 1)`: on average, each such solution has `p ^ (s - 1)` lifts.

The hypothesis `m ≥ 2δ + 1` cannot be dropped: for odd `p`, `F = t²`, `A = 0`, `δ = 1` and `ℓ = 0`
(no congruence condition) there are `p - 1` solutions modulo `p ^ 2` and none modulo `p ^ 3`.

In the form used for local densities of hypersurfaces, `F` has a zero `x ∈ ℤ^σ` whose gradient has
`p`-adic valuation exactly `e`. Moving a residue by multiples of `p ^ k`, for `k` beyond the capped
valuation of its gradient, leaves that valuation unchanged
(`FormDensity.cappedValuation_aeval_pderiv_eq_of_dvd_sub`). Hence every residue congruent to `x`
modulo `p ^ (e + 1)` has gradient valuation `e` again, so `R_e(p ^ M, A; p ^ (e + 1))` with centre
`x` is the set of all solutions of `F ≡ A` congruent to `x` modulo `p ^ (e + 1)`
(`FormDensity.mem_gradientValuationSolutions_iff_of_dvd_of_not_dvd`), and their number divided by
`p ^ (M (s - 1))` is the same at every level `M ≥ 2e + 1`. Up to level `2e + 1` every residue
congruent to a zero `x` modulo `p ^ (e + 1)` is again a zero, so for a zero `x` of `F` modulo
`p ^ M` with `e < M` there are at least `p ^ ((M - e - 1)(s - 1))` such solutions
(`FormDensity.pow_le_pow_mul_card_gradientValuationSolutions`). This is the count behind the lower
bound for local densities of forms on a gradient stratum.

## References

* T. D. Browning, L. Matthiesen, *Norm forms for arbitrary number fields as products of linear
  polynomials*, arXiv:1307.7641v4, Lemma 3.3.
* T. Browning, P. Le Boudec, W. Sawin, *The Hasse principle for random Fano hypersurfaces*,
  arXiv:2006.02356v1, proof of Lemma 5.7.
-/

public section

open Finset MvPolynomial

namespace TauCeti.FormDensity

variable {σ : Type*} [Fintype σ] {p m δ ℓ : ℕ}

variable (p m) in
/-- The residues `t` modulo `p ^ m` with `F(t) = A`, gradient `(∂F/∂tᵢ(t))ᵢ` of capped valuation
`δ`, and `t ≡ a` modulo `p ^ ℓ`. -/
noncomputable def gradientValuationSolutions [NeZero p] (F : MvPolynomial σ ℤ) (A : ℤ) (δ : ℕ)
    (a : σ → ℤ) (ℓ : ℕ) : Finset (σ → ZMod (p ^ m)) := by
  classical
  exact {t | aeval t F = A ∧ ZMod.cappedValuation (fun i ↦ aeval t (pderiv i F)) = δ ∧
    ∀ i, (p : ZMod (p ^ m)) ^ ℓ ∣ t i - a i}

@[simp]
theorem mem_gradientValuationSolutions [NeZero p] {F : MvPolynomial σ ℤ} {A : ℤ} {a : σ → ℤ}
    {t : σ → ZMod (p ^ m)} :
    t ∈ gradientValuationSolutions p m F A δ a ℓ ↔
      aeval t F = A ∧ ZMod.cappedValuation (fun i ↦ aeval t (pderiv i F)) = δ ∧
        ∀ i, (p : ZMod (p ^ m)) ^ ℓ ∣ t i - a i := by
  simp [gradientValuationSolutions]

omit [Fintype σ] in
/-- **Stability of the gradient valuation.** Moving a residue `t` by multiples of `p ^ k`, for an
exponent `k` beyond the capped valuation of the gradient `∇F(t)`, does not change that capped
valuation. -/
theorem cappedValuation_aeval_pderiv_eq_of_dvd_sub {r k : ℕ} {F : MvPolynomial σ ℤ}
    {t t' : σ → ZMod (p ^ r)} (hk : ZMod.cappedValuation (fun i ↦ aeval t (pderiv i F)) < k)
    (h : ∀ i, (p : ZMod (p ^ r)) ^ k ∣ t' i - t i) :
    ZMod.cappedValuation (fun i ↦ aeval t' (pderiv i F)) =
      ZMod.cappedValuation (fun i ↦ aeval t (pderiv i F)) := by
  have hsplit : (fun i ↦ aeval t' (pderiv i F)) = (fun i ↦ aeval t (pderiv i F)) +
      fun i ↦ aeval t' (pderiv i F) - aeval t (pderiv i F) := by
    funext i
    simp
  rw [hsplit, ZMod.cappedValuation_add_of_lt hk fun i ↦ Ideal.mem_span_singleton.mp <|
    aeval_sub_aeval_mem (pderiv i F) fun j ↦ Ideal.mem_span_singleton.mpr (h j)]

/-- Modulo `p ^ r`, the value of `F` is affine along translations by multiples of `p ^ k`, when
`r ≤ 2k`. -/
private theorem aeval_add_smul_eq (F : MvPolynomial σ ℤ) {r k : ℕ} (hk : r ≤ 2 * k)
    (T u : σ → ZMod (p ^ r)) :
    aeval (T + (p : ZMod (p ^ r)) ^ k • u) F =
      aeval T F + (p : ZMod (p ^ r)) ^ k * ∑ i, aeval T (pderiv i F) * u i :=
  aeval_add_smul_of_sq_eq_zero F (by rw [← pow_mul, ZMod.natCast_pow_eq_zero_of_le p (by omega)])
    T u

/-- **Translation invariance.** If `2δ < m` and `ℓ + δ ≤ m`, the set `R_δ(p ^ m, A; p ^ ℓ)` is a
union of cosets modulo `p ^ (m - δ)`. -/
theorem add_smul_mem_gradientValuationSolutions [NeZero p] {F : MvPolynomial σ ℤ} {A : ℤ}
    {a : σ → ℤ} (hδ : 2 * δ < m) (hℓ : ℓ + δ ≤ m) {t : σ → ZMod (p ^ m)}
    (ht : t ∈ gradientValuationSolutions p m F A δ a ℓ) (u : σ → ZMod (p ^ m)) :
    t + (p : ZMod (p ^ m)) ^ (m - δ) • u ∈ gradientValuationSolutions p m F A δ a ℓ := by
  rw [mem_gradientValuationSolutions] at ht ⊢
  obtain ⟨hF, hgrad, hcong⟩ := ht
  set d := (p : ZMod (p ^ m)) ^ (m - δ)
  have hgdvd (i : σ) : (p : ZMod (p ^ m)) ^ δ ∣ aeval t (pderiv i F) :=
    ((ZMod.le_cappedValuation_iff_natCast_pow_dvd _).mp hgrad.ge).2 i
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · -- The linear term of the Taylor expansion vanishes modulo `p ^ m`.
    have hlin : d * ∑ i, aeval t (pderiv i F) * u i = 0 := by
      obtain ⟨w, hw⟩ : (p : ZMod (p ^ m)) ^ δ ∣ ∑ i, aeval t (pderiv i F) * u i :=
        dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hgdvd i) _
      rw [hw, ← mul_assoc, ← pow_add, ZMod.natCast_pow_eq_zero_of_le p (by omega), zero_mul]
    have h : aeval (t + d • u) F = aeval t F + d * ∑ i, aeval t (pderiv i F) * u i :=
      aeval_add_smul_eq F (by omega) t u
    rw [h, hlin, add_zero, hF]
  · -- The point moves by a multiple of `p ^ (m - δ)`, beyond the gradient valuation `δ`.
    rw [cappedValuation_aeval_pderiv_eq_of_dvd_sub (t := t) (t' := t + d • u) (k := m - δ)
      (by omega) fun i ↦ by simp [d], hgrad]
  · have hsub : (t + d • u) i - a i = (t i - a i) + d * u i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    exact dvd_add (hcong i) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

section Lift

/-- The reduction from `ZMod (p ^ (m + 1))` to `ZMod (p ^ m)`. -/
private noncomputable abbrev red (p m : ℕ) : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p ^ m))

omit [Fintype σ] in
/-- Reducing a residue modulo `p ^ (m + 1)` to `p ^ m` commutes with evaluating the gradient. -/
private theorem aeval_pderiv_red_comp (F : MvPolynomial σ ℤ) (T : σ → ZMod (p ^ (m + 1))) :
    (fun i ↦ aeval (red p m ∘ T) (pderiv i F)) = red p m ∘ fun i ↦ aeval T (pderiv i F) := by
  funext i
  exact aeval_ringHom_comp (red p m) T _

/-- A residue modulo `p ^ (m + 1)` lies in `R_δ(p ^ (m + 1), A'; p ^ ℓ)` exactly when its reduction
lies in `R_δ(p ^ m, A; p ^ ℓ)` and it solves `F = A'`, provided `A' ≡ A` and `δ < m`, `ℓ ≤ m`. -/
private theorem mem_gradientValuationSolutions_succ_iff [NeZero p] {F : MvPolynomial σ ℤ} {A A' : ℤ}
    {a : σ → ℤ} (hδ : δ < m) (hℓ : ℓ ≤ m) (hA : (A' : ZMod (p ^ m)) = A)
    (T : σ → ZMod (p ^ (m + 1))) :
    T ∈ gradientValuationSolutions p (m + 1) F A' δ a ℓ ↔
      red p m ∘ T ∈ gradientValuationSolutions p m F A δ a ℓ ∧ aeval T F = A' := by
  have hcong (i : σ) : (p : ZMod (p ^ m)) ^ ℓ ∣ (red p m ∘ T) i - a i ↔
      (p : ZMod (p ^ (m + 1))) ^ ℓ ∣ T i - a i := by
    simpa only [red, Function.comp_apply, map_sub, map_intCast] using
      ZMod.natCast_pow_dvd_castHom_iff hℓ m.le_succ (T i - (a i : ZMod (p ^ (m + 1))))
  simp only [mem_gradientValuationSolutions, aeval_pderiv_red_comp, hcong]
  rw [red, ZMod.cappedValuation_castHom_comp m.le_succ, ← red, aeval_ringHom_comp]
  constructor
  · rintro ⟨hF, hv, hc⟩
    exact ⟨⟨by rw [hF, map_intCast, hA], by omega, hc⟩, hF⟩
  · rintro ⟨⟨-, hv, hc⟩, hF⟩
    exact ⟨hF, by omega, hc⟩

/-- The kernel of the reduction `ZMod (p ^ (m + 1)) → ZMod (p ^ m)` has `p` elements. -/
private theorem natCard_ker_red [NeZero p] :
    Nat.card (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker = p :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
    rw [AddMonoidHom.mem_ker, RingHom.mem_ker, AddMonoidHom.coe_ofClass])).trans
    (ZMod.natCard_ker_castHom (p ^ m) (pow_succ' p m).symm (pow_ne_zero m (NeZero.ne p)))

/-- For a vector `g` modulo `p ^ (m + 1)` whose reduction modulo `p ^ m` has capped valuation
`δ < m`, the values of `u ↦ p ^ (m - δ) Σᵢ gᵢ uᵢ` are exactly the multiples of `p ^ m`. -/
private theorem range_mulLeft_dotProduct_eq_ker_red [hp : Fact p.Prime] (hδ : δ < m)
    {g : σ → ZMod (p ^ (m + 1))} (hg : ZMod.cappedValuation (red p m ∘ g) = δ) :
    ((AddMonoidHom.mulLeft ((p : ZMod (p ^ (m + 1))) ^ (m - δ))).comp
      (dotProductBilin ℤ ℤ g).toAddMonoidHom).range =
      (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker := by
  classical
  set φ := (AddMonoidHom.mulLeft ((p : ZMod (p ^ (m + 1))) ^ (m - δ))).comp
    (dotProductBilin ℤ ℤ g).toAddMonoidHom
  obtain ⟨hgdvd, j, hj⟩ := (ZMod.cappedValuation_eq_iff_natCast_pow_dvd_of_lt _ hδ).mp hg
  -- The range lies in the kernel, since `p ^ δ` divides every `gᵢ`.
  have hle : φ.range ≤
      (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw⟩ : (p : ZMod (p ^ (m + 1))) ^ δ ∣ ∑ i, g i * u i :=
      dvd_sum fun i _ ↦ dvd_mul_of_dvd_left
        ((ZMod.natCast_pow_dvd_castHom_iff hδ.le m.le_succ _).mp (hgdvd i)) _
    simp [-ZMod.castHom_apply, φ, dotProduct, hw, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hδ.le,
      ZMod.natCast_pow_eq_zero_of_le p le_rfl]
  -- The range is nonzero: the value at the basis vector `eⱼ` is `p ^ (m - δ) gⱼ ≠ 0`.
  have hne : φ.range ≠ ⊥ := by
    intro hbot
    have h0 : (p : ZMod (p ^ (m + 1))) ^ (m - δ) * g j = 0 := by
      have hmem : φ (Pi.single j 1) ∈ φ.range := ⟨_, rfl⟩
      rw [hbot, AddSubgroup.mem_bot] at hmem
      simpa [φ] using hmem
    refine hj ((ZMod.natCast_pow_dvd_castHom_iff hδ m.le_succ _).mpr ?_)
    rw [← ZMod.natCast_zmod_val (g j), ← Nat.cast_pow, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h0
    have h1 : p ^ (m - δ) * p ^ (δ + 1) ∣ p ^ (m - δ) * (g j).val := by
      rwa [← pow_add, show m - δ + (δ + 1) = m + 1 by omega]
    rw [← Nat.cast_pow, ZMod.natCast_dvd_iff_dvd_val (pow_dvd_pow p (by omega))]
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity [hp.out.pos]) h1
  -- A nonzero subgroup of the kernel, a group of prime order `p`, is all of it.
  refine AddSubgroup.eq_of_le_of_card_ge hle ?_
  have hdvd := AddSubgroup.card_dvd_of_le hle
  rw [natCard_ker_red] at hdvd ⊢
  rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | h1
  · exact absurd (AddSubgroup.card_eq_one.mp h1) hne
  · exact h1.ge

/-- The linear form `u ↦ p ^ (m - δ) Σᵢ gᵢ uᵢ` modulo `p ^ (m + 1)`, for a vector `g` whose
reduction modulo `p ^ m` has capped valuation `δ < m`, takes each multiple of `p ^ m` exactly
`p ^ ((m + 1) #σ - 1)` times. -/
private theorem card_filter_mul_sum_eq [DecidableEq σ] [Fact p.Prime] (hδ : δ < m)
    {g : σ → ZMod (p ^ (m + 1))} (hg : ZMod.cappedValuation (red p m ∘ g) = δ)
    {y : ZMod (p ^ (m + 1))} (hy : red p m y = 0) :
    p * #{u : σ → ZMod (p ^ (m + 1)) | (p : ZMod (p ^ (m + 1))) ^ (m - δ) * ∑ i, g i * u i = y} =
      p ^ ((m + 1) * Fintype.card σ) := by
  set φ := (AddMonoidHom.mulLeft ((p : ZMod (p ^ (m + 1))) ^ (m - δ))).comp
    (dotProductBilin ℤ ℤ g).toAddMonoidHom
  have hrange := range_mulLeft_dotProduct_eq_ker_red hδ hg
  -- Each fiber of `φ` over a point of its range is a copy of its kernel, of index `p`.
  obtain ⟨u₀, hu₀⟩ : y ∈ φ.range := hrange ▸ AddMonoidHom.mem_ker.mpr hy
  have hidx := AddSubgroup.index_mul_card φ.ker
  rw [AddSubgroup.index_ker, hrange, natCard_ker_red, ← φ.card_fiber_eq_card_ker hu₀] at hidx
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, φ, dotProduct, ← pow_mul] using hidx

/-- Above a point of `R_δ(p ^ m, A; p ^ ℓ)`, a proportion `1 / p` of the translations by multiples
of `p ^ (m - δ)` solve `F = A'` modulo `p ^ (m + 1)`, for every `A' ≡ A` modulo `p ^ m`. -/
private theorem card_filter_aeval_add_smul_eq [DecidableEq σ] [Fact p.Prime] {F : MvPolynomial σ ℤ}
    {A A' : ℤ} {a : σ → ℤ} (hδ : 2 * δ < m) (hA : (A' : ZMod (p ^ m)) = A)
    {T : σ → ZMod (p ^ (m + 1))} (hT : red p m ∘ T ∈ gradientValuationSolutions p m F A δ a ℓ) :
    p * #{u : σ → ZMod (p ^ (m + 1)) |
        aeval (T + (p : ZMod (p ^ (m + 1))) ^ (m - δ) • u) F = A'} =
      Fintype.card (σ → ZMod (p ^ (m + 1))) := by
  obtain ⟨hF, hgrad, -⟩ := mem_gradientValuationSolutions.mp hT
  have hred : ZMod.cappedValuation (red p m ∘ fun i ↦ aeval T (pderiv i F)) = δ := by
    rwa [← aeval_pderiv_red_comp]
  have hy : red p m (A' - aeval T F) = 0 := by
    rw [map_sub, ← aeval_ringHom_comp, hF, map_intCast, hA, sub_self]
  rw [Fintype.card_fun, ZMod.card, ← pow_mul, ← card_filter_mul_sum_eq (by omega) hred hy]
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and,
    aeval_add_smul_eq F (show m + 1 ≤ 2 * (m - δ) by omega), eq_sub_iff_add_eq']

/-- **Hensel lifting at a fixed gradient valuation.** Let `p` be prime, `2δ < m` and `ℓ + δ ≤ m`.
Then for every `k ∈ ℤ`,
`p · #R_δ(p ^ (m + 1), A + k p ^ m; p ^ ℓ) = p ^ #σ · #R_δ(p ^ m, A; p ^ ℓ)`.
For nonempty `σ` this is the statement that `#R_δ(p ^ m, A; p ^ ℓ) / p ^ (m (#σ - 1))` does not
change from `m` to `m + 1`. -/
theorem card_gradientValuationSolutions_succ [Fact p.Prime] (F : MvPolynomial σ ℤ) (A k : ℤ)
    (a : σ → ℤ) (hδ : 2 * δ < m) (hℓ : ℓ + δ ≤ m) :
    p * #(gradientValuationSolutions p (m + 1) F (A + k * p ^ m) δ a ℓ) =
      p ^ Fintype.card σ * #(gradientValuationSolutions p m F A δ a ℓ) := by
  classical
  set A' := A + k * (p : ℤ) ^ m
  set c := (p : ZMod (p ^ (m + 1))) ^ (m - δ)
  set B : Finset (σ → ZMod (p ^ (m + 1))) :=
    {T | red p m ∘ T ∈ gradientValuationSolutions p m F A δ a ℓ}
  have hA : (A' : ZMod (p ^ m)) = A := by
    simp [A', ZMod.natCast_pow_eq_zero_of_le p le_rfl]
  -- Membership at level `m + 1` is membership of the reduction plus the equation `F = A'`.
  have hS' : gradientValuationSolutions p (m + 1) F A' δ a ℓ =
      B.filter fun T ↦ aeval T F = (A' : ZMod (p ^ (m + 1))) := by
    ext T
    simp only [mem_filter, B, mem_univ, true_and]
    exact mem_gradientValuationSolutions_succ_iff (by omega) (by omega) hA T
  -- `B` is stable under translation by multiples of `p ^ (m - δ)`.
  have hB (u : σ → ZMod (p ^ (m + 1))) (T) (hT : T ∈ B) : T + c • u ∈ B := by
    simp only [B, mem_filter, mem_univ, true_and] at hT ⊢
    convert add_smul_mem_gradientValuationSolutions hδ hℓ hT (red p m ∘ u) using 1
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, map_add,
      map_mul, map_pow, map_natCast]
  -- Translating by `c • u` permutes the solutions in `B`.
  have htrans (u : σ → ZMod (p ^ (m + 1))) :
      #(B.filter fun T ↦ aeval (T + c • u) F = (A' : ZMod (p ^ (m + 1)))) =
        #(gradientValuationSolutions p (m + 1) F A' δ a ℓ) := by
    rw [hS']
    exact card_filter_add_right_eq (fun T ↦ ⟨fun hT ↦ by simpa using hB (-u) _ hT, hB u T⟩)
      fun T ↦ aeval T F = (A' : ZMod (p ^ (m + 1)))
  -- Double counting the pairs `(T, u)` with `T ∈ B` and `F(T + c • u) = A'`.
  set V := Fintype.card (σ → ZMod (p ^ (m + 1)))
  have hcount : V * (p * #(gradientValuationSolutions p (m + 1) F A' δ a ℓ)) = V * #B := by
    calc V * (p * #(gradientValuationSolutions p (m + 1) F A' δ a ℓ))
        = (∑ u : σ → ZMod (p ^ (m + 1)),
            #(B.filter fun T ↦ aeval (T + c • u) F = (A' : ZMod (p ^ (m + 1))))) * p := by
          simp only [htrans, sum_const, card_univ, smul_eq_mul, V]
          ring
      _ = (∑ T ∈ B, #{u : σ → ZMod (p ^ (m + 1)) | aeval (T + c • u) F = A'}) * p := by
          simp only [card_filter]
          rw [sum_comm]
      _ = V * #B := by
          rw [sum_mul, sum_congr rfl fun T hT ↦ by
            rw [mul_comm, card_filter_aeval_add_smul_eq hδ hA (by simpa [B] using hT)],
            sum_const, smul_eq_mul, mul_comm]
  rw [Nat.eq_of_mul_eq_mul_left Fintype.card_pos hcount,
    ZMod.card_filter_castHom_comp_mem (m := p) (p ^ m) (pow_succ' p m).symm]

end Lift

/-- **Hensel lifting at a fixed gradient valuation, iterated.** For `p` prime, `2δ < m` and
`ℓ + δ ≤ m`, `p ^ j · #R_δ(p ^ (m + j), A; p ^ ℓ) = p ^ (j #σ) · #R_δ(p ^ m, A; p ^ ℓ)`. -/
theorem pow_mul_card_gradientValuationSolutions_add [Fact p.Prime] (F : MvPolynomial σ ℤ)
    (A : ℤ) (a : σ → ℤ) (hδ : 2 * δ < m) (hℓ : ℓ + δ ≤ m) (j : ℕ) :
    p ^ j * #(gradientValuationSolutions p (m + j) F A δ a ℓ) =
      p ^ (j * Fintype.card σ) * #(gradientValuationSolutions p m F A δ a ℓ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := card_gradientValuationSolutions_succ (p := p) (m := m + j) (δ := δ) (ℓ := ℓ) F A 0 a
      (by omega) (by omega)
    rw [zero_mul, add_zero] at h
    calc p ^ (j + 1) * #(gradientValuationSolutions p (m + (j + 1)) F A δ a ℓ)
        = p ^ j * (p * #(gradientValuationSolutions p (m + j + 1) F A δ a ℓ)) := by
          rw [← add_assoc, pow_succ, mul_assoc]
      _ = p ^ Fintype.card σ * (p ^ j * #(gradientValuationSolutions p (m + j) F A δ a ℓ)) := by
          rw [h, mul_left_comm]
      _ = p ^ ((j + 1) * Fintype.card σ) * #(gradientValuationSolutions p m F A δ a ℓ) := by
          rw [ih]
          ring

/-- **Residues near a zero of exact gradient valuation.** Let `x ∈ ℤ^σ` be such that `p ^ e`
divides every partial derivative `∂F/∂tᵢ(x)` but `p ^ (e + 1)` does not divide one of them. If
`e < M`, every residue modulo `p ^ M` congruent to `x` modulo `p ^ (e + 1)` has gradient of capped
valuation `e`, so `R_e(p ^ M, A; p ^ (e + 1))` consists of all solutions of `F = A` congruent to `x`
modulo `p ^ (e + 1)`. Combined with `FormDensity.pow_mul_card_gradientValuationSolutions_add`, the
number of these solutions divided by `p ^ (M (#σ - 1))` is the same for all `M ≥ 2e + 1`. -/
theorem mem_gradientValuationSolutions_iff_of_dvd_of_not_dvd [NeZero p] {F : MvPolynomial σ ℤ}
    {x : σ → ℤ} {e M : ℕ} (he : e < M) (hdvd : ∀ i, (p : ℤ) ^ e ∣ eval x (pderiv i F))
    (hndvd : ∃ i, ¬ (p : ℤ) ^ (e + 1) ∣ eval x (pderiv i F)) {A : ℤ} {b : σ → ZMod (p ^ M)} :
    b ∈ gradientValuationSolutions p M F A e x (e + 1) ↔
      (∀ i, (p : ZMod (p ^ M)) ^ (e + 1) ∣ b i - x i) ∧ aeval b F = A := by
  set X : σ → ZMod (p ^ M) := fun j ↦ (x j : ZMod (p ^ M))
  -- The gradient at the residue of `x` has capped valuation exactly `e`.
  have hx : ZMod.cappedValuation (fun i ↦ aeval X (pderiv i F)) = e := by
    simp only [X, aeval_intCast_eq_intCast_eval,
      ZMod.cappedValuation_eq_iff_natCast_pow_dvd_of_lt _ he,
      ZMod.natCast_pow_dvd_intCast_iff he.le,
      ZMod.natCast_pow_dvd_intCast_iff (Nat.succ_le_of_lt he)]
    exact ⟨hdvd, hndvd⟩
  rw [mem_gradientValuationSolutions]
  constructor
  · rintro ⟨hF, -, hb⟩
    exact ⟨hb, hF⟩
  · rintro ⟨hb, hF⟩
    refine ⟨hF, ?_, hb⟩
    -- Moving from `x` to `b` is a multiple of `p ^ (e + 1)`, beyond the gradient valuation `e`.
    rw [cappedValuation_aeval_pderiv_eq_of_dvd_sub (hx.trans_lt e.lt_succ_self) hb, hx]

open scoped Classical in
/-- The residues modulo `p ^ M` congruent to a given vector `y` modulo `p ^ k`, for `k ≤ M`, number
`p ^ ((M - k) #σ)`. -/
private theorem card_filter_forall_natCast_pow_dvd_sub [NeZero p] {M k : ℕ}
    (hk : k ≤ M) (y : σ → ZMod (p ^ M)) :
    #{b : σ → ZMod (p ^ M) | ∀ i, (p : ZMod (p ^ M)) ^ k ∣ b i - y i} =
      p ^ ((M - k) * Fintype.card σ) := by
  have h : p ^ (M - k) * p ^ k = p ^ M := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hcard := ZMod.card_filter_castHom_comp_mem (ι := σ) (p ^ k) h
    {ZMod.castHom (Dvd.intro_left _ h) (ZMod (p ^ k)) ∘ y}
  rw [card_singleton, mul_one, ← pow_mul] at hcard
  rw [← hcard]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff, Function.comp_apply]
  refine forall_congr' fun i ↦ ?_
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ZMod.ker_castHom_eq_span,
    Ideal.mem_span_singleton, Nat.cast_pow]

open scoped Classical in
/-- Up to level `2e + 1`, every residue congruent modulo `p ^ (e + 1)` to an integral zero `x` of
`F` modulo `p ^ M`, whose gradient has `p`-adic valuation exactly `e`, is again a zero of `F`: the
linear term of the Taylor expansion is divisible by `p ^ (2e + 1)`. -/
private theorem gradientValuationSolutions_eq_filter_of_le_two_mul_add_one [NeZero p]
    {F : MvPolynomial σ ℤ} {x : σ → ℤ} {e M : ℕ} (he : e < M) (hM : M ≤ 2 * e + 1)
    (hdvd : ∀ i, (p : ℤ) ^ e ∣ eval x (pderiv i F))
    (hndvd : ∃ i, ¬ (p : ℤ) ^ (e + 1) ∣ eval x (pderiv i F)) (hF : (p : ℤ) ^ M ∣ eval x F) :
    gradientValuationSolutions p M F 0 e x (e + 1) =
      ({b : σ → ZMod (p ^ M) | ∀ i, (p : ZMod (p ^ M)) ^ (e + 1) ∣ b i - x i} :
        Finset (σ → ZMod (p ^ M))) := by
  ext b
  rw [mem_gradientValuationSolutions_iff_of_dvd_of_not_dvd he hdvd hndvd, mem_filter]
  simp only [mem_univ, true_and, and_iff_left_iff_imp]
  intro hb
  choose u hu using hb
  set X : σ → ZMod (p ^ M) := fun j ↦ (x j : ZMod (p ^ M))
  have hbX : b = X + (p : ZMod (p ^ M)) ^ (e + 1) • u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X, ← hu i, add_sub_cancel]
  have hsq : ((p : ZMod (p ^ M)) ^ (e + 1)) ^ 2 = 0 := by
    rw [← pow_mul, ZMod.natCast_pow_eq_zero_of_le p (by omega)]
  -- The linear term is divisible by `p ^ (e + 1) * p ^ e`, which vanishes modulo `p ^ M`.
  obtain ⟨w, hw⟩ : (p : ZMod (p ^ M)) ^ e ∣ ∑ i, aeval X (pderiv i F) * u i :=
    dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (by
      rw [aeval_intCast_eq_intCast_eval, ZMod.natCast_pow_dvd_intCast_iff he.le]
      exact hdvd i) _
  have hX : aeval X F = 0 := by
    rw [aeval_intCast_eq_intCast_eval, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hF
  rw [hbX, aeval_add_smul_of_sq_eq_zero F hsq, hX, hw, ← mul_assoc, ← pow_add,
    ZMod.natCast_pow_eq_zero_of_le p (by omega), zero_mul, zero_add, Int.cast_zero]

/-- **Solutions near a zero of exact gradient valuation.** Let `p` be prime and `x ∈ ℤ^σ` a zero of
`F` modulo `p ^ M` such that `p ^ e` divides every partial derivative `∂F/∂tᵢ(x)` but `p ^ (e + 1)`
does not divide one of them, with `e < M`. Then the solutions of `F ≡ 0 mod p ^ M` congruent to `x`
modulo `p ^ (e + 1)` number at least `p ^ ((M - e - 1)(#σ - 1))`, in the form
`p ^ (M (#σ - 1)) ≤ p ^ ((e + 1)(#σ - 1)) · #R_e(p ^ M, 0; p ^ (e + 1))`.

Up to level `2e + 1` all residues congruent to `x` modulo `p ^ (e + 1)` are solutions; beyond it
the normalized count is constant by `FormDensity.pow_mul_card_gradientValuationSolutions_add`. -/
theorem pow_le_pow_mul_card_gradientValuationSolutions [hp : Fact p.Prime] {F : MvPolynomial σ ℤ}
    {x : σ → ℤ} {e M : ℕ} (he : e < M) (hdvd : ∀ i, (p : ℤ) ^ e ∣ eval x (pderiv i F))
    (hndvd : ∃ i, ¬ (p : ℤ) ^ (e + 1) ∣ eval x (pderiv i F)) (hF : (p : ℤ) ^ M ∣ eval x F) :
    p ^ (M * (Fintype.card σ - 1)) ≤
      p ^ ((e + 1) * (Fintype.card σ - 1)) * #(gradientValuationSolutions p M F 0 e x (e + 1)) := by
  classical
  have hp0 : 0 < p := hp.out.pos
  have : Nonempty σ := ⟨hndvd.choose⟩
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card σ = s + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hs, Nat.add_sub_cancel]
  -- Up to level `2e + 1`, the solutions are all residues congruent to `x` modulo `p ^ (e + 1)`.
  have base {M' : ℕ} (he' : e < M') (hM' : M' ≤ 2 * e + 1) (hF' : (p : ℤ) ^ M' ∣ eval x F) :
      p ^ (M' * s) ≤ p ^ ((e + 1) * s) * #(gradientValuationSolutions p M' F 0 e x (e + 1)) := by
    rw [gradientValuationSolutions_eq_filter_of_le_two_mul_add_one he' hM' hdvd hndvd hF',
      card_filter_forall_natCast_pow_dvd_sub he', hs, ← pow_add]
    refine Nat.pow_le_pow_right hp0 ?_
    obtain ⟨t, rfl⟩ : ∃ t, M' = e + 1 + t := ⟨M' - (e + 1), by omega⟩
    rw [Nat.add_sub_cancel_left]
    nlinarith
  rcases le_or_gt M (2 * e + 1) with hM | hM
  · exact base he hM hF
  -- Beyond level `2e + 1`, lift the count from level `2e + 1` by Hensel's lemma.
  obtain ⟨j, rfl⟩ : ∃ j, M = 2 * e + 1 + j := ⟨M - (2 * e + 1), by omega⟩
  have hH := pow_mul_card_gradientValuationSolutions_add (p := p) (δ := e) (ℓ := e + 1)
    (m := 2 * e + 1) F 0 x (by omega) (by omega) j
  have hb := base (M' := 2 * e + 1) (by omega) le_rfl
    ((pow_dvd_pow _ (Nat.le_add_right _ j)).trans hF)
  rw [hs] at hH
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp0 j)
  calc p ^ j * p ^ ((2 * e + 1 + j) * s)
      = p ^ (j * (s + 1)) * p ^ ((2 * e + 1) * s) := by
        rw [← pow_add, ← pow_add]
        ring_nf
    _ ≤ p ^ (j * (s + 1)) * (p ^ ((e + 1) * s) *
          #(gradientValuationSolutions p (2 * e + 1) F 0 e x (e + 1))) :=
        Nat.mul_le_mul_left _ hb
    _ = p ^ j * (p ^ ((e + 1) * s) *
          #(gradientValuationSolutions p (2 * e + 1 + j) F 0 e x (e + 1))) := by
        rw [mul_left_comm (p ^ j), hH, mul_left_comm]

end TauCeti.FormDensity
