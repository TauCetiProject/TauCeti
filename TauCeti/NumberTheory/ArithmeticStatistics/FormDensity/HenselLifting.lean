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
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Ideal
import TauCeti.Data.ZMod.MulCastHom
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
`FormDensity.pow_mul_card_gradientValuationSolutions_add`). For `δ = 0` this is the classical
statement that every nonsingular solution modulo `p ^ m` has `p ^ (s - 1)` lifts modulo
`p ^ (m + 1)`.

The hypothesis `m ≥ 2δ + 1` cannot be dropped: for odd `p`, `F = t²` and `δ = 1` there are `p - 1`
solutions modulo `p ^ 2` and none modulo `p ^ 3`.

In the form used for local densities of hypersurfaces, `F` has a zero `x ∈ ℤ^σ` whose gradient has
`p`-adic valuation exactly `e`. Then every residue congruent to `x` modulo `p ^ (e + 1)` has
gradient valuation `e` again, so `R_e(p ^ M, A; p ^ (e + 1))` with centre `x` is the set of all
solutions of `F ≡ A` congruent to `x` modulo `p ^ (e + 1)`
(`FormDensity.mem_gradientValuationSolutions_iff_of_dvd_of_not_dvd`), and their number divided by
`p ^ (M (s - 1))` is the same at every level `M ≥ 2e + 1`.

## References

* T. D. Browning, L. Matthiesen, *Norm forms for arbitrary number fields as products of linear
  polynomials*, arXiv:1307.7641v4, Lemma 3.3.
* T. Browning, P. Le Boudec, W. Sawin, *The Hasse principle for random Fano hypersurfaces*,
  arXiv:2006.02356v1, proof of Lemma 5.7.
-/

public section

open Finset MvPolynomial

namespace TauCeti.FormDensity

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p m δ ℓ : ℕ}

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

omit [DecidableEq σ] in
/-- First-order Taylor expansion of an integer polynomial along `t + d • u`, with an error
divisible by `d * d`. -/
private theorem mul_dvd_aeval_add_smul_sub {R : Type*} [CommRing R] (F : MvPolynomial σ ℤ)
    (t u : σ → R) (d : R) :
    d * d ∣ aeval (t + d • u) F - aeval t F - d * ∑ i, aeval t (pderiv i F) * u i := by
  have h := mul_dvd_aeval_sub_aeval_sub_sum_pderiv F (d := d) (e := d) (t := t) (x := t)
    (x' := t + d • u) (fun i ↦ by simp) dvd_rfl (fun i ↦ by simp)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at h
  convert h using 2
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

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
  · -- The Taylor error and the linear term both vanish modulo `p ^ m`.
    have hdd : d * d = 0 := by
      rw [← pow_add]
      exact ZMod.natCast_pow_eq_zero_of_le p (by omega)
    have hlin : d * ∑ i, aeval t (pderiv i F) * u i = 0 := by
      obtain ⟨w, hw⟩ : (p : ZMod (p ^ m)) ^ δ ∣ ∑ i, aeval t (pderiv i F) * u i :=
        dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hgdvd i) _
      rw [hw, ← mul_assoc, ← pow_add, ZMod.natCast_pow_eq_zero_of_le p (by omega), zero_mul]
    have h := mul_dvd_aeval_add_smul_sub F t u d
    rw [hdd, zero_dvd_iff, hlin, sub_zero, sub_eq_zero] at h
    rw [h, hF]
  · -- The gradient moves by a multiple of `p ^ (m - δ)`, beyond its valuation `δ`.
    have hsplit : (fun i ↦ aeval (t + d • u) (pderiv i F)) =
        (fun i ↦ aeval t (pderiv i F)) +
          fun i ↦ aeval (t + d • u) (pderiv i F) - aeval t (pderiv i F) := by
      funext i
      simp
    rw [hsplit, ZMod.cappedValuation_add_of_lt (e := m - δ) (by omega)
      fun i ↦ Ideal.mem_span_singleton.mp <| aeval_sub_aeval_mem (pderiv i F) fun j ↦
        Ideal.mem_span_singleton.mpr (by simp [d]), hgrad]
  · have hsub : (t + d • u) i - a i = (t i - a i) + d * u i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    exact dvd_add (hcong i) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

section Lift

/-- The reduction from `ZMod (p ^ (m + 1))` to `ZMod (p ^ m)`. -/
private noncomputable abbrev red (p m : ℕ) : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p ^ m))

/-- A residue modulo `p ^ (m + 1)` lies in `R_δ(p ^ (m + 1), A'; p ^ ℓ)` exactly when its reduction
lies in `R_δ(p ^ m, A; p ^ ℓ)` and it solves `F = A'`, provided `A' ≡ A` and `δ < m`, `ℓ ≤ m`. -/
private theorem mem_gradientValuationSolutions_succ_iff [NeZero p] {F : MvPolynomial σ ℤ} {A A' : ℤ}
    {a : σ → ℤ} (hδ : δ < m) (hℓ : ℓ ≤ m) (hA : (A' : ZMod (p ^ m)) = A)
    (T : σ → ZMod (p ^ (m + 1))) :
    T ∈ gradientValuationSolutions p (m + 1) F A' δ a ℓ ↔
      red p m ∘ T ∈ gradientValuationSolutions p m F A δ a ℓ ∧ aeval T F = A' := by
  have hgrad : (fun i ↦ aeval (red p m ∘ T) (pderiv i F)) =
      red p m ∘ fun i ↦ aeval T (pderiv i F) := by
    funext i
    exact (comp_aeval_apply T (red p m).toIntAlgHom _).symm
  have hcong (i : σ) : (p : ZMod (p ^ m)) ^ ℓ ∣ (red p m ∘ T) i - a i ↔
      (p : ZMod (p ^ (m + 1))) ^ ℓ ∣ T i - a i := by
    have h := ZMod.natCast_dvd_castHom_iff (pow_dvd_pow p hℓ) (pow_dvd_pow p m.le_succ)
      (T i - a i)
    simpa only [red, Function.comp_apply, Nat.cast_pow, map_sub, map_intCast] using h
  simp only [mem_gradientValuationSolutions, hgrad, hcong]
  have hF : aeval (red p m ∘ T) F = red p m (aeval T F) :=
    (comp_aeval_apply T (red p m).toIntAlgHom F).symm
  rw [red, ZMod.cappedValuation_castHom_comp m.le_succ, ← red, hF]
  constructor
  · rintro ⟨hF, hv, hc⟩
    exact ⟨⟨by rw [hF, map_intCast, hA], by omega, hc⟩, hF⟩
  · rintro ⟨⟨-, hv, hc⟩, hF⟩
    exact ⟨hF, by omega, hc⟩

/-- Each residue vector modulo `p ^ m` has `p ^ #σ` lifts modulo `p ^ (m + 1)`. -/
private theorem card_filter_red_comp_mem [NeZero p] (X : Finset (σ → ZMod (p ^ m))) :
    #{T : σ → ZMod (p ^ (m + 1)) | red p m ∘ T ∈ X} = p ^ Fintype.card σ * #X := by
  set ρ := (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).compLeft σ
  have hρ : Function.Surjective ρ :=
    (ZMod.castHom_surjective (pow_dvd_pow p m.le_succ)).comp_left
  -- The kernel of the reduction of vectors has `p ^ #σ` elements.
  have hker : Nat.card ρ.ker = p ^ Fintype.card σ := by
    have h := AddSubgroup.index_mul_card ρ.ker
    have hV : p ^ ((m + 1) * Fintype.card σ) = p ^ (m * Fintype.card σ) * p ^ Fintype.card σ := by
      rw [Nat.succ_mul, pow_add]
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hρ, AddSubgroup.card_top,
      Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card (α := σ),
      ← pow_mul, ← pow_mul, hV] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _) h
  have h := ρ.natCard_preimage_of_surjective hρ X
  have hpre : ρ ⁻¹' (X : Set (σ → ZMod (p ^ m))) =
      ((({T | red p m ∘ T ∈ X} : Finset (σ → ZMod (p ^ (m + 1))))) : Set _) := by
    ext T
    simp only [Set.mem_preimage, mem_coe, mem_filter, mem_univ, true_and]
    -- `ρ T` is `red p m ∘ T` by the definition of `AddMonoidHom.compLeft`.
    exact Iff.rfl
  rw [hpre, hker, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset] at h
  rw [h, mul_comm]

/-- The kernel of the reduction `ZMod (p ^ (m + 1)) → ZMod (p ^ m)` has `p` elements. -/
private theorem natCard_ker_red [NeZero p] :
    Nat.card (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker = p :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans
    (ZMod.natCard_ker_castHom (p ^ m) (pow_succ' p m).symm (pow_ne_zero m (NeZero.ne p)))

/-- The additive map `u ↦ c Σᵢ gᵢ uᵢ`. -/
private noncomputable def mulSum {R : Type*} [CommRing R] (c : R) (g : σ → R) : (σ → R) →+ R :=
  AddMonoidHom.mk' (fun u ↦ c * ∑ i, g i * u i) fun u v ↦ by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]

omit [DecidableEq σ] in
private theorem mulSum_apply {R : Type*} [CommRing R] (c : R) (g u : σ → R) :
    mulSum c g u = c * ∑ i, g i * u i :=
  (rfl)

omit [DecidableEq σ] in
/-- For a vector `g` modulo `p ^ (m + 1)` whose reduction modulo `p ^ m` has capped valuation
`δ < m`, the values of `u ↦ p ^ (m - δ) Σᵢ gᵢ uᵢ` are exactly the multiples of `p ^ m`. -/
private theorem range_mulSum_eq_ker_red [hp : Fact p.Prime] (hδ : δ < m)
    {g : σ → ZMod (p ^ (m + 1))} (hg : ZMod.cappedValuation (red p m ∘ g) = δ) :
    (mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g).range =
      (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker := by
  classical
  have hdiv (k : ℕ) (hk : k ≤ m) (x : ZMod (p ^ (m + 1))) :
      (p : ZMod (p ^ m)) ^ k ∣ red p m x ↔ (p : ZMod (p ^ (m + 1))) ^ k ∣ x := by
    simpa only [Nat.cast_pow] using
      ZMod.natCast_dvd_castHom_iff (pow_dvd_pow p hk) (pow_dvd_pow p m.le_succ) x
  obtain ⟨hgdvd, j, hj⟩ := (ZMod.cappedValuation_eq_iff_natCast_pow_dvd_of_lt _ hδ).mp hg
  -- The range lies in the kernel, since `p ^ δ` divides every `gᵢ`.
  have hle : (mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g).range ≤
      (red p m : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m)).ker := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw⟩ : (p : ZMod (p ^ (m + 1))) ^ δ ∣ ∑ i, g i * u i :=
      dvd_sum fun i _ ↦ dvd_mul_of_dvd_left ((hdiv δ hδ.le _).mp (hgdvd i)) _
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, mulSum_apply, hw,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hδ.le, map_mul, map_pow, map_natCast,
      ZMod.natCast_pow_eq_zero_of_le p le_rfl, zero_mul]
  -- The range is nonzero: the value at the basis vector `eⱼ` is `p ^ (m - δ) gⱼ ≠ 0`.
  have hne : (mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g).range ≠ ⊥ := by
    intro hbot
    have h0 : (p : ZMod (p ^ (m + 1))) ^ (m - δ) * g j = 0 := by
      have hmem : mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g (Pi.single j 1) ∈
          (mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g).range := ⟨_, rfl⟩
      rw [hbot, AddSubgroup.mem_bot] at hmem
      simpa [mulSum_apply, Pi.single_apply] using hmem
    refine hj ((hdiv (δ + 1) hδ _).mpr ?_)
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
private theorem card_filter_mul_sum_eq [Fact p.Prime] (hδ : δ < m)
    {g : σ → ZMod (p ^ (m + 1))} (hg : ZMod.cappedValuation (red p m ∘ g) = δ)
    {y : ZMod (p ^ (m + 1))} (hy : red p m y = 0) :
    p * #{u : σ → ZMod (p ^ (m + 1)) | (p : ZMod (p ^ (m + 1))) ^ (m - δ) * ∑ i, g i * u i = y} =
      p ^ ((m + 1) * Fintype.card σ) := by
  set φ := mulSum ((p : ZMod (p ^ (m + 1))) ^ (m - δ)) g
  have hrange := range_mulSum_eq_ker_red hδ hg
  -- Each fiber of `φ` over a point of its range is a copy of its kernel, of index `p`.
  obtain ⟨u₀, hu₀⟩ : y ∈ φ.range := hrange ▸ AddMonoidHom.mem_ker.mpr hy
  have hidx := AddSubgroup.index_mul_card φ.ker
  rw [AddSubgroup.index_ker, hrange, natCard_ker_red, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := σ), ← pow_mul] at hidx
  rw [← hidx, ← φ.card_fiber_eq_card_ker hu₀, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [φ, mulSum_apply]

omit [DecidableEq σ] in
/-- Over solutions whose reduction lies in `R_δ(p ^ m, A; p ^ ℓ)`, the value of `F` is affine along
translations by multiples of `p ^ (m - δ)` modulo `p ^ (m + 1)`, when `2δ < m`. -/
private theorem aeval_add_smul_eq (F : MvPolynomial σ ℤ) (hδ : 2 * δ < m)
    (T u : σ → ZMod (p ^ (m + 1))) :
    aeval (T + (p : ZMod (p ^ (m + 1))) ^ (m - δ) • u) F =
      aeval T F + (p : ZMod (p ^ (m + 1))) ^ (m - δ) * ∑ i, aeval T (pderiv i F) * u i := by
  have h := mul_dvd_aeval_add_smul_sub F T u ((p : ZMod (p ^ (m + 1))) ^ (m - δ))
  rw [← pow_add, ZMod.natCast_pow_eq_zero_of_le p (by omega), zero_dvd_iff, sub_sub,
    sub_eq_zero] at h
  exact h

/-- Above a point of `R_δ(p ^ m, A; p ^ ℓ)`, a proportion `1 / p` of the translations by multiples
of `p ^ (m - δ)` solve `F = A'` modulo `p ^ (m + 1)`, for every `A' ≡ A` modulo `p ^ m`. -/
private theorem card_filter_aeval_add_smul_eq [Fact p.Prime] {F : MvPolynomial σ ℤ} {A A' : ℤ}
    {a : σ → ℤ} (hδ : 2 * δ < m) (hA : (A' : ZMod (p ^ m)) = A) {T : σ → ZMod (p ^ (m + 1))}
    (hT : red p m ∘ T ∈ gradientValuationSolutions p m F A δ a ℓ) :
    p * #{u : σ → ZMod (p ^ (m + 1)) |
        aeval (T + (p : ZMod (p ^ (m + 1))) ^ (m - δ) • u) F = A'} =
      Fintype.card (σ → ZMod (p ^ (m + 1))) := by
  obtain ⟨hF, hgrad, -⟩ := mem_gradientValuationSolutions.mp hT
  have hred : ZMod.cappedValuation (red p m ∘ fun i ↦ aeval T (pderiv i F)) = δ := by
    rw [← hgrad]
    congr 1
    funext i
    exact comp_aeval_apply T (red p m).toIntAlgHom _
  have hy : red p m (A' - aeval T F) = 0 := by
    have hTF : red p m (aeval T F) = aeval (red p m ∘ T) F :=
      comp_aeval_apply T (red p m).toIntAlgHom F
    rw [map_sub, hTF, hF, map_intCast, hA, sub_self]
  rw [Fintype.card_fun, ZMod.card, ← pow_mul, ← card_filter_mul_sum_eq (by omega) hred hy]
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and, aeval_add_smul_eq F hδ, eq_sub_iff_add_eq']

/-- Translating by a vector `v` under which `B` is stable in both directions does not change the
number of points of `B` satisfying a predicate. -/
private theorem card_filter_add_eq {G : Type*} [AddGroup G] {B : Finset G}
    {v : G} (hB : ∀ T ∈ B, T + v ∈ B ∧ T - v ∈ B) (P : G → Prop) [DecidablePred P] :
    #(B.filter fun T ↦ P (T + v)) = #(B.filter P) := by
  refine card_nbij' (· + v) (· - v) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨(hB T hT.1).1, hT.2⟩
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨(hB T hT.1).2, by rw [sub_add_cancel]; exact hT.2⟩
  · intro T _
    simp
  · intro T _
    simp

/-- **Hensel lifting at a fixed gradient valuation.** Let `p` be prime, `2δ < m` and `ℓ + δ ≤ m`.
Then for every `k ∈ ℤ`,
`p · #R_δ(p ^ (m + 1), A + k p ^ m; p ^ ℓ) = p ^ #σ · #R_δ(p ^ m, A; p ^ ℓ)`.
For nonempty `σ` this is the statement that `#R_δ(p ^ m, A; p ^ ℓ) / p ^ (m (#σ - 1))` does not
change from `m` to `m + 1`. -/
theorem card_gradientValuationSolutions_succ [Fact p.Prime] (F : MvPolynomial σ ℤ) (A k : ℤ)
    (a : σ → ℤ) (hδ : 2 * δ < m) (hℓ : ℓ + δ ≤ m) :
    p * #(gradientValuationSolutions p (m + 1) F (A + k * p ^ m) δ a ℓ) =
      p ^ Fintype.card σ * #(gradientValuationSolutions p m F A δ a ℓ) := by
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
    exact card_filter_add_eq
      (fun T hT ↦ ⟨hB u T hT, by simpa [sub_eq_add_neg] using hB (-u) T hT⟩)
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
  rw [Nat.eq_of_mul_eq_mul_left Fintype.card_pos hcount, card_filter_red_comp_mem]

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
  have hint {k : ℕ} (hk : k ≤ M) (z : ℤ) :
      (p : ZMod (p ^ M)) ^ k ∣ (z : ZMod (p ^ M)) ↔ (p : ℤ) ^ k ∣ z := by
    simpa only [Nat.cast_pow] using ZMod.natCast_dvd_intCast_iff (pow_dvd_pow p hk) z
  -- The gradient at the residue of `x` has capped valuation exactly `e`.
  have hx : ZMod.cappedValuation (fun i ↦ aeval X (pderiv i F)) = e := by
    have heval (i : σ) : aeval X (pderiv i F) = (eval x (pderiv i F) : ZMod (p ^ M)) := by
      rw [← coe_aeval_eq_eval, ← eq_intCast (Int.castRingHom (ZMod (p ^ M)))]
      exact (comp_aeval_apply x (Int.castRingHom (ZMod (p ^ M))).toIntAlgHom (pderiv i F)).symm
    simp only [heval, ZMod.cappedValuation_eq_iff_natCast_pow_dvd_of_lt _ he, hint he.le,
      hint (Nat.succ_le_of_lt he)]
    exact ⟨hdvd, hndvd⟩
  rw [mem_gradientValuationSolutions]
  constructor
  · rintro ⟨hF, -, hb⟩
    exact ⟨hb, hF⟩
  · rintro ⟨hb, hF⟩
    refine ⟨hF, ?_, hb⟩
    -- Moving from `x` to `b` changes the gradient by a multiple of `p ^ (e + 1)`.
    have hsplit : (fun i ↦ aeval b (pderiv i F)) = (fun i ↦ aeval X (pderiv i F)) +
        fun i ↦ aeval b (pderiv i F) - aeval X (pderiv i F) := by
      funext i
      simp
    rw [hsplit, ZMod.cappedValuation_add_of_lt (hx.trans_lt e.lt_succ_self)
      fun i ↦ Ideal.mem_span_singleton.mp <| aeval_sub_aeval_mem (pderiv i F) fun j ↦
        Ideal.mem_span_singleton.mpr (hb j), hx]

end TauCeti.FormDensity
