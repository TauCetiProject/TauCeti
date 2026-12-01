/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.RingTheory.Polynomial.Monic.Coprime
import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Local maximality of monic integer polynomials

Fix a prime `p`. A monic integer polynomial `f` is `p`-maximal when it lies in no ideal
`(p ^ 2, p * u, u ^ 2)` of `ℤ[X]` with `u` monic and irreducible modulo `p`. This is the
polynomial form of Dedekind's criterion: for `f` irreducible it says that `p` does not divide the
index of `ℤ[X]/(f)` in the ring of integers of the field it generates (Ash, Brakenhoff and
Zarrabi, Lemma 3.1). The condition only depends on `f` modulo `p ^ 2`, so it cuts out an open
compact subset of the monic polynomials over `ℤ_p`, whose Haar measure is the proportion of
`p`-maximal residues modulo `p ^ 2`.

The main theorem computes this proportion: for every `n ≥ 2` it is `1 - 1/p ^ 2`, independently of
`n`, and in degrees `0` and `1` it is `1`. These are the local factors of the density of monic
polynomials whose root ring is the maximal order (Bhargava, Shankar and Wang).

The count goes through a Dedekind-type criterion. Write the reduction of a lift `F` of `f` modulo
`p` as `e ^ 2 * d`, with `d` squarefree, choose integer lifts `E`, `D` of `e`, `d`, and write
`F = E ^ 2 * D + p * S`. Then `F` is `p`-maximal exactly when `e` is coprime to `S` modulo `p`
(`TauCeti.isPMaximal_sq_mul_add_C_mul_iff`). Writing a residue modulo `p ^ 2` as `a + p * b` with
`a`, `b` residues modulo `p`, the lifts of a fixed reduction `e ^ 2 * d` therefore contribute the
number of polynomials of degree `< n` coprime to `e`. Summing over the factorizations `e ^ 2 * d`
of the monic polynomials of degree `n` over `𝔽_p` reduces the count to the counts of coprime pairs
(`TauCeti.Polynomial.ncard_monicCoprimePairs`) and of squarefree polynomials
(`Polynomial.sum_pow_mul_ncard_monicSquarefreePolysOfDegree`) over `𝔽_p`. This replaces the
inclusion–exclusion over sets of irreducible factors in Ash, Brakenhoff and Zarrabi.

## Main definitions

* `TauCeti.IsPMaximal p f`: `f` lies in no ideal `(p ^ 2, p * u, u ^ 2)` with `u` monic and
  irreducible modulo `p`.
* `TauCeti.pMaximalProportion n p`: the proportion of tuples of `n` residues modulo `p ^ 2` whose
  monic polynomial, with the canonical lifts as lower coefficients, is `p`-maximal.

## Main results

* `TauCeti.isPMaximal_iff_of_map_eq`: `p`-maximality only depends on `f` modulo `p ^ 2`.
* `TauCeti.isPMaximal_of_not_dvd_discr`: a monic polynomial whose discriminant is prime to `p` is
  `p`-maximal.
* `TauCeti.isPMaximal_of_natDegree_le_one`: a monic polynomial of degree at most one is
  `p`-maximal.
* `TauCeti.isPMaximal_sq_mul_add_C_mul_iff`: the criterion `E ^ 2 * D + p * S` is `p`-maximal iff
  `E` and `S` are coprime modulo `p`, when `D` is squarefree modulo `p`.
* `TauCeti.pMaximalProportion_of_le_one`: in degrees `0` and `1` the proportion is `1`.
* `TauCeti.pMaximalProportion_eq_one_sub_one_div_sq`: for a prime `p` and `n ≥ 2` the proportion
  is `1 - 1/p ^ 2`.

## References

* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), Lemma 3.1, Corollary 3.2 and Proposition 3.5.
* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1.
-/

public section

open Polynomial

namespace TauCeti

/-- A polynomial `f ∈ ℤ[X]` is `p`-maximal when it lies in no ideal `(p ^ 2, p * u, u ^ 2)` with
`u` monic and irreducible modulo `p`. For `f` monic and irreducible, Dedekind's criterion
(`TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_index_iff`) identifies this with `p` not
dividing the index of `ℤ[X]/(f)` in the ring of integers of its fraction field. -/
def IsPMaximal (p : ℕ) (f : ℤ[X]) : Prop :=
  ∀ u : ℤ[X], u.Monic → Irreducible (u.map (Int.castRingHom (ZMod p))) →
    f ∉ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2}

/-- Unfolding `TauCeti.IsPMaximal`. -/
theorem isPMaximal_iff {p : ℕ} {f : ℤ[X]} :
    IsPMaximal p f ↔ ∀ u : ℤ[X], u.Monic → Irreducible (u.map (Int.castRingHom (ZMod p))) →
      f ∉ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} :=
  Iff.rfl

section Ideal

variable {p : ℕ} {u f : ℤ[X]}

/-- The elements of `(p ^ 2, p * u, u ^ 2)` are the combinations of its three generators. -/
private theorem mem_span_iff : f ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} ↔
    ∃ a b c : ℤ[X], a * C (p : ℤ) ^ 2 + b * (C (p : ℤ) * u) + c * u ^ 2 = f := by
  simp only [Ideal.span, Submodule.mem_span_triple, smul_eq_mul]

/-- Modulo `p`, an element of `(p ^ 2, p * u, u ^ 2)` is divisible by the square of `u`. -/
private theorem map_sq_dvd_map_of_mem (h : f ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2}) :
    u.map (Int.castRingHom (ZMod p)) ^ 2 ∣ f.map (Int.castRingHom (ZMod p)) := by
  obtain ⟨a, b, c, rfl⟩ := mem_span_iff.mp h
  exact ⟨c.map (Int.castRingHom (ZMod p)), by simp [mul_comm]⟩

/-- If `u` divides `E` modulo `p`, then `E ^ 2 * D` lies in `(p ^ 2, p * u, u ^ 2)`. -/
private theorem sq_mul_mem_span {E : ℤ[X]}
    (h : u.map (Int.castRingHom (ZMod p)) ∣ E.map (Int.castRingHom (ZMod p))) (D : ℤ[X]) :
    E ^ 2 * D ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} := by
  obtain ⟨Q, R, rfl⟩ := Polynomial.exists_eq_mul_add_C_mul_of_map_zmod_dvd h
  exact mem_span_iff.mpr ⟨R ^ 2 * D, 2 * Q * R * D, Q ^ 2 * D, by ring⟩

/-- For `u` nonzero modulo the prime `p`, the multiple `p * S` lies in `(p ^ 2, p * u, u ^ 2)`
exactly when `u` divides `S` modulo `p`. -/
private theorem C_mul_mem_span_iff [hp : Fact p.Prime] (hu : u.map (Int.castRingHom (ZMod p)) ≠ 0)
    (S : ℤ[X]) : C (p : ℤ) * S ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} ↔
      u.map (Int.castRingHom (ZMod p)) ∣ S.map (Int.castRingHom (ZMod p)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, c, habc⟩ := mem_span_iff.mp h
    -- Modulo `p` the relation reads `c * u ^ 2 = 0`, so `p` divides `c`.
    have hc : c.map (Int.castRingHom (ZMod p)) = 0 := by
      simpa [hu] using congrArg (Polynomial.map (Int.castRingHom (ZMod p))) habc
    obtain ⟨c', rfl⟩ := (Polynomial.map_intCastRingHom_zmod_eq_zero_iff c).mp hc
    have hp0 : C (p : ℤ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)
    have hS : S = a * C (p : ℤ) + b * u + c' * u ^ 2 :=
      mul_left_cancel₀ hp0 (by rw [← habc, ← C_eq_natCast]; ring)
    exact ⟨b.map (Int.castRingHom (ZMod p)) + c'.map (Int.castRingHom (ZMod p)) *
      u.map (Int.castRingHom (ZMod p)), by rw [hS]; simp; ring⟩
  · obtain ⟨Q, D, rfl⟩ := Polynomial.exists_eq_mul_add_C_mul_of_map_zmod_dvd h
    exact mem_span_iff.mpr ⟨D, Q, 0, by ring⟩

end Ideal

/-- **`p`-maximality only depends on `f` modulo `p ^ 2`**: the ideals `(p ^ 2, p * u, u ^ 2)`
all contain `p ^ 2`. -/
theorem isPMaximal_iff_of_map_eq {p : ℕ} {f g : ℤ[X]}
    (h : f.map (Int.castRingHom (ZMod (p ^ 2))) = g.map (Int.castRingHom (ZMod (p ^ 2)))) :
    IsPMaximal p f ↔ IsPMaximal p g := by
  obtain ⟨D, hD⟩ := Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq h
  have key (u : ℤ[X]) : f ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} ↔
      g ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} := by
    have hfg : f - g ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} :=
      mem_span_iff.mpr ⟨D, 0, 0, by rw [← hD, Nat.cast_pow, C_pow]; ring⟩
    rw [← sub_add_cancel f g]
    exact Ideal.add_mem_iff_right _ hfg
  simp only [isPMaximal_iff, key]

/-- **A unit discriminant forces local maximality.** A monic polynomial whose discriminant is
prime to `p` is `p`-maximal: its reduction modulo `p` is separable, hence squarefree. -/
theorem isPMaximal_of_not_dvd_discr {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (h : ¬ (p : ℤ) ∣ f.discr) : IsPMaximal p f := by
  rw [← hf.separable_map_zmod_iff_not_dvd_discr] at h
  intro u _ hirr hmem
  exact hirr.not_isUnit (h.squarefree _ (by rw [← sq]; exact map_sq_dvd_map_of_mem hmem))

/-- **Linear polynomials are `p`-maximal.** A monic polynomial of degree at most one is
`p`-maximal: modulo `p` it is not divisible by the square of an irreducible polynomial. -/
theorem isPMaximal_of_natDegree_le_one {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (hn : f.natDegree ≤ 1) : IsPMaximal p f := by
  intro u _ hirr hmem
  have hdeg := natDegree_le_of_dvd (map_sq_dvd_map_of_mem hmem)
    (hf.map (Int.castRingHom (ZMod p))).ne_zero
  rw [natDegree_pow, hf.natDegree_map] at hdeg
  have := hirr.natDegree_pos
  omega

/-- **A Dedekind-type criterion.** If `D` is squarefree modulo the prime `p`, then
`E ^ 2 * D + p * S` is `p`-maximal exactly when `E` and `S` are coprime modulo `p`. -/
theorem isPMaximal_sq_mul_add_C_mul_iff {p : ℕ} [Fact p.Prime] {E D S : ℤ[X]}
    (hD : Squarefree (D.map (Int.castRingHom (ZMod p)))) :
    IsPMaximal p (E ^ 2 * D + C (p : ℤ) * S) ↔
      IsCoprime (E.map (Int.castRingHom (ZMod p))) (S.map (Int.castRingHom (ZMod p))) := by
  refine ⟨fun hmax => ?_, fun hcop u _ hirr hmem => ?_⟩
  · by_contra hcop
    -- A common irreducible factor modulo `p`, normalized to be monic and lifted to `ℤ[X]`, gives
    -- an ideal `(p ^ 2, p * u, u ^ 2)` containing both summands.
    obtain ⟨z, hz, hzE, hzS⟩ : ∃ z, Irreducible z ∧ z ∣ E.map (Int.castRingHom (ZMod p)) ∧
        z ∣ S.map (Int.castRingHom (ZMod p)) := by
      by_contra! h
      refine hcop (isCoprime_of_irreducible_dvd (fun h0 => ?_) h)
      exact h X irreducible_X (h0.1 ▸ dvd_zero X) (h0.2 ▸ dvd_zero X)
    have hassoc := associated_normalize z
    obtain ⟨u, hu, -, hum⟩ := lifts_and_degree_eq_and_monic
      ((mem_lifts _).2 (map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective _))
      (monic_normalize hz.ne_zero)
    have hirr : Irreducible (u.map (Int.castRingHom (ZMod p))) := hu ▸ hassoc.irreducible hz
    refine hmax u hum hirr (Ideal.add_mem _ (sq_mul_mem_span ?_ D)
      ((C_mul_mem_span_iff hirr.ne_zero S).mpr ?_))
    · exact hu ▸ hassoc.dvd_iff_dvd_left.mp hzE
    · exact hu ▸ hassoc.dvd_iff_dvd_left.mp hzS
  · -- Modulo `p`, `u ^ 2` divides `E ^ 2 * D` with `D` squarefree, so `u` divides `E`.
    have h2 : u.map (Int.castRingHom (ZMod p)) ^ 2 ∣
        E.map (Int.castRingHom (ZMod p)) ^ 2 * D.map (Int.castRingHom (ZMod p)) := by
      simpa using map_sq_dvd_map_of_mem hmem
    have hE : u.map (Int.castRingHom (ZMod p)) ∣ E.map (Int.castRingHom (ZMod p)) := by
      by_contra hE
      have hcop' := ((hirr.coprime_iff_not_dvd.mpr hE).pow (m := 2) (n := 2))
      exact hirr.not_isUnit (hD _ (by rw [← sq]; exact hcop'.dvd_of_dvd_mul_left h2))
    -- Then `p * S` lies in the ideal as well, so `u` also divides `S` modulo `p`.
    have hS : C (p : ℤ) * S ∈ Ideal.span {C (p : ℤ) ^ 2, C (p : ℤ) * u, u ^ 2} := by
      simpa using Ideal.sub_mem _ hmem (sq_mul_mem_span hE D)
    exact hirr.not_isUnit
      (hcop.isUnit_of_dvd' hE ((C_mul_mem_span_iff hirr.ne_zero S).mp hS))

/-- The proportion of tuples `c` of `n` residues modulo `p ^ 2` for which the monic integer
polynomial with lower coefficients the canonical lifts `(c i).val` is `p`-maximal. For a prime `p`
it is the Haar measure of the `p`-maximal monic polynomials of degree `n` over `ℤ_p`. -/
noncomputable def pMaximalProportion (n : ℕ) (p : ℕ+) : ℝ :=
  Nat.card {c : Fin n → ZMod ((p : ℕ) ^ 2) //
      IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))} / (p : ℝ) ^ (2 * n)

/-- The `p`-maximal proportion is the number of `p`-maximal residue tuples modulo `p ^ 2`, divided
by the number `p ^ (2 * n)` of all tuples. -/
theorem pMaximalProportion_def (n : ℕ) (p : ℕ+) :
    pMaximalProportion n p =
      Nat.card {c : Fin n → ZMod ((p : ℕ) ^ 2) //
          IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))} / (p : ℝ) ^ (2 * n) :=
  (rfl)

/-- There are `p ^ (2 * n)` tuples of `n` residues modulo `p ^ 2`. -/
private theorem natCard_fin_zmod_sq (n : ℕ) (p : ℕ+) :
    (Nat.card (Fin n → ZMod ((p : ℕ) ^ 2)) : ℝ) = (p : ℝ) ^ (2 * n) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  push_cast
  ring

/-- The `p`-maximal proportion is nonnegative. -/
theorem pMaximalProportion_nonneg (n : ℕ) (p : ℕ+) : 0 ≤ pMaximalProportion n p := by
  rw [pMaximalProportion_def]
  positivity

/-- The `p`-maximal proportion is at most one. -/
theorem pMaximalProportion_le_one (n : ℕ) (p : ℕ+) : pMaximalProportion n p ≤ 1 := by
  rw [pMaximalProportion_def, ← natCard_fin_zmod_sq]
  exact div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le _) (Nat.cast_nonneg _)

/-- In degrees `0` and `1` every monic polynomial is `p`-maximal, so the proportion is `1`. -/
theorem pMaximalProportion_of_le_one {n : ℕ} (hn : n ≤ 1) {p : ℕ+} (hp : (p : ℕ).Prime) :
    pMaximalProportion n p = 1 := by
  have := Fact.mk hp
  have hall (c : Fin n → ZMod ((p : ℕ) ^ 2)) :
      IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)) :=
    isPMaximal_of_natDegree_le_one (Polynomial.monic_monicOfCoeff _)
      ((Polynomial.natDegree_monicOfCoeff _).trans_le hn)
  rw [pMaximalProportion_def, Nat.card_congr (Equiv.subtypeUnivEquiv hall), natCard_fin_zmod_sq,
    div_self (by positivity)]

section Count

variable {p : ℕ}

/-- A residue `a + p * b` modulo `p ^ 2` built from the canonical lifts of residues `a`, `b`
modulo `p` has canonical lift `a.val + p * b.val`. -/
private theorem val_natCast_val_add_mul_val [NeZero p] (a b : ZMod p) :
    ((a.val + p * b.val : ℕ) : ZMod (p ^ 2)).val = a.val + p * b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := a.val_lt
  have := b.val_lt
  nlinarith

/-- A residue modulo `p ^ 2` is `a + p * b` for unique residues `a`, `b` modulo `p`, read through
their canonical lifts. -/
private noncomputable def addMulEquiv (p : ℕ) [NeZero p] : ZMod p × ZMod p ≃ ZMod (p ^ 2) :=
  Equiv.ofBijective (fun x => ((x.1.val + p * x.2.val : ℕ) : ZMod (p ^ 2))) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, by simp [ZMod.card, sq]⟩
    have h' := congrArg ZMod.val h
    simp only [val_natCast_val_add_mul_val] at h'
    have hp : 0 < p := Nat.pos_of_neZero p
    have h₁ : x.1.val = y.1.val := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· % p) h'
    have h₂ : x.2.val = y.2.val := by
      simpa [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· / p) h'
    exact Prod.ext (ZMod.val_injective _ h₁) (ZMod.val_injective _ h₂)

private theorem val_addMulEquiv [NeZero p] (x : ZMod p × ZMod p) :
    (addMulEquiv p x).val = x.1.val + p * x.2.val :=
  val_natCast_val_add_mul_val x.1 x.2

/-- The polynomial with lower coefficients `(a i).val + p * (b i).val` is the polynomial with lower
coefficients `(a i).val` plus `p` times the polynomial of degree `< n` with coefficients
`(b i).val`. -/
private theorem monicOfCoeff_val_addMulEquiv [NeZero p] {n : ℕ} (a b : Fin n → ZMod p) :
    Polynomial.monicOfCoeff (fun i ↦ ((addMulEquiv p (a i, b i)).val : ℤ)) =
      Polynomial.monicOfCoeff (fun i ↦ ((a i).val : ℤ)) +
        C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X]) := by
  have hc : (fun i ↦ ((addMulEquiv p (a i, b i)).val : ℤ)) =
      (fun i ↦ ((a i).val : ℤ)) + (p : ℤ) • fun i ↦ ((b i).val : ℤ) := by
    ext i
    simp [val_addMulEquiv]
  rw [hc, Polynomial.monicOfCoeff_eq_X_pow_add, Polynomial.monicOfCoeff_eq_X_pow_add, map_add,
    map_smul, Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul]
  ring

/-- Reducing modulo `p` the integer polynomial of degree `< n` whose coefficients are the canonical
lifts of `b` gives the polynomial with coefficients `b`. -/
private theorem map_degreeLTEquiv_symm_val [NeZero p] {n : ℕ} (b : Fin n → ZMod p) :
    ((degreeLTEquiv ℤ n).symm (fun i ↦ ((b i).val : ℤ)) : ℤ[X]).map
        (Int.castRingHom (ZMod p)) = ((degreeLTEquiv (ZMod p) n).symm b : (ZMod p)[X]) := by
  simp [degreeLTEquiv, Polynomial.map_sum]

variable [Fact p.Prime]

/-- **The lifts of one residue polynomial.** Let `F` be monic of degree `n` with reduction
`e ^ 2 * d` modulo `p`, `e` monic and `d` monic squarefree. Its translates `F + p * B`, with `B` of
degree `< n` running over the canonical lifts of the residue tuples `b`, are `p`-maximal exactly as
often as polynomials of degree `< n` over `𝔽_p` are coprime to `e`. -/
private theorem nonempty_equiv_isCoprime {n : ℕ} {F : ℤ[X]} (hF : F.Monic) (hFn : F.natDegree = n)
    {e d : (ZMod p)[X]} (he : e.Monic) (hd : d.Monic) (hds : Squarefree d)
    (hed : F.map (Int.castRingHom (ZMod p)) = e ^ 2 * d) :
    Nonempty ({b : Fin n → ZMod p // IsPMaximal p
        (F + C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X]))} ≃
      {s : degreeLT (ZMod p) n // IsCoprime e (s : (ZMod p)[X])}) := by
  -- Lift `e` and `d` to monic integer polynomials `E` and `D`, and write `F = E ^ 2 * D + p * R`.
  obtain ⟨E, hE, hEdeg, hEm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts _).2 (map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective e)) he
  obtain ⟨D, hD, hDdeg, hDm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts _).2 (map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective d)) hd
  obtain ⟨R, hR⟩ := Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (G := F)
    (G' := E ^ 2 * D) (by simp [hed, hE, hD])
  -- `R` has degree `< n`, as `F` and `E ^ 2 * D` are both monic of degree `n`.
  have hRdeg : R.map (Int.castRingHom (ZMod p)) ∈ degreeLT (ZMod p) n := by
    refine map_mem_degreeLT _ ?_
    have hdeg : F.natDegree = (E ^ 2 * D).natDegree := by
      rw [(hEm.pow 2).natDegree_mul hDm, hEm.natDegree_pow, natDegree_eq_of_degree_eq hEdeg,
        natDegree_eq_of_degree_eq hDdeg, ← hF.natDegree_map (Int.castRingHom (ZMod p)), hed,
        (he.pow 2).natDegree_mul hd, he.natDegree_pow]
    have hsub := hF.sub_mem_degreeLT ((hEm.pow 2).mul hDm) hdeg
    rwa [← hR, hFn, mem_degreeLT, degree_C_mul (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
      ← mem_degreeLT] at hsub
  refine ⟨Equiv.subtypeEquiv ((degreeLTEquiv (ZMod p) n).symm.toEquiv.trans
    (Equiv.addLeft ⟨_, hRdeg⟩)) fun b => ?_⟩
  have hF' : F + C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X]) =
      E ^ 2 * D + C (p : ℤ) * (R + ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X])) := by
    linear_combination -hR
  rw [hF', isPMaximal_sq_mul_add_C_mul_iff (hD ▸ hds), hE, Polynomial.map_add,
    map_degreeLTEquiv_symm_val]
  exact Iff.rfl

/-- Triples `(e, b, s)` with `e` monic of degree `j` and `s` of degree `< m` coprime to `e`, sorted
by `(e, b)`, are the coprime pairs `(e, s)` together with `b`. -/
private def sigmaIsCoprimeEquiv (j m : ℕ) (β : Type*) :
    (Σ eb : {e : (ZMod p)[X] // e.Monic ∧ e.natDegree = j} × β,
      {s : degreeLT (ZMod p) m // IsCoprime (eb.1 : (ZMod p)[X]) (s : (ZMod p)[X])}) ≃
      Polynomial.monicCoprimePairs (ZMod p) j m × β where
  toFun x := (⟨(x.1.1, x.2.val), Polynomial.mem_monicCoprimePairs.mpr
    ⟨x.1.1.property, x.2.val.property, x.2.property⟩⟩, x.1.2)
  invFun x := ⟨(⟨x.1.val.1, (Polynomial.mem_monicCoprimePairs.mp x.1.property).1⟩, x.2),
    ⟨x.1.val.2, (Polynomial.mem_monicCoprimePairs.mp x.1.property).2.1⟩,
    (Polynomial.mem_monicCoprimePairs.mp x.1.property).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The count of `p`-maximal residue tuples.** Sorting by the factorization `e ^ 2 * d` of the
reduction modulo `p`, the number of `p`-maximal tuples of `n` residues modulo `p ^ 2` is
`∑_{j ≤ n/2} c(j, n) * s_{n - 2j}`, with `c(j, n)` the number of coprime pairs of degrees `j`
and `< n`, and `s_k` the number of monic squarefree polynomials of degree `k`, over `𝔽_p`. -/
private theorem natCard_isPMaximal (n : ℕ) :
    Nat.card {c : Fin n → ZMod (p ^ 2) //
        IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))} =
      ∑ j ∈ Finset.range (n / 2 + 1), (Polynomial.monicCoprimePairs (ZMod p) j n).ncard *
        (monicSquarefreePolysOfDegree (ZMod p) (n - 2 * j)).ncard := by
  have : ∀ d, Finite {e : (ZMod p)[X] // e.Monic ∧ e.natDegree = d} := fun d =>
    (finite_setOf_monic_natDegree_eq (ZMod p) d).to_subtype
  have : ∀ k, Finite (monicSquarefreePolysOfDegree (ZMod p) k) := fun k =>
    (finite_monicSquarefreePolysOfDegree (ZMod p) k).to_subtype
  have : Finite (degreeLT (ZMod p) n) := .of_equiv _ (degreeLTEquiv _ n).toEquiv.symm
  -- The residues modulo `p ^ 2` are the pairs of residues modulo `p`.
  let Ψ : (Fin n → ZMod p) × (Fin n → ZMod p) ≃ (Fin n → ZMod (p ^ 2)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => addMulEquiv p)
  -- The fibre over a residue polynomial `e ^ 2 * d` modulo `p`.
  have hfib (x : Σ j : Fin (n / 2 + 1), {e : (ZMod p)[X] // e.Monic ∧ e.natDegree = j} ×
      monicSquarefreePolysOfDegree (ZMod p) (n - 2 * j)) :=
    nonempty_equiv_isCoprime (n := n)
      (F := Polynomial.monicOfCoeff fun i ↦
        ((((Polynomial.monicOfCoeffEquiv (ZMod p) n).symm (sqMulSquarefreeEquiv n x)) i).val : ℤ))
      (Polynomial.monic_monicOfCoeff _) (Polynomial.natDegree_monicOfCoeff _)
      x.2.1.property.1 (mem_monicSquarefreePolysOfDegree_iff.mp x.2.2.property).1
      (mem_monicSquarefreePolysOfDegree_iff.mp x.2.2.property).2.1 (by
        simp only [Polynomial.map_monicOfCoeff, eq_intCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, Polynomial.monicOfCoeffEquiv_symm_apply]
        rw [Polynomial.monicOfCoeff_coeff (sqMulSquarefreeEquiv n x).property.1
          (sqMulSquarefreeEquiv n x).property.2, coe_sqMulSquarefreeEquiv_apply])
  let Φ := (Equiv.subtypeEquiv Ψ (p := fun ab => IsPMaximal p
      (Polynomial.monicOfCoeff fun i ↦ ((Ψ (ab.1, ab.2) i).val : ℤ)))
      (q := fun c => IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)))
      fun _ => Iff.rfl).symm.trans <|
    (Equiv.subtypeProdEquivSigmaSubtype fun a b => IsPMaximal p
      (Polynomial.monicOfCoeff fun i ↦ ((Ψ (a, b) i).val : ℤ))).trans <|
    (Equiv.sigmaCongrRight fun a => Equiv.subtypeEquivRight fun b => by
      rw [show Ψ (a, b) = fun i => addMulEquiv p (a i, b i) from rfl,
        monicOfCoeff_val_addMulEquiv]).trans <|
    (Equiv.sigmaCongrLeft (Polynomial.monicOfCoeffEquiv (ZMod p) n).symm).symm.trans <|
    (Equiv.sigmaCongrLeft (sqMulSquarefreeEquiv n)).symm.trans <|
    (Equiv.sigmaCongrRight fun x => (hfib x).some).trans <|
    Equiv.sigmaAssoc fun (j : Fin (n / 2 + 1))
      (ed : {e : (ZMod p)[X] // e.Monic ∧ e.natDegree = j} ×
        monicSquarefreePolysOfDegree (ZMod p) (n - 2 * j)) =>
        {s : degreeLT (ZMod p) n // IsCoprime (ed.1 : (ZMod p)[X]) (s : (ZMod p)[X])}
  rw [Nat.card_congr Φ, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range
    (fun j => (Polynomial.monicCoprimePairs (ZMod p) j n).ncard *
      (monicSquarefreePolysOfDegree (ZMod p) (n - 2 * j)).ncard)]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- In each degree `j`, the count is that of coprime pairs times that of squarefree polynomials.
  rw [Nat.card_congr (sigmaIsCoprimeEquiv _ _ _), Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]

/-- The number of `p`-maximal tuples of `m + 2` residues modulo `p ^ 2`, plus `p ^ (2 * m + 2)`,
is the number `p ^ (2 * m + 4)` of all tuples. -/
private theorem natCard_isPMaximal_add (m : ℕ) :
    Nat.card {c : Fin (m + 2) → ZMod (p ^ 2) //
        IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))} + p ^ (2 * m + 2) =
      p ^ (2 * m + 4) := by
  have hq : Nat.card (ZMod p) = p := Nat.card_zmod p
  -- The squarefree identities in degrees `m` and `m + 2`.
  have hS := sum_pow_mul_ncard_monicSquarefreePolysOfDegree (ZMod p) m
  have hS₂ := sum_pow_mul_ncard_monicSquarefreePolysOfDegree (ZMod p) (m + 2)
  rw [hq] at hS hS₂
  rw [show (m + 2) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ'] at hS₂
  have hS₂' : p * p ^ m + (monicSquarefreePolysOfDegree (ZMod p) (m + 2)).ncard = p ^ (m + 2) := by
    rw [← hS₂, ← hS, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show m + 2 - 2 * (k + 1) = m - 2 * k by omega, pow_succ']
    ring
  -- The coprime-pair identities `c(k + 1, m + 2) + p ^ (k + m + 2) = p ^ (k + m + 3)`.
  have hc (k : ℕ) (hk : k ∈ Finset.range (m / 2 + 1)) :
      (Polynomial.monicCoprimePairs (ZMod p) (k + 1) (m + 2)).ncard + p ^ (k + m + 2) =
        p ^ (k + m + 3) := by
    have hk : k + 1 ≤ m + 2 := by
      have := Finset.mem_range.mp hk
      omega
    rw [Polynomial.ncard_monicCoprimePairs _ (by omega) hk, hq,
      show k + 1 + (m + 2) = k + m + 3 by omega, show k + m + 3 - 1 = k + m + 2 by omega]
    exact Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have hA : ∑ k ∈ Finset.range (m / 2 + 1),
      (Polynomial.monicCoprimePairs (ZMod p) (k + 1) (m + 2)).ncard *
        (monicSquarefreePolysOfDegree (ZMod p) (m - 2 * k)).ncard +
        p ^ (m + 2) * p ^ m = p ^ (m + 3) * p ^ m := by
    rw [← hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← pow_add, ← pow_add,
      show m + 2 + k = k + m + 2 by omega, show m + 3 + k = k + m + 3 by omega, hc k hk]
  rw [natCard_isPMaximal, show (m + 2) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ',
    Polynomial.ncard_monicCoprimePairs_zero, hq]
  simp only [Nat.mul_zero, Nat.sub_zero, show ∀ k, m + 2 - 2 * (k + 1) = m - 2 * k from
    fun k => by omega]
  zify at hA hS₂' ⊢
  linear_combination hA + (p : ℤ) ^ (m + 2) * hS₂'

end Count

/-- **The local maximal-order proportion.** For a prime `p` and `n ≥ 2`, a proportion
`1 - 1/p ^ 2` of the monic polynomials of degree `n` over `ℤ_p` are `p`-maximal, independently of
`n`. -/
theorem pMaximalProportion_eq_one_sub_one_div_sq {n : ℕ} (hn : 2 ≤ n) {p : ℕ+}
    (hp : (p : ℕ).Prime) : pMaximalProportion n p = 1 - 1 / (p : ℝ) ^ 2 := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (Nat.card {c : Fin (m + 2) → ZMod ((p : ℕ) ^ 2) //
      IsPMaximal p (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))} : ℝ) =
        (p : ℝ) ^ (2 * m + 4) - (p : ℝ) ^ (2 * m + 2) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast natCard_isPMaximal_add (p := p) m
  rw [pMaximalProportion_def, h]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end TauCeti
