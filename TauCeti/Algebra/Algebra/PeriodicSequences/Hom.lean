/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Algebra.PeriodicSequences

import Mathlib.Tactic.FieldSimp

/-!
# Ring and algebra homomorphisms out of periodic sequences

For a commutative semiring `R`, an `R`-algebra `S`, and the subalgebra
`TauCeti.periodicSequences R S` of periodic sequences `ℕ → S`, this file studies homomorphisms out
of `periodicSequences R S` into semirings without zero divisors.

Any ring homomorphism `ψ` from `periodicSequences R S` to a semiring `D` with no zero divisors
agrees on every finite family of periodic sequences with evaluation at a single index `k : ℕ`
followed by the restriction of `ψ` to constants (`TauCeti.periodicSequences.exists_eq_eval`).
Dually, any sequence of indices `a : ℕ → ℕ` such that, for every `n : ℕ`, `a m ≡ a n [MOD n !]` for
all sufficiently large `m` defines a limit evaluation ring homomorphism
`periodicSequences R S →+* S` (`TauCeti.periodicSequences.exists_ringHom_of_eventually_mod`).

For multiplicative characters `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E` with
`ζ a` a primitive `a.den`-th root of unity, `r (ofAdd 1) ≠ 0`, and `u (ofAdd 1) = r (ofAdd 1)`,
there is an index sequence `a : ℕ → ℕ` satisfying `(ζ ^ a m * r) t = u t` eventually for every `t`,
`a m ≡ a n [MOD n !]` eventually for every `n`, and `a n = k % n !` whenever `k` solves the
character equation at `1 / n !`
(`TauCeti.periodicSequences.exists_eventually_mod_of_isPrimitiveRoot`).

Combining these gives the Kummer-torsor universal property: given a ring homomorphism
`f : S →+* D`, a map `s : D → E`, characters `ζ, r, u` as above, and periodic sequences `x n`
lifting `k ↦ (ζ ^ k * r) n` along `s ∘ f`, there is a unique ring homomorphism
`ϕ : periodicSequences R S →+* D` extending `f` on constants with `s (ϕ (x n)) = u n`
(`TauCeti.periodicSequences.existsUnique_ringHom`). The same holds for `R`-algebra homomorphisms
(`TauCeti.periodicSequences.existsUnique_algHom`).

These results provide the Kummer-torsor universal property of periodic sequences used to identify
compatible root systems of units with points of `periodicSequences` in the toric-tower argument.

## Main results

* `TauCeti.periodicSequences.exists_eq_eval`: a ring homomorphism `ψ` from `periodicSequences R S`
  into a semiring without zero divisors agrees on any finite family of periodic sequences with
  evaluation at a single index `k : ℕ` followed by the restriction of `ψ` to constants.
* `TauCeti.periodicSequences.exists_periodic_factorial`: every element of `periodicSequences R S`
  has a factorial period `n !`.
* `TauCeti.periodicSequences.exists_ringHom_of_eventually_mod`: a sequence `a : ℕ → ℕ` with
  `a m ≡ a n [MOD n !]` eventually for every `n : ℕ` induces a ring homomorphism
  `periodicSequences R S →+* S` evaluating each `n !`-periodic sequence at `a n`.
* `TauCeti.periodicSequences.exists_eventually_mod_of_isPrimitiveRoot`: given multiplicative
  characters `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E` with `ζ a` a primitive
  `a.den`-th root of unity, `r (ofAdd 1) ≠ 0`, and `u (ofAdd 1) = r (ofAdd 1)`, constructs an
  eventually `n !`-compatible index sequence `a : ℕ → ℕ` solving `(ζ ^ a m * r) t = u t` eventually
  and uniquely determined modulo `n !` by the character equation at `1 / n !`.
* `TauCeti.periodicSequences.existsUnique_ringHom`: the Kummer-torsor universal property for ring
  homomorphisms `periodicSequences R S →+* D`.
* `TauCeti.periodicSequences.existsUnique_algHom`: the corresponding universal property for
  `R`-algebra homomorphisms `periodicSequences R S →ₐ[R] D`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013),
  Lemmas 4.5 and 5.5.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 7.3.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.exists_eq_eval`,
  `New.Variety.periodicSeq.existsUnique_hom`).
-/

public section

open Filter Finset Nat NNRat Multiplicative

namespace TauCeti.periodicSequences

section Eval

variable {R S D F : Type*} {ι : Sort*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D]
  [NoZeroDivisors D] [FunLike F (periodicSequences R S) D]
  [RingHomClass F (periodicSequences R S) D]

/-- For a ring homomorphism `ψ` from `periodicSequences R S` into a semiring `D` without zero
divisors and a finite family of periodic sequences `w`, there exists `k : ℕ` such that
`ψ (w i) = ψ (const R S ((w i).val k))` for every `i`. -/
theorem exists_eq_eval [Finite ι] (ψ : F) (w : ι → periodicSequences R S) :
    ∃ k : ℕ, ∀ i : ι, ψ (w i) = ψ (const R S ((w i).val k)) := by
  classical
  cases subsingleton_or_nontrivial D with
  | inl _ => exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  | inr _ =>
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    choose n hn_pos hper using fun i ↦ mem_periodicSequences_iff.mp (w i).property
    let N : ℕ := ∏ j : Fin m, n (e.symm j)
    have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ hn_pos (e.symm j)
    have hN_per (i : ι) : Function.Periodic (w i).val N := by
      obtain ⟨c, hc⟩ :=
        Finset.dvd_prod_of_mem (fun j : Fin m ↦ n (e.symm j)) (Finset.mem_univ (e i))
      have hN_eq : N = c * n i := by dsimp only [N]; rw [hc, e.symm_apply_apply, mul_comm]
      rw [hN_eq]
      exact (hper i).nat_mul c
    let δ (k : ℕ) : periodicSequences R S :=
      ⟨fun x ↦ if x % N = k then 1 else 0,
        mem_periodicSequences_iff.mpr ⟨N, hN_pos, fun x ↦ by simp [Nat.add_mod_right]⟩⟩
    have h_sum : ∑ k ∈ Finset.range N, δ k = 1 := by
      refine Subtype.ext (funext fun x ↦ ?_)
      simp [δ, Nat.mod_lt x hN_pos]
    have h_sum_ψ : ∑ k ∈ Finset.range N, ψ (δ k) = 1 := by
      rw [← map_sum, h_sum, map_one]
    obtain ⟨k, hk_mem, hk_ne⟩ : ∃ k ∈ Finset.range N, ψ (δ k) ≠ 0 := by
      by_contra! h
      exact one_ne_zero (h_sum_ψ.symm.trans (Finset.sum_eq_zero h))
    have h_orth {j : ℕ} (hjk : j ≠ k) : ψ (δ j) = 0 := by
      have hmul : δ k * δ j = 0 := Subtype.ext (funext fun x ↦ by
        by_cases hx : x % N = k <;> simp [δ, hx, hjk.symm])
      exact (_root_.mul_eq_zero.mp (by rw [← map_mul, hmul, map_zero])).resolve_left hk_ne
    have hδk : ψ (δ k) = 1 := by
      rwa [Finset.sum_eq_single k (fun j _ hjk ↦ h_orth hjk) (fun hk ↦ (hk hk_mem).elim)] at h_sum_ψ
    refine ⟨k, fun i ↦ ?_⟩
    have h_mul : w i * δ k = const R S ((w i).val k) * δ k := Subtype.ext (funext fun x ↦ by
      by_cases hx : x % N = k
      · simp [δ, hx, ← (hN_per i).map_mod_nat x]
      · simp [δ, hx])
    calc ψ (w i) = ψ (w i) * ψ (δ k) := by rw [hδk, mul_one]
      _ = ψ (w i * δ k) := (map_mul ψ _ _).symm
      _ = ψ (const R S ((w i).val k) * δ k) := by rw [h_mul]
      _ = ψ (const R S ((w i).val k)) := by rw [map_mul, hδk, mul_one]

end Eval

section Limit

/-- Every element of `periodicSequences R S` has a factorial period `n !`. -/
theorem exists_periodic_factorial {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (y : periodicSequences R S) : ∃ n : ℕ, Function.Periodic y.val n ! := by
  obtain ⟨n, hn, hper⟩ := mem_periodicSequences_iff.mp y.property
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn le_rfl
  exact ⟨n, by rw [hc, mul_comm]; exact hper.nat_mul c⟩

/-- A sequence of indices `a : ℕ → ℕ` such that, for every `n : ℕ`, `a m ≡ a n [MOD n !]` for all
sufficiently large `m` induces a ring homomorphism `lim : periodicSequences R S →+* S` evaluating
each `n !`-periodic sequence at `a n`. -/
theorem exists_ringHom_of_eventually_mod {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (a : ℕ → ℕ) (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) :
    ∃ lim : periodicSequences R S →+* S,
      ∀ (y : periodicSequences R S) (n : ℕ), Function.Periodic y.val n ! → lim y = y.val (a n) := by
  choose N hN using exists_periodic_factorial (R := R) (S := S)
  have h_lim (y : periodicSequences R S) (n : ℕ) (hn : Function.Periodic y.val n !) :
      (fun _ ↦ y.val (a n)) =ᶠ[atTop] fun m ↦ y.val (a m) :=
    (ha n).mono fun m hm ↦ by dsimp only; rw [← hn.map_mod_nat (a n), ← hn.map_mod_nat (a m), hm]
  let lim : periodicSequences R S →+* S :=
    { toFun y := y.val (a (N y))
      map_one' := rfl
      map_zero' := rfl
      map_mul' y y' := eventually_const.mp <|
        (h_lim (y * y') (N (y * y')) (hN _)).trans
          ((h_lim y (N y) (hN y)).mul (h_lim y' (N y') (hN y'))).symm
      map_add' y y' := eventually_const.mp <|
        (h_lim (y + y') (N (y + y')) (hN _)).trans
          ((h_lim y (N y) (hN y)).add (h_lim y' (N y') (hN y'))).symm }
  exact ⟨lim, fun y n hn ↦ eventually_const.mp ((h_lim y (N y) (hN y)).trans (h_lim y n hn).symm)⟩

end Limit

section Kummer

/-- Given multiplicative characters `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E`
such that `ζ a` is a primitive `a.den`-th root of unity for every `a`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`, there exists a sequence `a : ℕ → ℕ` such that:
1. for every `t : Multiplicative ℚ≥0`, `(ζ ^ a m * r) t = u t` for all sufficiently large `m`;
2. for every `n : ℕ`, `a m ≡ a n [MOD n !]` for all sufficiently large `m`;
3. for every `n k : ℕ`, if `(ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹)`, then
   `a n = k % n !`. -/
theorem exists_eventually_mod_of_isPrimitiveRoot {E : Type*} [CommRing E] [IsDomain E]
    {ζ r u : Multiplicative ℚ≥0 →* E}
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃ a : ℕ → ℕ,
      (∀ t : Multiplicative ℚ≥0, ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t) ∧
      (∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) ∧
      (∀ n k : ℕ, (ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹) →
        a n = k % n !) := by
  let q (n : ℕ) : Multiplicative ℚ≥0 := ofAdd (n ! : ℚ≥0)⁻¹
  have h_one (n : ℕ) : ofAdd (1 : ℚ≥0) = q n ^ n ! := by
    simp [q, ← ofAdd_nsmul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ≥0).mpr (Nat.factorial_ne_zero n))]
  have h_prim (n : ℕ) : IsPrimitiveRoot (ζ (q n)) n ! := by
    simpa [q, NNRat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      using hζ (q n)
  have h_root (n : ℕ) : ∃ k ∈ Finset.range n !, ζ (q n) ^ k * r (q n) = u (q n) := by
    have h_pow : u (q n) ^ n ! = r (q n) ^ n ! := by simpa [h_one n] using hu
    rw [← Polynomial.mem_nthRoots (Nat.factorial_pos n), (h_prim n).nthRoots_eq rfl,
      Multiset.mem_map] at h_pow
    simpa only [Multiset.mem_range, Finset.mem_range] using h_pow
  choose a ha_lt ha using h_root
  have h_mod (n k : ℕ) (hk : (ζ ^ k * r) (q n) = u (q n)) : a n = k % n ! := by
    have hr : r (q n) ≠ 0 := ne_zero_pow (Nat.factorial_ne_zero n) (by rwa [← map_pow, ← h_one n])
    refine (h_prim n).pow_inj (Finset.mem_range.mp (ha_lt n)) (Nat.mod_lt k (Nat.factorial_pos n))
      (mul_right_cancel₀ hr ?_)
    rw [← pow_eq_pow_mod k (h_prim n).pow_eq_one, ha]
    simpa [MonoidHom.mul_apply, MonoidHom.pow_apply] using hk.symm
  have h_large (t : Multiplicative ℚ≥0) : ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t := by
    filter_upwards [mem_atTop t.toAdd.den] with m hm
    have h_pow : q m ^ (t.toAdd.num * (m ! / t.toAdd.den)) = t := toAdd.injective <| by
      have hm_ne : (m ! : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hden_ne : (t.toAdd.den : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr t.toAdd.den_pos.ne'
      calc toAdd (q m ^ (t.toAdd.num * (m ! / t.toAdd.den)))
          = (t.toAdd.num : ℚ≥0) * ((m ! : ℚ≥0) / t.toAdd.den) * (m ! : ℚ≥0)⁻¹ := by
            simp [q, Nat.cast_div (Nat.dvd_factorial t.toAdd.den_pos hm) hden_ne]
        _ = (t.toAdd.num : ℚ≥0) / t.toAdd.den := by field_simp [hm_ne, hden_ne]
        _ = toAdd t := NNRat.num_div_den t.toAdd
    rw [← h_pow, map_pow, map_pow, ← ha m, MonoidHom.mul_apply, MonoidHom.pow_apply]
  refine ⟨a, h_large, fun n ↦ (h_large (q n)).mono fun m hm ↦ ?_, h_mod⟩
  rw [← h_mod n (a m) hm, Nat.mod_eq_of_lt (Finset.mem_range.mp (ha_lt n))]

variable {R S D E : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D]
  [NoZeroDivisors D] [CommRing E] [IsDomain E]

/-- The Kummer-torsor universal property of `periodicSequences R S` for ring homomorphisms.
Let `ζ`, `r`, `u` be multiplicative characters of `(ℚ≥0, +)` into an integral domain `E`, with
`ζ a` a primitive `a.den`-th root of unity for every `a : ℚ≥0`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`. Given a ring homomorphism `f : S →+* D` into a semiring `D` without
zero divisors, any map `s : D → E`, and periodic sequences `x n` satisfying
`s (f ((x n).val k)) = (ζ ^ k * r) n` for all `n` and `k`, there is a unique ring homomorphism
`ϕ : periodicSequences R S →+* D` extending `f` on constants with `s (ϕ (x n)) = u n` for all `n`.
-/
theorem existsUnique_ringHom (f : S →+* D) (s : D → E) (ζ r u : Multiplicative ℚ≥0 →* E)
    (x : Multiplicative ℚ≥0 → periodicSequences R S)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSequences R S →+* D,
      ϕ.comp (const R S).toRingHom = f ∧ ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by
  obtain ⟨a, h_large, ha_mod, h_mod⟩ := exists_eventually_mod_of_isPrimitiveRoot hr_ne hζ hu
  obtain ⟨lim, hlim⟩ := exists_ringHom_of_eventually_mod (R := R) (S := S) a ha_mod
  refine ⟨f.comp lim, ⟨RingHom.ext fun c ↦ by simp [hlim (const R S c) 0 fun _ ↦ by simp],
    fun t ↦ ?_⟩, fun ψ ⟨hψ_comp, hψ⟩ ↦ ?_⟩
  · obtain ⟨n, hper⟩ := exists_periodic_factorial (x t)
    obtain ⟨m, hm1, hm2⟩ := ((h_large (ofAdd (n ! : ℚ≥0)⁻¹)).and (h_large t)).exists
    rw [RingHom.comp_apply, hlim (x t) n hper, h_mod n (a m) hm1, hper.map_mod_nat, hx, hm2]
  · subst hψ_comp
    ext y
    obtain ⟨n, hper⟩ := exists_periodic_factorial y
    obtain ⟨k, hk⟩ := exists_eq_eval ψ ![y, x (ofAdd (n ! : ℚ≥0)⁻¹)]
    have hk0 : ψ y = ψ (const R S (y.val k)) := by simpa using hk 0
    have hk1 : ψ (x (ofAdd (n ! : ℚ≥0)⁻¹)) =
        ψ (const R S ((x (ofAdd (n ! : ℚ≥0)⁻¹)).val k)) := by simpa using hk 1
    have h_exp : (ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹) := by
      simp [← hx, ← hψ, hk1]
    rw [RingHom.comp_apply, hlim y n hper, h_mod n k h_exp, hper.map_mod_nat]
    exact hk0

/-- The Kummer-torsor universal property of `periodicSequences R S` for `R`-algebra homomorphisms:
under the hypotheses of `existsUnique_ringHom`, an `R`-algebra homomorphism `f : S →ₐ[R] D` extends
uniquely to an `R`-algebra homomorphism `ϕ : periodicSequences R S →ₐ[R] D` satisfying
`s (ϕ (x n)) = u n` for all `n`. -/
theorem existsUnique_algHom [Algebra R D] (f : S →ₐ[R] D) (s : D → E)
    (ζ r u : Multiplicative ℚ≥0 →* E) (x : Multiplicative ℚ≥0 → periodicSequences R S)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSequences R S →ₐ[R] D,
      ϕ.comp (const R S) = f ∧ ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by
  obtain ⟨ϕ₀, ⟨hϕ₀_comp, hϕ₀_x⟩, hϕ₀_uniq⟩ :=
    existsUnique_ringHom f.toRingHom s ζ r u x hx hr_ne hζ hu
  let ϕ : periodicSequences R S →ₐ[R] D :=
    { toRingHom := ϕ₀
      commutes' c := by
        rw [← (const R S).commutes c]
        exact (RingHom.congr_fun hϕ₀_comp (algebraMap R S c)).trans (f.commutes c) }
  refine ⟨ϕ, ⟨AlgHom.ext fun c ↦ RingHom.congr_fun hϕ₀_comp c, hϕ₀_x⟩, ?_⟩
  rintro ψ ⟨hψ_comp, hψ_x⟩
  exact AlgHom.toRingHom_injective (hϕ₀_uniq ψ.toRingHom ⟨congrArg AlgHom.toRingHom hψ_comp, hψ_x⟩)

end Kummer

end TauCeti.periodicSequences
