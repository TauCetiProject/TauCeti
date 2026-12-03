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

/-!
# Ring and algebra homomorphisms out of periodic sequences

For a commutative ring `R`, an `R`-algebra `S`, and the subalgebra `TauCeti.periodicSequences R S`
of periodic sequences `ℕ → S`, this file studies homomorphisms out of `periodicSequences R S` into
rings without zero divisors.

Any ring homomorphism from `periodicSequences R S` to a ring `D` with no zero divisors agrees on
every finite family of periodic sequences with evaluation at a single index `k : ℕ`
(`TauCeti.periodicSequences.exists_eq_eval`). Dually, any sequence of indices `a : ℕ → ℕ` that is
eventually constant modulo `n !` for every `n : ℕ` defines a limit evaluation ring homomorphism
`periodicSequences R S →+* S` (`TauCeti.periodicSequences.exists_ringHom_of_eventually_mod`).

Combining these gives the Kummer-torsor universal property: given a ring homomorphism
`f : S →+* D`, a map `s : D → E` into an integral domain `E`, multiplicative characters
`ζ, r, u : Multiplicative ℚ≥0 →* E` with `ζ a` a primitive `a.den`-th root of unity,
`r (ofAdd 1) ≠ 0`, and `u (ofAdd 1) = r (ofAdd 1)`, and periodic sequences `x n` lifting
`k ↦ (ζ ^ k * r) n` along `s ∘ f`, there is a unique ring homomorphism
`ϕ : periodicSequences R S →+* D` extending `f` on constants with `s (ϕ (x n)) = u n`
(`TauCeti.periodicSequences.existsUnique_ringHom`). The same holds for `R`-algebra homomorphisms
(`TauCeti.periodicSequences.existsUnique_algHom`).

These results provide the Kummer-torsor universal property of periodic sequences used to identify
compatible root systems of units with points of `periodicSequences` in the toric-tower argument.

## Main results

* `TauCeti.periodicSequences.exists_eq_eval`: a ring homomorphism from `periodicSequences R S` into
  a ring without zero divisors agrees with evaluation at a single index `k : ℕ` on any finite
  family of periodic sequences.
* `TauCeti.periodicSequences.exists_periodic_factorial`: every element of `periodicSequences R S`
  has a factorial period `n !`.
* `TauCeti.periodicSequences.exists_ringHom_of_eventually_mod`: a sequence `a : ℕ → ℕ` that is
  eventually constant modulo every `n !` induces a ring homomorphism `periodicSequences R S →+* S`
  evaluating each `n !`-periodic sequence at `a n`.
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

variable {R S D F : Type*} {ι : Sort*} [CommRing R] [Ring S] [Algebra R S] [Ring D]
  [NoZeroDivisors D] [FunLike F (periodicSequences R S) D]
  [RingHomClass F (periodicSequences R S) D]

/-- For a ring homomorphism `ψ` from `periodicSequences R S` into a ring `D` without zero divisors
and a finite family of periodic sequences `w`, there exists `k : ℕ` such that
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
    by_contra! h_bad
    choose f hf using h_bad
    let L : List (periodicSequences R S) :=
      (List.range N).map fun k ↦ w (f k) - const R S ((w (f k)).val k)
    have h_prod : L.prod = 0 := by
      refine Subtype.ext (funext fun x ↦ ?_)
      have h_eval : (L.prod).val x = (L.map fun g ↦ g.val x).prod :=
        map_list_prod
          ((Pi.evalRingHom (fun _ : ℕ ↦ S) x).comp (periodicSequences R S).val.toRingHom) L
      rw [h_eval, Subalgebra.coe_zero, Pi.zero_apply]
      refine List.prod_eq_zero (List.mem_map.mpr
        ⟨w (f (x % N)) - const R S ((w (f (x % N))).val (x % N)),
        List.mem_map.mpr ⟨x % N, List.mem_range.mpr (Nat.mod_lt x hN_pos), rfl⟩, ?_⟩)
      simp [(hN_per (f (x % N))).map_mod_nat]
    have h_zero : (L.map ψ).prod = 0 := by rw [← map_list_prod ψ L, h_prod, map_zero]
    obtain ⟨g, hg, hψg⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h_zero)
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    exact hf k (sub_eq_zero.mp (by simpa [map_sub] using hψg))

end Eval

section Limit

/-- Every element of `periodicSequences R S` has a factorial period `n !`. -/
theorem exists_periodic_factorial {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (y : periodicSequences R S) : ∃ n : ℕ, Function.Periodic y.val n ! := by
  obtain ⟨n, hn, hper⟩ := mem_periodicSequences_iff.mp y.property
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn le_rfl
  exact ⟨n, by rw [hc, mul_comm]; exact hper.nat_mul c⟩

/-- A sequence of indices `a : ℕ → ℕ` that is eventually constant modulo `n !` for every `n : ℕ`
induces a ring homomorphism `lim : periodicSequences R S →+* S` evaluating each `n !`-periodic
sequence at `a n`. -/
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

variable {R S D E : Type*} [CommRing R] [Ring S] [Algebra R S] [Ring D] [NoZeroDivisors D]
  [CommRing E] [IsDomain E]

/-- The Kummer-torsor universal property of `periodicSequences R S` for ring homomorphisms.
Let `ζ`, `r`, `u` be multiplicative characters of `(ℚ≥0, +)` into an integral domain `E`, with
`ζ a` a primitive `a.den`-th root of unity for every `a : ℚ≥0`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`. Given a ring homomorphism `f : S →+* D` into a ring `D` without zero
divisors, any map `s : D → E`, and periodic sequences `x n` satisfying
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
  let q (n : ℕ) : Multiplicative ℚ≥0 := ofAdd (n ! : ℚ≥0)⁻¹
  have h_one (n : ℕ) : ofAdd (1 : ℚ≥0) = q n ^ n ! := by
    simp [q, ← ofAdd_nsmul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ≥0).mpr (Nat.factorial_ne_zero n))]
  have h_prim (n : ℕ) : IsPrimitiveRoot (ζ (q n)) n ! := by
    simpa [q, NNRat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      using hζ (q n)
  have h_root (n : ℕ) : ∃ k ∈ Finset.range n !, ζ (q n) ^ k * r (q n) = u (q n) := by
    have h_pow : u (q n) ^ n ! = r (q n) ^ n ! := by simpa [h_one n] using hu
    rwa [← Polynomial.mem_nthRoots (Nat.factorial_pos n), (h_prim n).nthRoots_eq rfl,
      Multiset.mem_map] at h_pow
  choose a ha_lt ha using h_root
  have h_mod (n k : ℕ) (hk : ζ (q n) ^ k * r (q n) = u (q n)) : a n = k % n ! := by
    have hr : r (q n) ≠ 0 := ne_zero_pow (Nat.factorial_ne_zero n) (by rwa [← map_pow, ← h_one n])
    refine (h_prim n).pow_inj (Finset.mem_range.mp (ha_lt n)) (Nat.mod_lt k (Nat.factorial_pos n))
      (mul_right_cancel₀ hr ?_)
    rw [← pow_eq_pow_mod k (h_prim n).pow_eq_one, ha, hk]
  have h_large (t : Multiplicative ℚ≥0) : ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t := by
    filter_upwards [mem_atTop t.toAdd.den] with m hm
    have h_pow : q m ^ (t.toAdd.num * (m ! / t.toAdd.den)) = t := toAdd.injective <| by
      simp only [q, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_div (Nat.dvd_factorial t.toAdd.den_pos hm)
          (Nat.cast_ne_zero.mpr t.toAdd.den_pos.ne')]
      rw [mul_assoc, div_mul_eq_mul_div,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
        one_div, ← div_eq_mul_inv, NNRat.num_div_den]
    rw [← h_pow, map_pow, map_pow, ← ha m, MonoidHom.mul_apply, MonoidHom.pow_apply]
  obtain ⟨lim, hlim⟩ := exists_ringHom_of_eventually_mod (R := R) (S := S) a fun n ↦
    (h_large (q n)).mono fun m hm ↦ by
      rw [← h_mod n (a m) hm, Nat.mod_eq_of_lt (Finset.mem_range.mp (ha_lt n))]
  refine ⟨f.comp lim, ⟨RingHom.ext fun c ↦ by simp [hlim (const R S c) 0 fun _ ↦ by simp],
    fun t ↦ ?_⟩, fun ψ ⟨hψ_comp, hψ⟩ ↦ ?_⟩
  · obtain ⟨n, hper⟩ := exists_periodic_factorial (x t)
    obtain ⟨m, hm1, hm2⟩ := ((h_large (q n)).and (h_large t)).exists
    rw [RingHom.comp_apply, hlim (x t) n hper, h_mod n (a m) hm1, hper.map_mod_nat, hx, hm2]
  · subst hψ_comp
    ext y
    obtain ⟨n, hper⟩ := exists_periodic_factorial y
    obtain ⟨k, hk⟩ := exists_eq_eval ψ ![y, x (q n)]
    have hk1 : ψ (x (q n)) = ψ (const R S ((x (q n)).val k)) := hk 1
    have h_exp : (ζ ^ k * r) (q n) = u (q n) := by
      rw [← hx, ← hψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hk1]
    rw [RingHom.comp_apply, hlim y n hper, h_mod n k h_exp, hper.map_mod_nat]
    exact hk 0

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
