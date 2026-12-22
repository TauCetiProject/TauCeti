/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# The number of points of a given minimal period

Let `f : α → α` be a self-map and `m ≠ 0`. A point is fixed by `f^[n]`, `n ≠ 0`, exactly when its
minimal period divides `n` (`Function.isPeriodicPt_iff_minimalPeriod_dvd`), so the set
`Function.ptsOfPeriod f n` of points fixed by `f^[n]` is the disjoint union of the sets of points
of minimal period `k`, for the divisors `k` of `n`. When `f^[n]` has finitely many fixed points,
this gives

`#Fix(f^[n]) = ∑_{k ∣ n} #{x | minimalPeriod f x = k}`

(`Function.natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq`). If `f^[m]` has
finitely many fixed points, then so has `f^[n]` for each divisor `n` of `m`, and Möbius inversion
on the divisors of `m` gives the number of points of minimal period `m`:

`#{x | minimalPeriod f x = m} = ∑_{k ∣ m} μ (m / k) #Fix(f^[k])`

(`Function.natCard_setOfPred_minimalPeriod_eq_sum_moebius`). The points of minimal period `m`
form the disjoint union of the orbits of their points, and each orbit has exactly `m` points, so
`m` divides their number (`Function.dvd_natCard_setOfPred_minimalPeriod_eq`). If there are
infinitely many such points, `Nat.card` takes the value `0`, and the divisibility still holds.

Both statements need `m ≠ 0`: the points of minimal period `0` are the points that are not
periodic, and every point is fixed by `f^[0] = id`.

## Main statements

* `Function.ptsOfPeriod_eq_fixedPoints_iterate`: the points of period `n` are the fixed points of
  `f^[n]`.
* `Function.natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq`: the number of points
  of period `n ≠ 0` is the sum over the divisors `k` of `n` of the number of points of minimal
  period `k`.
* `Function.natCard_setOfPred_minimalPeriod_eq_sum_moebius`: the Möbius inversion of this sum.
* `Function.dvd_natCard_setOfPred_minimalPeriod_eq`: `m ≠ 0` divides the number of points of
  minimal period `m`.
* `Function.exists_minimalPeriod_eq_and_eq_insert_range`: for a prime `m`, a set of `m + 1` points
  of period `m`, mapped into itself by `f` and containing exactly one fixed point of `f`, is that
  fixed point and one orbit of least period `m`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, arXiv:0808.3489v1 (2008), equations (2) and (3).
-/

public section

open scoped ArithmeticFunction.Moebius

namespace Function

variable {α : Type*} {f : α → α} {m n : ℕ}

/-- The points of period `n` of `f` are the fixed points of the `n`-th iterate of `f`. -/
theorem ptsOfPeriod_eq_fixedPoints_iterate (f : α → α) (n : ℕ) :
    ptsOfPeriod f n = fixedPoints f^[n] :=
  -- `IsPeriodicPt f n x` is defined as `IsFixedPt f^[n] x`.
  (rfl)

/-- **Points of period `n` by minimal period.** If `n ≠ 0` and `f` has finitely many points of
period `n`, their number is the sum, over the divisors `k` of `n`, of the number of points of
minimal period `k`. -/
theorem natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq (hn : n ≠ 0)
    (h : (ptsOfPeriod f n).Finite) :
    Nat.card (ptsOfPeriod f n) = ∑ k ∈ n.divisors, Nat.card {x | minimalPeriod f x = k} := by
  classical
  have hmaps : Set.MapsTo (minimalPeriod f) (h.toFinset : Set α) (n.divisors : Set ℕ) :=
    fun x hx ↦ Nat.mem_divisors.2
      ⟨isPeriodicPt_iff_minimalPeriod_dvd.1 (mem_ptsOfPeriod.1 (h.mem_toFinset.1 hx)), hn⟩
  rw [Nat.card_eq_card_finite_toFinset h, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  -- The points of minimal period `k ∣ n` all have period `n`.
  congr 1
  ext x
  simp only [Finset.coe_filter, h.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro rfl
  exact mem_ptsOfPeriod.2 (isPeriodicPt_iff_minimalPeriod_dvd.2 (Nat.dvd_of_mem_divisors hk))

/-- **Möbius inversion for the number of points of minimal period `m`.** If `m ≠ 0` and `f` has
finitely many points of period `m`, the number of points of minimal period `m` is
`∑_{k ∣ m} μ (m / k) #Fix(f^[k])`. -/
theorem natCard_setOfPred_minimalPeriod_eq_sum_moebius (hm : m ≠ 0)
    (h : (ptsOfPeriod f m).Finite) :
    (Nat.card {x | minimalPeriod f x = m} : ℤ) =
      ∑ k ∈ m.divisors, μ (m / k) * (Nat.card (ptsOfPeriod f k) : ℤ) := by
  have hsum : ∀ n > 0, n ∈ {n | n ∣ m} → ∑ k ∈ n.divisors,
      (Nat.card {x | minimalPeriod f x = k} : ℤ) = Nat.card (ptsOfPeriod f n) := fun n hn hnm ↦ by
    have hfin : (ptsOfPeriod f n).Finite :=
      h.subset fun x hx ↦ mem_ptsOfPeriod.2 ((mem_ptsOfPeriod.1 hx).trans_dvd hnm)
    exact_mod_cast
      (natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq hn.ne' hfin).symm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on {n | n ∣ m}
    (fun _ _ hab hb ↦ hab.trans hb)).1 hsum m (Nat.pos_of_ne_zero hm) (dvd_refl m)
  rw [← hinv, Nat.sum_divisorsAntidiagonal' (fun a b ↦ μ a • (Nat.card (ptsOfPeriod f b) : ℤ))]
  simp only [smul_eq_mul]

/-- **The number of points of minimal period `m` is divisible by `m`.** For `m ≠ 0`, `m` divides
the number of points of minimal period `m` of `f`. If there are infinitely many such points,
`Nat.card` gives `0`. -/
theorem dvd_natCard_setOfPred_minimalPeriod_eq (hm : m ≠ 0) :
    m ∣ Nat.card {x | minimalPeriod f x = m} := by
  set S := {x | minimalPeriod f x = m}
  rcases S.finite_or_infinite with hS | hS
  swap
  · have := hS.to_subtype
    rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero m
  have hper : S ⊆ periodicPts f := fun x (hx : minimalPeriod f x = m) ↦
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hx]; exact Nat.pos_of_ne_zero hm)
  -- `S` is the disjoint union of the orbits of its points, each with exactly `m` points.
  obtain ⟨ι, _, p, hpS, hcover, hdisj⟩ := exists_orbit_representatives hS hper
  have hp (i : ι) : minimalPeriod f (p i) = m := hpS i
  -- The points of `S` are the points `f^[j] (p i)` with `j < m`, each one counted once.
  let e : ι × Fin m → S := fun ij ↦ ⟨f^[ij.2] (p ij.1),
    (minimalPeriod_apply_iterate (hper (hpS ij.1)) ij.2).trans (hp ij.1)⟩
  have he : Bijective e := by
    refine ⟨fun ⟨i, j⟩ ⟨i', j'⟩ hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hij : f^[j] (p i) = f^[j'] (p i') := Subtype.ext_iff.1 hij
      have hii' : i' = i := hdisj (j := m - j + j') <| by
        rw [iterate_add_apply, ← hij, ← iterate_add_apply, Nat.sub_add_cancel j.isLt.le, ← hp i]
        exact isPeriodicPt_minimalPeriod f (p i)
      subst hii'
      rw [iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hp]; exact j.isLt)
        (by rw [hp]; exact j'.isLt)] at hij
      rw [Fin.ext hij]
    · obtain ⟨i, j, hj⟩ := hcover x hx
      have hj' : f^[j % m] (p i) = x := by rw [← hp i, iterate_mod_minimalPeriod_eq, hj]
      exact ⟨⟨i, ⟨j % m, Nat.mod_lt j (Nat.pos_of_ne_zero hm)⟩⟩, Subtype.ext hj'⟩
  rw [← Nat.card_eq_of_bijective e he, Nat.card_prod, Nat.card_fin]
  exact dvd_mul_left m _

/-- **One orbit of prime period from a count of periodic points.** Let `S` be a set of `m + 1`
points of period `m`, for a prime `m`, which `f` maps into itself and in which `x₀` is the only
fixed point of `f`. Then the points of `S` other than `x₀` form one orbit of least period `m`. -/
theorem exists_minimalPeriod_eq_and_eq_insert_range {x₀ : α} (hm : m.Prime) {S : Set α}
    (hS : ∀ z ∈ S, IsPeriodicPt f m z) (hSf : Set.MapsTo f S S) (hx₀ : x₀ ∈ S)
    (hfx₀ : IsFixedPt f x₀) (hfix : ∀ z ∈ S, IsFixedPt f z → z = x₀) (hcard : S.ncard = m + 1) :
    ∃ q, minimalPeriod f q = m ∧ S = insert x₀ (Set.range fun i : Fin m ↦ f^[i] q) := by
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hcard' : (S \ {x₀}).ncard = m := by
    have := Set.ncard_sdiff_singleton_add_one hx₀ hfin
    omega
  obtain ⟨q, hqS, hqx₀⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := S \ {x₀}) (by rw [hcard']; exact hm.ne_zero)
  have hqx₀' : q ≠ x₀ := Set.mem_singleton_iff.not.1 hqx₀
  -- `q` is not fixed by `f`, so its least period is the prime `m`.
  have hper : minimalPeriod f q = m :=
    minimalPeriod_eq_prime (hp := ⟨hm⟩) (hS q hqS) fun h ↦ hqx₀' (hfix q hqS h)
  -- Its orbit consists of `m` distinct points of `S` other than `x₀`, hence is all of them.
  have hsub : (Set.range fun i : Fin m ↦ f^[i] q) ⊆ S \ {x₀} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨hSf.iterate i hqS, fun h ↦ hqx₀' ?_⟩
    -- If `f^[i] q = x₀`, then `q = f^[m - i] (f^[i] q) = x₀`.
    have hi : f^[i] q = x₀ := Set.mem_singleton_iff.1 h
    rw [← (hS q hqS).eq, ← Nat.sub_add_cancel i.isLt.le, iterate_add_apply, hi,
      iterate_fixed hfx₀]
  have hinj : Injective fun i : Fin m ↦ f^[i] q := fun i j h ↦ Fin.ext <|
    iterate_injOn_Iio_minimalPeriod (by simp [hper]) (by simp [hper]) h
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard', Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin])
    hfin.sdiff
  refine ⟨q, hper, ?_⟩
  rw [heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx₀]

end Function
