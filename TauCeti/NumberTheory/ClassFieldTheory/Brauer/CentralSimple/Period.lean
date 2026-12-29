/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Index
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
import Mathlib.FieldTheory.Galois.Sylow
import TauCeti.Algebra.CentralSimple.FiniteGalois

/-!
# Period and index of a Brauer class

The **period** of a finite-dimensional central simple algebra `A` over a field `K` is the order of
its class in the Brauer group, and its **index** `TauCeti.Algebra.index K A` is the degree of the
division algebra in its Wedderburn presentation. This file proves, over every field, that the
period divides the index and that the two have the same prime divisors.

A finite separable extension `L/K` that splits a Brauer class `x` kills it after multiplication by
`[L : K]` (`TauCeti.BrauerGroup.pow_finrank_eq_one_of_baseChange_eq_one`). Indeed, read in the
cohomological Brauer group through `TauCeti.ClassFieldTheory.brauerGroupEquivBr`, scalar extension
to `L` is restriction (`TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange`), and corestriction
after restriction is multiplication by `[L : K]` (`TauCeti.ClassFieldTheory.brCor_brRes`). Every
central simple algebra has a separable splitting field of degree its index
(`TauCeti.Algebra.exists_isSplittingField_finrank_eq_index`), so its period divides its index
(`TauCeti.BrauerGroup.orderOf_mk_dvd_index`, and `BrauerGroup.orderOf_dvd_index` for classes).

Conversely, let `p` be a prime not dividing the period of `x`. Split `x` by a finite Galois
extension `L/K` and let `F` be the fixed field of a Sylow `p`-subgroup of `Gal(L/K)`. Over `F`, the
class of `x` is split by `L`, so its order divides `[L : F]`, a power of `p`; it also divides the
period of `x`, so the class dies over `F`. Hence the index of `x` divides `[F : K]`, which is prime
to `p` (`BrauerGroup.dvd_index_iff_dvd_orderOf`, `BrauerGroup.primeFactors_index`).

Over a number field the period and the index are in fact equal (`BrauerGroup.orderOf_eq_index`);
over a general field they need not be.

## Main results

* `TauCeti.BrauerGroup.pow_finrank_eq_one_of_baseChange_eq_one`: a Brauer class split by a finite
  separable extension `L/K` has order dividing `[L : K]`.
* `TauCeti.BrauerGroup.orderOf_mk_dvd_index`, `BrauerGroup.orderOf_dvd_index`: the period of a
  central simple algebra, or of a Brauer class, divides its index.
* `BrauerGroup.dvd_index_iff_dvd_orderOf`, `BrauerGroup.primeFactors_index`: the period and the
  index of a Brauer class have the same prime divisors.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), Proposition
  4.5.13.
* J.-L. Colliot-Thélène, *Algèbre simple centrale sur les corps de fonctions de deux variables
  (d'après A. J. de Jong)*, Séminaire Bourbaki, exposé 949 (2005), §2.2 and Proposition 2.2.
* J.-P. Serre, *Local Fields*, Chapter X, §5.
-/

public section

noncomputable section

namespace TauCeti.BrauerGroup

open Module ClassFieldTheory

universe u

variable {K : Type u} [Field K]

/-- **A Brauer class split by a finite separable extension `L/K` is killed by `[L : K]`.** -/
theorem pow_finrank_eq_one_of_baseChange_eq_one {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {x : BrauerGroup.{u, u} K}
    (h : baseChange K L x = 1) : x ^ finrank K L = 1 := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  apply Additive.ofMul.injective
  apply (brauerGroupEquivBr K).injective
  rw [ofMul_pow, map_nsmul, ← brCor_brRes K L σ, ← brauerGroupEquivBr_baseChange, h]
  simp

/-- **The period divides the index**: the order of the Brauer class of a finite-dimensional
central simple algebra divides its index. -/
theorem orderOf_mk_dvd_index (A : CSA.{u, u} K) : orderOf (mk A) ∣ Algebra.index K A := by
  obtain ⟨L, _, _, _, _, hL, hsplit⟩ := Algebra.exists_isSplittingField_finrank_eq_index K A
  rw [← hL]
  exact orderOf_dvd_of_pow_eq_one (pow_finrank_eq_one_of_baseChange_eq_one
    ((mk_mem_ker_baseChange_iff_isSplittingField K L).2 hsplit))

end TauCeti.BrauerGroup

namespace BrauerGroup

open Module
open TauCeti.BrauerGroup (baseChange baseChange_comp mk mk_mem_ker_baseChange_iff_isSplittingField)

universe u

variable {K : Type u} [Field K]

/-- **The period divides the index**: the order of a Brauer class divides its index. -/
theorem orderOf_dvd_index (x : BrauerGroup.{u, u} K) : orderOf x ∣ index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A => exact index_mk A ▸ TauCeti.BrauerGroup.orderOf_mk_dvd_index A

/-- **The period and the index have the same prime divisors**: a prime divides the index of a
Brauer class exactly when it divides its period. -/
theorem dvd_index_iff_dvd_orderOf (x : BrauerGroup.{u, u} K) {p : ℕ} (hp : p.Prime) :
    p ∣ index x ↔ p ∣ orderOf x := by
  refine ⟨fun hdvd ↦ ?_, fun h ↦ h.trans (orderOf_dvd_index x)⟩
  by_contra hpx
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
  -- Split `x` by a finite Galois extension `L`, and write `[L : K] = p ^ k * m` with `p ∤ m`.
  obtain ⟨L, _, _, hsplit⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K A
  have hL : baseChange K L (mk A) = 1 :=
    (mk_mem_ker_baseChange_iff_isSplittingField K L).2 hsplit
  obtain ⟨k, m, hm, hLK⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (finrank_pos (R := K) (M := L)).ne' p hp.ne_one
  -- The fixed field `F` of a Sylow `p`-subgroup of `Gal(L/K)` has `[L : F] = p ^ k` and
  -- `[F : K] = m`.
  obtain ⟨F, hF⟩ := IsGalois.exists_intermediateField_finrank_pow_prime (K := K) (L := L) hp
    (hLK ▸ dvd_mul_right _ _)
  have hFK : finrank K F = m := by
    have h := finrank_mul_finrank K F L
    rw [hF, hLK, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h
  -- Over `F` the class dies: its order divides both `p ^ k` and the period of `x`, which is prime
  -- to `p`.
  have hxF : baseChange K F (mk A) = 1 := by
    have hyL : baseChange F L (baseChange K F (mk A)) = 1 := by
      rw [← MonoidHom.comp_apply, baseChange_comp, hL]
    refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes ?_ (orderOf_map_dvd _ _)
      ((orderOf_dvd_index _).trans (hF ▸ index_dvd_finrank_of_baseChange_eq_one hyL)))
    exact Nat.Coprime.pow_right k (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpx))
  -- So the index divides `[F : K] = m`, which is prime to `p`.
  exact hm (hFK ▸ hdvd.trans (index_dvd_finrank_of_baseChange_eq_one hxF))

/-- **The period and the index of a Brauer class have the same prime factors.** -/
theorem primeFactors_index (x : BrauerGroup.{u, u} K) :
    (index x).primeFactors = (orderOf x).primeFactors := by
  have h0 : orderOf x ≠ 0 := ne_zero_of_dvd_ne_zero (index_ne_zero x) (orderOf_dvd_index x)
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, index_ne_zero, h0, not_false_eq_true, and_true]
  exact and_congr_right fun hp ↦ dvd_index_iff_dvd_orderOf x hp

end BrauerGroup
