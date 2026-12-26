/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.QCalculus.Series
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Charpoly.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Polynomial.Monic.Multiplicative

/-!
# Matrices by characteristic polynomial, and the cycle index at size weights

Let `F` be a field with `q` elements. For a monic irreducible polynomial `f` over `F` put
`u_f = q ^ (-deg f)`, write `v_f(p)` for the multiplicity of `f` in `p`, and let
`(u; u)_k = ∏_{i=1}^{k} (1 - uⁱ)`.

This file counts the matrices with a given characteristic polynomial `p` of degree `n`: divided by
`|GLₙ|`, their number is `∏_f u_f ^ v_f(p) / (u_f; u_f)_{v_f(p)}`. Both sides satisfy the recursion
`q ^ deg p * A(p) = ∑_{r ∣ p} A(r)` of `TauCeti.LinearAlgebra.Charpoly.Card`.

Since the count is a product of local factors, its generating function is an Euler product:
`∑_n |GLₙ|⁻¹ (∑_M ∏_f t_f ^ v_f(χ_M)) xⁿ = ∏_f U_{u_f}(u_f t_f x ^ deg f)`,
where `M` runs over the `n × n` matrices, `χ_M` is the characteristic polynomial, the `t_f` are
arbitrary elements of a commutative `ℚ`-algebra, and `U_u(y) = ∑_k yᵏ / (u; u)_k`.
In terms of the primary decomposition of `F ^ n` under `M`, given by a partition `λ_f` for each `f`,
the multiplicity `v_f(χ_M)` is `|λ_f|`. So the left side is the cycle index of the matrix algebra
with the indeterminate of the pair `(f, λ)` set to `t_f ^ |λ|`, and the identity is Stanley's
Corollary 1.10.10.

## Main results

* `Polynomial.Monic.natCard_charpoly_div_natCard_GL`: the number of matrices with a given
  characteristic polynomial, divided by `|GLₙ|`.
* `Polynomial.Monic.natCard_charpoly_eq`: the number itself.
* `TauCeti.hasProd_mk_finsum_finprod_pow_multiplicity_charpoly`: the cycle index at the weights
  `t_f ^ |λ|`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Corollary 1.10.10.
* I. Reiner, *On the number of matrices with given characteristic polynomial*, Illinois J. Math. 5
  (1961), 324–329.
* A form of Corollary 1.10.10 over `ℝ`, with each factor written as an infinite product, is
  `hasProd_matrixCycleIndicatorHat` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). It is deduced there from the cycle
  index in all indeterminates and the centralizer counts. The proof here does not use either.
-/

public section

open Finset Module Polynomial

namespace TauCeti

open _root_.TauCeti.Polynomial (MonicIrreducible)

variable {F : Type*} [Field F] [Finite F]

/-- With `q` the order of a finite field, no `1 - (q⁻¹) ^ (d (n + 1))` with `d > 0` vanishes. -/
private theorem isUnit_one_sub_inv_natCard_pow {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    IsUnit (1 - ((Nat.card F : ℚ)⁻¹ ^ d) ^ (n + 1)) := by
  have h1 : (Nat.card F : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card)
  exact isUnit_iff_ne_zero.mpr (sub_pos.mpr (pow_lt_one₀ (by positivity)
    (pow_lt_one₀ (by positivity) h1 hd) n.succ_ne_zero)).ne'

/-- The partial sums of the coefficients `uʲ / (u; u)_j` are `1 / (u; u)_k`. -/
private theorem sum_range_pow_div_qPochhammer {u : ℚ} (hu : ∀ n, IsUnit (1 - u ^ (n + 1)))
    (k : ℕ) :
    ∑ j ∈ range (k + 1), u ^ j / qPochhammer u u j = (qPochhammer u u k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk (n : ℕ) : qPochhammer u u n ≠ 0 :=
      ((isUnit_qPochhammer_self_iff u n).mpr fun i _ ↦ hu i).ne_zero
    have h := qPochhammer_succ u u k
    have hs := hk (k + 1)
    have hk' := hk k
    rw [← pow_succ'] at h
    rw [sum_range_succ, ih, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hk' hs,
      div_eq_div_iff (mul_ne_zero hk' hs) hs, h]
    ring

/-- The local factors `uᵏ / (u; u)ₖ`, `u = q ^ (-deg f)`, satisfy the recursion of
`Polynomial.Monic.natCard_pow_mul_natCard_charpoly_div_natCard_GL`. -/
private theorem natCard_pow_mul_finprod_multiplicity {p : F[X]} (hp : p.Monic) :
    (Nat.card F : ℚ) ^ p.natDegree *
        ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p /
          qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            (multiplicity f.val p) =
      ∑ r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val r /
          qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            (multiplicity f.val r) := by
  have hq : (Nat.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let u (f : MonicIrreducible F) : ℚ := (Nat.card F : ℚ)⁻¹ ^ f.val.natDegree
  rw [Polynomial.sum_monic_dvd_finprod_multiplicity
    (c := fun f k ↦ u f ^ k / qPochhammer (u f) (u f) k) (by simp) hp,
    ← hp.finprod_pow_natDegree_mul_multiplicity]
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ (Nat.card F : ℚ) ^ (f.val.natDegree * k)) (by simp),
    Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ u f ^ k / qPochhammer (u f) (u f) k) (by simp),
    Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ ∑ j ∈ range (k + 1), u f ^ j / qPochhammer (u f) (u f) j) (by simp),
    ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun f _ ↦ ?_
  rw [sum_range_pow_div_qPochhammer (isUnit_one_sub_inv_natCard_pow f.property.2.natDegree_pos.ne'),
    pow_mul, ← mul_div_assoc, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_pow, one_div]

/-- **The number of matrices with a given characteristic polynomial**, as a proportion of `|GLₙ|`.
Over a field with `q` elements let `p` be monic of degree `n`, and for a monic irreducible `f` let
`u_f = q ^ (-deg f)` and let `v_f(p)` be the multiplicity of `f` in `p`. The number of `n × n`
matrices with characteristic polynomial `p`, divided by `|GLₙ|`, is
`∏_f u_f ^ v_f(p) / (u_f; u_f)_{v_f(p)}`, where `(u; u)_k = ∏_{i=1}^{k} (1 - uⁱ)`. -/
theorem _root_.Polynomial.Monic.natCard_charpoly_div_natCard_GL {p : F[X]} (hp : p.Monic) :
    (Nat.card {A : Matrix (Fin p.natDegree) (Fin p.natDegree) F // A.charpoly = p} /
        Nat.card (GL (Fin p.natDegree) F) : ℚ) =
      ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p /
        qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
          (multiplicity f.val p) := by
  classical
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · obtain rfl := hp.natDegree_eq_zero.mp h0
    have hone (f : MonicIrreducible F) : multiplicity f.val 1 = 0 :=
      multiplicity_eq_zero_of_not_dvd fun h ↦ f.property.2.not_isUnit (isUnit_of_dvd_one h)
    have : IsEmpty (Fin (1 : F[X]).natDegree) := by simpa only [h0] using Fin.isEmpty
    simp [hone, Nat.card_unique]
  have hq : (Nat.card F : ℚ) ^ p.natDegree - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact (one_lt_pow₀ (by exact_mod_cast Finite.one_lt_card) hpos.ne').ne'
  have hmem : p ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hp, dvd_rfl⟩
  have hA := hp.natCard_pow_mul_natCard_charpoly_div_natCard_GL
  have hB := natCard_pow_mul_finprod_multiplicity hp
  rw [← add_sum_erase _ _ hmem] at hA hB
  rw [sum_congr rfl fun r hr ↦ ?_] at hA
  · refine mul_left_cancel₀ hq ?_
    linear_combination hA - hB
  · obtain ⟨hne, hr⟩ := mem_erase.mp hr
    obtain ⟨hrm, hrp⟩ := (Set.Finite.mem_toFinset _).mp hr
    refine ih _ (lt_of_le_of_ne (natDegree_le_of_dvd hrp hp.ne_zero) fun h ↦ hne ?_) hrm rfl
    exact (eq_of_monic_of_dvd_of_natDegree_le hrm hp hrp h.ge).symm

/-- **Reiner's formula for the number of matrices with a given characteristic polynomial.** Over a
field with `q` elements let `p` be monic of degree `n`, with a monic irreducible `f` of multiplicity
`v_f(p)` in `p`. The number of `n × n` matrices with characteristic polynomial `p` is
`q ^ (n (n - 1)) ∏_{i=1}^{n} (1 - q⁻ⁱ) / ∏_f ∏_{i=1}^{v_f(p)} (1 - q ^ (-i deg f))`. -/
theorem _root_.Polynomial.Monic.natCard_charpoly_eq {p : F[X]} (hp : p.Monic) :
    (Nat.card {A : Matrix (Fin p.natDegree) (Fin p.natDegree) F // A.charpoly = p} : ℚ) =
      (Nat.card F : ℚ) ^ (p.natDegree * (p.natDegree - 1)) *
        qPochhammer (Nat.card F : ℚ)⁻¹ (Nat.card F : ℚ)⁻¹ p.natDegree /
          ∏ᶠ f : MonicIrreducible F, qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) (multiplicity f.val p) := by
  have hq : (Nat.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGL : (Nat.card (GL (Fin p.natDegree) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsq : p.natDegree * p.natDegree = p.natDegree * (p.natDegree - 1) + p.natDegree := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hu : ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p
      = ((Nat.card F : ℚ) ^ p.natDegree)⁻¹ := by
    simp_rw [← pow_mul]
    rw [hp.finprod_pow_natDegree_mul_multiplicity, inv_pow]
  have hdiv := hp.natCard_charpoly_div_natCard_GL
  rw [finprod_div_distrib
    (Polynomial.hasFiniteMulSupport_multiplicity
      (c := fun f k ↦ ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k) (by simp) hp)
    (Polynomial.hasFiniteMulSupport_multiplicity
      (c := fun f k ↦ qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
        ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) k) (by simp) hp), hu, div_eq_iff hGL,
    Matrix.natCast_natCard_GL_eq_pow_mul_qPochhammer hq, Fintype.card_fin, hsq, pow_add] at hdiv
  rw [hdiv]
  field_simp

section CycleIndex

open PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A] (t : MonicIrreducible F → A)

/-- The coefficients of the factor of the product at `f`: with `u = q ^ (-deg f)`, the coefficient
of `xᵏ` in `∏_{r ≥ 1} (1 - uʳ t_f x)⁻¹` is `t_f ^ k * (uᵏ / (u; u)ₖ)`. -/
private theorem coeff_rescale_qPochhammerInvSeries (f : MonicIrreducible F) (k : ℕ) :
    coeff k (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
        (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))) =
      t f ^ k * algebraMap ℚ A (((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k /
        qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
          k) := by
  generalize hu : (Nat.card F : ℚ)⁻¹ ^ f.val.natDegree = u
  have hk : IsUnit (qPochhammer u u k) := (isUnit_qPochhammer_self_iff _ k).mpr
    fun i _ ↦ hu ▸ isUnit_one_sub_inv_natCard_pow f.property.2.natDegree_pos.ne' i
  rw [coeff_rescale, coeff_qPochhammerInvSeries, ← map_qPochhammer, ← hk.map_ringInverse,
    Ring.inverse_eq_inv', div_eq_mul_inv, map_mul, map_pow, mul_pow]
  ac_rfl

/-- The product over `f` of the coefficients of `x ^ v_f(p)` in the factors is the contribution of
the matrices with characteristic polynomial `p` to the cycle index. -/
private theorem finprod_coeff_rescale_qPochhammerInvSeries {p : F[X]} (hp : p.Monic) :
    ∏ᶠ f : MonicIrreducible F, coeff (multiplicity f.val p)
        (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
          (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))) =
      (∏ᶠ f : MonicIrreducible F, t f ^ multiplicity f.val p) * algebraMap ℚ A
        (Nat.card {M : Matrix (Fin p.natDegree) (Fin p.natDegree) F // M.charpoly = p} /
          Nat.card (GL (Fin p.natDegree) F)) := by
  let c (f : MonicIrreducible F) (k : ℕ) : ℚ := ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k /
    qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) k
  have hc (f : MonicIrreducible F) : c f 0 = 1 := by simp [c]
  have ht := Polynomial.hasFiniteMulSupport_multiplicity (c := fun f k ↦ t f ^ k) (by simp) hp
  have hcA := Polynomial.hasFiniteMulSupport_multiplicity (c := fun f k ↦ algebraMap ℚ A (c f k))
    (by simp [hc]) hp
  simp_rw [coeff_rescale_qPochhammerInvSeries]
  rw [finprod_mul_distrib ht hcA,
    ← map_finprod _ (Polynomial.hasFiniteMulSupport_multiplicity hc hp),
    hp.natCard_charpoly_div_natCard_GL]

variable [TopologicalSpace A]

open scoped PowerSeries.WithPiTopology in
/-- **The cycle index of the matrix algebra at the weights `t_f ^ v_f(χ_M)`** (EC1,
Corollary 1.10.10). Let `F` be a field with `q` elements, let `A` be a commutative `ℚ`-algebra, and
let `t_f ∈ A` for every monic irreducible polynomial `f` over `F`. Weight an `n × n` matrix `M` by
`∏_f t_f ^ v_f(χ_M)`, where `v_f(χ_M)` is the multiplicity of `f` in the characteristic polynomial.
Then, with `u_f = q ^ (-deg f)`,

`∑_n |GLₙ|⁻¹ (∑_M ∏_f t_f ^ v_f(χ_M)) xⁿ = ∏_f U_{u_f}(u_f t_f x ^ deg f)`,

where `U_u(y) = ∑_k yᵏ / (u; u)_k` is `TauCeti.qPochhammerInvSeries`. The product converges
coefficientwise for every topology on `A`. -/
theorem hasProd_mk_finsum_finprod_pow_multiplicity_charpoly :
    HasProd (fun f : MonicIrreducible F ↦
        expand f.val.natDegree f.property.2.natDegree_pos.ne'
          (rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
            (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)))))
      (mk fun n ↦ (Nat.card (GL (Fin n) F) : ℚ)⁻¹ • ∑ᶠ M : Matrix (Fin n) (Fin n) F,
        ∏ᶠ f : MonicIrreducible F, t f ^ multiplicity f.val M.charpoly) := by
  classical
  convert Polynomial.hasProd_expand_monicIrreducible
    (G := fun f : MonicIrreducible F ↦
      rescale (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) * t f)
        (qPochhammerInvSeries (algebraMap ℚ A ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree))))
    (fun f ↦ by simp [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]) using 2
  funext n
  let := Fintype.ofFinite (Matrix (Fin n) (Fin n) F)
  have hmem (M : Matrix (Fin n) (Fin n) F) : M.charpoly ∈ Polynomial.monicsOfDegree F n :=
    Polynomial.mem_monicsOfDegree.mpr ⟨M.charpoly_monic, by simp [M.charpoly_natDegree_eq_dim]⟩
  rw [finsum_eq_sum_of_fintype, ← sum_fiberwise_of_maps_to (g := Matrix.charpoly) fun M _ ↦ hmem M,
    smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hpm, rfl⟩ := Polynomial.mem_monicsOfDegree.mp hp
  rw [finprod_coeff_rescale_qPochhammerInvSeries t hpm,
    sum_congr rfl fun M hM ↦ by rw [(mem_filter.mp hM).2], sum_const, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, div_eq_mul_inv, map_mul, map_natCast, Algebra.smul_def,
    nsmul_eq_mul]
  ac_rfl

end CycleIndex

end TauCeti
