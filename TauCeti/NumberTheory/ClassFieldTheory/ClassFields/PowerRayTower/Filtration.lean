/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Torsion
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.RingTheory.Valuation.GeomSum

/-!
# The congruence filtration of the Galois group of `K(p^∞ 𝔣)`

Let `K` be a number field, `p` a natural number and `𝔣` a modulus of `K`. The group
`G = Gal(K(p^∞ 𝔣)/K) ≅ lim_n Cl_{pⁿ 𝔣}` is filtered by the kernels `Uₘ` of its projections to the
finite levels `Cl_{pᵐ 𝔣}`, equivalently of restriction to the ray class fields `K(pᵐ 𝔣)`. This file
shows that, once `m ≥ 1` and no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`, the
filtration from `Uₘ` on behaves like the filtration `pᵐ ℤ_p^d` of `ℤ_p^d`, `d = [K : ℚ]`:
`[Uₘ : Uₙ] = p ^ (d (n - m))`, and for `p` prime and `m ≥ 2` raising to the `p`-th power maps
`Uₘ` bijectively onto `Uₘ₊₁`. When `𝓞 K` has finitely many units, as for an imaginary quadratic
field, the hypothesis on units holds for all large `m`
(`TauCeti.ClassFieldTheory.exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot`). These are the
inputs from which `Uₘ ≅ ℤ_p^d` follows, and with it the identification of the torsion-free
quotient of the CM ray group with `ℤ_p²`.

Two facts about the finite levels drive the argument. Write `K_{n,m}` for the kernel of the
transition map `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}`, for `m ≤ n`.

* *Counting.* For `1 ≤ m ≤ n` the moduli `pᵐ 𝔣` and `pⁿ 𝔣` have the same prime divisors, so
  Euler's totient for ideals gives `#(𝓞 K ⧸ pⁿ 𝔣)ˣ = p ^ (d (n - m)) · #(𝓞 K ⧸ pᵐ 𝔣)ˣ`
  (`TauCeti.ClassFieldTheory.card_units_quotient_rayTowerModulus`). The ray class number formula
  then gives `#K_{n,m} · [Eₘ : Eₙ] = p ^ (d (n - m))`, with `Eₖ` the units of `𝓞 K` congruent to
  one modulo `pᵏ 𝔣` (`TauCeti.ClassFieldTheory.card_ker_classMap_rayTowerModulus_mul_relIndex`).
* *Powers.* For `k ≥ 1`, if `x` is congruent to one modulo `pᵏ 𝔣` then `x ^ p` is congruent to one
  modulo `pᵏ⁺¹ 𝔣`: at a prime `v ∣ p` the bound `v (x - 1) ≤ v p` gives
  `v (x ^ p - 1) ≤ v (x - 1) · max (v p) (v (x - 1)) = v (x - 1) · v p`
  (`Valuation.map_one_add_pow_pow_sub_one_le`). Hence
  `c ↦ c ^ p` maps `K_{n,m}` into `K_{n,m+1}`, and `K_{n,m}` has exponent dividing `p ^ (n - m)`
  (`TauCeti.ClassFieldTheory.pow_pow_eq_one_of_classMap_eq_one`).

Conversely, when `p` is prime and no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`,
`TauCeti.ClassFieldTheory.classMap_eq_one_of_pow_eq_one` says that the `p`-th power map on
`K_{n+1,m}` has kernel exactly `K_{n+1,n}`. Comparing orders, it maps `K_{n+1,m}` onto `K_{n+1,m+1}`
(`TauCeti.ClassFieldTheory.map_powMonoidHom_ker_classMap`). These `p`-th roots are unique at
level `n`, so they assemble to a `p`-th root in the inverse limit, and `x ↦ x ^ p` maps `Uₘ` onto
`Uₘ₊₁`; it is injective on `Uₘ` because `Uₘ` is torsion-free
(`TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_proj_eq_one`).

## Main results

* `TauCeti.ClassFieldTheory.card_units_quotient_rayTowerModulus`: residue units along the tower.
* `TauCeti.ClassFieldTheory.card_ker_classMap_rayTowerModulus`: when no unit `u ≠ 1` is congruent
  to one modulo `pᵐ 𝔣`, `#K_{n,m} = p ^ ([K : ℚ] (n - m))` for `1 ≤ m ≤ n`.
* `TauCeti.ClassFieldTheory.pow_pow_eq_one_of_classMap_eq_one`: `K_{n,m}` is killed by
  `p ^ (n - m)`.
* `TauCeti.ClassFieldTheory.map_powMonoidHom_ker_classMap`: `p`-th powers map `K_{n+1,m}` onto
  `K_{n+1,m+1}`.
* `TauCeti.ClassFieldTheory.relIndex_ker_proj_rayTowerClassGroupTower`,
  `TauCeti.ClassFieldTheory.map_powMonoidHom_ker_proj_rayTowerClassGroupTower` and
  `TauCeti.ClassFieldTheory.injOn_pow_ker_proj_rayTowerClassGroupTower`: in `lim_n Cl_{pⁿ 𝔣}`,
  `[Uₘ : Uₙ] = p ^ ([K : ℚ] (n - m))`, and `x ↦ x ^ p` maps `Uₘ` bijectively onto `Uₘ₊₁`.
* `TauCeti.ClassFieldTheory.pow_pow_mem_ker_restrictNormalHom_rayTowerField`: for `1 ≤ m ≤ n`,
  the `p ^ (n - m)`-th power of an automorphism of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` is trivial
  on `K(pⁿ 𝔣)`.
* `TauCeti.ClassFieldTheory.relIndex_ker_restrictNormalHom_rayTowerField`,
  `TauCeti.ClassFieldTheory.exists_pow_eq_of_restrictNormalHom_eq_one`,
  `TauCeti.ClassFieldTheory.range_powMonoidHom_ker_restrictNormalHom_rayTowerField` and
  `TauCeti.ClassFieldTheory.injOn_pow_ker_restrictNormalHom_rayTowerField`: the same for the
  kernels of restriction from `K(p^∞ 𝔣)` to the fields `K(pᵐ 𝔣)`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IntermediateField IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

/-! ### Counting along the tower of moduli -/

/-- For `m, n ≥ 1` the moduli `pᵐ 𝔣` and `pⁿ 𝔣` have the same prime divisors. -/
private theorem mem_support_rayTowerModulus_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ (rayTowerModulus p 𝔣 m).support ↔ v.asIdeal ∣ (rayTowerModulus p 𝔣 n).finitePart := by
  rw [← Modulus.mem_support_iff, Modulus.mem_support_iff_exponent_ne_zero,
    Modulus.mem_support_iff_exponent_ne_zero, rayTowerModulus_exponent, rayTowerModulus_exponent]
  simp only [ne_eq, Nat.add_eq_zero_iff, mul_eq_zero]
  omega

/-- **Residue units along the tower.** For `1 ≤ m ≤ n`, passing from `pᵐ 𝔣` to `pⁿ 𝔣` multiplies
the number of residue units by `N(p) ^ (n - m) = p ^ ([K : ℚ] (n - m))`. -/
theorem card_units_quotient_rayTowerModulus {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.card (𝓞 K ⧸ (rayTowerModulus p 𝔣 n).finitePart)ˣ =
      p ^ (Module.finrank ℚ K * (n - m)) *
        Nat.card (𝓞 K ⧸ (rayTowerModulus p 𝔣 m).finitePart)ˣ := by
  -- Euler's totient at both levels, over the common set of prime divisors.
  have hn := Ideal.card_units_quotient_mul_prod_absNorm _
    (mem_support_rayTowerModulus_iff p 𝔣 hm (hm.trans hmn))
  have hm' := Ideal.card_units_quotient_mul_prod_absNorm _
    (mem_support_rayTowerModulus_iff p 𝔣 hm hm)
  have hN : Ideal.absNorm (rayTowerModulus p 𝔣 n).finitePart =
      p ^ (Module.finrank ℚ K * (n - m)) * Ideal.absNorm (rayTowerModulus p 𝔣 m).finitePart := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    simp only [rayTowerModulus_def, Modulus.mul_finitePart, Modulus.spanNat_finitePart, map_mul,
      Nat.cast_pow, ← Ideal.span_singleton_pow, map_pow, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, Nat.add_sub_cancel_left]
    ring
  have hpos : 0 < ∏ v ∈ (rayTowerModulus p 𝔣 m).support, Ideal.absNorm v.asIdeal :=
    Finset.prod_pos fun v _ ↦ Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [hn, mul_assoc, hm', hN, mul_assoc]

/-- **The order of the kernel of a transition map along the tower.** For `1 ≤ m ≤ n`, the kernel
`K_{n,m}` of `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}`, times the index of the units congruent to one modulo `pⁿ 𝔣`
among those congruent to one modulo `pᵐ 𝔣`, is `p ^ ([K : ℚ] (n - m))`. -/
theorem card_ker_classMap_rayTowerModulus_mul_relIndex {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.card (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)).ker *
        (unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n)).relIndex
          (unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m)) =
      p ^ (Module.finrank ℚ K * (n - m)) := by
  have hdvd := rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn
  have hle := unitsCongruenceSubgroup_antitone hdvd
  -- `classMap` is surjective, so `#Cl_{pⁿ 𝔣} = #K_{n,m} · #Cl_{pᵐ 𝔣}`.
  have hcl : Nat.card (classMap hdvd).ker * Nat.card (RayClassGroup (rayTowerModulus p 𝔣 m)) =
      Nat.card (RayClassGroup (rayTowerModulus p 𝔣 n)) := by
    rw [← (classMap hdvd).ker.card_mul_index, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (classMap_surjective hdvd), Subgroup.card_top]
  have hcn := card_rayClassGroup_mul_index (rayTowerModulus p 𝔣 n)
  have hcm := card_rayClassGroup_mul_index (rayTowerModulus p 𝔣 m)
  rw [← Subgroup.relIndex_mul_index hle, card_units_quotient_rayTowerModulus p 𝔣 hm hmn,
    rayTowerModulus_infinitePart, ← hcl] at hcn
  rw [rayTowerModulus_infinitePart] at hcm
  have hpos : 0 < Nat.card (RayClassGroup (rayTowerModulus p 𝔣 m)) *
      (unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m)).index :=
    Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  -- Regroup `hcn` as `#K_{n,m} · [Eₘ : Eₙ] · (#Cl_{pᵐ 𝔣} · [E : Eₘ]) = ...` and evaluate the last
  -- factor by `hcm` on both sides.
  rw [mul_mul_mul_comm, hcm] at hcn
  rw [hcm, hcn]
  ring

/-- **The order of the kernel of a transition map deep in the tower.** If no unit `u ≠ 1` of `𝓞 K`
is congruent to one modulo `pᵐ 𝔣`, then for `1 ≤ m ≤ n` the kernel of `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` has
order `p ^ ([K : ℚ] (n - m))`. -/
theorem card_ker_classMap_rayTowerModulus {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    Nat.card (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)).ker =
      p ^ (Module.finrank ℚ K * (n - m)) := by
  simpa [hU] using card_ker_classMap_rayTowerModulus_mul_relIndex p 𝔣 hm hmn

/-! ### Powers along the tower -/

/-- If `x` is congruent to one modulo `pᵏ 𝔣` for some `k ≥ 1`, then `x ^ p` is congruent to one
modulo `pᵏ⁺¹ 𝔣`. -/
private theorem isCongrOne_rayTowerModulus_succ_pow {k : ℕ} (hk : 1 ≤ k) {x : Kˣ}
    (hx : IsCongrOne (rayTowerModulus p 𝔣 k) x) :
    IsCongrOne (rayTowerModulus p 𝔣 (k + 1)) (x ^ p) := by
  refine isCongrOne_iff.mpr ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  swap
  · rw [rayTowerModulus_infinitePart] at hw
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_pos (hx.pos (by rwa [rayTowerModulus_infinitePart])) p
  have hvk := (mem_support_rayTowerModulus_iff p 𝔣 (by omega : 1 ≤ k + 1) hk v).mp
    ((Modulus.mem_support_iff _ v).mpr hv)
  have hxv := hx.valuation_sub_one_le hvk
  rw [rayTowerModulus_exponent] at hxv ⊢
  rw [Units.val_pow_eq_pow_val]
  set E := (Modulus.spanNat K p).exponent v with hE
  -- Since `k ≥ 1`, `v (x - 1) ≤ v p`, so `v (x ^ p - 1) ≤ v p * v (x - 1)`. At a place `v ∤ p`
  -- this only says that `v (x ^ p - 1) ≤ v (x - 1)`, as the exponents of `pᵏ 𝔣` and `pᵏ⁺¹ 𝔣` agree.
  have hvp := Modulus.valuation_natCast_eq_exp_neg_exponent_spanNat (K := K) p v
  rw [← hE] at hvp
  have hle : v.valuation K ((x : K) - 1) ≤ v.valuation K (p : K) := by
    refine hxv.trans ?_
    rw [hvp, WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    nlinarith
  -- The case `n = 1` of `v ((1 + y) ^ p ^ n - 1) ≤ v y * max (v p) (v y) ^ n`, with `y = x - 1`.
  have hpow := (v.valuation K).map_one_add_pow_pow_sub_one_le
    (hle.trans ((v.valuation K).map_natCast_le_one p)) p 1
  rw [add_sub_cancel, pow_one, pow_one, max_eq_left hle, mul_comm] at hpow
  refine hpow.trans ?_
  rw [hvp]
  calc WithZero.exp (-(E : ℤ)) * v.valuation K ((x : K) - 1)
      ≤ WithZero.exp (-(E : ℤ)) * WithZero.exp (-((k * E + 𝔣.exponent v : ℕ) : ℤ)) :=
        mul_le_mul_right hxv _
    _ = WithZero.exp (-(((k + 1) * E + 𝔣.exponent v : ℕ) : ℤ)) := by
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring

/-- **Iterated `p`-th powers along the tower.** If `x` is congruent to one modulo `pᵏ 𝔣` for some
`k ≥ 1`, then `x ^ (p ^ j)` is congruent to one modulo `pᵏ⁺ʲ 𝔣`. -/
theorem isCongrOne_rayTowerModulus_add_pow_pow {k : ℕ} (hk : 1 ≤ k) {x : Kˣ}
    (hx : IsCongrOne (rayTowerModulus p 𝔣 k) x) (j : ℕ) :
    IsCongrOne (rayTowerModulus p 𝔣 (k + j)) (x ^ p ^ j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact isCongrOne_rayTowerModulus_succ_pow p 𝔣 (hk.trans (Nat.le_add_right k j)) ih

/-- **Iterated `p`-th powers of ray classes along the tower.** Let `1 ≤ m` and `m + j ≤ n`. If a
ray class `c` of modulus `pⁿ 𝔣` is trivial modulo `pᵐ 𝔣`, then `c ^ (p ^ j)` is trivial modulo
`pᵐ⁺ʲ 𝔣`. -/
theorem classMap_pow_pow_eq_one {m n j : ℕ} (hm : 1 ≤ m) (hmn : m + j ≤ n)
    {c : RayClassGroup (rayTowerModulus p 𝔣 n)}
    (hc : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 ((Nat.le_add_right m j).trans hmn))
      c = 1) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn) (c ^ p ^ j) = 1 := by
  obtain ⟨I, rfl⟩ := rayClassMk_surjective _ c
  rw [classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff] at hc
  obtain ⟨x, hx, hxI⟩ := hc
  rw [NumberFieldArithmetic.coe_idealsAwayInclusion] at hxI
  rw [← map_pow, classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff]
  refine ⟨x ^ p ^ j, isCongrOne_rayTowerModulus_add_pow_pow p 𝔣 hm hx j, ?_⟩
  rw [NumberFieldArithmetic.coe_idealsAwayInclusion, map_pow, hxI, Subgroup.coe_pow]

/-- **The kernels of the transition maps have `p`-power exponent.** For `1 ≤ m ≤ n`, every ray
class of modulus `pⁿ 𝔣` that is trivial modulo `pᵐ 𝔣` is killed by `p ^ (n - m)`. -/
theorem pow_pow_eq_one_of_classMap_eq_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {c : RayClassGroup (rayTowerModulus p 𝔣 n)}
    (hc : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn) c = 1) :
    c ^ p ^ (n - m) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simpa using classMap_pow_pow_eq_one p 𝔣 hm le_rfl hc

/-- **`p`-th roots of ray classes deep in the tower.** Let `p` be prime and `2 ≤ m ≤ n` be such
that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Then `c ↦ c ^ p` maps the ray
classes of modulus `pⁿ⁺¹ 𝔣` that are trivial modulo `pᵐ 𝔣` onto those that are trivial modulo
`pᵐ⁺¹ 𝔣`. -/
theorem map_powMonoidHom_ker_classMap (hp : p.Prime) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hmn.trans n.le_succ))).ker.map
        (powMonoidHom p) =
      (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (Nat.succ_le_succ hmn))).ker := by
  set A := (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hmn.trans n.le_succ))).ker
  have hle : A.map (powMonoidHom p) ≤
      (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (Nat.succ_le_succ hmn))).ker := by
    rintro _ ⟨c, hc, rfl⟩
    simpa using classMap_pow_pow_eq_one p 𝔣 (j := 1) (by omega) (Nat.succ_le_succ hmn) hc
  -- On `A`, the kernel of the `p`-th power map is the kernel of `Cl_{pⁿ⁺¹ 𝔣} → Cl_{pⁿ 𝔣}`.
  have hker : (powMonoidHom p).ker ⊓ A =
      (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ)).ker := by
    ext c
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker, powMonoidHom_apply, A]
    refine ⟨fun ⟨hcp, hcA⟩ ↦ classMap_eq_one_of_pow_eq_one hm hp hU (hmn.trans n.le_succ) hcA hcp,
      fun hc ↦ ⟨?_, ?_⟩⟩
    · simpa using pow_pow_eq_one_of_classMap_eq_one p 𝔣 (by omega) n.le_succ hc
    · rw [← classMap_classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)
        (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ), hc, map_one]
  have hUn : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n) = ⊥ :=
    eq_bot_mono (unitsCongruenceSubgroup_antitone
      (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)) hU
  have hcard := Subgroup.relIndex_mul_card (powMonoidHom p).ker A
  rw [Subgroup.relIndex_ker, hker, card_ker_classMap_rayTowerModulus p 𝔣 (by omega) n.le_succ hUn,
    card_ker_classMap_rayTowerModulus p 𝔣 (by omega) (hmn.trans n.le_succ) hU] at hcard
  refine Subgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)
  rw [card_ker_classMap_rayTowerModulus p 𝔣 (by omega) (Nat.succ_le_succ hmn)
    (eq_bot_mono (unitsCongruenceSubgroup_antitone
      (rayTowerModulus_dvd_rayTowerModulus p 𝔣 m.le_succ)) hU)]
  refine (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (Module.finrank ℚ K * (n + 1 - n))) ?_).symm
  rw [hcard, ← pow_add, ← mul_add]
  congr 2
  omega

/-- `p`-th roots deep in the tower are unique one level down: two ray classes of modulus `pⁿ⁺¹ 𝔣`
that are trivial modulo `pᵐ 𝔣` and have the same `p`-th power agree modulo `pⁿ 𝔣`. -/
private theorem classMap_eq_classMap_of_pow_eq_pow (hp : p.Prime) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥)
    {c₁ c₂ : RayClassGroup (rayTowerModulus p 𝔣 (n + 1))}
    (h₁ : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hmn.trans n.le_succ)) c₁ = 1)
    (h₂ : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hmn.trans n.le_succ)) c₂ = 1)
    (h : c₁ ^ p = c₂ ^ p) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) c₁ =
      classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) c₂ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact classMap_eq_one_of_pow_eq_one hm hp hU (hmn.trans n.le_succ)
    (by rw [map_mul, map_inv, h₁, h₂, inv_one, mul_one])
    (by rw [mul_pow, inv_pow, h, mul_inv_cancel])

/-! ### The filtration of the inverse limit `lim_n Cl_{pⁿ 𝔣}` -/

variable {p 𝔣}

/-- The image of the kernel `Uₘ` of `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` in `Cl_{pⁿ 𝔣}` is the kernel of
the transition map `Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}`. -/
theorem map_proj_ker_proj_rayTowerClassGroupTower {m n : ℕ} (hmn : m ≤ n) :
    ((rayTowerClassGroupTower p 𝔣).proj m).ker.map ((rayTowerClassGroupTower p 𝔣).proj n) =
      (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)).ker := by
  ext c
  obtain ⟨x, rfl⟩ := proj_rayTowerClassGroupTower_surjective (p := p) (𝔣 := 𝔣) n c
  rw [MonoidHom.mem_ker, GroupTower.proj_apply, classMap_rayTowerClassGroupTower_lim p 𝔣 x hmn,
    Subgroup.mem_map]
  refine ⟨fun ⟨x', hx', hxx'⟩ ↦ ?_,
    fun hx ↦ ⟨x, by rwa [MonoidHom.mem_ker, GroupTower.proj_apply], GroupTower.proj_apply _ _ _⟩⟩
  rw [MonoidHom.mem_ker, GroupTower.proj_apply] at hx'
  rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x hmn, ← hxx', GroupTower.proj_apply,
    classMap_rayTowerClassGroupTower_lim p 𝔣 x' hmn, hx']

/-- **The indices of the filtration of `lim_n Cl_{pⁿ 𝔣}`.** If `1 ≤ m ≤ n` and no unit `u ≠ 1` of
`𝓞 K` is congruent to one modulo `pᵐ 𝔣`, then the kernel of the projection to `Cl_{pⁿ 𝔣}` has index
`p ^ ([K : ℚ] (n - m))` in the kernel of the projection to `Cl_{pᵐ 𝔣}`. -/
theorem relIndex_ker_proj_rayTowerClassGroupTower {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    ((rayTowerClassGroupTower p 𝔣).proj n).ker.relIndex
        ((rayTowerClassGroupTower p 𝔣).proj m).ker =
      p ^ (Module.finrank ℚ K * (n - m)) := by
  rw [Subgroup.relIndex_ker, map_proj_ker_proj_rayTowerClassGroupTower hmn,
    card_ker_classMap_rayTowerModulus p 𝔣 hm hmn hU]

/-- **`p`-th roots in the filtration of `lim_n Cl_{pⁿ 𝔣}`.** Let `p` be prime and `m ≥ 2` be such
that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Every element of
`lim_n Cl_{pⁿ 𝔣}` that is trivial in `Cl_{pᵐ⁺¹ 𝔣}` is the `p`-th power of an element that is
trivial in `Cl_{pᵐ 𝔣}`. -/
theorem exists_pow_eq_of_proj_eq_one (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥)
    {y : (rayTowerClassGroupTower p 𝔣).lim}
    (hy : (rayTowerClassGroupTower p 𝔣).proj (m + 1) y = 1) :
    ∃ x, (rayTowerClassGroupTower p 𝔣).proj m x = 1 ∧ x ^ p = y := by
  -- At level `n + m + 1`, the coordinate of `y` has a `p`-th root trivial modulo `pᵐ 𝔣`
  -- (`map_powMonoidHom_ker_classMap`); its image at level `n` does not depend on the choice of
  -- root, so these images form an element of the inverse limit.
  have hroot (n : ℕ) : ∃ c : RayClassGroup (rayTowerModulus p 𝔣 (n + m + 1)),
      classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (by omega : m ≤ n + m + 1)) c = 1 ∧
        c ^ p = y.val (n + m + 1) := by
    have hy' : y.val (n + m + 1) ∈ (classMap
        (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (by omega : m + 1 ≤ n + m + 1))).ker := by
      rw [GroupTower.proj_apply] at hy
      rw [MonoidHom.mem_ker, classMap_rayTowerClassGroupTower_lim p 𝔣 y (by omega)]
      exact hy
    rw [← map_powMonoidHom_ker_classMap p 𝔣 hp hm (by omega : m ≤ n + m) hU] at hy'
    obtain ⟨c, hc, hcy⟩ := hy'
    exact ⟨c, hc, hcy⟩
  choose c hc hcy using hroot
  let x : (rayTowerClassGroupTower p 𝔣).lim :=
    ⟨fun n ↦ classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (by omega : n ≤ n + m + 1)) (c n),
      (rayTowerClassGroupTower p 𝔣).mem_lim.mpr fun n ↦ by
        rw [rayTowerClassGroupTower_apply, classMap_classMap]
        -- The image of `c (n + 1)` at level `n + m + 1` is another admissible root there, so the
        -- two roots agree at level `n + m`, hence at level `n`.
        have h := congrArg
          (classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (by omega : n ≤ n + m)))
          (classMap_eq_classMap_of_pow_eq_pow p 𝔣 hp hm (by omega : m ≤ n + m) hU
            (c₁ := classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣
              (by omega : n + m + 1 ≤ n + 1 + m + 1)) (c (n + 1))) (c₂ := c n)
            (by rw [classMap_classMap, hc (n + 1)]) (hc n)
            (by rw [← map_pow, hcy, hcy, classMap_rayTowerClassGroupTower_lim p 𝔣 y (by omega)]))
        simpa only [classMap_classMap] using h⟩
  refine ⟨x, by rw [GroupTower.proj_apply]; exact hc m, GroupTower.lim_ext _ fun n ↦ ?_⟩
  simp only [map_pow, GroupTower.proj_apply, x]
  rw [← map_pow, hcy, classMap_rayTowerClassGroupTower_lim p 𝔣 y (by omega)]

/-- **`p`-th powers map each step of the filtration onto the next.** Let `p` be prime and `m ≥ 2`
be such that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Then `x ↦ x ^ p` maps the
kernel of `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` onto the kernel of `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ⁺¹ 𝔣}`. -/
theorem map_powMonoidHom_ker_proj_rayTowerClassGroupTower (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    ((rayTowerClassGroupTower p 𝔣).proj m).ker.map (powMonoidHom p) =
      ((rayTowerClassGroupTower p 𝔣).proj (m + 1)).ker := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, GroupTower.proj_apply] at hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, GroupTower.proj_apply]
    have hx' := classMap_pow_pow_eq_one p 𝔣 (j := 1) (by omega) le_rfl
      ((classMap_rayTowerClassGroupTower_lim p 𝔣 x m.le_succ).trans hx)
    rwa [classMap_refl_apply, pow_one] at hx'
  · obtain ⟨x, hx, rfl⟩ := exists_pow_eq_of_proj_eq_one hp hm hU hy
    exact ⟨x, hx, rfl⟩

/-- **`p`-th roots in the filtration are unique.** If `m ≥ 2` and no unit `u ≠ 1` of `𝓞 K` is
congruent to one modulo `pᵐ 𝔣`, then `x ↦ x ^ p` is injective on the kernel of
`lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}`, which is torsion-free. -/
theorem injOn_pow_ker_proj_rayTowerClassGroupTower {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    Set.InjOn (· ^ p)
      (((rayTowerClassGroupTower p 𝔣).proj m).ker : Set (rayTowerClassGroupTower p 𝔣).lim) := by
  intro x hx y hy hxy
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx hy
  rw [← mul_inv_eq_one]
  refine eq_one_of_isOfFinOrder_of_proj_eq_one hm hU (by rw [map_mul, map_inv, hx, hy, inv_one,
    mul_one]) (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, Nat.pos_of_ne_zero (NeZero.ne p), ?_⟩)
  beta_reduce at hxy
  rw [mul_pow, inv_pow, hxy, mul_inv_cancel]

/-! ### The filtration of `Gal(K(p^∞ 𝔣)/K)` -/

/-- **The indices of the filtration of `Gal(K(p^∞ 𝔣)/K)`.** If `1 ≤ m ≤ n` and no unit `u ≠ 1` of
`𝓞 K` is congruent to one modulo `pᵐ 𝔣`, then the automorphisms of `K(p^∞ 𝔣)` trivial on `K(pⁿ 𝔣)`
have index `p ^ ([K : ℚ] (n - m))` among those trivial on `K(pᵐ 𝔣)`. -/
theorem relIndex_ker_restrictNormalHom_rayTowerField {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker.relIndex
        (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker =
      p ^ (Module.finrank ℚ K * (n - m)) := by
  rw [← map_ker_proj_rayTowerArtinEquiv, ← map_ker_proj_rayTowerArtinEquiv,
    Subgroup.relIndex_map_map_of_injective _ _ (rayTowerArtinEquiv p 𝔣).injective,
    relIndex_ker_proj_rayTowerClassGroupTower hm hmn hU]

/-- **`p`-th roots in the filtration of `Gal(K(p^∞ 𝔣)/K)`.** Let `p` be prime and `m ≥ 2` be such
that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Every automorphism of
`K(p^∞ 𝔣)` trivial on `K(pᵐ⁺¹ 𝔣)` is the `p`-th power of one trivial on `K(pᵐ 𝔣)`. -/
theorem exists_pow_eq_of_restrictNormalHom_eq_one (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) {σ : Gal(rayTowerField p 𝔣/K)}
    (hσ : (inclusion (rayClassField_le_rayTowerField p 𝔣 (m + 1))).restrictNormalHom σ = 1) :
    ∃ τ : Gal(rayTowerField p 𝔣/K),
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom τ = 1 ∧ τ ^ p = σ := by
  rw [← MonoidHom.mem_ker, ← map_ker_proj_rayTowerArtinEquiv] at hσ
  obtain ⟨y, hy, rfl⟩ := hσ
  obtain ⟨x, hx, rfl⟩ := exists_pow_eq_of_proj_eq_one hp hm hU hy
  refine ⟨rayTowerArtinEquiv p 𝔣 x, ?_, by simp⟩
  rw [← MonoidHom.mem_ker, ← map_ker_proj_rayTowerArtinEquiv]
  exact ⟨x, hx, rfl⟩

/-- **The filtration of `Gal(K(p^∞ 𝔣)/K)` modulo `p`-power exponents.** For `1 ≤ m ≤ n`, the
`p ^ (n - m)`-th power of an automorphism of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` is trivial on
`K(pⁿ 𝔣)`. No condition on the units of `𝓞 K` is needed. -/
theorem pow_pow_mem_ker_restrictNormalHom_rayTowerField {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {σ : Gal(rayTowerField p 𝔣/K)}
    (hσ : σ ∈ (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker) :
    σ ^ p ^ (n - m) ∈ (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker := by
  rw [← map_ker_proj_rayTowerArtinEquiv] at hσ ⊢
  obtain ⟨x, hx, rfl⟩ := hσ
  refine ⟨x ^ p ^ (n - m), ?_, map_pow _ _ _⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, GroupTower.proj_apply] at hx
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, GroupTower.proj_apply]
  exact pow_pow_eq_one_of_classMap_eq_one p 𝔣 hm hmn
    ((classMap_rayTowerClassGroupTower_lim p 𝔣 x hmn).trans hx)

section Comm

open scoped IsMulCommutative

-- The numeral is typed as `(1 : ℕ)`: with an untyped `1`, resolving `.ker` searches for the
-- `Normal` instance of `K(pᵐ⁺¹ 𝔣)` before the level is known to be a natural number, and times out.
/-- **The `p`-th powers in the filtration of `Gal(K(p^∞ 𝔣)/K)`.** Let `p` be prime and `m ≥ 2` be
such that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Inside the group `Uₘ` of
automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)`, the `p`-th powers are exactly the elements of
`Uₘ₊₁`. -/
theorem range_powMonoidHom_ker_restrictNormalHom_rayTowerField (hp : p.Prime) {m : ℕ}
    (hm : 2 ≤ m) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    (powMonoidHom p : (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker →*
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker).range =
      Subgroup.subgroupOf
        (inclusion (rayClassField_le_rayTowerField p 𝔣 (m + (1 : ℕ)))).restrictNormalHom.ker
        (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  ext ⟨σ, hσ⟩
  simp only [MonoidHom.mem_range, powMonoidHom_apply, Subgroup.mem_subgroupOf]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h := pow_pow_mem_ker_restrictNormalHom_rayTowerField (n := m + 1) (by omega) m.le_succ
      τ.property
    rwa [Nat.add_sub_cancel_left, pow_one, ← Subgroup.coe_pow, hτ] at h
  · obtain ⟨τ, hτ, hτσ⟩ := exists_pow_eq_of_restrictNormalHom_eq_one hp hm hU h
    exact ⟨⟨τ, hτ⟩, Subtype.ext hτσ⟩

end Comm

/-- **`p`-th roots in the filtration of `Gal(K(p^∞ 𝔣)/K)` are unique.** If `m ≥ 2` and no unit
`u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`, then `σ ↦ σ ^ p` is injective on the
automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)`. -/
theorem injOn_pow_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    Set.InjOn (· ^ p) ((inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :
      Set Gal(rayTowerField p 𝔣/K)) := by
  rw [← map_ker_proj_rayTowerArtinEquiv]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  simp only [MulEquiv.coe_toMonoidHom, ← map_pow, EmbeddingLike.apply_eq_iff_eq] at hxy ⊢
  exact injOn_pow_ker_proj_rayTowerClassGroupTower hm hU hx hy hxy

end TauCeti.ClassFieldTheory
