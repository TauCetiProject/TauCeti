/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Basic
import Mathlib.RingTheory.Filtration
import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

/-!
# The torsion subgroup of `Gal(K(p^∞ 𝔣)/K)` is finite

Let `K` be a number field with finitely many integer units, which by Dirichlet's unit theorem means
that `K` is `ℚ` or an imaginary quadratic field. Let `p ≥ 2` and let `𝔣` be a modulus of `K` with no
real places. This file proves that the torsion subgroup `Δ` of `G = Gal(K(p^∞ 𝔣)/K)` is finite
(`TauCeti.ClassFieldTheory.finite_torsion_gal_rayTowerField`). For an imaginary quadratic field
and a prime `p`, `G` is the CM ray group, and `Δ` is the finite group in the presentation
`O[[G]] ≅ O[Δ][[S, T]]` of its Iwasawa algebra over the integers `O` of a finite extension of `ℚ_p`.

The proof exhibits an open subgroup of `G` without torsion
(`TauCeti.ClassFieldTheory.exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField`): the
automorphisms that are trivial on `K(pⁿ 𝔣)` for `n` large. Then `Δ` meets that subgroup trivially
and so embeds in the finite group `Gal(K(pⁿ 𝔣)/K)`. Through the Artin isomorphism
`G ≅ lim_n Cl_{pⁿ 𝔣}`, an element of that subgroup is a compatible family of ray classes which are
trivial at level `n`, so the class at each level `m + 1 ≥ n` is the class of a residue `a` with
`a ≡ 1 mod pⁿ 𝔣` (`TauCeti.GlobalNumberFields.ker_classMap_of_infinitePart_eq_empty`). Two inputs
then show that such a family of prime order `q` is trivial:

* for `n` large no integer unit other than `1` is congruent to one modulo `pⁿ 𝔣`
  (`TauCeti.ClassFieldTheory.exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot`, from the
  finiteness of the units and Krull's intersection theorem), so `a ^ q ≡ 1 mod p^{m+1} 𝔣`;
* a `q`-th root of a principal unit of an ideal inside `(p²)` loses at most one factor of `p` in its
  congruence (`Ideal.sub_one_mem_span_pow_mul_of_pow_sub_one_mem`), so `a ≡ 1 mod pᵐ 𝔣`, and the
  class at level `m` is trivial.

The finiteness of the integer units enters only through the first input.

## Main results

* `TauCeti.ClassFieldTheory.exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot`: only the unit
  `1` is congruent to one modulo `pⁿ 𝔣` once `n` is large.
* `TauCeti.ClassFieldTheory.exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField`: for
  `n` large, the automorphisms of `K(p^∞ 𝔣)` trivial on `K(pⁿ 𝔣)` form a torsion-free subgroup.
* `TauCeti.ClassFieldTheory.finite_torsion_gal_rayTowerField`: the torsion subgroup of
  `Gal(K(p^∞ 𝔣)/K)` is finite.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IntermediateField NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

/-- **Only the unit `1` is congruent to one modulo `pⁿ 𝔣` for large `n`**, when `p ≠ 1` and `K` has
finitely many integer units. Each unit `ε ≠ 1` has `ε - 1 ≠ 0`, which by Krull's intersection
theorem lies outside `(p)ⁿ` for `n` large. -/
theorem exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot [Finite (𝓞 K)ˣ] (hp : p ≠ 1) :
    ∃ n₀, ∀ n, n₀ ≤ n → unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n) = ⊥ := by
  have hpt : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top, isUnit_natCast_iff_eq_one]
  have hlevel (ε : (𝓞 K)ˣ) : ∃ N, ∀ n, N ≤ n →
      (ε : 𝓞 K) - 1 ∈ Ideal.span {(p : 𝓞 K)} ^ n → ε = 1 := by
    by_cases hε : ε = 1
    · exact ⟨0, fun _ _ _ ↦ hε⟩
    have hnot : (ε : 𝓞 K) - 1 ∉ ⨅ i, Ideal.span {(p : 𝓞 K)} ^ i := by
      rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hpt, Ideal.mem_bot, sub_eq_zero, ← Units.val_one,
        Units.val_inj]
      exact hε
    obtain ⟨N, hN⟩ := not_forall.mp fun h ↦ hnot ((Submodule.mem_iInf _).mpr h)
    exact ⟨N, fun n hn hmem ↦ absurd (Ideal.pow_le_pow_right hn hmem) hN⟩
  choose N hN using hlevel
  obtain ⟨n₀, hn₀⟩ := Finite.bddAbove_range N
  refine ⟨n₀, fun n hn ↦ (Subgroup.eq_bot_iff_forall _).mpr fun ε hε ↦ ?_⟩
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker] at hε
  have h1 := congrArg Prod.fst hε
  rw [unitsResidueSignHom_fst, Prod.fst_one, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    Units.val_one, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    rayTowerModulus_finitePart] at h1
  refine hN ε n ((hn₀ ⟨ε, rfl⟩).trans hn) ?_
  rw [Ideal.span_singleton_pow]
  exact Ideal.mul_le_left h1

/-- The ray-class step behind the torsion-freeness: let `n₀ ≥ 2` be a level beyond which no integer
unit other than `1` is congruent to one. A ray class of `p^{n+1} 𝔣` of order dividing a prime `q`
that dies in `Cl_{pⁿ⁰ 𝔣}` already dies in `Cl_{pⁿ 𝔣}`, for every `n ≥ n₀`. -/
private theorem classMap_eq_one_of_pow_eq_one (h𝔣 : 𝔣.infinitePart = ∅) {n₀ : ℕ} (h2 : 2 ≤ n₀)
    (hunits : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n₀) = ⊥) {q : ℕ} (hq : q.Prime)
    {n : ℕ} (hn : n₀ ≤ n) {c : RayClassGroup (rayTowerModulus p 𝔣 (n + 1))}
    (hc : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hn.trans n.le_succ)) c = 1)
    (hcq : c ^ q = 1) : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) c = 1 := by
  have hinf (n : ℕ) : (rayTowerModulus p 𝔣 n).infinitePart = ∅ := by
    rw [rayTowerModulus_infinitePart, h𝔣]
  -- The class `c` dies at level `n₀`: it is the class of a residue `a ≡ 1 mod pⁿ⁰ 𝔣`.
  have hker := MonoidHom.mem_ker.mpr hc
  rw [ker_classMap_of_infinitePart_eq_empty _ (hinf _)] at hker
  obtain ⟨u, hu, rfl⟩ := hker
  obtain ⟨a, ha⟩ :=
    Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ (rayTowerModulus p 𝔣 (n + 1)).finitePart)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, coe_finiteUnitsMap, ← ha,
    Ideal.Quotient.factor_mk, Units.val_one, ← map_one (Ideal.Quotient.mk _),
    Ideal.Quotient.eq] at hu
  -- As `c ^ q = 1`, the residue `a ^ q` is that of an integer unit `ε ≡ 1 mod pⁿ⁰ 𝔣`, so `ε = 1`.
  rw [← map_pow, ← MonoidHom.mem_ker, ker_residueRayClass_of_infinitePart_eq_empty (hinf _)] at hcq
  obtain ⟨ε, hε⟩ := hcq
  have haq : a ^ q - (ε : 𝓞 K) ∈ (rayTowerModulus p 𝔣 (n + 1)).finitePart := by
    rw [← Ideal.Quotient.eq, map_pow, ha, ← Units.val_pow_eq_pow_val, ← hε, Units.coe_map,
      MonoidHom.coe_ofClass]
  have hε1 : ε = 1 := by
    have hle := Ideal.le_of_dvd (Modulus.dvd_iff.mp
      (rayTowerModulus_dvd_rayTowerModulus p 𝔣 (hn.trans n.le_succ))).1
    have hmem : ε ∈ unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n₀) := by
      rw [mem_unitsCongruenceSubgroup_iff_of_infinitePart_eq_empty (hinf _)]
      simpa using sub_mem (Ideal.pow_sub_one_mem _ hu q) (hle haq)
    rwa [hunits, Subgroup.mem_bot] at hmem
  rw [hε1, Units.val_one] at haq
  -- Taking a `q`-th root loses at most one factor of `p`, so `a ≡ 1 mod pⁿ 𝔣`.
  have hroot : a - 1 ∈ (rayTowerModulus p 𝔣 n).finitePart := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hI : (rayTowerModulus p 𝔣 n₀).finitePart ≤ Ideal.span {(p : 𝓞 K) ^ 2} := by
      rw [rayTowerModulus_finitePart]
      exact Ideal.mul_le_left.trans
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h2))
    have hassoc (j : ℕ) : Ideal.span {(p : 𝓞 K) ^ j} * (rayTowerModulus p 𝔣 n₀).finitePart =
        (rayTowerModulus p 𝔣 (n₀ + j)).finitePart := by
      rw [rayTowerModulus_finitePart, rayTowerModulus_finitePart, ← mul_assoc,
        Ideal.span_singleton_mul_span_singleton, ← pow_add, add_comm]
    rw [← hassoc]
    exact Ideal.sub_one_mem_span_pow_mul_of_pow_sub_one_mem hq hI hu (by rwa [hassoc])
  -- The class at level `n` is the class of the reduction of `a`, which is trivial.
  rw [classMap_residueRayClass]
  convert map_one (residueRayClass (rayTowerModulus p 𝔣 n))
  rw [Units.ext_iff, coe_finiteUnitsMap, ← ha, Ideal.Quotient.factor_mk, Units.val_one,
    ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact hroot

/-- A compatible family of ray classes in `lim_n Cl_{pⁿ 𝔣}` that has prime order and is trivial at a
level `n₀ ≥ 2` beyond which no integer unit other than `1` is congruent to one is trivial. -/
private theorem eq_one_of_pow_eq_one_of_val_eq_one (h𝔣 : 𝔣.infinitePart = ∅) {n₀ : ℕ}
    (h2 : 2 ≤ n₀) (hunits : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 n₀) = ⊥) {q : ℕ}
    (hq : q.Prime) {x : (rayTowerClassGroupTower p 𝔣).lim} (hx : x.val n₀ = 1)
    (hxq : x ^ q = 1) : x = 1 := by
  -- The levels below `n₀` are images of level `n₀`; each level `n ≥ n₀` is the image of level
  -- `n + 1`, to which `classMap_eq_one_of_pow_eq_one` applies.
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [Subgroup.coe_one, Pi.one_apply]
  rcases le_total n₀ n with hn | hn
  · rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x n.le_succ]
    refine classMap_eq_one_of_pow_eq_one p 𝔣 h𝔣 h2 hunits hq hn ?_ ?_
    · rw [classMap_rayTowerClassGroupTower_lim p 𝔣 x (hn.trans n.le_succ), hx]
    · rw [← Pi.pow_apply, ← Subgroup.coe_pow, hxq, Subgroup.coe_one, Pi.one_apply]
  · rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x hn, hx, map_one]

/-- **An open torsion-free subgroup of `Gal(K(p^∞ 𝔣)/K)`.** When `p ≠ 1`, `K` has finitely many
integer units and `𝔣` has no real places, the automorphisms of `K(p^∞ 𝔣)` that are trivial on
`K(pⁿ 𝔣)` form a torsion-free subgroup for every large `n`. -/
theorem exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField [Finite (𝓞 K)ˣ]
    (hp : p ≠ 1) (h𝔣 : 𝔣.infinitePart = ∅) :
    ∃ n₀, ∀ n, n₀ ≤ n → IsMulTorsionFree
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker := by
  obtain ⟨N, hN⟩ := exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot p 𝔣 hp
  refine ⟨max N 2, fun n hn ↦ isMulTorsionFree_iff_not_isOfFinOrder.mpr fun σ hσ1 hσ ↦ ?_⟩
  -- A nontrivial element of finite order has a power `τ` of prime order `q`.
  obtain ⟨q, hq, hqσ⟩ :=
    Nat.exists_prime_and_dvd (n := orderOf σ) (by rwa [Ne, orderOf_eq_one_iff])
  have hτ : orderOf (σ ^ (orderOf σ / q)) = q := orderOf_pow_orderOf_div hσ.orderOf_pos.ne' hqσ
  set τ := σ ^ (orderOf σ / q)
  -- Read in `lim_m Cl_{pᵐ 𝔣}`, the element `τ` is trivial at level `n` and has order dividing `q`.
  have hx : ((rayTowerArtinEquiv p 𝔣).symm (τ : Gal(rayTowerField p 𝔣/K))).val n = 1 := by
    rw [rayTowerArtinEquiv_symm_apply, τ.property, map_one]
  have hxq : ((rayTowerArtinEquiv p 𝔣).symm (τ : Gal(rayTowerField p 𝔣/K))) ^ q = 1 := by
    rw [← map_pow, ← Subgroup.coe_pow, ← hτ, pow_orderOf_eq_one, Subgroup.coe_one, map_one]
  have h1 := eq_one_of_pow_eq_one_of_val_eq_one p 𝔣 h𝔣 (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn)) hq hx hxq
  rw [MulEquiv.map_eq_one_iff, OneMemClass.coe_eq_one] at h1
  rw [h1, orderOf_one] at hτ
  exact hq.one_lt.ne hτ

open scoped IsMulCommutative in
/-- **The torsion subgroup `Δ` of `Gal(K(p^∞ 𝔣)/K)` is finite** when `p ≠ 1`, `K` has finitely
many integer units (so that `K` is `ℚ` or imaginary quadratic) and `𝔣` has no real places. For an
imaginary quadratic field `K` and a prime `p`, this is the finiteness of the torsion subgroup of the
CM ray group. -/
theorem finite_torsion_gal_rayTowerField [Finite (𝓞 K)ˣ] (hp : p ≠ 1)
    (h𝔣 : 𝔣.infinitePart = ∅) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  obtain ⟨n, hn⟩ := exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField p 𝔣 hp h𝔣
  have hfree := hn n le_rfl
  have : Finite Gal(rayClassField (rayTowerModulus p 𝔣 n)/K) :=
    Finite.of_equiv _ (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).toEquiv
  -- The torsion subgroup meets the torsion-free kernel of restriction to `K(pⁿ 𝔣)` trivially, so it
  -- embeds in the finite group `Gal(K(pⁿ 𝔣)/K)`.
  refine Finite.of_injective (fun σ : CommGroup.torsion Gal(rayTowerField p 𝔣/K) ↦
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ) fun σ τ hστ ↦ ?_
  have hker : (σ / τ : Gal(rayTowerField p 𝔣/K)) ∈
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker := by
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact hστ
  have hfin : IsOfFinOrder (⟨_, hker⟩ :
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker) :=
    Submonoid.isOfFinOrder_coe.mp (CommGroup.mem_torsion _ |>.mp (σ / τ).property)
  have h1 : (⟨_, hker⟩ : (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker) =
      1 := by
    by_contra h
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp hfree h hfin
  rw [Subgroup.mk_eq_one, div_eq_one] at h1
  exact Subtype.ext h1

end TauCeti.ClassFieldTheory
