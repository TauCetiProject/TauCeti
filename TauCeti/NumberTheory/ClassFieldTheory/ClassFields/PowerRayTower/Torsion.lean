/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# The torsion of the Galois group of `K(p^∞ 𝔣)`

Let `K` be a number field whose unit group `(𝓞 K)ˣ` is finite, that is `K = ℚ` or `K` imaginary
quadratic, let `p ≥ 2` and let `𝔣` be a modulus of `K`. This file proves that the torsion
elements of `G = Gal(K(p^∞ 𝔣)/K)` form a finite set
(`TauCeti.ClassFieldTheory.finite_setOf_isOfFinOrder_rayTowerField`). For an imaginary quadratic
field `K` and a prime `p` this is the finiteness of the torsion subgroup `Δ` of the CM ray group
`G` (`TauCeti.ClassFieldTheory.finite_setOf_isOfFinOrder_rayTowerField_of_isTotallyComplex`).

The proof exhibits a torsion-free subgroup of finite index. Through the Artin isomorphism
`TauCeti.ClassFieldTheory.rayTowerArtinEquiv`, `G` is the inverse limit `lim_n Cl_{pⁿ 𝔣}` of ray
class groups, and the subgroup is the kernel of the projection to `Cl_{pᵐ 𝔣}`, for `m ≥ 2` so
large that no unit `u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`
(`TauCeti.ClassFieldTheory.exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot`). Such an `m`
exists because the units are finite and `p` is not a unit of `𝓞 K`. A ray class `c` of modulus
`pⁿ⁺¹ 𝔣` that is trivial modulo `pᵐ 𝔣` is the class of an element `x` congruent to one modulo
`pᵐ 𝔣`. If `c ^ ℓ = 1` for a prime `ℓ`, then `x ^ ℓ` is congruent to one modulo `pⁿ⁺¹ 𝔣`: the
two generators of the principal ideal `(x ^ ℓ)` differ by a unit congruent to one modulo `pᵐ 𝔣`,
which is `1`. At a prime `v ∣ p` the bound `v (x - 1) < v p`, which uses `m ≥ 2`, and
`v p ≤ v ℓ` give `v (x ^ ℓ - 1) = v ℓ · v (x - 1)` (`Valuation.map_one_add_pow_sub_one_of_lt`),
so `x` is congruent to one modulo `pⁿ 𝔣`
(`TauCeti.ClassFieldTheory.isCongrOne_rayTowerModulus_of_pow`).
Hence an element of the kernel of order `ℓ` is trivial at every level, and the kernel is
torsion-free (`TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_proj_eq_one`). The hypothesis
that `(𝓞 K)ˣ` is finite is used only to find `m`.

## Main results

* `TauCeti.ClassFieldTheory.classMap_eq_one_of_pow_eq_one`: for `m ≥ 2` with no unit `u ≠ 1`
  congruent to one modulo `pᵐ 𝔣`, a ray class of modulus `pⁿ⁺¹ 𝔣` that is trivial modulo `pᵐ 𝔣`
  and is killed by a prime `ℓ` is trivial modulo `pⁿ 𝔣`.
* `TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_proj_eq_one`: for `m ≥ 2` with no unit
  `u ≠ 1` congruent to one modulo `pᵐ 𝔣`, the kernel of `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` is
  torsion-free.
* `TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one`: the same for the
  kernel of restriction from `K(p^∞ 𝔣)` to `K(pᵐ 𝔣)`.
* `TauCeti.ClassFieldTheory.isMulTorsionFree_ker_restrictNormalHom_rayTowerField`: the same,
  stated as torsion-freeness of that kernel.
* `TauCeti.ClassFieldTheory.finite_setOf_isOfFinOrder_rayTowerClassGroupTower_lim` and
  `TauCeti.ClassFieldTheory.finite_setOf_isOfFinOrder_rayTowerField`: when `(𝓞 K)ˣ` is finite, the
  torsion elements of `lim_n Cl_{pⁿ 𝔣}` and of `Gal(K(p^∞ 𝔣)/K)` form finite sets.
* `TauCeti.ClassFieldTheory.finite_torsion_rayTowerField`,
  `TauCeti.ClassFieldTheory.finite_torsion_rayTowerField_of_isTotallyComplex` and
  `TauCeti.ClassFieldTheory.discreteTopology_torsion_rayTowerField`: if `𝓞 K` has finitely many
  units, in particular for `K` imaginary quadratic, the torsion subgroup `Δ` of
  `Gal(K(p^∞ 𝔣)/K)` is finite and discrete.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NumberField IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [NeZero p] {𝔣 : Modulus K}

/-! ### Congruences along the tower of moduli -/

/-- **Roots of congruences along the tower `pⁿ 𝔣`.** If `x` is congruent to one modulo `pᵐ 𝔣`
for some `m ≥ 2` and `x ^ ℓ` is congruent to one modulo `pⁿ⁺¹ 𝔣` for a prime `ℓ`, then `x` is
congruent to one modulo `pⁿ 𝔣`. -/
theorem isCongrOne_rayTowerModulus_of_pow {m n ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ.Prime) {x : Kˣ}
    (hx : IsCongrOne (rayTowerModulus p 𝔣 m) x)
    (hxℓ : IsCongrOne (rayTowerModulus p 𝔣 (n + 1)) (x ^ ℓ)) :
    IsCongrOne (rayTowerModulus p 𝔣 n) x := by
  refine isCongrOne_iff.mpr ⟨fun v hv ↦ ?_, fun w hw ↦ hx.pos (by simpa using hw)⟩
  have hvn : v ∈ (rayTowerModulus p 𝔣 n).support := (Modulus.mem_support_iff _ v).mpr hv
  rw [Modulus.mem_support_iff_exponent_ne_zero, rayTowerModulus_exponent] at hvn
  set E := (Modulus.spanNat K p).exponent v with hE
  by_cases hE0 : E = 0
  · -- At a place `v ∤ p` the exponents of `pⁿ 𝔣` and `pᵐ 𝔣` agree.
    have hexp : (rayTowerModulus p 𝔣 n).exponent v = (rayTowerModulus p 𝔣 m).exponent v := by
      rw [rayTowerModulus_exponent, rayTowerModulus_exponent, ← hE, hE0, mul_zero, mul_zero]
    have hvm : v.asIdeal ∣ (rayTowerModulus p 𝔣 m).finitePart := by
      rw [← Modulus.mem_support_iff, Modulus.mem_support_iff_exponent_ne_zero,
        rayTowerModulus_exponent, ← hE, hE0, mul_zero]
      simpa [hE0] using hvn
    rw [hexp]
    exact hx.valuation_sub_one_le hvm
  · -- At a place `v ∣ p`, `v (x - 1) < v p ≤ v ℓ`, so `v (x ^ ℓ - 1) = v ℓ * v (x - 1)`.
    have hvp := Modulus.valuation_natCast_eq_exp_neg_exponent_spanNat (K := K) p v
    rw [← hE] at hvp
    have hvp1 : v.valuation K (p : K) < 1 := by
      rw [hvp, WithZero.exp_lt_one_iff]
      omega
    have hxv : v.valuation K ((x : K) - 1) < v.valuation K (p : K) := by
      refine (hx.valuation_sub_one_le ((Modulus.mem_support_iff _ v).mp ?_)).trans_lt ?_
      · rw [Modulus.mem_support_iff_exponent_ne_zero, rayTowerModulus_exponent]
        positivity
      · rw [hvp, rayTowerModulus_exponent, ← hE, WithZero.exp_lt_exp, neg_lt_neg_iff,
          Nat.cast_lt]
        nlinarith [Nat.pos_of_ne_zero hE0]
    have hxℓv : v.valuation K ((x : K) ^ ℓ - 1) ≤
        v.valuation K (p : K) * WithZero.exp (-((rayTowerModulus p 𝔣 n).exponent v : ℤ)) := by
      have h := hxℓ.valuation_sub_one_le (v := v)
        (hv.trans (Modulus.dvd_iff.mp (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ)).1)
      rw [Units.val_pow_eq_pow_val, rayTowerModulus_exponent] at h
      rw [hvp, ← WithZero.exp_add, rayTowerModulus_exponent]
      refine h.trans_eq (congrArg WithZero.exp ?_)
      push_cast
      ring
    exact (v.valuation K).map_sub_one_le_of_map_pow_sub_one_le
      ((v.valuation K).map_natCast_le_map_natCast_of_prime hℓ hvp1) hxv hxℓv

variable (p 𝔣) in
/-- **No unit is congruent to one high up the tower**, when there are finitely many units: for all
large `m`, the only unit of `𝓞 K` congruent to one modulo `pᵐ 𝔣` is `1`. -/
theorem exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot [Finite (𝓞 K)ˣ] (hp : p ≠ 1) :
    ∃ m₀, ∀ m ≥ m₀, unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥ := by
  have hpu : ¬IsUnit (p : 𝓞 K) := by
    rw [RingOfIntegers.isUnit_natCast, Nat.isUnit_iff]
    exact hp
  -- Each unit `u ≠ 1` fails to be congruent to one modulo `(pᵐ)`, hence modulo `pᵐ 𝔣`, for large
  -- `m`, since `u - 1 ≠ 0` has finite multiplicity at `p`.
  have hu (u : (𝓞 K)ˣ) : ∀ᶠ m in Filter.atTop,
      u ∈ unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) → u = 1 := by
    by_cases hu1 : u = 1
    · exact Filter.Eventually.of_forall fun _ _ ↦ hu1
    obtain ⟨k, hk⟩ := FiniteMultiplicity.def.mp (FiniteMultiplicity.of_not_isUnit hpu
      (sub_ne_zero.mpr (Units.val_eq_one.not.mpr hu1)))
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun m hm hum ↦ absurd ?_ hk⟩
    have hspan : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) ≤
        unitsCongruenceSubgroup (Modulus.spanNat K (p ^ m)) :=
      unitsCongruenceSubgroup_antitone (rayTowerModulus_def p 𝔣 m ▸ Modulus.dvd_mul_right _ _)
    have hdvd := mem_unitsCongruenceSubgroup_spanNat_iff.mp (hspan hum)
    rw [Nat.cast_pow] at hdvd
    exact (pow_dvd_pow _ hm).trans hdvd
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hu)
  exact ⟨m₀, fun m hm ↦ (Subgroup.eq_bot_iff_forall _).mpr fun u h ↦ hm₀ m hm u h⟩

/-! ### Torsion in the inverse limit of ray class groups -/

/-- **Ray classes of prime order deep in the tower.** Let `m ≥ 2` be such that no unit `u ≠ 1` is
congruent to one modulo `pᵐ 𝔣`. If a ray class `c` of modulus `pⁿ⁺¹ 𝔣` is trivial modulo `pᵐ 𝔣`
and `c ^ ℓ = 1` for a prime `ℓ`, then `c` is trivial modulo `pⁿ 𝔣`. -/
theorem classMap_eq_one_of_pow_eq_one {m n ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ.Prime)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) (hmn : m ≤ n + 1)
    {c : RayClassGroup (rayTowerModulus p 𝔣 (n + 1))}
    (hc : classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn) c = 1) (hcℓ : c ^ ℓ = 1) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) c = 1 := by
  obtain ⟨I, rfl⟩ := rayClassMk_surjective _ c
  rw [classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff] at hc
  obtain ⟨x, hx, hxI⟩ := hc
  rw [NumberFieldArithmetic.coe_idealsAwayInclusion] at hxI
  rw [← map_pow, rayClassMk_eq_one_iff, mem_ray_iff] at hcℓ
  obtain ⟨y, hy, hyI⟩ := hcℓ
  -- The generators `y` and `x ^ ℓ` of the principal ideal `I ^ ℓ` differ by a unit `u`, which is
  -- congruent to one modulo `pᵐ 𝔣`, hence trivial.
  obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (y * (x ^ ℓ)⁻¹)).mp
    (by rw [map_mul, map_inv, map_pow, hyI, hxI, Subgroup.coe_pow, mul_inv_cancel])
  -- `toPrincipalIdeal_eq_one_iff` states `hu` with the coercion `(algebraMap (𝓞 K) K : _ →* K)`,
  -- while `mem_unitsCongruenceSubgroup` uses `.toMonoidHom`; the two are definitionally equal.
  have hu' : Units.map (algebraMap (𝓞 K) K).toMonoidHom u = y * (x ^ ℓ)⁻¹ := hu
  have hum : u ∈ unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) := by
    rw [mem_unitsCongruenceSubgroup, hu', ← mem_congruenceSubgroup]
    exact mul_mem (congruenceSubgroup_antitone (rayTowerModulus_dvd_rayTowerModulus p 𝔣 hmn)
      (mem_congruenceSubgroup.mpr hy))
      (inv_mem (pow_mem (mem_congruenceSubgroup.mpr hx) ℓ))
  rw [hU, Subgroup.mem_bot] at hum
  rw [hum, map_one, eq_comm, mul_inv_eq_one] at hu'
  rw [classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff]
  exact ⟨x, isCongrOne_rayTowerModulus_of_pow hm hℓ hx (hu' ▸ hy),
    by rw [NumberFieldArithmetic.coe_idealsAwayInclusion, hxI]⟩

/-- An element of `lim_n Cl_{pⁿ 𝔣}` of prime order `ℓ` that is trivial in `Cl_{pᵐ 𝔣}` is trivial,
when `m ≥ 2` and no unit `u ≠ 1` is congruent to one modulo `pᵐ 𝔣`. -/
private theorem eq_one_of_pow_eq_one_of_proj_eq_one {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ.Prime)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥)
    {x : (rayTowerClassGroupTower p 𝔣).lim} (hxm : (rayTowerClassGroupTower p 𝔣).proj m x = 1)
    (hx : x ^ ℓ = 1) : x = 1 := by
  refine GroupTower.lim_ext _ fun n ↦ ?_
  rw [GroupTower.proj_apply] at hxm
  rw [map_one, GroupTower.proj_apply]
  rcases le_or_gt n m with hnm | hmn
  · rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x hnm, hxm, map_one]
  · rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x n.le_succ]
    refine classMap_eq_one_of_pow_eq_one (n := n) hm hℓ hU (by omega) ?_ ?_
    · rw [classMap_rayTowerClassGroupTower_lim p 𝔣 x (by omega), hxm]
    · rw [← Pi.pow_apply, ← Subgroup.coe_pow, hx, OneMemClass.coe_one, Pi.one_apply]

/-- **The kernel of the projection to `Cl_{pᵐ 𝔣}` is torsion-free.** For `m ≥ 2` such that no
unit `u ≠ 1` is congruent to one modulo `pᵐ 𝔣`, the kernel of the projection
`lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` has no nontrivial element of finite order. Since `Cl_{pᵐ 𝔣}` is
finite, this kernel has finite index, but that is not part of this statement. -/
theorem eq_one_of_isOfFinOrder_of_proj_eq_one {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥)
    {x : (rayTowerClassGroupTower p 𝔣).lim} (hxm : (rayTowerClassGroupTower p 𝔣).proj m x = 1)
    (hx : IsOfFinOrder x) : x = 1 := by
  -- If `x ≠ 1`, then for a prime `ℓ` dividing the order `k` of `x`, the element `x ^ (k / ℓ)` has
  -- order `ℓ` and lies in the kernel, so it is trivial, contradicting the minimality of `k`.
  by_contra hx1
  have hk : orderOf x ≠ 1 := orderOf_eq_one_iff.not.mpr hx1
  obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd hk
  have hpos := hx.orderOf_pos
  have hy : x ^ (orderOf x / ℓ) = 1 := by
    refine eq_one_of_pow_eq_one_of_proj_eq_one hm hℓ hU (by rw [map_pow, hxm, one_pow]) ?_
    rw [← pow_mul, Nat.div_mul_cancel hℓk, pow_orderOf_eq_one]
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hℓk) hℓ.pos)
    (orderOf_dvd_of_pow_eq_one hy)
  exact absurd hle (not_le.mpr (Nat.div_lt_self hpos hℓ.one_lt))

variable (p 𝔣) in
/-- **The torsion of `lim_n Cl_{pⁿ 𝔣}` is finite** when `𝓞 K` has finitely many units. -/
theorem finite_setOf_isOfFinOrder_rayTowerClassGroupTower_lim [Finite (𝓞 K)ˣ]
    (hp : p ≠ 1) :
    {x : (rayTowerClassGroupTower p 𝔣).lim | IsOfFinOrder x}.Finite := by
  obtain ⟨m₀, hm₀⟩ := exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot p 𝔣 hp
  -- The projection to `Cl_{pᵐ 𝔣}` is injective on torsion elements, since its kernel is
  -- torsion-free.
  refine Set.Finite.of_finite_image (f := (rayTowerClassGroupTower p 𝔣).proj (max m₀ 2))
    (Set.toFinite _) fun x hx y hy hxy ↦ ?_
  have h := eq_one_of_isOfFinOrder_of_proj_eq_one (le_max_right m₀ 2)
    (hm₀ _ (le_max_left m₀ 2)) (x := x * y⁻¹) (by rw [map_mul, map_inv, hxy, mul_inv_cancel])
    ((Commute.all x y⁻¹).isOfFinOrder_mul hx hy.inv)
  exact mul_inv_eq_one.mp h

/-! ### Torsion in the Galois group of `K(p^∞ 𝔣)` -/

/-- **The kernel of restriction to `K(pᵐ 𝔣)` is torsion-free.** For `m ≥ 2` such that no unit
`u ≠ 1` is congruent to one modulo `pᵐ 𝔣`, an automorphism of finite order of `K(p^∞ 𝔣)` that is
trivial on `K(pᵐ 𝔣)` is trivial. That this kernel is a neighbourhood of the identity is the
separate statement `hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField`. -/
theorem eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) {σ : Gal(rayTowerField p 𝔣/K)}
    (hσm : (IntermediateField.inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom σ
      = 1)
    (hσ : IsOfFinOrder σ) : σ = 1 := by
  have h := eq_one_of_isOfFinOrder_of_proj_eq_one hm hU
    (x := (rayTowerArtinEquiv p 𝔣).symm σ)
    (by rw [GroupTower.proj_apply, rayTowerArtinEquiv_symm_apply, hσm, map_one])
    ((rayTowerArtinEquiv p 𝔣).symm.toMonoidHom.isOfFinOrder hσ)
  rwa [MulEquiv.symm_apply_eq, map_one] at h

/-- **The subgroups `Uₘ` are torsion-free** once `m ≥ 2` and no unit `u ≠ 1` of `𝓞 K` is congruent
to one modulo `pᵐ 𝔣`. -/
theorem isMulTorsionFree_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    IsMulTorsionFree
      (IntermediateField.inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :=
  .of_not_isOfFinOrder fun σ hσ1 hσ ↦ hσ1 <| Subtype.ext <|
    eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one hm hU σ.property
      ((Subgroup.subtype _).isOfFinOrder hσ)

variable (p 𝔣) in
/-- **The torsion of `Gal(K(p^∞ 𝔣)/K)` is finite** when `𝓞 K` has finitely many units. -/
theorem finite_setOf_isOfFinOrder_rayTowerField [Finite (𝓞 K)ˣ] (hp : p ≠ 1) :
    {σ : Gal(rayTowerField p 𝔣/K) | IsOfFinOrder σ}.Finite := by
  refine ((finite_setOf_isOfFinOrder_rayTowerClassGroupTower_lim p 𝔣 hp).image
    (rayTowerArtinEquiv p 𝔣)).subset
    fun σ hσ ↦ ⟨(rayTowerArtinEquiv p 𝔣).symm σ, ?_, MulEquiv.apply_symm_apply _ σ⟩
  exact (rayTowerArtinEquiv p 𝔣).symm.toMonoidHom.isOfFinOrder hσ

variable (p 𝔣) in
/-- **The torsion subgroup `Δ` of the CM ray group is finite**: for an imaginary quadratic field
`K`, a natural number `p ≥ 2` (for instance a prime) and a modulus `𝔣`, the elements of finite
order of `Gal(K(p^∞ 𝔣)/K)` form a finite set. -/
theorem finite_setOf_isOfFinOrder_rayTowerField_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hp : p ≠ 1) :
    {σ : Gal(rayTowerField p 𝔣/K) | IsOfFinOrder σ}.Finite := by
  have := TauCeti.NumberField.Units.finite_units_of_isTotallyComplex hK
  exact finite_setOf_isOfFinOrder_rayTowerField p 𝔣 hp

/-! ### The torsion subgroup `Δ` -/

variable (p 𝔣) in
/-- **The torsion subgroup of `Gal(K(p^∞ 𝔣)/K)` is finite** when `𝓞 K` has finitely many units:
`finite_setOf_isOfFinOrder_rayTowerField` stated for the subgroup `CommGroup.torsion`. -/
theorem finite_torsion_rayTowerField [Finite (𝓞 K)ˣ] (hp : p ≠ 1) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) :=
  (finite_setOf_isOfFinOrder_rayTowerField p 𝔣 hp).to_subtype

variable (p 𝔣) in
/-- **The torsion subgroup `Δ` of the CM ray group is finite**: for an imaginary quadratic field
`K`, a natural number `p ≥ 2` (for instance a prime) and a modulus `𝔣`, the torsion subgroup of
`Gal(K(p^∞ 𝔣)/K)` is finite. -/
theorem finite_torsion_rayTowerField_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hp : p ≠ 1) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) :=
  (finite_setOf_isOfFinOrder_rayTowerField_of_isTotallyComplex p 𝔣 hK hp).to_subtype

/-- **A finite torsion subgroup of `Gal(K(p^∞ 𝔣)/K)` is discrete**, since the Krull topology is
Hausdorff (`krullTopology_t2`). With `finite_torsion_rayTowerField_of_isTotallyComplex` this makes
the torsion subgroup `Δ` of the CM ray group a finite discrete group. -/
theorem discreteTopology_torsion_rayTowerField
    [Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K))] :
    DiscreteTopology (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : T1Space (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := T2Space.t1Space
  exact Finite.instDiscreteTopology

end TauCeti.ClassFieldTheory
