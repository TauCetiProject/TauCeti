/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.LinearAlgebra.FreeModule.CardQuotient
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The deep principal units of `O_p` are uniform

Let `O_p = ℤ_p ⊗[ℤ] 𝓞 K` be the integral `p`-adic algebra of a number field `K`, with principal
unit groups `H_s = 1 + pˢ O_p`. This file shows that `H_s` is a uniform pro-`p` group as soon as
`1 < (p - 1) s`, that is, for `s ≥ 1` when `p` is odd and for `s ≥ 2` when `p = 2`. A commutative
uniform group is topologically isomorphic to `ℤ_pᵈ`, here with `d = [K : ℚ]`, so this is what
makes `H_s` a chart of `O_pˣ` on which weights can be expanded in coordinates.

Everything rests on the binomial expansion
(`TauCeti.exists_one_add_prime_pow_succ_nsmul_pow_eq`): for `1 < (p - 1) s` and `a ∈ O_p`,

```text
(1 + pˢ a) ^ p ≡ 1 + pˢ⁺¹ a   (mod pˢ⁺² O_p).
```

Since `p` is a nonzerodivisor of `O_p` (which is free over `ℤ_p`), this gives two facts.

* A unit `u ∈ H_s` lies in `H_(s+1)` exactly when `u ^ p ∈ H_(s+2)`. Hence a `p`-torsion element
  of `H_s` lies in every `H_r`, and so is `1`: `H_s` is torsion-free.
* Every `v ∈ H_(s+1)` is a `p`-th power of an element of `H_s` up to `H_(s+2)`, because `p` lies
  in the Jacobson radical of `O_p`, so `1 + pˢ a` is a unit. Iterating, `v` lies in the closure
  of `H_s ^ p`, which is closed as the image of the compact group `H_s`. So the `p`-th power map
  carries `H_s` onto `H_(s+1)`.

In the commutative pro-`p` group `H_s` the Frattini subgroup is the subgroup of `p`-th powers, so
it is `H_(s+1)`, which is open. Hence `H_s` is topologically finitely generated, and, being
commutative, it is powerful.

The dimension of `H_s` is `[K : ℚ]`. Its Frattini quotient `H_s ⧸ H_(s+1)` is identified, by
`u ↦ u - 1`, with `pˢ O_p ⧸ pˢ⁺¹ O_p` (`Ideal.principalUnitGroupPowQuotientEquiv`), which has
`p ^ [K : ℚ]` elements because `O_p` is free of rank `[K : ℚ]` over `ℤ_p`. So
`H_s ≃ₜ* ℤ_p ^ [K : ℚ]`.

The bound is sharp for torsion-freeness: `-1` is a nontrivial element of order two of
`H_0 = O_pˣ` for odd `p`, and of `H_1` for `p = 2`.

## Main results

All declarations are in the namespace `TauCeti.NumberField.PadicIntegralAlgebra`.

* `span_le_jacobson`: `p` lies in the Jacobson radical of `O_p`.
* `pow_mem_principalUnits_succ`: for `s ≥ 1`, the `p`-th power map sends `H_s` into `H_(s+1)`.
* `pow_mem_principalUnits_add_two_iff`: for `1 < (p - 1) s` and `u ∈ H_s`,
  `u ^ p ∈ H_(s+2) ↔ u ∈ H_(s+1)`.
* `map_powMonoidHom_principalUnits`: for `1 < (p - 1) s`, `H_s ^ p = H_(s+1)`.
* `isMulTorsionFree_principalUnits`: for `1 < (p - 1) s`, `H_s` is torsion-free.
* `proPFrattini_principalUnits`: for `1 < (p - 1) s`, the Frattini subgroup of `H_s` is
  `H_(s+1)`.
* `isUniform_principalUnits`: for `1 < (p - 1) s`, `H_s` is uniform.
* `natCard_quotient_span_pow`: `O_p ⧸ pᵏ O_p` has `p ^ ([K : ℚ] k)` elements.
* `natCard_principalUnits_quotient_succ`: for `s ≥ 1`, `H_s ⧸ H_(s+1)` has `p ^ [K : ℚ]`
  elements.
* `topologicalGeneratorRankNat_principalUnits`: for `1 < (p - 1) s`, the dimension of `H_s` is
  `[K : ℚ]`.
* `nonempty_continuousMulEquiv_principalUnits`: for `1 < (p - 1) s`, `H_s ≃ₜ* ℤ_p ^ [K : ℚ]`.

## References

* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Theorem 5.2, for the analogous statement on congruence subgroups of `GL_d(ℤ_p)`.
* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

open Filter Topology

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]

/-- **The binomial expansion at depth `s`.** If `1 < (p - 1) s`, then
`(1 + pˢ a) ^ p - 1 = pˢ⁺¹ (a + p w)` for some `w ∈ O_p`. -/
private theorem exists_one_add_pow_mul_pow_sub_one_eq {s : ℕ} (hs : 1 < (p - 1) * s)
    (a : PadicIntegralAlgebra K p) :
    ∃ w, (1 + (p : PadicIntegralAlgebra K p) ^ s * a) ^ p - 1 =
      (p : PadicIntegralAlgebra K p) ^ (s + 1) * (a + p * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hs)
  have hpk : p ≠ 2 ∨ k ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    simp at hs
  obtain ⟨w, hw⟩ := exists_one_add_prime_pow_succ_nsmul_pow_eq hp.out hpk a
  refine ⟨w, ?_⟩
  simp only [nsmul_eq_mul, Nat.cast_pow] at hw
  rw [hw, add_sub_cancel_left]

/-- For `1 < (p - 1) s`, a unit `u ∈ H_s` with `u - 1 = pˢ a` has
`u ^ p - 1 = pˢ⁺¹ (a + p w)` for some `w`. -/
private theorem exists_pow_sub_one_eq {s : ℕ} (hs : 1 < (p - 1) * s)
    {u : (PadicIntegralAlgebra K p)ˣ} {a : PadicIntegralAlgebra K p}
    (ha : (u : PadicIntegralAlgebra K p) - 1 = (p : PadicIntegralAlgebra K p) ^ s * a) :
    ∃ w, ((u ^ p : (PadicIntegralAlgebra K p)ˣ) : PadicIntegralAlgebra K p) - 1 =
      (p : PadicIntegralAlgebra K p) ^ (s + 1) * (a + p * w) := by
  rw [Units.val_pow_eq_pow_val, ← sub_add_cancel (u : PadicIntegralAlgebra K p) 1, ha,
    add_comm _ 1]
  exact exists_one_add_pow_mul_pow_sub_one_eq hs a

/-- **The `p`-th power map climbs the principal unit filtration.** For `s ≥ 1`, the `p`-th
power of a unit of `H_s = 1 + pˢ O_p` lies in `H_(s+1)`: if `u = 1 + x` with `x ∈ pˢ O_p`, then
`u ^ p - 1 = p x + x² c` for some `c`, and `x² ∈ p²ˢ O_p ⊆ pˢ⁺¹ O_p`. -/
theorem pow_mem_principalUnits_succ {s : ℕ} (hs : s ≠ 0) {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p s) : u ^ p ∈ principalUnits K p (s + 1) := by
  obtain ⟨a, ha⟩ := mem_principalUnits_iff.mp hu
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub_sub ((p : PadicIntegralAlgebra K p) ^ (t + 1) * a) 1 p
  refine mem_principalUnits_iff.mpr ⟨a + (p : PadicIntegralAlgebra K p) ^ t * a ^ 2 * c, ?_⟩
  rw [Units.val_pow_eq_pow_val, ← sub_add_cancel (u : PadicIntegralAlgebra K p) 1, ha,
    add_comm _ 1]
  simp only [one_pow, one_mul] at hc
  linear_combination hc

variable (K p) [NumberField K]

/-- **`p` lies in the Jacobson radical of `O_p`.** The algebra `O_p` is finite, hence integral,
over the local ring `ℤ_p`, whose maximal ideal is generated by `p`. Consequently `1 + p a` is a
unit of `O_p` for every `a`. -/
theorem span_le_jacobson :
    Ideal.span {(p : PadicIntegralAlgebra K p)} ≤ Ring.jacobson (PadicIntegralAlgebra K p) := by
  have h := Ideal.map_le_ringJacobson_of_isIntegral (B := PadicIntegralAlgebra K p)
    (I := Ideal.span {(p : ℤ_[p])})
    ((Ideal.span_singleton_le_iff_mem _).mpr PadicInt.p_mem_jacobson)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

variable {K p}

/-- Multiplication by a power of `p` is injective on `O_p`, which is torsion-free over `ℤ_p`. -/
private theorem pow_mul_left_cancel {n : ℕ} {a b : PadicIntegralAlgebra K p}
    (h : (p : PadicIntegralAlgebra K p) ^ n * a = (p : PadicIntegralAlgebra K p) ^ n * b) :
    a = b := by
  have hp0 : ((p : ℤ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have h' : ((p : ℤ_[p]) ^ n) • (a - b) = 0 := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hp0)

/-- **The `p`-th power map detects the next step of the filtration.** If `1 < (p - 1) s` and
`u ∈ H_s`, then `u ^ p ∈ H_(s+2)` exactly when `u ∈ H_(s+1)`. -/
theorem pow_mem_principalUnits_add_two_iff {s : ℕ} (hs : 1 < (p - 1) * s)
    {u : (PadicIntegralAlgebra K p)ˣ} (hu : u ∈ principalUnits K p s) :
    u ^ p ∈ principalUnits K p (s + 2) ↔ u ∈ principalUnits K p (s + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ pow_mem_principalUnits_succ s.succ_ne_zero h⟩
  obtain ⟨a, ha⟩ := mem_principalUnits_iff.mp hu
  obtain ⟨w, hw⟩ := exists_pow_sub_one_eq hs ha
  obtain ⟨b, hb⟩ := mem_principalUnits_iff.mp h
  -- `pˢ⁺¹ (a + p w) = pˢ⁺² b`, so `a = p (b - w)` and `u - 1 = pˢ⁺¹ (b - w)`.
  have hab : a + p * w = p * b := pow_mul_left_cancel (n := s + 1) <| by
    rw [← hw, hb, pow_succ _ (s + 1), mul_assoc]
  refine mem_principalUnits_iff.mpr ⟨b - w, ?_⟩
  rw [ha, eq_sub_of_add_eq hab]
  ring

/-- **Successive approximation of `p`-th roots.** If `1 < (p - 1) s`, every unit of `H_(s+1)` is
the `p`-th power of a unit of `H_s` modulo `H_(s+2)`: if `v = 1 + pˢ⁺¹ a`, take
`u = 1 + pˢ a`, which is a unit because `p` lies in the Jacobson radical of `O_p`. -/
private theorem exists_pow_inv_mul_mem_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s)
    {v : (PadicIntegralAlgebra K p)ˣ} (hv : v ∈ principalUnits K p (s + 1)) :
    ∃ u ∈ principalUnits K p s, (u ^ p)⁻¹ * v ∈ principalUnits K p (s + 2) := by
  obtain ⟨a, ha⟩ := mem_principalUnits_iff.mp hv
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hmem : (p : PadicIntegralAlgebra K p) ^ s * a ∈ Ring.jacobson (PadicIntegralAlgebra K p) :=
    span_le_jacobson K p <| Ideal.mul_mem_right _ _ <|
      Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (Nat.pos_of_ne_zero hs0)
  let u : (PadicIntegralAlgebra K p)ˣ :=
    ((TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hmem).mpr isUnit_one).unit
  have hu : (u : PadicIntegralAlgebra K p) - 1 = (p : PadicIntegralAlgebra K p) ^ s * a := by
    simp [u]
  obtain ⟨w, hw⟩ := exists_pow_sub_one_eq hs hu
  refine ⟨u, mem_principalUnits_iff.mpr ⟨a, hu⟩, mem_principalUnits_iff.mpr ⟨-(↑(u ^ p)⁻¹ * w), ?_⟩⟩
  -- `(u ^ p)⁻¹ v - 1 = (u ^ p)⁻¹ ((v - 1) - (u ^ p - 1)) = -(u ^ p)⁻¹ pˢ⁺² w`.
  have hv' : (v : PadicIntegralAlgebra K p) = 1 + (p : PadicIntegralAlgebra K p) ^ (s + 1) * a :=
    by rw [← ha, add_sub_cancel]
  have hup : ((u ^ p : (PadicIntegralAlgebra K p)ˣ) : PadicIntegralAlgebra K p) =
      1 + (p : PadicIntegralAlgebra K p) ^ (s + 1) * (a + p * w) := by rw [← hw, add_sub_cancel]
  have hinv : ((u ^ p)⁻¹ : (PadicIntegralAlgebra K p)ˣ) * (u ^ p : (PadicIntegralAlgebra K p)ˣ) =
      (1 : PadicIntegralAlgebra K p) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Units.val_mul, hv']
  linear_combination hinv -
    (((u ^ p)⁻¹ : (PadicIntegralAlgebra K p)ˣ) : PadicIntegralAlgebra K p) * hup

/-- Iterating the approximation: if `1 < (p - 1) s`, every unit of `H_(s+1)` is the `p`-th power
of a unit of `H_s` modulo `H_(s+n+1)`, for every `n`. -/
private theorem exists_pow_inv_mul_mem_principalUnits_add {s : ℕ} (hs : 1 < (p - 1) * s)
    {v : (PadicIntegralAlgebra K p)ˣ} (hv : v ∈ principalUnits K p (s + 1)) (n : ℕ) :
    ∃ u ∈ principalUnits K p s, (u ^ p)⁻¹ * v ∈ principalUnits K p (s + n + 1) := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simpa using hv⟩
  | succ n ih =>
    obtain ⟨u, hu, huv⟩ := ih
    obtain ⟨t, ht, htv⟩ := exists_pow_inv_mul_mem_principalUnits
      (hs.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right s n))) huv
    refine ⟨u * t, mul_mem hu (principalUnits_antitone K p (Nat.le_add_right s n) ht), ?_⟩
    rw [mul_pow, mul_inv, mul_comm (u ^ p)⁻¹, mul_assoc]
    exact htv

/-- **The `p`-th powers of `H_s` are `H_(s+1)`.** If `1 < (p - 1) s`, that is, `s ≥ 1` for odd
`p` and `s ≥ 2` for `p = 2`, the `p`-th power map carries `H_s = 1 + pˢ O_p` onto
`H_(s+1)`. -/
theorem map_powMonoidHom_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    (principalUnits K p s).map (powMonoidHom p) = principalUnits K p (s + 1) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun u hu ↦
    pow_mem_principalUnits_succ (by rintro rfl; simp at hs) hu) fun v hv ↦ ?_
  -- The `p`-th powers of the compact group `H_s` form a closed set, and `v` is a limit of them.
  have hclosed : IsClosed ((principalUnits K p s).map (powMonoidHom p) :
      Set (PadicIntegralAlgebra K p)ˣ) := by
    rw [Subgroup.coe_map]
    exact ((isCompact_principalUnits K p s).image (continuous_pow p)).isClosed
  choose u hu huv using exists_pow_inv_mul_mem_principalUnits_add hs hv
  have hlim : Tendsto (fun n ↦ (u n ^ p)⁻¹ * v) atTop (𝓝 1) :=
    (hasBasis_nhds_one_principalUnits K p).tendsto_right_iff.mpr fun r _ ↦
      eventually_atTop.mpr ⟨r, fun n hn ↦ principalUnits_antitone K p (by omega) (huv n)⟩
  have hlim' : Tendsto (fun n ↦ u n ^ p) atTop (𝓝 v) := by
    have := (tendsto_const_nhds (x := v)).mul hlim.inv
    simpa only [inv_one, mul_one, mul_inv_rev, inv_inv, mul_inv_cancel_left] using this
  exact hclosed.mem_of_tendsto hlim' (Eventually.of_forall fun n ↦ ⟨u n, hu n, rfl⟩)

/-- **The deep principal units are torsion-free.** If `1 < (p - 1) s`, that is, `s ≥ 1` for odd
`p` and `s ≥ 2` for `p = 2`, then `H_s = 1 + pˢ O_p` has no nontrivial element of finite order.
The bound is sharp: `-1` is a nontrivial element of order two of `H_0 = O_pˣ` for odd `p` and of
`H_1` for `p = 2`. -/
theorem isMulTorsionFree_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    IsMulTorsionFree (principalUnits K p s) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  refine ((isProP_principalUnits K p hs0).isMulTorsionFree_iff_pow_eq_one).mpr fun x hx ↦ ?_
  -- A `p`-torsion element of `H_s` lies in every `H_(s+n)`.
  have hmem : ∀ n, (x : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (s + n) := by
    intro n
    induction n with
    | zero => exact x.property
    | succ n ih =>
      refine (pow_mem_principalUnits_add_two_iff
        (hs.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right s n))) ih).mp ?_
      rw [← Subgroup.coe_pow, hx, Subgroup.coe_one]
      exact one_mem _
  have h : (x : (PadicIntegralAlgebra K p)ˣ) ∈ ⨅ r, principalUnits K p r :=
    Subgroup.mem_iInf.mpr fun r ↦ principalUnits_antitone K p (Nat.le_add_left r s) (hmem r)
  rw [iInf_principalUnits, Subgroup.mem_bot] at h
  exact Subtype.ext h

/-- **The Frattini subgroup of `H_s` is `H_(s+1)`.** If `1 < (p - 1) s`, the pro-`p` Frattini
subgroup of the commutative pro-`p` group `H_s`, which is its subgroup of `p`-th powers, is
`H_(s+1)`. -/
theorem proPFrattini_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    proPFrattini p (principalUnits K p s) =
      (principalUnits K p (s + 1)).subgroupOf (principalUnits K p s) := by
  ext x
  rw [mem_proPFrattini_iff_exists_pow hp.out, Subgroup.mem_subgroupOf,
    ← map_powMonoidHom_principalUnits hs]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.property, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- **The deep principal units of `O_p` are uniform.** If `1 < (p - 1) s`, that is, `s ≥ 1` for
odd `p` and `s ≥ 2` for `p = 2`, then `H_s = 1 + pˢ O_p` is a uniform pro-`p` group: it is
pro-`p`, topologically finitely generated (its Frattini subgroup `H_(s+1)` is open),
torsion-free, and powerful since it is commutative. Its dimension is `[K : ℚ]`
(`TauCeti.NumberField.PadicIntegralAlgebra.topologicalGeneratorRankNat_principalUnits`). -/
theorem isUniform_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    IsUniform p (principalUnits K p s) where
  isProP := isProP_principalUnits K p (by rintro rfl; simp at hs)
  isTopologicallyFinitelyGenerated := by
    refine (isProP_principalUnits K p (by rintro rfl; simp at hs)
      ).isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr ?_
    rw [proPFrattini_principalUnits hs, Subgroup.coe_subgroupOf]
    exact (isOpen_principalUnits K p (s + 1)).preimage continuous_subtypeVal
  isMulTorsionFree := isMulTorsionFree_principalUnits hs
  isPowerful := isPowerful_of_isMulCommutative

variable (K p) in
/-- The quotient `O_p ⧸ pᵏ O_p` has `p ^ (d k)` elements, where `d = [K : ℚ]`: multiplication by
`pᵏ` on the free `ℤ_p`-module `O_p` of rank `d` has determinant `p ^ (k d)`. -/
theorem natCard_quotient_span_pow (k : ℕ) :
    Nat.card (PadicIntegralAlgebra K p ⧸ Ideal.span {(p : PadicIntegralAlgebra K p)} ^ k) =
      p ^ (Module.finrank ℚ K * k) := by
  let f : PadicIntegralAlgebra K p →ₗ[ℤ_[p]] PadicIntegralAlgebra K p :=
    ((p : ℤ_[p]) ^ k) • LinearMap.id
  have hf : f.det = (p : ℤ_[p]) ^ (k * Module.finrank ℚ K) := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_eq, pow_mul]
  have hrange : LinearMap.range f =
      (Ideal.span {(p : PadicIntegralAlgebra K p)} ^ k).restrictScalars ℤ_[p] := by
    ext x
    rw [Submodule.restrictScalars_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
      LinearMap.mem_range]
    refine exists_congr fun y ↦ ?_
    rw [show f y = (p : PadicIntegralAlgebra K p) ^ k * y by
      rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_pow, map_natCast],
      mul_comm]
  have hp0 : (p : ℤ_[p]) ^ (k * Module.finrank ℚ K) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [← Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] _).toEquiv, ← hrange,
    LinearMap.card_quotient_range_eq_card_quotient_span_det (by rw [hf]; exact hp0), hf,
    PadicInt.natCard_quotient_span hp0, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one,
    mul_comm]

/-- **The successive quotients of the principal unit filtration.** For `s ≥ 1` the quotient
`H_s ⧸ H_(s+1)` has `p ^ [K : ℚ]` elements: subtracting `1` identifies it with
`pˢ O_p ⧸ pˢ⁺¹ O_p`, which has as many elements as `O_p ⧸ p O_p`. -/
theorem natCard_principalUnits_quotient_succ {s : ℕ} (hs : s ≠ 0) :
    Nat.card (principalUnits K p s ⧸
        (principalUnits K p (s + 1)).subgroupOf (principalUnits K p s)) =
      p ^ Module.finrank ℚ K := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  set I := Ideal.span {(p : PadicIntegralAlgebra K p)}
  have hST : I ^ (n + 2) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
  have hcard := Submodule.card_quotient_mul_card_quotient (I ^ (n + 1)) (I ^ (n + 2)) hST
  rw [natCard_quotient_span_pow, natCard_quotient_span_pow, show
    p ^ (Module.finrank ℚ K * (n + 2)) = p ^ Module.finrank ℚ K * p ^ (Module.finrank ℚ K * (n + 1))
    by ring] at hcard
  have hpos : 0 < p ^ (Module.finrank ℚ K * (n + 1)) := pow_pos hp.out.pos _
  -- `(1 + pⁿ⁺¹ O_p) ⧸ (1 + pⁿ⁺² O_p)` is the additive group `pⁿ⁺¹ O_p ⧸ pⁿ⁺² O_p`.
  let g := ((I ^ (n + 2)).mkQ).comp (I ^ (n + 1)).subtype
  have hker : LinearMap.ker g = Submodule.comap (I ^ (n + 1)).subtype (I ^ (n + 2)) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range g = Submodule.map (I ^ (n + 2)).mkQ (I ^ (n + 1)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [principalUnits_def, principalUnits_def]
  refine (Nat.card_congr
    (Ideal.principalUnitGroupPowQuotientEquiv (span_le_jacobson K p) n).toEquiv).trans ?_
  rw [Nat.card_congr Multiplicative.toAdd,
    ← Nat.card_congr (Submodule.quotEquivOfEq _ _ hker).toEquiv,
    Nat.card_congr g.quotKerEquivRange.toEquiv, hrange]
  exact Nat.eq_of_mul_eq_mul_right hpos hcard

/-- **The dimension of the deep principal units.** If `1 < (p - 1) s`, the uniform group
`H_s = 1 + pˢ O_p` has dimension `[K : ℚ]`: its Frattini quotient `H_s ⧸ H_(s+1)` has
`p ^ [K : ℚ]` elements. -/
theorem topologicalGeneratorRankNat_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    topologicalGeneratorRankNat (principalUnits K p s)
        (isUniform_principalUnits hs).isTopologicallyFinitelyGenerated =
      Module.finrank ℚ K := by
  have h := (isUniform_principalUnits (K := K) hs).isProP.natCard_quotient_proPFrattini
    (isUniform_principalUnits hs).isTopologicallyFinitelyGenerated
  rw [proPFrattini_principalUnits hs,
    natCard_principalUnits_quotient_succ (by rintro rfl; simp at hs)] at h
  exact (Nat.pow_right_injective hp.out.two_le h).symm

/-- **The deep principal units are `ℤ_p ^ [K : ℚ]`.** If `1 < (p - 1) s`, that is, `s ≥ 1` for
odd `p` and `s ≥ 2` for `p = 2`, then `H_s = 1 + pˢ O_p` is topologically isomorphic to
`ℤ_p ^ [K : ℚ]`. -/
theorem nonempty_continuousMulEquiv_principalUnits {s : ℕ} (hs : 1 < (p - 1) * s) :
    Nonempty (principalUnits K p s ≃ₜ* Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p])) := by
  have h := (isUniform_principalUnits (K := K) hs).nonempty_continuousMulEquiv_pi_padicInt
  rwa [topologicalGeneratorRankNat_principalUnits hs] at h

end TauCeti.NumberField.PadicIntegralAlgebra
