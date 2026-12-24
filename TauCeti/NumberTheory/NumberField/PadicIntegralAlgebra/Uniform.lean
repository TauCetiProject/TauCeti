/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform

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

The two algebraic steps hold in any commutative ring: the first for a prime `p` that is a
nonzerodivisor (`Ideal.pow_mem_principalUnitGroup_span_pow_add_two_iff`), the second for a prime
`p` in the Jacobson radical (`Ideal.exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add`).
They apply to `O_p` by `TauCeti.NumberField.PadicIntegralAlgebra.isLeftRegular_natCast` and
`TauCeti.NumberField.PadicIntegralAlgebra.span_le_jacobson`.

In the commutative pro-`p` group `H_s` the Frattini subgroup is the subgroup of `p`-th powers, so
it is `H_(s+1)`, which is open. Hence `H_s` is topologically finitely generated, and, being
commutative, it is powerful.

The dimension of `H_s` is `[K : ℚ]`. Its Frattini quotient `H_s ⧸ H_(s+1)` is identified, by
`u ↦ u - 1`, with `pˢ O_p ⧸ pˢ⁺¹ O_p` (`Ideal.principalUnitGroupPowQuotientEquiv`), which has
`p ^ [K : ℚ]` elements because `O_p` is free of rank `[K : ℚ]` over `ℤ_p`
(`TauCeti.NumberField.PadicIntegralAlgebra.natCard_quotient_span_pow`). So
`H_s ≃ₜ* ℤ_p ^ [K : ℚ]`.

The bound is sharp for torsion-freeness: `-1` is a nontrivial element of order two of
`H_0 = O_pˣ` for odd `p`, and of `H_1` for `p = 2`.

## Main results

All declarations are in the namespace `TauCeti.NumberField.PadicIntegralAlgebra`.

* `pow_mem_principalUnits_add_two_iff`: for `1 < (p - 1) s` and `u ∈ H_s`,
  `u ^ p ∈ H_(s+2) ↔ u ∈ H_(s+1)`.
* `map_powMonoidHom_principalUnits`: for `1 < (p - 1) s`, `H_s ^ p = H_(s+1)`.
* `isMulTorsionFree_principalUnits`: for `1 < (p - 1) s`, `H_s` is torsion-free.
* `proPFrattini_principalUnits`: for `1 < (p - 1) s`, the Frattini subgroup of `H_s` is
  `H_(s+1)`.
* `isUniform_principalUnits`: for `1 < (p - 1) s`, `H_s` is uniform.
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

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [NumberField K]

omit [NumberField K] in
/-- **The `p`-th power map detects the next step of the filtration.** If `1 < (p - 1) s` and
`u ∈ H_s`, then `u ^ p ∈ H_(s+2)` exactly when `u ∈ H_(s+1)`. -/
theorem pow_mem_principalUnits_add_two_iff [CharZero K] {s : ℕ} (hs : 1 < (p - 1) * s)
    {u : (PadicIntegralAlgebra K p)ˣ} (hu : u ∈ principalUnits K p s) :
    u ^ p ∈ principalUnits K p (s + 2) ↔ u ∈ principalUnits K p (s + 1) := by
  simp only [principalUnits_def] at hu ⊢
  exact Ideal.pow_mem_principalUnitGroup_span_pow_add_two_iff hp.out
    (isLeftRegular_natCast hp.out.ne_zero) hs hu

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
  have happrox : ∀ n, ∃ u ∈ principalUnits K p s,
      (u ^ p)⁻¹ * v ∈ principalUnits K p (s + n + 1) := fun n ↦ by
    simp only [principalUnits_def] at hv ⊢
    exact Ideal.exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add hp.out
      (span_le_jacobson K p) hs hv n
  choose u hu huv using happrox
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

/-- **The successive quotients of the principal unit filtration.** For `s ≥ 1` the quotient
`H_s ⧸ H_(s+1)` has `p ^ [K : ℚ]` elements. -/
theorem natCard_principalUnits_quotient_succ {s : ℕ} (hs : s ≠ 0) :
    Nat.card (principalUnits K p s ⧸
        (principalUnits K p (s + 1)).subgroupOf (principalUnits K p s)) =
      p ^ Module.finrank ℚ K := by
  -- Subtracting `1` identifies the quotient with `pˢ O_p ⧸ pˢ⁺¹ O_p`, which has as many elements
  -- as `O_p ⧸ p O_p`.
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
