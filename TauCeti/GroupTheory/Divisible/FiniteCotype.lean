/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Padic
import Mathlib.FieldTheory.Finiteness
import TauCeti.GroupTheory.PGroup.TorsionBy

/-!
# Primary groups of finite cotype

A `p`-primary abelian group `G` whose `p`-torsion `G[p]` is finite is said to have finite cotype.
Such a group is noncanonically `(ℚ_p/ℤ_p)^r × F` with `r` finite and `F` a finite `p`-group:
the first factor is the maximal divisible subgroup and `F` is the quotient by it. This is the
structure of the `p`-primary Tate–Shafarevich group of an abelian variety over a number field,
and of the `p^∞`-Selmer group of an elliptic curve, once their `p`-torsion is known to be finite.

The decomposition does not count orders. Every `G[q]` with `q ≠ 0` is finite
(`IsAddPGroup.finite_torsionBy`), so the subgroup `div G = ⋂_{m ≥ 1} m G` is the maximal
divisible subgroup `Div(G)`
(`TauCeti.AddCommGroup.maxDivisible_eq_divisibleSubgroup_of_finite_torsionBy`). A complement `C`
of `Div(G)` then has `div C = 0`, so by the eventual intersection theorem some `m₀ C` meets the
finite group `C[p]` trivially; being `p`-primary, `m₀ C` is zero, and `C` lies in the finite group
`G[p ^ m₀]`.

## Main results

* `IsAddPGroup.nonempty_addEquiv_pi_padicQuotient`: a divisible `p`-group with finite `p`-torsion
  is `(ℚ_p/ℤ_p)^r`, with `r` the dimension of `G[p]` over `𝔽_p`.
* `IsAddPGroup.finite_quotient_maxDivisible`: a `p`-primary group with finite `p`-torsion is
  finite modulo its maximal divisible subgroup.
* `IsAddPGroup.exists_addEquiv_pi_padicQuotient_prod`: such a group is
  `(ℚ_p/ℤ_p)^r × G/Div(G)`.
* `IsAddPGroup.nonempty_addEquiv_padicQuotient_or_isAddCyclic`: if `G[p]` has `p` elements, then
  `G` is `ℚ_p/ℤ_p` or a nonzero finite cyclic group.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, §6, where the
  decomposition is applied to the `p`-primary Tate–Shafarevich group.
* L. Fuchs, *Abelian Groups* (2015), Chapter 4, Theorem 3.1, pp. 140–141, for the classification
  of divisible groups used for the first factor.
-/

public section

open AddSubgroup

namespace IsAddPGroup

open TauCeti.AddCommGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]

attribute [local instance] AddSubgroup.torsionBy.zmodModule

omit [Fact p.Prime] in
/-- A subgroup meeting the maximal divisible subgroup trivially is finite. -/
private theorem finite_of_disjoint_maxDivisible (hG : IsAddPGroup p G) [Finite G[p]]
    {C : AddSubgroup G} (hC : Disjoint (maxDivisible G) C) : Finite C := by
  have hCp : Finite C[p] := C.subtype.finite_torsionBy_of_injective Subtype.val_injective
  -- `div C` lies in `div G = Div(G)`, which meets `C` trivially.
  have hdiv : divisibleSubgroup C = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    have h1 : (x : G) ∈ maxDivisible G := by
      rw [maxDivisible_eq_divisibleSubgroup_of_finite_torsionBy
        fun _ hq ↦ hG.finite_torsionBy hq.ne_zero]
      exact C.subtype.map_mem_divisibleSubgroup hx
    exact mem_bot.2 (Subtype.ext ((mem_bot.1 (hC.le_bot ⟨h1, x.property⟩)).trans
      (ZeroMemClass.coe_zero C).symm))
  obtain ⟨m, hm0, hm⟩ := exists_inf_range_nsmul_eq_inf_divisibleSubgroup (A := C) C[p]
  have hm' := hm m hm0 dvd_rfl
  rw [hdiv, inf_bot_eq] at hm'
  -- The `p`-group `m C` has no nonzero element killed by `p`, so it is zero.
  have hR := (hG.to_addSubgroup C).eq_bot_of_disjoint_torsionBy
    (disjoint_iff.2 ((inf_comm _ _).trans hm'))
  have hkill (y : C) : m • (y : G) = 0 := by
    have hy : m • y ∈ (nsmulAddMonoidHom (α := C) m).range :=
      AddMonoidHom.mem_range.2 ⟨y, nsmulAddMonoidHom_apply m y⟩
    rw [hR] at hy
    simpa using congrArg Subtype.val (mem_bot.1 hy)
  -- Hence `C` lies in `G[m] ≤ G[p ^ m]`, which is finite.
  have := finite_torsionBy_pow (A := G) (p := p) m
  have hle : C ≤ G[(p ^ m : ℕ)] := fun y hy ↦
    hG.torsionBy_le_torsionBy_pow hm0 (torsionBy.nsmul_iff.2 (hkill ⟨y, hy⟩))
  exact Finite.of_injective _ (inclusion_injective hle)

omit [Fact p.Prime] in
/-- **A `p`-primary group with finite `p`-torsion is finite modulo its maximal divisible
subgroup.** Here `p` need not be prime. -/
theorem finite_quotient_maxDivisible (hG : IsAddPGroup p G) [Finite G[p]] :
    Finite (G ⧸ maxDivisible G) := by
  -- A complement of `Div(G)` is finite and maps onto the quotient.
  obtain ⟨C, hC⟩ := (isDivisible_maxDivisible G).exists_isCompl
  have := hG.finite_of_disjoint_maxDivisible hC.disjoint
  refine Finite.of_surjective (fun c : C ↦ (c : G ⧸ maxDivisible G)) fun z ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨d, hd, c, hc, rfl⟩ := mem_sup.1 (hC.sup_eq_top ▸ mem_top x)
  refine ⟨⟨c, hc⟩, ?_⟩
  simp [(QuotientAddGroup.eq_zero_iff d).2 hd]

/-- **Divisible primary groups of finite cotype.** A divisible `p`-primary abelian group `G` with
finite `p`-torsion is `(ℚ_p/ℤ_p)^r`, where `r` is the dimension of `G[p]` over `𝔽_p`. -/
theorem nonempty_addEquiv_pi_padicQuotient [IsDivisibleBy G ℕ] (hG : IsAddPGroup p G)
    [Finite G[p]] : Nonempty (G ≃+
      (Fin (Module.finrank (ZMod p) G[p]) → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) := by
  obtain ⟨e, -⟩ := hG.exists_addEquiv_ratCirclePrimarySum (Module.finBasis (ZMod p) G[p])
  exact ⟨e.trans <| (Finsupp.mapRange.addEquiv (TauCeti.ratCirclePrimaryEquivPadicQuotient p)).trans
    Finsupp.addEquivFunOnFinite⟩

/-- **Primary groups of finite cotype.** A `p`-primary abelian group `G` with finite `p`-torsion
is noncanonically `(ℚ_p/ℤ_p)^r × G/Div(G)`, with `r` finite. The second projection is the
quotient map by the maximal divisible subgroup `Div(G)`, so the first factor is `Div(G)`, and the
quotient is finite (`IsAddPGroup.finite_quotient_maxDivisible`). -/
theorem exists_addEquiv_pi_padicQuotient_prod (hG : IsAddPGroup p G) [Finite G[p]] :
    ∃ (r : ℕ) (e : G ≃+ (Fin r → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ×
      (G ⧸ maxDivisible G)), ∀ x : G, (e x).2 = QuotientAddGroup.mk x := by
  obtain ⟨e₁, he₁, -⟩ := (isDivisible_maxDivisible G).exists_addEquiv_prod_quotient
  let D := maxDivisible G
  have : IsDivisibleBy D ℕ := isDivisible_iff_isDivisibleBy.mp (isDivisible_maxDivisible G)
  have : Finite D[p] := D.subtype.finite_torsionBy_of_injective Subtype.val_injective
  obtain ⟨e₂⟩ := (hG.to_addSubgroup D).nonempty_addEquiv_pi_padicQuotient
  exact ⟨_, e₁.trans (AddEquiv.prodCongr e₂ (AddEquiv.refl _)), he₁⟩

/-- A divisible `p`-group whose `p`-torsion has `p` elements is `ℚ_p/ℤ_p`. -/
theorem nonempty_addEquiv_padicQuotient [IsDivisibleBy G ℕ] (hG : IsAddPGroup p G)
    (h : Nat.card G[p] = p) : Nonempty (G ≃+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  have hp : p.Prime := Fact.out
  have : Finite G[p] := Nat.finite_of_card_ne_zero (by rw [h]; exact hp.ne_zero)
  have : Fintype G[p] := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod p) G[p] = 1 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := G[p])
    rw [← Nat.card_eq_fintype_card, h, ZMod.card] at hc
    exact Nat.pow_right_injective hp.two_le (hc.symm.trans (pow_one p).symm)
  obtain ⟨e⟩ := hG.nonempty_addEquiv_pi_padicQuotient
  exact ⟨e.trans ((AddEquiv.arrowCongr (finCongr hfr) (AddEquiv.refl _)).trans
    (AddEquiv.funUnique (Fin 1) _))⟩

/-- **Primary groups with `p`-torsion of order `p`.** A `p`-primary abelian group whose
`p`-torsion has `p` elements is either `ℚ_p/ℤ_p` or a nonzero finite cyclic group. For the
`p^∞`-Selmer group of an elliptic curve with `Sel_{p^∞}[p]` of order `p`, this is the alternative
between a divisible line and a finite cyclic group. -/
theorem nonempty_addEquiv_padicQuotient_or_isAddCyclic (hG : IsAddPGroup p G)
    (h : Nat.card G[p] = p) :
    Nonempty (G ≃+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ∨
      (Finite G ∧ IsAddCyclic G ∧ Nontrivial G) := by
  have hp : p.Prime := Fact.out
  have : Finite G[p] := Nat.finite_of_card_ne_zero (by rw [h]; exact hp.ne_zero)
  have : Fact (Nat.card G[p]).Prime := ⟨by rw [h]; exact hp⟩
  have hnt : Nontrivial G[p] := Finite.one_lt_card_iff_nontrivial.1 (by rw [h]; exact hp.one_lt)
  obtain ⟨C, hC⟩ := (isDivisible_maxDivisible G).exists_isCompl
  -- In the group `G[p]` of prime order, `Div(G)` and `C` cannot both meet it nontrivially.
  have hdisj : Disjoint (maxDivisible G) G[p] ∨ Disjoint C G[p] := by
    rcases ((maxDivisible G).addSubgroupOf G[p]).eq_bot_or_eq_top_of_prime_card with hD | hD
    · exact .inl (addSubgroupOf_eq_bot.1 hD)
    rcases (C.addSubgroupOf G[p]).eq_bot_or_eq_top_of_prime_card with hC' | hC'
    · exact .inr (addSubgroupOf_eq_bot.1 hC')
    have hx (z : G[p]) : (z : G) = 0 := mem_bot.1 <| hC.disjoint.le_bot
      ⟨(addSubgroupOf_eq_top.1 hD) z.property, (addSubgroupOf_eq_top.1 hC') z.property⟩
    have : Subsingleton G[p] := ⟨fun x y ↦ Subtype.ext ((hx x).trans (hx y).symm)⟩
    exact (false_of_nontrivial_of_subsingleton G[p]).elim
  rcases hdisj with hD | hCp
  · -- `Div(G) = 0`, so `G` is finite.
    have hD0 := hG.eq_bot_of_disjoint_torsionBy hD
    have := hG.finite_of_disjoint_maxDivisible (C := ⊤) (by rw [hD0]; exact disjoint_bot_left)
    have : Finite G := Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
    exact .inr ⟨‹_›, hG.isAddCyclic_of_natCard_torsionBy_le h.le,
      (Subtype.val_injective (p := (· ∈ G[p]))).nontrivial⟩
  · -- The complement is zero, so `G` is divisible.
    have hdiv : maxDivisible G = ⊤ := by
      simpa [hG.eq_bot_of_disjoint_torsionBy hCp] using hC.sup_eq_top
    have : IsDivisibleBy G ℕ :=
      (isDivisibleBy_iff_smul_surjective G ℕ).2 fun hn ↦ maxDivisible_eq_top_iff.1 hdiv _ hn
    exact .inl (hG.nonempty_addEquiv_padicQuotient h)

end IsAddPGroup
