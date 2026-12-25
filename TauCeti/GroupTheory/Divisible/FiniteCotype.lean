/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Padic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Group.Exponent
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Primary groups of finite cotype

A `p`-primary abelian group `G` whose `p`-torsion `G[p]` is finite is said to have finite cotype.
Such a group is noncanonically `(ℚ_p/ℤ_p)^r × F` with `r` finite and `F` a finite `p`-group:
the first factor is the maximal divisible subgroup and `F` is the quotient by it. This is the
structure of the `p`-primary Tate–Shafarevich group of an abelian variety over a number field,
and of the `p^∞`-Selmer group of an elliptic curve, once their `p`-torsion is known to be finite.

The decomposition does not count orders. If every `A[q]`, `q` prime, is finite, then the subgroup
`div A = ⋂_{m ≥ 1} m A` is divisible: the solutions of `q • y = x` form a coset of `A[q]`, so
finitely many moduli decide which of them lie in `div A`, and one of them lies in every `m A`.
Hence `div A` is the maximal divisible subgroup `Div(A)`. A complement `C` of `Div(G)` then
has `div C = 0`, so by the eventual intersection theorem some `m₀ C` meets the finite group
`C[p]` trivially; being `p`-primary, `m₀ C` is zero, and `C` lies in the finite group
`G[p ^ v_p(m₀)]`.

## Main results

* `TauCeti.AddCommGroup.isDivisible_divisibleSubgroup`: if `A[q]` is finite for every prime `q`,
  then `div A` is divisible, so `Div(A) = div A`
  (`TauCeti.AddCommGroup.maxDivisible_eq_divisibleSubgroup_of_finite_torsionBy`).
* `IsAddPGroup.finite_quotient_maxDivisible`: a `p`-primary group with finite `p`-torsion is
  finite modulo its maximal divisible subgroup.
* `IsAddPGroup.exists_addEquiv_pi_padicQuotient_prod`: such a group is
  `(ℚ_p/ℤ_p)^r × G/Div(G)`.
* `IsAddPGroup.isAddCyclic_of_natCard_torsionBy_le`: a finite `p`-group with at most `p`
  elements killed by `p` is cyclic.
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

namespace TauCeti.AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- If `A[n]` is finite, every element of `div A` is `n` times an element of `div A`. -/
theorem exists_mem_divisibleSubgroup_nsmul_eq {n : ℕ} [Finite A[n]] {x : A}
    (hx : x ∈ divisibleSubgroup A) : ∃ y ∈ divisibleSubgroup A, n • y = x := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · -- `A = A[0]` is finite, so `x` is a multiple of `#A`, hence zero.
    have : Finite A := Finite.of_injective (fun x : A ↦ (⟨x, by simp⟩ : A[(0 : ℕ)]))
      fun x y hxy ↦ congrArg Subtype.val hxy
    obtain ⟨w, rfl⟩ := mem_divisibleSubgroup_iff.1 hx (Nat.card A) Nat.card_pos.ne'
    exact ⟨0, zero_mem _, by simp⟩
  -- Finitely many moduli exclude the finitely many solutions of `n • y = x` outside `div A`; a
  -- root of `x` of order `n` times their product gives a solution excluded by none of them.
  by_contra! h
  have hex (y : A) (hy : n • y = x) : ∃ m : ℕ, m ≠ 0 ∧ ∀ z : A, m • z ≠ y := by
    have hy' : y ∉ divisibleSubgroup A := fun hy' ↦ h y hy' hy
    simpa [mem_divisibleSubgroup_iff] using hy'
  choose! f hf0 hf using hex
  let s := (finite_setOf_nsmul_eq (n := n) x).toFinset
  have hs {y : A} : y ∈ s ↔ n • y = x := by simp [s]
  have hM : ∏ y ∈ s, f y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y hy ↦ hf0 y (hs.1 hy)
  obtain ⟨w, hw⟩ := mem_divisibleSubgroup_iff.1 hx (n * ∏ y ∈ s, f y) (mul_ne_zero hn hM)
  have hy : n • (∏ y ∈ s, f y) • w = x := by rw [smul_smul]; exact hw
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f (hs.2 hy)
  exact hf _ hy (k • w) (by rw [smul_smul, ← hk])

/-- **`div A` is divisible when every `A[q]` is finite.** If `A[q]` is finite for every prime `q`,
then the subgroup `div A = ⋂_{m ≥ 1} m A` is divisible. In general `div A` need not be
divisible. -/
theorem isDivisible_divisibleSubgroup (h : ∀ q : ℕ, q.Prime → Finite A[q]) :
    (divisibleSubgroup A).IsDivisible := isDivisible_def.2 fun _ hn x hx ↦
  exists_mem_nsmul_eq_of_forall_prime (S := divisibleSubgroup A)
    (fun q hq _ hy ↦ haveI := h q hq; exists_mem_divisibleSubgroup_nsmul_eq hy)
    (Nat.pos_of_ne_zero hn) x hx

/-- If `A[q]` is finite for every prime `q`, the maximal divisible subgroup of `A` is
`div A = ⋂_{m ≥ 1} m A`. -/
theorem maxDivisible_eq_divisibleSubgroup_of_finite_torsionBy
    (h : ∀ q : ℕ, q.Prime → Finite A[q]) : maxDivisible A = divisibleSubgroup A :=
  le_antisymm maxDivisible_le_divisibleSubgroup (isDivisible_divisibleSubgroup h).le_maxDivisible

end TauCeti.AddCommGroup

namespace IsAddPGroup

open TauCeti.AddCommGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]

attribute [local instance] AddSubgroup.torsionBy.zmodModule

omit [Fact p.Prime] in
/-- A `p`-primary group with finite `p`-torsion has finite `q`-torsion for every prime `q`: it
lies in `G[p]` when `q ∣ p`, and is zero otherwise. -/
theorem finite_torsionBy_prime (hG : IsAddPGroup p G) [Finite G[p]] {q : ℕ} (hq : q.Prime) :
    Finite G[q] := by
  by_cases hqp : q ∣ p
  · exact Finite.of_injective _ (inclusion_injective (torsionBy_le_torsionBy_of_dvd hqp))
  have hbot : G[q] = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hG.primaryComponent_eq_bot ((Nat.Prime.coprime_iff_not_dvd hq).2 hqp).symm]
    exact AddCommGroup.mem_primaryComponent.2 ⟨1, by simpa using torsionBy.nsmul_iff.1 hx⟩
  rw [hbot]
  infer_instance

omit [Fact p.Prime] in
/-- In a `p`-group, a subgroup meeting the `p`-torsion trivially is zero. -/
private theorem eq_bot_of_disjoint_torsionBy (hG : IsAddPGroup p G) {H : AddSubgroup G}
    (h : Disjoint H G[p]) : H = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ mem_bot.2 ?_
  have hinj := (hG.to_addSubgroup H).injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero
    (0 : H →+ H) fun z hz _ ↦ Subtype.ext <|
      h.le_bot ⟨z.property, torsionBy.nsmul_iff.2 (by simpa using congrArg Subtype.val hz)⟩
  exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := 0) rfl)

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
        fun _ hq ↦ hG.finite_torsionBy_prime hq]
      exact C.subtype.map_mem_divisibleSubgroup hx
    exact (mem_bot.2 (Subtype.ext (hC.le_bot ⟨h1, x.property⟩)) :)
  obtain ⟨m, hm0, hm⟩ := exists_inf_range_nsmul_eq_inf_divisibleSubgroup (A := C) C[p]
  have hm' := hm m hm0 dvd_rfl
  rw [hdiv, inf_bot_eq] at hm'
  -- The `p`-group `m C` has no nonzero element killed by `p`, so it is zero.
  have hCG : IsAddPGroup p C := hG.to_addSubgroup C
  have hR := hCG.eq_bot_of_disjoint_torsionBy (disjoint_iff.2 ((inf_comm _ _).trans hm'))
  have hkill (y : C) : m • (y : G) = 0 := by
    simpa using congrArg Subtype.val (mem_bot.1 (hR ▸ ⟨y, rfl⟩) : m • y = 0)
  -- Hence `C` lies in `G[p ^ m]`: write `m = a * c` with `a ∣ p ^ m` and `c` prime to `p`.
  obtain ⟨a, c, hac, ⟨b, hb⟩, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime hm0 p
  have := finite_torsionBy_pow (A := G) (p := p) m
  refine Finite.of_injective (fun y : C ↦ (⟨y, torsionBy.nsmul_iff.2 <|
    TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent hc.symm
      (by rw [hb, mul_right_comm, mul_nsmul, ← hac, hkill y, smul_zero])
      (AddCommMonoid.mem_primaryComponent.2 (hG y))⟩ : G[(p ^ m : ℕ)]))
    fun x y hxy ↦ Subtype.ext (congrArg Subtype.val hxy :)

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

/-- **Primary groups of finite cotype.** A `p`-primary abelian group `G` with finite `p`-torsion
is noncanonically `(ℚ_p/ℤ_p)^r × G/Div(G)`, with `r` finite. The second projection is the
quotient map by the maximal divisible subgroup `Div(G)`, so the first factor is `Div(G)`, and the
quotient is finite (`IsAddPGroup.finite_quotient_maxDivisible`). -/
theorem exists_addEquiv_pi_padicQuotient_prod (hG : IsAddPGroup p G) [Finite G[p]] :
    ∃ (r : ℕ) (e : G ≃+ (Fin r → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ×
      (G ⧸ maxDivisible G)), ∀ x : G, (e x).2 = QuotientAddGroup.mk x := by
  classical
  obtain ⟨e₁, he₁, -⟩ := (isDivisible_maxDivisible G).exists_addEquiv_prod_quotient
  let D := maxDivisible G
  have : IsDivisibleBy D ℕ := isDivisible_iff_isDivisibleBy.mp (isDivisible_maxDivisible G)
  have : Finite D[p] := D.subtype.finite_torsionBy_of_injective Subtype.val_injective
  let b := Module.Basis.ofVectorSpace (ZMod p) D[p]
  obtain ⟨e₂, -⟩ := (hG.to_addSubgroup D).exists_addEquiv_ratCirclePrimarySum b
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) D[p]
  have : Fintype ι := Fintype.ofFinite _
  let e₃ : (ι →₀ TauCeti.ratCirclePrimaryComponent p) ≃+
      (Fin (Fintype.card ι) → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :=
    (Finsupp.domCongr (Fintype.equivFin _)).trans <|
      (Finsupp.mapRange.addEquiv (TauCeti.ratCirclePrimaryEquivPadicQuotient p)).trans
        Finsupp.addEquivFunOnFinite
  exact ⟨_, e₁.trans (AddEquiv.prodCongr (e₂.trans e₃) (AddEquiv.refl _)), he₁⟩

/-- A finite `p`-group with at most `p` elements killed by `p` is cyclic. -/
theorem isAddCyclic_of_natCard_torsionBy_le [Finite G] (hG : IsAddPGroup p G)
    (h : Nat.card G[p] ≤ p) : IsAddCyclic G := by
  -- The order is at most `#G[p] ^ k ≤ p ^ k`, where `p ^ k` is the exponent.
  obtain ⟨k, hk⟩ := hG.exists_exponent_eq_pow
  have htop : G[(p ^ k : ℕ)] = ⊤ := TauCeti.torsionBy_eq_top_of_forall_nsmul_eq_zero
    fun x ↦ hk ▸ AddMonoid.exponent_nsmul_eq_zero x
  have hcard : Nat.card G ≤ AddMonoid.exponent G := by
    calc Nat.card G = Nat.card G[(p ^ k : ℕ)] := by rw [htop, AddSubgroup.card_top]
      _ ≤ Nat.card G[p] ^ k := natCard_torsionBy_pow_le p k
      _ ≤ AddMonoid.exponent G := hk ▸ Nat.pow_le_pow_left h k
  exact IsAddCyclic.of_exponent_eq_card
    (le_antisymm (Nat.le_of_dvd Nat.card_pos AddGroup.exponent_dvd_nat_card) hcard)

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
  obtain ⟨e, -⟩ := hG.exists_addEquiv_ratCirclePrimarySum
    (Module.finBasisOfFinrankEq (ZMod p) G[p] hfr)
  exact ⟨e.trans ((Finsupp.uniqueAddEquiv 0).trans
    (TauCeti.ratCirclePrimaryEquivPadicQuotient p))⟩

/-- **Primary groups with `p`-torsion of order `p`.** A `p`-primary abelian group whose
`p`-torsion has `p` elements is either `ℚ_p/ℤ_p` or a nonzero finite cyclic group. For the
`p^∞`-Selmer group of an elliptic curve with `Sel_p` a line, this is the alternative between a
divisible line and a finite cyclic group. -/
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
    have hx (z : G[p]) : (z : G) = 0 := hC.disjoint.le_bot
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
