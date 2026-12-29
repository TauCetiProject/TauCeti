/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Module.Torsion.Powers
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.GroupTheory.Divisible.Classification
import TauCeti.GroupTheory.Divisible.Torsion
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.PGroup.TorsionBy
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.NumberTheory.Padics.PruferQuotient

/-!
# Abelian `p`-groups with finite `p`-torsion

An abelian `p`-group `A` with finite `p`-torsion `A[p]` (a group of finite cotype) is a finite
sum of copies of `ℚ_p/ℤ_p` and a finite group.

## Main results

* `IsAddPGroup.exists_range_nsmul_pow_eq_maxDivisible`: some `p ^ M A` is the maximal divisible
  subgroup of `A`.
* `IsAddPGroup.finite_quotient_maxDivisible`: the quotient of `A` by its maximal divisible
  subgroup is finite.
* `IsAddPGroup.finite_torsionBy_of_surjective`: a quotient of an abelian `p`-group with finite
  `p`-torsion has finite `p`-torsion.
* `IsAddPGroup.nonempty_addEquiv_pi_padicQuotient`: a divisible `p`-group with finite
  `p`-torsion is `(ℚ_p/ℤ_p) ^ r`, where `r` is the dimension of `A[p]` over `ZMod p`.
* `IsAddPGroup.exists_addEquiv_pi_padicQuotient_prod_quotient`: `A` is isomorphic to
  `(ℚ_p/ℤ_p) ^ r` times this finite quotient, where `r` is the dimension over `ZMod p` of the
  `p`-torsion of the maximal divisible subgroup.
* `IsAddPGroup.nonempty_addEquiv_padicQuotient_or_isAddCyclic`: if `A[p]` has `p` elements, then
  `A` is `ℚ_p/ℤ_p` or a nonzero finite cyclic group.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, §6, where the
  decomposition is applied to the `p`-primary Tate–Shafarevich group.
-/

public section

open scoped AddSubgroup Pointwise

namespace TauCeti

open _root_.AddCommGroup TauCeti.AddCommGroup

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- In an abelian `p`-group with finite `p`-torsion there is an `M` such that `p ^ M A` lies in
`p ^ m A` for all `m ≥ M`. This is private because it is only the first step of
`IsAddPGroup.exists_range_nsmul_pow_eq_maxDivisible`, which implies it. -/
private theorem exists_forall_range_nsmul_pow_le (hA : IsAddPGroup p A) [Finite A[p]] :
    ∃ M : ℕ, ∀ m, M ≤ m → (nsmulAddMonoidHom (α := A) (p ^ M)).range ≤
      (nsmulAddMonoidHom (α := A) (p ^ m)).range := by
  -- The descending chain of the subgroups `A[p] ∩ p ^ m A` of the finite group `A[p]` stops.
  have hanti : Antitone fun m ↦
      (nsmulAddMonoidHom (α := A) (p ^ m)).range.comap (A[p]).subtype :=
    fun _ _ h ↦
    AddSubgroup.comap_mono (range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p h))
  obtain ⟨M, hM⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hA x
  induction j generalizing x m with
  | zero =>
    rw [pow_zero, one_smul] at hj
    exact hj ▸ zero_mem _
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih (m + 1) (hm.trans (Nat.le_add_right m 1)) _ (nsmul_mem hx p)
      (by rwa [smul_smul, ← pow_succ])
    have htor : x - p ^ m • z ∈ A[p] := by
      rw [AddSubgroup.torsionBy.nsmul_iff, smul_sub, smul_smul, ← pow_succ', sub_eq_zero]
      exact hz.symm
    have hmem := (SetLike.ext_iff.mp (hM m hm) ⟨_, htor⟩).mp (sub_mem hx
      (range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p hm) ⟨z, rfl⟩))
    simpa using add_mem (AddSubgroup.mem_comap.mp hmem) ⟨z, rfl⟩

/-- In an abelian `p`-group with finite `p`-torsion, the maximal divisible subgroup is
`p ^ M A` for some `M`. -/
theorem _root_.IsAddPGroup.exists_range_nsmul_pow_eq_maxDivisible [NeZero p]
    (hA : IsAddPGroup p A) [Finite A[p]] :
    ∃ M : ℕ, (nsmulAddMonoidHom (α := A) (p ^ M)).range = maxDivisible A := by
  obtain ⟨M, hM⟩ := exists_forall_range_nsmul_pow_le hA
  set D := (nsmulAddMonoidHom (α := A) (p ^ M)).range
  refine ⟨M, le_antisymm (AddSubgroup.IsDivisible.le_maxDivisible ?_)
    (maxDivisible_le_range_nsmul (pow_ne_zero M (NeZero.ne p)))⟩
  -- Multiplication by each prime divisor of `p` is surjective on the stable range.
  have hsurj (q : ℕ) (_ : q.Prime) (hq : q ∣ p) : Function.Surjective fun x : D ↦ q • x := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hM (M + 1) (Nat.le_add_right M 1) hx
    obtain ⟨a, ha⟩ := hq
    refine ⟨⟨a • p ^ M • y, nsmul_mem (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩) a⟩, Subtype.ext ?_⟩
    simp only [AddSubmonoidClass.coe_nsmul, nsmulAddMonoidHom_apply, smul_smul]
    rw [← mul_assoc, ← ha, ← pow_succ']
  have htop : primaryComponent D p = ⊤ :=
    isAddPGroup_iff_primaryComponent_eq_top.mp (hA.to_addSubgroup D)
  have h := isDivisible_primaryComponent_of_surjective_prime_nsmul p hsurj
  rw [htop] at h
  simpa only [← AddMonoidHom.range_eq_map, D.range_subtype] using h.map D.subtype

/-- The quotient of an abelian `p`-group with finite `p`-torsion by its maximal divisible
subgroup is finite. -/
theorem _root_.IsAddPGroup.finite_quotient_maxDivisible [NeZero p] (hA : IsAddPGroup p A)
    [Finite A[p]] :
    Finite (A ⧸ maxDivisible A) := by
  obtain ⟨M, hM⟩ := hA.exists_range_nsmul_pow_eq_maxDivisible
  obtain ⟨e, -⟩ := (isDivisible_maxDivisible A).exists_addEquiv_prod_quotient
  have := Nat.finite_torsionBy_pow (A := A) p M
  -- The quotient embeds into the finite group of elements killed by `p ^ M`.
  have hmem (q : A ⧸ maxDivisible A) : e.symm (0, q) ∈ A[(p ^ M : ℕ)] := by
    have hq : p ^ M • q = 0 := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← hM]
      exact ⟨x, rfl⟩
    have hpair : p ^ M • ((0, q) : maxDivisible A × A ⧸ maxDivisible A) = 0 := by
      rw [Prod.smul_mk, smul_zero, hq, Prod.mk_zero_zero]
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hpair, map_zero]
  exact Finite.of_injective (fun q ↦ (⟨_, hmem q⟩ : A[(p ^ M : ℕ)]))
    fun q q' h ↦ (Prod.ext_iff.mp (e.symm.injective (congrArg Subtype.val h))).2

/-- **Finite cotype passes to quotients.** If `A` is an abelian `p`-group with finite `p`-torsion
and `f : A → B` is surjective, then `B` has finite `p`-torsion. -/
theorem _root_.IsAddPGroup.finite_torsionBy_of_surjective [NeZero p] (hA : IsAddPGroup p A)
    [Finite A[p]] {B : Type*} [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f) :
    Finite B[p] := by
  have hK := hA.to_addSubgroup f.ker
  have : Finite f.ker[p] := f.ker.subtype.finite_torsionBy_of_injective f.ker.subtype_injective
  -- `K / pK` is a quotient of the finite group `K / Div(K)`, for `K = ker f`.
  have := hK.finite_quotient_maxDivisible
  have : Finite (QuotSMulTop (p : ℤ) f.ker) := by
    refine Finite.of_surjective (QuotientAddGroup.lift (maxDivisible f.ker)
      (Submodule.mkQ (((p : ℤ) • ⊤ : Submodule ℤ f.ker))).toAddMonoidHom fun x hx ↦ ?_)
      (QuotientAddGroup.lift_surjective_of_surjective _ _ (Submodule.mkQ_surjective _) _)
    obtain ⟨y, rfl⟩ := maxDivisible_le_range_nsmul (NeZero.ne p) hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, trivial, by simp⟩
  have hex : Function.Exact f.ker.subtype.toIntLinearMap f.toIntLinearMap := fun x ↦ by
    simp [AddMonoidHom.mem_ker]
  exact (exact_torsionByMap_torsionByδ (r := (p : ℤ)) hex f.ker.subtype_injective hf).finite

/-- **Divisible groups of finite cotype.** A divisible `p`-primary abelian group `A` with finite
`p`-torsion is `(ℚ_p/ℤ_p) ^ r`, where `r` is the dimension of `A[p]` over `ZMod p`. The
`ZMod p`-module structure on the `p`-torsion is unique; `AddSubgroup.torsionBy.zmodModule`
supplies it. -/
theorem _root_.IsAddPGroup.nonempty_addEquiv_pi_padicQuotient [Fact p.Prime] [IsDivisibleBy A ℕ]
    (hA : IsAddPGroup p A) [Finite A[p]] [Module (ZMod p) A[p]] :
    Nonempty (A ≃+ (Fin (Module.finrank (ZMod p) A[p]) → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) := by
  obtain ⟨e, -⟩ := hA.exists_addEquiv_ratCirclePrimarySum (Module.finBasis (ZMod p) A[p])
  exact ⟨e.trans <| (Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient p)).trans
    Finsupp.addEquivFunOnFinite⟩

/-- **Groups of finite cotype.** An abelian `p`-group with finite `p`-torsion is isomorphic to
`(ℚ_p/ℤ_p) ^ r × A ⧸ maxDivisible A`, where `r` is the dimension over `ZMod p` of the `p`-torsion
of `maxDivisible A`. The second component of the isomorphism is the quotient map. So its first
factor is the maximal divisible subgroup. The `ZMod p`-module structure on the `p`-torsion is
unique; `AddSubgroup.torsionBy.zmodModule` supplies it. -/
theorem _root_.IsAddPGroup.exists_addEquiv_pi_padicQuotient_prod_quotient [Fact p.Prime]
    (hA : IsAddPGroup p A) [Finite A[p]] [Module (ZMod p) (maxDivisible A)[p]] :
    ∃ e : A ≃+ (Fin (Module.finrank (ZMod p) (maxDivisible A)[p]) →
        ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) × A ⧸ maxDivisible A,
      ∀ x, (e x).2 = QuotientAddGroup.mk x := by
  have hD : (maxDivisible A).IsDivisible := isDivisible_maxDivisible A
  obtain ⟨e, he, -⟩ := hD.exists_addEquiv_prod_quotient
  have := AddSubgroup.isDivisible_iff_isDivisibleBy.mp hD
  have : Finite (maxDivisible A)[p] :=
    (maxDivisible A).subtype.finite_torsionBy_of_injective Subtype.val_injective
  obtain ⟨f⟩ := (hA.to_addSubgroup (maxDivisible A)).nonempty_addEquiv_pi_padicQuotient
  exact ⟨e.trans (AddEquiv.prodCongr f (AddEquiv.refl _)), he⟩

/-- A divisible `p`-group whose `p`-torsion has `p` elements is `ℚ_p/ℤ_p`. -/
theorem _root_.IsAddPGroup.nonempty_addEquiv_padicQuotient [Fact p.Prime] [IsDivisibleBy A ℕ]
    (hA : IsAddPGroup p A) (h : Nat.card A[p] = p) :
    Nonempty (A ≃+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  have hp : p.Prime := Fact.out
  let := AddSubgroup.torsionBy.zmodModule (A := A) (n := p)
  have : Finite A[p] := Nat.finite_of_card_ne_zero (by rw [h]; exact hp.ne_zero)
  have : Fintype A[p] := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod p) A[p] = 1 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := A[p])
    rw [← Nat.card_eq_fintype_card, h, ZMod.card] at hc
    exact Nat.pow_right_injective hp.two_le (hc.symm.trans (pow_one p).symm)
  obtain ⟨e⟩ := hA.nonempty_addEquiv_pi_padicQuotient
  exact ⟨e.trans ((AddEquiv.arrowCongr (finCongr hfr) (AddEquiv.refl _)).trans
    (AddEquiv.funUnique (Fin 1) _))⟩

/-- **Primary groups with `p`-torsion of order `p`.** A `p`-primary abelian group whose
`p`-torsion has `p` elements is either `ℚ_p/ℤ_p` or a nonzero finite cyclic group. For the
`p^∞`-Selmer group of an elliptic curve with `Sel_{p^∞}[p]` of order `p`, this is the alternative
between a divisible line and a finite cyclic group. -/
theorem _root_.IsAddPGroup.nonempty_addEquiv_padicQuotient_or_isAddCyclic [Fact p.Prime]
    (hA : IsAddPGroup p A) (h : Nat.card A[p] = p) :
    Nonempty (A ≃+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ∨
      (Finite A ∧ IsAddCyclic A ∧ Nontrivial A) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite A[p] := Nat.finite_of_card_ne_zero (by rw [h]; exact hp.ne_zero)
  have : Fact (Nat.card A[p]).Prime := ⟨by rw [h]; exact hp⟩
  have hnt : Nontrivial A[p] := Finite.one_lt_card_iff_nontrivial.1 (by rw [h]; exact hp.one_lt)
  obtain ⟨C, hC⟩ := (isDivisible_maxDivisible A).exists_isCompl
  -- In the group `A[p]` of prime order, `Div(A)` and `C` cannot both meet it nontrivially.
  have hdisj : Disjoint (maxDivisible A) A[p] ∨ Disjoint C A[p] := by
    rcases ((maxDivisible A).addSubgroupOf A[p]).eq_bot_or_eq_top_of_prime_card with hD | hD
    · exact .inl (AddSubgroup.addSubgroupOf_eq_bot.1 hD)
    rcases (C.addSubgroupOf A[p]).eq_bot_or_eq_top_of_prime_card with hC' | hC'
    · exact .inr (AddSubgroup.addSubgroupOf_eq_bot.1 hC')
    have hx (z : A[p]) : (z : A) = 0 := AddSubgroup.mem_bot.1 <| hC.disjoint.le_bot
      ⟨(AddSubgroup.addSubgroupOf_eq_top.1 hD) z.property,
        (AddSubgroup.addSubgroupOf_eq_top.1 hC') z.property⟩
    have : Subsingleton A[p] := ⟨fun x y ↦ Subtype.ext ((hx x).trans (hx y).symm)⟩
    exact (false_of_nontrivial_of_subsingleton A[p]).elim
  rcases hdisj with hD | hCp
  · -- `Div(A) = 0`, so `A` is finite.
    have hD0 := hA.eq_bot_of_disjoint_torsionBy hD
    have := hA.finite_quotient_maxDivisible
    rw [hD0] at this
    have : Finite A := Finite.of_equiv _ QuotientAddGroup.quotientBot.toEquiv
    exact .inr ⟨‹_›, hA.isAddCyclic_of_natCard_torsionBy_le h.le,
      (Subtype.val_injective (p := (· ∈ A[p]))).nontrivial⟩
  · -- The complement is zero, so `A` is divisible.
    have hdiv : maxDivisible A = ⊤ := by
      simpa [hA.eq_bot_of_disjoint_torsionBy hCp] using hC.sup_eq_top
    have : IsDivisibleBy A ℕ :=
      (isDivisibleBy_iff_smul_surjective A ℕ).2 fun hn ↦ maxDivisible_eq_top_iff.1 hdiv _ hn
    exact .inl (hA.nonempty_addEquiv_padicQuotient h)

end TauCeti
