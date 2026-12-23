/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import TauCeti.Algebra.Module.Torsion.Powers
import TauCeti.GroupTheory.Divisible.Classification
import TauCeti.NumberTheory.Padics.PruferQuotient

/-!
# Abelian `p`-groups with finite `p`-torsion

An abelian `p`-group `A` with finite `p`-torsion `A[p]` (a group of finite cotype) is a finite
sum of copies of `ℚ_p/ℤ_p` and a finite group.

## Main results

* `IsAddPGroup.exists_forall_range_nsmul_pow_le`: the subgroups `p ^ m A` stop decreasing.
* `IsAddPGroup.exists_range_nsmul_pow_eq_maxDivisible`: some `p ^ M A` is the maximal divisible
  subgroup of `A`.
* `IsAddPGroup.finite_quotient_maxDivisible`: the quotient of `A` by its maximal divisible
  subgroup is finite.
* `IsAddPGroup.exists_addEquiv_padicQuotientSum_prod_quotient`: `A` is isomorphic to
  `(ℚ_p/ℤ_p) ^ r` times this finite quotient.
-/

public section

open scoped AddSubgroup

namespace TauCeti

open TauCeti.AddCommGroup

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]

omit [Fact p.Prime] in
/-- In an abelian `p`-group with finite `p`-torsion there is an `M` such that `p ^ M A` lies in
`p ^ m A` for all `m ≥ M`. -/
theorem _root_.IsAddPGroup.exists_forall_range_nsmul_pow_le (hA : IsAddPGroup p A) [Finite A[p]] :
    ∃ M : ℕ, ∀ m, M ≤ m → (nsmulAddMonoidHom (α := A) (p ^ M)).range ≤
      (nsmulAddMonoidHom (α := A) (p ^ m)).range := by
  have hle {m n : ℕ} (h : m ≤ n) : (nsmulAddMonoidHom (α := A) (p ^ n)).range ≤
      (nsmulAddMonoidHom (α := A) (p ^ m)).range := by
    rintro _ ⟨y, rfl⟩
    refine ⟨p ^ (n - m) • y, ?_⟩
    simp only [nsmulAddMonoidHom_apply, smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  -- The descending chain of the subgroups `A[p] ∩ p ^ m A` of the finite group `A[p]` stops.
  have hanti : Antitone fun m ↦
      (nsmulAddMonoidHom (α := A) (p ^ m)).range.comap (A[p]).subtype :=
    fun _ _ h ↦ AddSubgroup.comap_mono (hle h)
  obtain ⟨M, hM⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hA x
  induction j generalizing x m with
  | zero => simp_all
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih (m + 1) (hm.trans (Nat.le_add_right m 1)) _ (nsmul_mem hx p)
      (by rwa [smul_smul, ← pow_succ])
    have htor : x - p ^ m • z ∈ A[p] := by
      rw [AddSubgroup.torsionBy.nsmul_iff, smul_sub, smul_smul, ← pow_succ', sub_eq_zero]
      exact hz.symm
    have hmem : (⟨_, htor⟩ : A[p]) ∈ (nsmulAddMonoidHom (α := A) (p ^ m)).range.comap
        (A[p]).subtype :=
      (SetLike.ext_iff.mp (hM m hm) _).mp (sub_mem hx (hle hm ⟨z, rfl⟩))
    simpa using add_mem (AddSubgroup.mem_comap.mp hmem) ⟨z, rfl⟩

/-- In an abelian `p`-group with finite `p`-torsion, the maximal divisible subgroup is
`p ^ M A` for some `M`. -/
theorem _root_.IsAddPGroup.exists_range_nsmul_pow_eq_maxDivisible (hA : IsAddPGroup p A)
    [Finite A[p]] :
    ∃ M : ℕ, (nsmulAddMonoidHom (α := A) (p ^ M)).range = maxDivisible A := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ := hA.exists_forall_range_nsmul_pow_le
  refine ⟨M, range_nsmul_eq_maxDivisible (pow_ne_zero M hp.ne_zero) fun k hk x hx ↦ ?_⟩
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.ne_one
  obtain ⟨y, rfl⟩ := hM (M + a) (Nat.le_add_right M a) hx
  obtain ⟨z, rfl⟩ := (hA.nsmulEquiv (hp.coprime_iff_not_dvd.mpr hu)).surjective y
  refine ⟨z, ?_⟩
  simp only [nsmulAddMonoidHom_apply, IsAddPGroup.nsmulEquiv_apply, smul_smul, pow_add, mul_assoc]

/-- The quotient of an abelian `p`-group with finite `p`-torsion by its maximal divisible
subgroup is finite. -/
theorem _root_.IsAddPGroup.finite_quotient_maxDivisible (hA : IsAddPGroup p A) [Finite A[p]] :
    Finite (A ⧸ maxDivisible A) := by
  obtain ⟨M, hM⟩ := hA.exists_range_nsmul_pow_eq_maxDivisible
  obtain ⟨e, -⟩ := (isDivisible_maxDivisible A).exists_addEquiv_prod_quotient
  have : Finite (Submodule.torsionBySet ℤ A (Ideal.span {(p : ℤ)})) := by
    rw [← Submodule.torsionBySet_eq_torsionBySet_span, Submodule.torsionBySet_singleton_eq]
    exact ‹Finite A[p]›
  have := Ideal.FG.finite_torsionBySet_pow (M := A) (Submodule.fg_span_singleton (p : ℤ)) M
  -- The quotient embeds into the finite group of elements killed by `p ^ M`.
  have hmem (q : A ⧸ maxDivisible A) : e.symm (0, q) ∈
      Submodule.torsionBySet ℤ A ↑(Ideal.span {(p : ℤ)} ^ M) := by
    rw [Ideal.span_singleton_pow, ← Submodule.torsionBySet_eq_torsionBySet_span,
      Submodule.torsionBySet_singleton_eq, Submodule.mem_torsionBy_iff]
    have hq : p ^ M • q = 0 := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← hM]
      exact ⟨x, rfl⟩
    have hpair : p ^ M • ((0, q) : maxDivisible A × A ⧸ maxDivisible A) = 0 := by
      simp [hq]
    rw [← Nat.cast_pow, natCast_zsmul, ← map_nsmul, hpair, map_zero]
  exact Finite.of_injective (fun q ↦ (⟨_, hmem q⟩ :
      Submodule.torsionBySet ℤ A ↑(Ideal.span {(p : ℤ)} ^ M)))
    fun q q' h ↦ (Prod.ext_iff.mp (e.symm.injective (congrArg Subtype.val h))).2

/-- **Groups of finite cotype.** An abelian `p`-group with finite `p`-torsion is isomorphic to
`(ℚ_p/ℤ_p) ^ r × A ⧸ maxDivisible A` for some `r`, and the second component of the isomorphism
is the quotient map. So its first factor is the maximal divisible subgroup. -/
theorem _root_.IsAddPGroup.exists_addEquiv_padicQuotientSum_prod_quotient (hA : IsAddPGroup p A)
    [Finite A[p]] :
    ∃ (r : ℕ) (e : A ≃+ (Fin r → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) × A ⧸ maxDivisible A),
      ∀ x, (e x).2 = QuotientAddGroup.mk x := by
  have hD : (maxDivisible A).IsDivisible := isDivisible_maxDivisible A
  obtain ⟨e, he, -⟩ := hD.exists_addEquiv_prod_quotient
  have := AddSubgroup.isDivisible_iff_isDivisibleBy.mp hD
  have : Finite (maxDivisible A)[p] :=
    Finite.of_injective (fun x ↦ (⟨x.val.val, AddSubgroup.torsionBy.nsmul_iff.mpr <|
        congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property)⟩ : A[p]))
      fun x y h ↦ by
        rw [Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)
  let := AddSubgroup.torsionBy.zmodModule (A := maxDivisible A) (n := p)
  obtain ⟨e₁, -⟩ := (hA.to_addSubgroup (maxDivisible A)).exists_addEquiv_ratCirclePrimarySum
    (Module.finBasis (ZMod p) (maxDivisible A)[p])
  let f := e₁.trans <| Finsupp.addEquivFunOnFinite.trans <|
    AddEquiv.piCongrRight fun _ ↦ ratCirclePrimaryEquivPadicQuotient p
  exact ⟨_, e.trans (AddEquiv.prodCongr f (AddEquiv.refl _)), he⟩

end TauCeti
