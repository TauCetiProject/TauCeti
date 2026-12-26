/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.Algebra.Module.Torsion.Powers
import TauCeti.GroupTheory.Divisible.Classification
import TauCeti.GroupTheory.Divisible.Torsion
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
* `IsAddPGroup.exists_addEquiv_pi_padicQuotient_prod_quotient`: `A` is isomorphic to
  `(ℚ_p/ℤ_p) ^ r` times this finite quotient, where `r` is the dimension over `ZMod p` of the
  `p`-torsion of the maximal divisible subgroup.
-/

public section

open scoped AddSubgroup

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
  have : Finite (maxDivisible A)[p] := by
    have : Finite (Submodule.torsionBy ℤ A p) :=
      Finite.of_equiv A[p] (Equiv.subtypeEquivRight fun _ ↦ Submodule.mem_toAddSubgroup _)
    have : Finite (Submodule.torsionBy ℤ (maxDivisible A) p) :=
      Finite.of_injective _ (injective_torsionByMap (r := (p : ℤ))
        (f := (maxDivisible A).subtype.toIntLinearMap) (maxDivisible A).subtype_injective)
    exact Finite.of_equiv _
      (Equiv.subtypeEquivRight fun _ ↦ Submodule.mem_toAddSubgroup _).symm
  obtain ⟨e₁, -⟩ := (hA.to_addSubgroup (maxDivisible A)).exists_addEquiv_ratCirclePrimarySum
    (Module.finBasis (ZMod p) (maxDivisible A)[p])
  let f := e₁.trans <| Finsupp.addEquivFunOnFinite.trans <|
    AddEquiv.piCongrRight fun _ ↦ ratCirclePrimaryEquivPadicQuotient p
  exact ⟨e.trans (AddEquiv.prodCongr f (AddEquiv.refl _)), he⟩

end TauCeti
