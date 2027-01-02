/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.Divisible.DivisibleSubgroup
public import TauCeti.GroupTheory.Divisible.Splitting
public import TauCeti.Algebra.Group.Primary.Basic
public import Mathlib.GroupTheory.Exponent
import TauCeti.GroupTheory.Divisible.Torsion
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# The maximal divisible subgroup of an abelian group

A subgroup `D` of an additive group is *divisible* (`AddSubgroup.IsDivisible`) when every element
of `D` is an `n`-fold multiple of an element of `D`, for every `n ≠ 0`. In an abelian group `A`
the divisible subgroups are closed under arbitrary suprema, so their supremum
`TauCeti.AddCommGroup.maxDivisible A`, often written `Div(A)`, is the largest divisible subgroup.
The quotient `A ⧸ Div(A)` is *reduced*: it has no nonzero divisible subgroup. Since divisible
abelian groups are injective `ℤ`-modules, every divisible subgroup is a direct summand, so
`A ≃+ Div(A) × (A ⧸ Div(A))` noncanonically.

The maximal divisible subgroup is the part of an abelian group that is invisible to finite
coefficients and to completions: it lies in the subgroup `div A = ⋂_{m ≥ 1} m A`
(`TauCeti.AddCommGroup.divisibleSubgroup`). The file isolates the criterion used to identify it in
computations of algebraic K-groups: if `w ≠ 0` and `w A ≤ (w k) A` for every `k ≠ 0`, then
`w A = Div(A) = div A`, and if moreover `A ⧸ w A` is cyclic of order `w` then
`A ≃+ Div(A) × ℤ/w`.

A last criterion concerns a homomorphism `h : A →+ B` that is injective modulo a natural number `p`
and maps `A[p]` onto `B[p]`. The cokernel of `h` has no `p`-torsion. If `B` has no nonzero
`p`-divisible subgroup, that is no nonzero subgroup `D` with `D ≤ p D`, then `ker h` is the greatest
`p`-divisible subgroup of `A`. If the `p`-primary component `B{p}` is reduced, then `h` induces an
isomorphism from the quotient of `A{p}` by `Div(A{p})` onto `B{p}`.

## Main definitions

* `TauCeti.AddCommGroup.maxDivisible`: the supremum of the divisible subgroups.
* `AddMonoidHom.primaryComponentQuotientEquiv`: the isomorphism `A{p} ⧸ Div(A{p}) ≃+ B{p}` induced
  by a homomorphism `h : A →+ B` that is injective modulo `p` and maps `A[p]` onto `B[p]`, if
  `Div(B{p}) = 0`.

## Main results

* `AddSubgroup.IsDivisible.sSup`: a supremum of divisible subgroups is divisible.
* `TauCeti.AddCommGroup.isGreatest_maxDivisible`: `Div(A)` is the greatest divisible subgroup.
* `TauCeti.AddCommGroup.maxDivisible_quotient_eq_bot`: the quotient `A ⧸ Div(A)` is reduced.
* `TauCeti.AddCommGroup.maxDivisible_prod`, `TauCeti.AddCommGroup.maxDivisible_pi`: compatibility
  with products.
* `TauCeti.AddCommGroup.map_maxDivisible_le`: functoriality under additive homomorphisms.
* `TauCeti.AddCommGroup.maxDivisible_eq_bot_of_exponentExists`,
  `TauCeti.AddCommGroup.maxDivisible_eq_bot_of_residuallyFinite`: a group of bounded exponent, or a
  residually finite one, in particular a finitely generated group, is reduced.
* `TauCeti.AddCommGroup.maxDivisible_le_divisibleSubgroup`: `Div(A) ≤ div A = ⋂_{m ≥ 1} m A`.
* `TauCeti.AddCommGroup.range_nsmul_eq_maxDivisible`,
  `TauCeti.AddCommGroup.maxDivisible_eq_divisibleSubgroup`: the stabilization criterion.
* `TauCeti.AddCommGroup.nonempty_addEquiv_maxDivisible_prod_zmod`: the splitting
  `A ≃+ Div(A) × ℤ/w` under the stabilization criterion with cyclic quotient.
* `AddMonoidHom.maxDivisible_eq_ker`, `AddMonoidHom.divisibleSubgroup_eq_ker`: if `h : A →+ B` has
  divisible kernel, then `ker h` is `Div(A)` or `div A` when `Div(B) = 0` or `div B = 0`
  respectively.
* `TauCeti.AddCommGroup.maxDivisible_addSubgroup_eq_bot`: a subgroup of a reduced group is reduced.
* `TauCeti.AddCommGroup.maxDivisible_eq_bot_of_le_map_nsmul`: a group without nonzero `n`-divisible
  subgroups is reduced, for `n ≠ 0`.
* `AddMonoidHom.isGreatest_ker_of_nsmul`, `AddMonoidHom.nsmul_quotient_range_injective`,
  `AddMonoidHom.primaryComponent_surjective`, `AddMonoidHom.maxDivisible_primaryComponent_eq_ker`:
  the kernel, the cokernel and the `p`-primary component of a homomorphism `h : A →+ B` that is
  injective modulo `p` and maps `A[p]` onto `B[p]`. Such an `h` is injective modulo every power of
  `p` (`AddMonoidHom.exists_pow_nsmul_eq_and_apply_eq`).

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, proof of Lemma VI.1.6 and
  Proposition VI.7.3.
* L. Fuchs, *Infinite abelian groups*, Vol. I, §§20–21.
-/

public section

open Function

namespace AddSubgroup

section AddCommGroup

variable {A : Type*} [AddCommGroup A]

namespace IsDivisible

/-- A supremum of divisible subgroups of an abelian group is divisible. -/
theorem sSup {S : Set (AddSubgroup A)} (hS : ∀ D ∈ S, D.IsDivisible) :
    (SupSet.sSup S).IsDivisible := by
  let K : AddSubgroup A :=
    { carrier := {x | ∀ n : ℕ, n ≠ 0 → ∃ y ∈ SupSet.sSup S, n • y = x}
      zero_mem' := fun _ _ ↦ ⟨0, zero_mem _, smul_zero _⟩
      add_mem' := fun ha hb n hn ↦ by
        obtain ⟨y, hy, rfl⟩ := ha n hn
        obtain ⟨z, hz, rfl⟩ := hb n hn
        exact ⟨y + z, add_mem hy hz, smul_add _ _ _⟩
      neg_mem' := fun ha n hn ↦ by
        obtain ⟨y, hy, rfl⟩ := ha n hn
        exact ⟨-y, neg_mem hy, smul_neg _ _⟩ }
  have hle : SupSet.sSup S ≤ K := sSup_le fun D hDS x hx n hn ↦ by
    obtain ⟨y, hy, rfl⟩ := isDivisible_def.mp (hS D hDS) n hn x hx
    exact ⟨y, le_sSup hDS hy, rfl⟩
  exact isDivisible_def.mpr fun n hn x hx ↦ hle hx n hn

/-- The sum of two divisible subgroups of an abelian group is divisible. -/
theorem sup {D E : AddSubgroup A} (hD : D.IsDivisible) (hE : E.IsDivisible) :
    (D ⊔ E).IsDivisible := by
  rw [← sSup_pair]
  refine IsDivisible.sSup ?_
  rintro F (rfl | rfl)
  exacts [hD, hE]

end IsDivisible

end AddCommGroup

end AddSubgroup

namespace TauCeti.AddCommGroup

open AddSubgroup

variable (A : Type*) [AddCommGroup A]

/-- The **maximal divisible subgroup** `Div(A)` of an abelian group `A`: the supremum of its
divisible subgroups. By `isGreatest_maxDivisible` it is the greatest divisible subgroup. -/
def maxDivisible : AddSubgroup A :=
  sSup {D : AddSubgroup A | D.IsDivisible}

theorem maxDivisible_def : maxDivisible A = sSup {D : AddSubgroup A | D.IsDivisible} :=
  (rfl)

/-- The maximal divisible subgroup is divisible. -/
theorem isDivisible_maxDivisible : (maxDivisible A).IsDivisible :=
  IsDivisible.sSup (S := {D : AddSubgroup A | D.IsDivisible}) fun _ hD ↦ hD

variable {A}

/-- Every divisible subgroup lies in the maximal divisible subgroup. -/
theorem _root_.AddSubgroup.IsDivisible.le_maxDivisible {D : AddSubgroup A} (hD : D.IsDivisible) :
    D ≤ maxDivisible A :=
  le_sSup hD

variable (A) in
/-- The maximal divisible subgroup is the greatest divisible subgroup. -/
theorem isGreatest_maxDivisible :
    IsGreatest {D : AddSubgroup A | D.IsDivisible} (maxDivisible A) :=
  ⟨isDivisible_maxDivisible A, fun _ hD ↦ hD.le_maxDivisible⟩

/-- An element lies in the maximal divisible subgroup exactly when it lies in some divisible
subgroup. -/
theorem mem_maxDivisible_iff {x : A} :
    x ∈ maxDivisible A ↔ ∃ D : AddSubgroup A, D.IsDivisible ∧ x ∈ D :=
  ⟨fun hx ↦ ⟨_, isDivisible_maxDivisible A, hx⟩, fun ⟨_, hD, hx⟩ ↦ hD.le_maxDivisible hx⟩

/-- Elements of the maximal divisible subgroup are `n`-fold multiples of elements of it, for every
`n ≠ 0`. -/
theorem exists_mem_maxDivisible_nsmul_eq {x : A} (hx : x ∈ maxDivisible A) {n : ℕ} (hn : n ≠ 0) :
    ∃ y ∈ maxDivisible A, n • y = x :=
  isDivisible_def.mp (isDivisible_maxDivisible A) n hn x hx

/-- The maximal divisible subgroup is contained in `div A = ⋂_{m ≥ 1} m A`. -/
theorem maxDivisible_le_divisibleSubgroup : maxDivisible A ≤ divisibleSubgroup A :=
  le_divisibleSubgroup fun _ hx _ hn ↦ (exists_mem_maxDivisible_nsmul_eq hx hn).imp fun _ hy ↦ hy.2

/-- The maximal divisible subgroup is the whole group exactly when the group is divisible. -/
theorem maxDivisible_eq_top_iff :
    maxDivisible A = ⊤ ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun x : A ↦ n • x := by
  rw [← isDivisible_top_iff]
  exact ⟨fun h ↦ h ▸ isDivisible_maxDivisible A, fun h ↦ eq_top_iff.2 h.le_maxDivisible⟩

/-- A divisible abelian group is its own maximal divisible subgroup. -/
@[simp]
theorem maxDivisible_eq_top [IsDivisibleBy A ℕ] : maxDivisible A = ⊤ :=
  maxDivisible_eq_top_iff.2 fun _ hn ↦ IsDivisibleBy.surjective_smul A ℕ hn

section Functoriality

variable {B : Type*} [AddCommGroup B]

/-- An additive homomorphism carries the maximal divisible subgroup into the maximal divisible
subgroup. -/
theorem map_maxDivisible_le (f : A →+ B) : (maxDivisible A).map f ≤ maxDivisible B :=
  ((isDivisible_maxDivisible A).map f).le_maxDivisible

/-- An additive homomorphism carries the maximal divisible subgroup into the maximal divisible
subgroup, stated with preimages. -/
theorem maxDivisible_le_comap (f : A →+ B) : maxDivisible A ≤ (maxDivisible B).comap f :=
  map_le_iff_le_comap.1 (map_maxDivisible_le f)

/-- An additive homomorphism carries elements of the maximal divisible subgroup to elements of the
maximal divisible subgroup. -/
theorem map_mem_maxDivisible (f : A →+ B) {x : A} (hx : x ∈ maxDivisible A) :
    f x ∈ maxDivisible B :=
  maxDivisible_le_comap f hx

/-- An additive equivalence identifies the maximal divisible subgroups. -/
@[simp]
theorem map_maxDivisible_addEquiv (e : A ≃+ B) :
    (maxDivisible A).map (e : A →+ B) = maxDivisible B := by
  refine le_antisymm (map_maxDivisible_le _) fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  exact map_mem_maxDivisible (e.symm : B →+ A) hx

/-- A subgroup of a reduced abelian group is reduced. -/
theorem maxDivisible_addSubgroup_eq_bot (hA : maxDivisible A = ⊥) (H : AddSubgroup A) :
    maxDivisible H = ⊥ :=
  (AddSubgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 <|
    eq_bot_iff.2 ((map_maxDivisible_le H.subtype).trans hA.le)

end Functoriality

section Quotient

/-- The quotient by the maximal divisible subgroup is **reduced**: it has no nonzero divisible
subgroup. -/
@[simp]
theorem maxDivisible_quotient_eq_bot : maxDivisible (A ⧸ maxDivisible A) = ⊥ := by
  set π := QuotientAddGroup.mk' (maxDivisible A)
  -- The preimage of the maximal divisible subgroup of the quotient is divisible.
  have hP : ((maxDivisible (A ⧸ maxDivisible A)).comap π).IsDivisible := by
    rw [isDivisible_def]
    intro n hn x hx
    obtain ⟨y', hy', hyx⟩ := exists_mem_maxDivisible_nsmul_eq hx hn
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (maxDivisible A) y'
    have hd : x - n • y ∈ maxDivisible A := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
      exact sub_eq_zero.2 hyx.symm
    obtain ⟨z, hz, hzd⟩ := exists_mem_maxDivisible_nsmul_eq hd hn
    refine ⟨y + z, add_mem hy' ((maxDivisible_le_comap π) hz), ?_⟩
    rw [smul_add, hzd, add_sub_cancel]
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (maxDivisible A) x
  exact (QuotientAddGroup.eq_zero_iff a).2 (hP.le_maxDivisible hx)

/-- An abelian group splits, noncanonically, as the product of its maximal divisible subgroup and
the reduced quotient. -/
theorem nonempty_addEquiv_maxDivisible_prod_quotient :
    Nonempty (A ≃+ maxDivisible A × (A ⧸ maxDivisible A)) := by
  obtain ⟨e, _, _⟩ := (isDivisible_maxDivisible A).exists_addEquiv_prod_quotient
  exact ⟨e⟩

/-- The maximal divisible subgroup has a (noncanonical) complement. -/
theorem exists_isCompl_maxDivisible : ∃ C : AddSubgroup A, IsCompl (maxDivisible A) C :=
  (isDivisible_maxDivisible A).exists_isCompl

end Quotient

section Products

variable {B : Type*} [AddCommGroup B]

/-- The maximal divisible subgroup of a product is the product of the maximal divisible
subgroups. -/
theorem maxDivisible_prod :
    maxDivisible (A × B) = (maxDivisible A).prod (maxDivisible B) := by
  refine le_antisymm (fun x hx ↦ ⟨map_mem_maxDivisible (AddMonoidHom.fst A B) hx,
    map_mem_maxDivisible (AddMonoidHom.snd A B) hx⟩) ?_
  refine IsDivisible.le_maxDivisible <| isDivisible_def.mpr fun n hn x hx ↦ ?_
  obtain ⟨a, ha, ha'⟩ := exists_mem_maxDivisible_nsmul_eq hx.1 hn
  obtain ⟨b, hb, hb'⟩ := exists_mem_maxDivisible_nsmul_eq hx.2 hn
  exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext ha' hb'⟩

/-- The maximal divisible subgroup of an arbitrary product is the product of the maximal
divisible subgroups. -/
theorem maxDivisible_pi {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] :
    maxDivisible (∀ i, A i) = AddSubgroup.pi Set.univ fun i ↦ maxDivisible (A i) := by
  refine le_antisymm (fun x hx i _ ↦ map_mem_maxDivisible (Pi.evalAddMonoidHom A i) hx) ?_
  refine IsDivisible.le_maxDivisible <| isDivisible_def.mpr fun n hn x hx ↦ ?_
  choose y hy hyx using fun i ↦ exists_mem_maxDivisible_nsmul_eq (hx i trivial) hn
  exact ⟨y, fun i _ ↦ hy i, funext hyx⟩

end Products

section Exponent

/-- An abelian group of bounded exponent has no nonzero divisible subgroup. -/
theorem maxDivisible_eq_bot_of_exponentExists (h : AddMonoid.ExponentExists A) :
    maxDivisible A = ⊥ :=
  eq_bot_iff.2 <| maxDivisible_le_divisibleSubgroup.trans
    (divisibleSubgroup_eq_bot_of_exponentExists h).le

/-- A residually finite abelian group has no nonzero divisible subgroup. This applies to every
finitely generated abelian group, for example `ℤ` and every finite abelian group. -/
@[simp]
theorem maxDivisible_eq_bot_of_residuallyFinite [AddGroup.ResiduallyFinite A] :
    maxDivisible A = ⊥ :=
  eq_bot_iff.2 <| maxDivisible_le_divisibleSubgroup.trans
    divisibleSubgroup_eq_bot_of_residuallyFinite.le

end Exponent

section Multiples

/-- The maximal divisible subgroup is contained in every subgroup `n A` with `n ≠ 0`. -/
theorem maxDivisible_le_range_nsmul {n : ℕ} (hn : n ≠ 0) :
    maxDivisible A ≤ (nsmulAddMonoidHom (α := A) n).range :=
  maxDivisible_le_divisibleSubgroup.trans (divisibleSubgroup_le_range_nsmul hn)

/-- **Stabilization criterion.** If `w A ≤ (w k) A` for every `k ≠ 0`, then `w A` is
divisible. -/
theorem isDivisible_range_nsmul {w : ℕ}
    (h : ∀ k : ℕ, k ≠ 0 →
      (nsmulAddMonoidHom (α := A) w).range ≤ (nsmulAddMonoidHom (α := A) (w * k)).range) :
    (nsmulAddMonoidHom (α := A) w).range.IsDivisible := by
  rw [isDivisible_def]
  intro n hn x hx
  obtain ⟨b, rfl⟩ := h n hn hx
  refine ⟨w • b, ⟨b, rfl⟩, ?_⟩
  rw [nsmulAddMonoidHom_apply, smul_smul, mul_comm]

/-- **Stabilization criterion.** If `w ≠ 0` and `w A ≤ (w k) A` for every `k ≠ 0`, then `w A` is
the maximal divisible subgroup. -/
theorem range_nsmul_eq_maxDivisible {w : ℕ} (hw : w ≠ 0)
    (h : ∀ k : ℕ, k ≠ 0 →
      (nsmulAddMonoidHom (α := A) w).range ≤ (nsmulAddMonoidHom (α := A) (w * k)).range) :
    (nsmulAddMonoidHom (α := A) w).range = maxDivisible A :=
  le_antisymm (isDivisible_range_nsmul h).le_maxDivisible (maxDivisible_le_range_nsmul hw)

/-- **Stabilization criterion.** If `w ≠ 0` and `w A ≤ (w k) A` for every `k ≠ 0`, then the
maximal divisible subgroup is `div A = ⋂_{m ≥ 1} m A`. -/
theorem maxDivisible_eq_divisibleSubgroup {w : ℕ} (hw : w ≠ 0)
    (h : ∀ k : ℕ, k ≠ 0 →
      (nsmulAddMonoidHom (α := A) w).range ≤ (nsmulAddMonoidHom (α := A) (w * k)).range) :
    maxDivisible A = divisibleSubgroup A := by
  refine le_antisymm maxDivisible_le_divisibleSubgroup ?_
  rw [← range_nsmul_eq_maxDivisible hw h]
  exact divisibleSubgroup_le_range_nsmul hw

/-- **Splitting off a cyclic quotient.** If `w ≠ 0`, `w A ≤ (w k) A` for every `k ≠ 0`, and
`A ⧸ w A` is cyclic of order `w`, then `A ≃+ Div(A) × ℤ/w`, noncanonically. -/
theorem nonempty_addEquiv_maxDivisible_prod_zmod {w : ℕ} (hw : w ≠ 0)
    (h : ∀ k : ℕ, k ≠ 0 →
      (nsmulAddMonoidHom (α := A) w).range ≤ (nsmulAddMonoidHom (α := A) (w * k)).range)
    (e : A ⧸ (nsmulAddMonoidHom (α := A) w).range ≃+ ZMod w) :
    Nonempty (A ≃+ maxDivisible A × ZMod w) := by
  obtain ⟨f⟩ := nonempty_addEquiv_maxDivisible_prod_quotient (A := A)
  have hq : A ⧸ maxDivisible A ≃+ ZMod w :=
    (QuotientAddGroup.quotientAddEquivOfEq (range_nsmul_eq_maxDivisible hw h).symm).trans e
  exact ⟨f.trans (AddEquiv.prodCongr (AddEquiv.refl _) hq)⟩

/-- An abelian group without nonzero subgroups `D` such that `D ≤ n D`, for some `n ≠ 0`, is
reduced. -/
theorem maxDivisible_eq_bot_of_le_map_nsmul {n : ℕ} (hn : n ≠ 0)
    (hA : ∀ D : AddSubgroup A, D ≤ D.map (nsmulAddMonoidHom n) → D = ⊥) : maxDivisible A = ⊥ :=
  hA _ fun _ hx ↦ exists_mem_maxDivisible_nsmul_eq hx hn

end Multiples

section Ker

variable {B : Type*} [AddCommGroup B]

/-- If `B` is reduced, a homomorphism `A → B` with divisible kernel has kernel `Div(A)`. -/
theorem _root_.AddMonoidHom.maxDivisible_eq_ker (h : A →+ B) (hB : maxDivisible B = ⊥)
    (hker : h.ker.IsDivisible) :
    maxDivisible A = h.ker := by
  refine le_antisymm (fun x hx ↦ ?_) hker.le_maxDivisible
  simpa [hB] using map_mem_maxDivisible h hx

/-- If `div B = 0`, a homomorphism `A → B` with divisible kernel has kernel `div A`. -/
theorem _root_.AddMonoidHom.divisibleSubgroup_eq_ker (h : A →+ B) (hB : divisibleSubgroup B = ⊥)
    (hker : h.ker.IsDivisible) : divisibleSubgroup A = h.ker := by
  refine le_antisymm (fun x hx ↦ ?_)
    (hker.le_maxDivisible.trans maxDivisible_le_divisibleSubgroup)
  simpa [hB] using h.map_mem_divisibleSubgroup hx

end Ker

section PrimeDivision

open _root_.AddCommGroup

variable {B : Type*} [AddCommGroup B] {p : ℕ} (h : A →+ B)
  (hdiv : ∀ a b, p • b = h a → ∃ a', p • a' = a) (htor : ∀ b, p • b = 0 → ∃ a, p • a = 0 ∧ h a = b)

include hdiv htor

/-- Let `h : A →+ B` be injective modulo `p` and map `A[p]` onto `B[p]`. If `p b = h a`, then a
single element `a'` satisfies both `p a' = a` and `h a' = b`. -/
theorem _root_.AddMonoidHom.exists_nsmul_eq_and_apply_eq {a : A} {b : B} (hab : p • b = h a) :
    ∃ a', p • a' = a ∧ h a' = b := by
  obtain ⟨a', rfl⟩ := hdiv a b hab
  obtain ⟨t, ht, htb⟩ := htor (b - h a') (by rw [smul_sub, hab, map_nsmul, sub_self])
  exact ⟨a' + t, by rw [smul_add, ht, add_zero], by rw [map_add, htb, add_sub_cancel]⟩

/-- Let `h : A →+ B` be injective modulo `p` and map `A[p]` onto `B[p]`. If `p ^ n b = h a`, then a
single element `a'` satisfies both `p ^ n a' = a` and `h a' = b`. In particular `h` is injective
modulo `p ^ n`. -/
theorem _root_.AddMonoidHom.exists_pow_nsmul_eq_and_apply_eq (n : ℕ) {a : A} {b : B}
    (hab : p ^ n • b = h a) : ∃ a', p ^ n • a' = a ∧ h a' = b := by
  induction n generalizing b with
  | zero => exact ⟨a, by simp, by simpa using hab.symm⟩
  | succ n ih =>
    obtain ⟨a₁, rfl, h₁⟩ := ih (b := p • b) (by rwa [smul_smul, ← pow_succ])
    obtain ⟨a', rfl, h'⟩ := h.exists_nsmul_eq_and_apply_eq hdiv htor h₁.symm
    exact ⟨a', by rw [pow_succ, mul_smul], h'⟩

/-- If `h : A →+ B` is injective modulo `p` and maps `A[p]` onto `B[p]`, then `ker h` is
`p`-divisible. -/
theorem _root_.AddMonoidHom.ker_le_map_nsmul_ker : h.ker ≤ h.ker.map (nsmulAddMonoidHom p) := by
  intro a ha
  obtain ⟨a', ha', h0⟩ := h.exists_nsmul_eq_and_apply_eq hdiv htor (a := a) (b := 0)
    (by rw [smul_zero, AddMonoidHom.mem_ker.1 ha])
  exact ⟨a', h0, ha'⟩

/-- **The kernel is the greatest `p`-divisible subgroup.** Let `h : A →+ B` be injective modulo `p`
and map `A[p]` onto `B[p]`. If `B` has no nonzero `p`-divisible subgroup, then `ker h` is the
greatest `p`-divisible subgroup of `A`. -/
theorem _root_.AddMonoidHom.isGreatest_ker_of_nsmul
    (hB : ∀ D : AddSubgroup B, D ≤ D.map (nsmulAddMonoidHom p) → D = ⊥) :
    IsGreatest {D : AddSubgroup A | D ≤ D.map (nsmulAddMonoidHom p)} h.ker := by
  refine ⟨h.ker_le_map_nsmul_ker hdiv htor, fun D hD ↦ (AddSubgroup.map_eq_bot_iff D).1 (hB _ ?_)⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨a', ha', rfl⟩ := hD ha
  exact ⟨h a', ⟨a', ha', rfl⟩, by simp⟩

/-- **The cokernel has no `p`-torsion** if `h : A →+ B` is injective modulo `p` and maps `A[p]` onto
`B[p]`. -/
theorem _root_.AddMonoidHom.nsmul_quotient_range_injective :
    Injective fun x : B ⧸ h.range ↦ p • x := by
  refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := B ⧸ h.range) p)).2 fun x hx ↦ ?_
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨a', -, ha'⟩ := h.exists_nsmul_eq_and_apply_eq hdiv htor ha.symm
  exact (QuotientAddGroup.eq_zero_iff b).2 ⟨a', ha'⟩

/-- If `h : A →+ B` is injective modulo `p` and maps `A[p]` onto `B[p]`, then `h` maps the
`p`-primary component of `A` onto that of `B`. -/
theorem _root_.AddMonoidHom.primaryComponent_surjective : Surjective (h.primaryComponent p) := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := mem_primaryComponent.1 hb
  obtain ⟨a, ha, hab⟩ := h.exists_pow_nsmul_eq_and_apply_eq hdiv htor n (a := 0)
    (by rw [hn, map_zero])
  exact ⟨⟨a, mem_primaryComponent.2 ⟨n, ha⟩⟩, Subtype.ext (by simpa using hab)⟩

variable (hB : maxDivisible (primaryComponent B p) = ⊥)

include hB

/-- **The maximal divisible subgroup of the `p`-primary component.** Let `h : A →+ B` be injective
modulo `p` and map `A[p]` onto `B[p]`, and suppose that `Div(B{p}) = 0`. Then `Div(A{p})` is the
kernel of the map `A{p} → B{p}` induced by `h`. -/
theorem _root_.AddMonoidHom.maxDivisible_primaryComponent_eq_ker :
    maxDivisible (primaryComponent A p) = (h.primaryComponent p).ker := by
  refine AddMonoidHom.maxDivisible_eq_ker _ hB (isDivisible_def.2 fun n hn x hx ↦ ?_)
  -- the kernel is a `p`-primary group on which `p` is surjective, hence so are its prime divisors
  let K := (h.primaryComponent p).ker
  have hsurj : Surjective fun x : K ↦ p • x := by
    rintro ⟨⟨a, ha⟩, h0⟩
    obtain ⟨a', rfl, ha'⟩ := h.exists_nsmul_eq_and_apply_eq hdiv htor (a := a) (b := 0)
      (by simpa using (congrArg Subtype.val (AddMonoidHom.mem_ker.1 h0)).symm)
    obtain ⟨n, hn⟩ := mem_primaryComponent.1 ha
    exact ⟨⟨⟨a', mem_primaryComponent.2 ⟨n + 1, by rwa [pow_succ, mul_smul]⟩⟩,
      AddMonoidHom.mem_ker.2 (Subtype.ext (by simpa using ha'))⟩, rfl⟩
  have hK : (primaryComponent K p).IsDivisible :=
    isDivisible_primaryComponent_of_surjective_prime_nsmul p fun q _ ⟨c, hc⟩ y ↦ by
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨c • z, by simp only [hc, mul_smul]⟩
  obtain ⟨k, hk⟩ := mem_primaryComponent.1 x.property
  obtain ⟨y, -, hy⟩ := isDivisible_def.1 hK n hn ⟨x, hx⟩
    (mem_primaryComponent.2 ⟨k, Subtype.ext (Subtype.ext (by simpa using hk))⟩)
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- **The primary component modulo its maximal divisible subgroup.** Let `h : A →+ B` be
injective modulo `p` and map `A[p]` onto `B[p]`, and suppose that `Div(B{p}) = 0`. Then `h` induces
an isomorphism `A{p} ⧸ Div(A{p}) ≃+ B{p}`. -/
noncomputable def _root_.AddMonoidHom.primaryComponentQuotientEquiv :
    primaryComponent A p ⧸ maxDivisible (primaryComponent A p) ≃+ primaryComponent B p :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (h.maxDivisible_primaryComponent_eq_ker hdiv htor hB)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (h.primaryComponent_surjective hdiv htor))

/-- `AddMonoidHom.primaryComponentQuotientEquiv` sends the class of `a` to `h a`. -/
@[simp]
theorem _root_.AddMonoidHom.coe_primaryComponentQuotientEquiv_mk (a : primaryComponent A p) :
    (h.primaryComponentQuotientEquiv hdiv htor hB (QuotientAddGroup.mk a) : B) = h a := by
  rw [AddMonoidHom.primaryComponentQuotientEquiv, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk,
    AddMonoidHom.coe_primaryComponent_apply]

end PrimeDivision

end TauCeti.AddCommGroup
