/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.QuotSMulTop
public import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Torsion and reduction of abelian groups

For an integer `n ≠ 0`, the `n`-torsion of a torsion-free abelian group `M`, such as `ℤ`, is zero,
and the reduction `M ⧸ nM = QuotSMulTop n M` of a finitely generated abelian group is finite (via
`Ring.HasFiniteQuotients.finite_quotSMulTop`). These
are recorded as instances, so that such groups meet the finiteness hypotheses of constructions that
take both the `n`-torsion and the reduction mod `n` of a `ℤ`-module. The reduction `M ⧸ 2M` is
moreover a vector space over `ZMod 2`, whose dimension is the rank of `M` when `M` is finite free;
quadratic forms reduced modulo two live on it. Torsion-freeness is tested one prime at a time: an
additive monoid on which multiplication by every prime is injective is torsion-free, and by
Nakayama's lemma over `ℤ` a finitely generated abelian group on which every prime acts surjectively
is zero.

## Main results

* `TauCeti.ker_nsmulAddMonoidHom_eq_torsionBy`: the kernel of multiplication by `n` is the
  `n`-torsion subgroup.
* `TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy`: the kernel of multiplication
  by `n` has the same order as the `n`-torsion submodule.
* `IsAddCyclic.natCard_torsionBy`: the `n`-torsion of a finite cyclic group `M` has order
  `gcd(n, #M)`.
* `TauCeti.subsingleton_torsionBy_int`: the `n`-torsion of a torsion-free abelian group is zero for
  `n ≠ 0`.
* `Int.subsingleton_torsionBy_of_noZeroDivisors`,
  `Nat.subsingleton_torsionBy_natCast_of_noZeroDivisors`: a ring without zero divisors has no
  `n`-torsion when `n` is nonzero in the ring.
* `TauCeti.instModuleZModTwoQuotSMulTop`: `M ⧸ 2M` is a vector space over `ZMod 2`.
* `TauCeti.finrank_zmod_quotSMulTop_two`: its dimension is the rank of a finite free `M`.
* `TauCeti.mem_torsion_int_iff`: the torsion submodule of an abelian group over `ℤ` consists of
  the elements of finite additive order.
* `TauCeti.exists_apply_eq_ite_and_isOfFinAddOrder_sub_sum_smul`: a finitely generated abelian
  group has dual families of elements and functionals spanning it modulo torsion.
* `AddEquiv.isTorsion'_iff`: for a submonoid `S` of `ℤ`, being `S`-torsion is invariant under
  additive equivalences.
* `AddMonoidHom.map_mem_torsion'`: an additive homomorphism maps `S`-torsion elements to
  `S`-torsion elements.
* `AddMonoidHom.zero_mem_of_injective_of_isTorsion'`: if an `S`-torsion `ℤ`-module contains a
  copy of `ℤ`, then `0 ∈ S`.
* `Module.isTorsion'_of_intModule`: `S`-torsion is preserved between any two `ℤ`-module
  structures on the same abelian group.
* `TauCeti.span_range_mk_ofMul_eq_top_iff`: a family generates a commutative group modulo torsion
  exactly when its classes span the torsion-free quotient of the associated `ℤ`-module.
* `TauCeti.hasUniqueDiv_of_forall_prime`: an additive monoid on which every prime acts injectively
  is torsion-free.
* `IsAddTorsion.subsingleton_of_forall_prime_injective`: a torsion additive monoid on which
  every prime acts injectively is zero.
* `TauCeti.subsingleton_of_forall_prime_surjective`: a finitely generated abelian group on which
  every prime acts surjectively is zero.
* `Submodule.torsionPoints`: the torsion points modulo a subgroup `L`, the vectors with a positive
  natural multiple in `L`, i.e. the preimage of the torsion subgroup of `V ⧸ L`.
* `Submodule.finite_torsionBy_quotient`: for `L` finitely generated in a torsion-free group and
  `n ≠ 0`, the `n`-torsion submodule of `V ⧸ L` is finite.
* `Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ`: for `L` finitely
  generated in a torsion-free group, a function on torsion points factoring through `V ⧸ L`
  takes finitely many values on the points killed by `n ≠ 0` modulo `L`.

## Provenance

`Submodule.torsionPoints` is adapted from `New.ThetaTori.torsionPoints`, and
`Submodule.finite_torsionBy_quotient` and
`Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ` from the proof of
`New.ThetaTori.bddAbove_of_mem_sizes` (file `src/Lib/Shimura/GoodReduction/TorsionSizes.lean`),
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

namespace TauCeti

/-- The kernel of multiplication by `n` on an abelian group is its `n`-torsion subgroup. -/
theorem ker_nsmulAddMonoidHom_eq_torsionBy (M : Type*) [AddCommGroup M] (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).ker = AddSubgroup.torsionBy M (n : ℤ) := by
  ext x
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddSubgroup.torsionBy.nsmul_iff]

/-- The kernel of multiplication by `n` on an abelian group has the same order as its
`n`-torsion submodule. No finiteness or nonzero hypothesis is needed. -/
theorem natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy (M : Type*) [AddCommGroup M]
    (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := M) n).ker =
      Nat.card (Submodule.torsionBy ℤ M n) := by
  -- The additive torsion subgroup and the torsion submodule have the same elements by definition.
  rw [ker_nsmulAddMonoidHom_eq_torsionBy]
  rfl

/-- A ring without zero divisors has no `n`-torsion when `n : ℤ` is nonzero in the ring. -/
instance _root_.Int.subsingleton_torsionBy_of_noZeroDivisors {R : Type*} [NonAssocRing R]
    [NoZeroDivisors R] (n : ℤ) [NeZero (n : R)] :
    Subsingleton (Submodule.torsionBy ℤ R n) :=
  Submodule.subsingleton_torsionBy_iff_smul_right_injective.mpr <| by
    simpa only [zsmul_eq_mul] using mul_right_injective₀ (NeZero.ne (n : R))

/-- A ring without zero divisors has no `n`-torsion when `n : ℕ` is nonzero in the ring. -/
instance _root_.Nat.subsingleton_torsionBy_natCast_of_noZeroDivisors {R : Type*} [NonAssocRing R]
    [NoZeroDivisors R] (n : ℕ) [NeZero (n : R)] :
    Subsingleton (Submodule.torsionBy ℤ R (n : ℤ)) :=
  have : NeZero ((n : ℤ) : R) := by simpa only [Int.cast_natCast] using ‹NeZero (n : R)›
  Int.subsingleton_torsionBy_of_noZeroDivisors (n : ℤ)

/-- **The `n`-torsion of a finite cyclic group has order `gcd(n, #M)`.** -/
theorem _root_.IsAddCyclic.natCard_torsionBy (M : Type*) [AddCommGroup M] [IsAddCyclic M] [Finite M]
    (n : ℕ) : Nat.card (Submodule.torsionBy ℤ M n) = n.gcd (Nat.card M) := by
  rw [← natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, IsAddCyclic.card_nsmulAddMonoidHom_ker,
    Nat.gcd_comm]

variable (n : ℤ) [NeZero n] (M : Type*) [AddCommGroup M]

/-- A torsion-free abelian group, such as `ℤ`, has no nonzero `n`-torsion for `n ≠ 0`. -/
instance subsingleton_torsionBy_int [HasUniqueDiv M] :
    Subsingleton (Submodule.torsionBy ℤ M n) :=
  Submodule.subsingleton_iff_eq_bot.mpr <|
    (isSMulRegular_iff_torsionBy_eq_bot M n).mp (.of_ne_zero (NeZero.ne n))

/-- The reduction `M ⧸ 2M` of an abelian group is a vector space over `ZMod 2`, since twice each
of its elements vanishes. Like every `ZMod 2`-module structure on an abelian group, it is unique,
and it restricts to the `ℤ`-module structure of the quotient. -/
instance instModuleZModTwoQuotSMulTop : Module (ZMod 2) (QuotSMulTop (2 : ℤ) M) :=
  AddCommGroup.zmodModule fun x ↦ by
    rw [two_nsmul]
    nth_rewrite 1 [← QuotSMulTop.neg_eq_self x]
    exact neg_add_cancel x

/-- **The dimension of `M ⧸ 2M`.** For a finite free abelian group `M`, the `ZMod 2`-vector space
`M ⧸ 2M` has dimension the rank of `M`. -/
theorem finrank_zmod_quotSMulTop_two [Module.Free ℤ M] [Module.Finite ℤ M] :
    Module.finrank (ZMod 2) (QuotSMulTop (2 : ℤ) M) = Module.finrank ℤ M := by
  have h := QuotSMulTop.natCard_eq_pow_finrank (2 : ℤ) M
  have h2 : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
    rw [Nat.card_congr (Int.quotientSpanEquivZMod 2).toEquiv]
    simp
  rw [h2, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  exact Nat.pow_right_injective le_rfl h

section ModTwo

open Module
open scoped Pointwise

/-- The `ZMod 2`-linear equivalence between `ModN M 2` and `QuotSMulTop (2 : ℤ) M`, the two
presentations of `M ⧸ 2M`, sending the class of `x` to the class of `x`. -/
noncomputable def modTwoEquivQuotSMulTop :
    ModN M 2 ≃ₗ[ZMod 2] QuotSMulTop (2 : ℤ) M :=
  (Submodule.quotEquivOfEq (LinearMap.range (LinearMap.lsmul ℤ M (↑(2 : ℕ) : ℤ)))
    ((2 : ℤ) • (⊤ : Submodule ℤ M)) (by
      ext x
      simp [Submodule.mem_smul_pointwise_iff_exists])).toAddEquiv.toLinearEquiv
        (ZMod.map_smul _)

variable {M} {ι : Type*}

@[simp] theorem modTwoEquivQuotSMulTop_mkQ (x : M) :
    modTwoEquivQuotSMulTop M (ModN.mkQ 2 x) = Submodule.Quotient.mk x := (rfl)

@[simp] theorem modTwoEquivQuotSMulTop_symm_mk (x : M) :
    (modTwoEquivQuotSMulTop M).symm (Submodule.Quotient.mk x) = ModN.mkQ 2 x :=
  (modTwoEquivQuotSMulTop M).symm_apply_eq.mpr (modTwoEquivQuotSMulTop_mkQ x).symm

/-- An integral basis descends to a basis of the quotient by twice the module. -/
noncomputable def _root_.Module.Basis.modTwo (b : Basis ι ℤ M) :
    Basis ι (ZMod 2) (QuotSMulTop (2 : ℤ) M) :=
  (ModN.basis b).map (modTwoEquivQuotSMulTop M)

@[simp] theorem _root_.Module.Basis.modTwo_apply (b : Basis ι ℤ M) (i : ι) :
    b.modTwo i = Submodule.Quotient.mk (b i) := by
  rw [Module.Basis.modTwo, Basis.map_apply, ModN.basis_apply_eq_mkQ, modTwoEquivQuotSMulTop_mkQ]

end ModTwo

/-- An element of an abelian group lies in its torsion submodule over `ℤ` exactly when it has
finite additive order. -/
theorem mem_torsion_int_iff {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ Submodule.torsion ℤ A ↔ IsOfFinAddOrder x := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion]

/-- **Dual families modulo torsion.** A finitely generated abelian group `M` has finitely many
elements `e i` and functionals `f i : M →ₗ[ℤ] ℤ` with `f i (e j) = δᵢⱼ` such that every `x ∈ M`
differs from `∑ i, f i x • e i` by an element of finite additive order. -/
theorem exists_apply_eq_ite_and_isOfFinAddOrder_sub_sum_smul (M : Type*) [AddCommGroup M]
    [Module ℤ M] [Module.Finite ℤ M] :
    ∃ (n : ℕ) (e : Fin n → M) (f : Fin n → M →ₗ[ℤ] ℤ),
      (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
        ∀ x, IsOfFinAddOrder (x - ∑ i, f i x • e i) := by
  -- `M` has only one `ℤ`-module structure, the one `mem_torsion_int_iff` uses.
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  let b := Module.finBasis ℤ (M ⧸ Submodule.torsion ℤ M)
  choose e he using fun k ↦ Submodule.mkQ_surjective (Submodule.torsion ℤ M) (b k)
  refine ⟨_, e, fun i ↦ b.coord i ∘ₗ (Submodule.torsion ℤ M).mkQ, fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp [he, Finsupp.single_apply]
  · refine mem_torsion_int_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp ?_)
    simp only [← Submodule.mkQ_apply, map_sub, map_sum, map_zsmul, LinearMap.comp_apply, he,
      Module.Basis.coord_apply, Module.Basis.sum_repr, sub_self]

/-- An element of a commutative group `G` lies in the torsion submodule of the `ℤ`-module
`Additive G` exactly when it lies in the torsion subgroup of `G`. -/
theorem ofMul_mem_torsion_int_iff {G : Type*} [CommGroup G] {x : G} :
    Additive.ofMul x ∈ Submodule.torsion ℤ (Additive G) ↔ x ∈ CommGroup.torsion G := by
  rw [mem_torsion_int_iff, isOfFinAddOrder_ofMul_iff, CommGroup.mem_torsion]

/-- A family `ε` in a commutative group `G` generates `G` together with the torsion subgroup
exactly when its classes span the `ℤ`-module `Additive G` modulo its torsion submodule. -/
theorem span_range_mk_ofMul_eq_top_iff {G ι : Type*} [CommGroup G] (ε : ι → G) :
    Submodule.span ℤ (Set.range fun i ↦
        (Submodule.Quotient.mk (Additive.ofMul (ε i)) :
          Additive G ⧸ Submodule.torsion ℤ (Additive G))) = ⊤ ↔
      Subgroup.closure (Set.range ε) ⊔ CommGroup.torsion G = ⊤ := by
  set T := Submodule.torsion ℤ (Additive G)
  set N := Submodule.span ℤ (Set.range fun i ↦ Additive.ofMul (ε i))
  -- Subgroups of `G` are the `ℤ`-submodules of `Additive G`.
  let e : Subgroup G ≃o Submodule ℤ (Additive G) :=
    Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule
  -- `e` sends the subgroup generated by `ε` to `N`, and the torsion subgroup to `T`.
  have hclosure : e (Subgroup.closure (Set.range ε)) = N := by
    simp [e, N, Subgroup.toAddSubgroup_closure, AddSubgroup.toIntSubmodule_closure,
      ← Equiv.image_symm_eq_preimage, ← Set.range_comp, Function.comp_def]
  have htors : e (CommGroup.torsion G) = T := by
    ext x
    rw [← Submodule.mem_toAddSubgroup, OrderIso.trans_apply,
      AddSubgroup.toIntSubmodule_toAddSubgroup, Additive.mem_toAddSubgroup,
      ← ofMul_mem_torsion_int_iff, ofMul_toMul]
  -- So both sides say that `N ⊔ T` is everything.
  calc _ ↔ N.map T.mkQ = ⊤ := by
        simp [N, Submodule.map_span, ← Set.range_comp, Function.comp_def]
    _ ↔ N ⊔ T = ⊤ := by rw [Submodule.map_mkQ_eq_top, sup_comm]
    _ ↔ e (Subgroup.closure (Set.range ε) ⊔ CommGroup.torsion G) = e ⊤ := by
        rw [map_sup, hclosure, htors, map_top]
    _ ↔ _ := e.injective.eq_iff

/-- Multiplication by a nonzero natural number on an additive monoid is a composite of
multiplications by primes, so it has every property of maps that holds for multiplication by
primes and for the identity and is stable under composition. -/
private theorem nsmul_of_forall_prime {M : Type*} [AddMonoid M] {P : (M → M) → Prop}
    (hid : P id) (hcomp : ∀ f g, P f → P g → P (f ∘ g))
    (hprime : ∀ p : ℕ, p.Prime → P fun x ↦ p • x) {n : ℕ} (hn : n ≠ 0) : P fun x ↦ n • x := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => exact (funext fun x ↦ (one_nsmul x).symm : (id : M → M) = fun x ↦ 1 • x) ▸ hid
  | prime_mul p a hp ha =>
    rw [show (fun x : M ↦ (p * a) • x) = (fun x ↦ p • x) ∘ fun x ↦ a • x from
      funext fun x ↦ mul_nsmul' x p a]
    exact hcomp _ _ (hprime p hp) (ha (right_ne_zero_of_mul hn))

/-- **Torsion-freeness is tested on primes.** An additive monoid on which multiplication by every
prime is injective is torsion-free: every nonzero natural number is a product of primes. -/
theorem hasUniqueDiv_of_forall_prime {M : Type*} [AddMonoid M]
    (h : ∀ p : ℕ, p.Prime → Function.Injective fun x : M ↦ p • x) : HasUniqueDiv M where
  nsmul_right_injective _ hn :=
    nsmul_of_forall_prime Function.injective_id (fun _ _ ↦ .comp) h hn

/-- A torsion additive monoid on which multiplication by every prime is injective is zero. -/
theorem _root_.IsAddTorsion.subsingleton_of_forall_prime_injective {M : Type*} [AddMonoid M]
    (hM : IsAddTorsion M) (h : ∀ p : ℕ, p.Prime → Function.Injective fun x : M ↦ p • x) :
    Subsingleton M := by
  have := hasUniqueDiv_of_forall_prime h
  exact subsingleton_of_forall_eq 0 fun x ↦ (isOfFinAddOrder_iff_eq_zero x).1 (hM x)

/-- **Vanishing is tested on primes, for finitely generated abelian groups.** A finitely generated
abelian group on which multiplication by every prime is surjective is zero, by Nakayama's lemma
over `ℤ`. The `ℤ`-module structure may be any one, since it is unique. -/
theorem subsingleton_of_forall_prime_surjective {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] (h : ∀ p : ℕ, p.Prime → Function.Surjective fun x : M ↦ p • x) :
    Subsingleton M := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  refine subsingleton_of_forall_eq 0 fun a ↦ (Submodule.eq_bot_iff _).1
    (Submodule.eq_bot_of_forall_prime_le_smul Module.Finite.fg_top fun p hp x _ ↦ ?_) a
    Submodule.mem_top
  obtain ⟨y, rfl⟩ := h p hp x
  beta_reduce
  rw [← natCast_zsmul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- For a submonoid `S` of `ℤ`, being `S`-torsion, every element killed by an element of `S`, is
invariant under additive equivalences of abelian groups, for the canonical action of `ℤ`. This is
`LinearEquiv.isTorsion'_iff` for the induced `ℤ`-linear equivalence. -/
theorem _root_.AddEquiv.isTorsion'_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {S : Submonoid ℤ} : Module.IsTorsion' G S ↔ Module.IsTorsion' H S :=
  e.toIntLinearEquiv.isTorsion'_iff

end TauCeti

namespace AddMonoidHom

/-- An additive homomorphism sends an `S`-torsion element to an `S`-torsion element. -/
theorem map_mem_torsion' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) {S : Submonoid ℤ} {x : M} (hx : x ∈ Submodule.torsion' ℤ M S) :
    f x ∈ Submodule.torsion' ℤ N S :=
  f.toIntLinearMap.le_comap_torsion' S hx

/-- If an `S`-torsion `ℤ`-module admits an injective additive homomorphism from `ℤ`, then
`0 ∈ S`. -/
theorem zero_mem_of_injective_of_isTorsion' {M : Type*} [AddCommGroup M]
    {S : Submonoid ℤ} (f : ℤ →+ M) (hf : Function.Injective f) (hM : Module.IsTorsion' M S) :
    (0 : ℤ) ∈ S := by
  obtain ⟨s, hs⟩ := @hM (f 1)
  have hs0 : (s : ℤ) = 0 := hf <| by
    have hmap : f (s : ℤ) = (s : ℤ) • f 1 := by
      simpa [zsmul_eq_mul] using map_zsmul f (s : ℤ) 1
    rw [hmap, ← Submonoid.smul_def, hs, map_zero]
  exact hs0 ▸ s.property

end AddMonoidHom

namespace Module

/-- Transport `S`-torsion between two `ℤ`-module structures on the same abelian group. -/
theorem isTorsion'_of_intModule {G : Type*} [AddCommGroup G]
    (m₁ m₂ : Module ℤ G) {S : Submonoid ℤ}
    (h : @Module.IsTorsion' G _ S (@Submonoid.smul ℤ G _ m₁.toSMul S)) :
    @Module.IsTorsion' G _ S (@Submonoid.smul ℤ G _ m₂.toSMul S) := by
  obtain rfl := Subsingleton.elim m₁ m₂
  exact h

end Module

namespace Submodule

variable {V : Type*} [AddCommGroup V]

/-- The `ℤ`-submodule of vectors `a ∈ V` with `n • a ∈ L` for some `n ≠ 0`: the preimage in `V` of
the torsion subgroup of `V ⧸ L`. -/
def torsionPoints (L : Submodule ℤ V) : Submodule ℤ V :=
  ((Submodule.torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ).copy
    {a : V | ∃ n ≠ (0 : ℕ), n • a ∈ L}
    (by
      ext a
      simp [mem_nonZeroDivisors_iff_ne_zero, ← Submodule.Quotient.mk_smul])

/-- `L.torsionPoints` is the preimage under `L.mkQ` of the torsion submodule of `V ⧸ L`. -/
theorem torsionPoints_eq_comap (L : Submodule ℤ V) :
    L.torsionPoints = (Submodule.torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ :=
  Submodule.copy_eq _ _ _

/-- A vector lies in `L.torsionPoints` if and only if some positive natural multiple lies in `L`. -/
@[simp]
theorem mem_torsionPoints_iff {L : Submodule ℤ V} {a : V} :
    a ∈ L.torsionPoints ↔ ∃ n ≠ (0 : ℕ), n • a ∈ L := Iff.rfl

/-- Every element of `L` is a torsion point modulo `L`. -/
theorem le_torsionPoints (L : Submodule ℤ V) : L ≤ L.torsionPoints :=
  fun _ ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩

/-- A `ℤ`-linear map that maps `L` into itself maps the torsion points modulo `L` into
themselves. -/
theorem torsionPoints_le_comap {L : Submodule ℤ V} {f : V →ₗ[ℤ] V} (hf : L ≤ L.comap f) :
    L.torsionPoints ≤ L.torsionPoints.comap f := fun _ ⟨n, hn, ha⟩ ↦
  ⟨n, hn, by simpa only [Submodule.mem_comap, map_nsmul] using hf ha⟩

/-- `torsionPoints` is monotone in the lattice. -/
theorem torsionPoints_mono {L L₀ : Submodule ℤ V} (h : L ≤ L₀) :
    L.torsionPoints ≤ L₀.torsionPoints :=
  fun _ hx ↦ let ⟨m, hm, hmx⟩ := mem_torsionPoints_iff.mp hx
    mem_torsionPoints_iff.mpr ⟨m, hm, h hmx⟩

/-- If a nonzero `N` maps every element of `S` into `L`, then `S` consists of `L`-torsion points. -/
theorem le_torsionPoints_of_nsmul_mem {L S : Submodule ℤ V} {N : ℕ} (hN : N ≠ 0)
    (h : ∀ a ∈ S, N • a ∈ L) : S ≤ L.torsionPoints :=
  fun a ha ↦ mem_torsionPoints_iff.mpr ⟨N, hN, h a ha⟩

/-- Commensurable lattices (`L ≤ L₀` with `N • L₀ ≤ L` for some `N ≠ 0`) have the same torsion
points. -/
theorem torsionPoints_eq_of_le_of_nsmul_mem {L L₀ : Submodule ℤ V} (h_le : L ≤ L₀) {N : ℕ}
    (hN : N ≠ 0) (hN_le : ∀ x ∈ L₀, N • x ∈ L) : L.torsionPoints = L₀.torsionPoints :=
  (torsionPoints_mono h_le).antisymm fun _ hx ↦ let ⟨m, hm, hmx⟩ := mem_torsionPoints_iff.mp hx
    mem_torsionPoints_iff.mpr ⟨N * m, mul_ne_zero hN hm, by rw [mul_smul]; exact hN_le _ hmx⟩

/-- For a finitely generated subgroup `L` of a torsion-free abelian group `V` and `n ≠ 0`, the
`n`-torsion submodule of `V ⧸ L` is finite: the connecting homomorphism embeds it into `L ⧸ nL`. -/
theorem finite_torsionBy_quotient [HasUniqueDiv V] (L : Submodule ℤ V) [Module.Finite ℤ L]
    {n : ℕ} (hn : n ≠ 0) : Finite (Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ)) := by
  have : NeZero (n : ℤ) := ⟨Int.natCast_ne_zero.mpr hn⟩
  have hz_inj : Function.Injective fun x : V ↦ (n : ℤ) • x := fun x y h ↦
    nsmul_right_injective hn (by simpa [natCast_zsmul] using h)
  exact Finite.of_injective _ (TauCeti.injective_torsionByδ (r := (n : ℤ))
    (LinearMap.exact_subtype_mkQ L) L.injective_subtype L.mkQ_surjective hz_inj)

/-- Let `L` be a finitely generated subgroup of a torsion-free abelian group `V` and `n ≠ 0`. A
function `p` on `L.torsionPoints` that factors through `V ⧸ L` takes finitely many values on the
points `x` with `n • x ∈ L`: the class of `x` in `V ⧸ L` is determined by the class of `n • x` in
the finite group `L ⧸ nL`. -/
theorem finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ [HasUniqueDiv V]
    {L : Submodule ℤ V} [Module.Finite ℤ L] {α : Type*} {p : L.torsionPoints → α}
    {n : ℕ} (hn : n ≠ 0) (hp : p.FactorsThrough fun x : L.torsionPoints ↦ L.mkQ x) :
    (Set.range fun x : L.comap (n • L.torsionPoints.subtype) ↦ p x).Finite := by
  have : Finite (Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ)) := L.finite_torsionBy_quotient hn
  have hmem (x : L.comap (n • L.torsionPoints.subtype)) : n • (x : V) ∈ L := by
    simpa using Submodule.mem_comap.mp x.property
  let q (x : L.comap (n • L.torsionPoints.subtype)) : Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ) :=
    ⟨L.mkQ x, by
      rw [Submodule.mem_torsionBy_iff, ← map_zsmul, natCast_zsmul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hmem x⟩
  have hq : Function.FactorsThrough (fun x : L.comap (n • L.torsionPoints.subtype) ↦ p x) q := by
    intro x y hxy
    exact hp (congrArg Subtype.val hxy)
  refine (Set.finite_range (Function.extend q (fun x ↦ p x) fun _ ↦ p 0)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨q x, hq.extend_apply _ x⟩

end Submodule
