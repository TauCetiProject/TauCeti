/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.MilnorK.AlgebraicExtension
public import TauCeti.FieldTheory.PExtension.Basic
public import TauCeti.RingTheory.MilnorK.Grading

import TauCeti.RingTheory.MilnorK.Transfer

/-!
# The kernel of restriction on Milnor K-groups

Let `E / F` be a finite field extension of degree `d`. If the image in `K_nᴹ(E)` of a class
`x ∈ K_nᴹ(F)` vanishes, then `d • x = 0`
(`TauCeti.MilnorK.finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`). For a simple extension
`F⟮a⟯ / F` this is the degree formula `N_{a/F}(res x) = [F⟮a⟯ : F] x` of the simple transfer
(`TauCeti.MilnorK.simpleTransfer_degreeMap_algebraMap`). A finite extension is a tower of simple
extensions, and the degrees multiply along the tower. The same holds for a commutative
`F`-algebra `E` of finite dimension `d`: a composition series of `E` has the residue fields
`E ⧸ m` at maximal ideals `m` as factors, so `d` is a sum of their degrees over `F`, and each of
them kills `x`.

For an algebraic extension `L / F`, a class of `K_nᴹ(F)` that vanishes in `K_nᴹ(L)` already
vanishes in `K_nᴹ(E)` for an intermediate field `E` of finite degree over `F`
(`TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq_zero`), so it is killed by
`[E : F]`. Suppose now that `L / F` is a `P`-extension (`TauCeti.IsPExtension`), so that these
degrees are `P`-numbers. Then every element of the kernel of `K_nᴹ(F) → K_nᴹ(L)` is killed by a
`P`-number, and the kernel has no `q`-primary torsion for a prime `q ∉ P`, by Bézout.

For a prime `p`, a prime-to-`p` closure of `F` is a maximal `{p}ᶜ`-extension of `F` inside an
algebraic closure. These exist by Zorn's lemma (`TauCeti.exists_maximal_isPExtension`), and every
finite extension of one has `p`-power degree
(`TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`). For such a closure
`F^(p)`, every element of the kernel of `K_nᴹ(F) → K_nᴹ(F^(p))` is killed by an integer prime to
`p`, and restriction to `F^(p)` is injective on `p`-primary torsion.

## Main results

* `TauCeti.MilnorK.finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`: for a commutative
  algebra `E` over a field `F`, such as a finite extension, the kernel of `K_nᴹ(F) → K_nᴹ(E)` is
  killed by `[E : F]`.
* `TauCeti.MilnorK.exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`: for an algebraic
  extension `L / F`, each element of the kernel of `K_nᴹ(F) → K_nᴹ(L)` is killed by the degree of
  some intermediate field of finite degree over `F`.
* `TauCeti.MilnorK.exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`: for a
  `P`-extension `L / F`, each element of the kernel is killed by a `P`-number.
* `TauCeti.MilnorK.eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`: for a
  `P`-extension `L / F` and a prime `q ∉ P`, the kernel has no `q`-primary torsion.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7: Corollary 7.5.3, and the paragraph after Theorem 7.6.1.
-/

public section

open IntermediateField Module
open scoped IntermediateField

universe u v

namespace TauCeti.MilnorK

/-! ### Finite extensions -/

/-- If the structure map of a `K`-algebra `A` has a `K`-algebra retraction `A → K`, it induces an
injection `K_nᴹ(K) → K_nᴹ(A)`. -/
private theorem degreeMap_algebraMap_injective_of_algHom {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (φ : A →ₐ[K] K) (n : ℕ) : Function.Injective (degreeMap (algebraMap K A) n) :=
  Function.LeftInverse.injective (g := degreeMap (φ : A →+* K) n) fun x ↦ by
    rw [← LinearMap.comp_apply, ← degreeMap_comp, AlgHom.comp_algebraMap, Algebra.algebraMap_self,
      degreeMap_id, LinearMap.id_apply]

/-- The kernel of restriction to a finite extension is killed by the degree, for a base field in
the universe of the extension: the induction on the degree. -/
private theorem nsmul_eq_zero_of_finrank_eq_of_degreeMap_eq_zero {E : Type v} [Field E] (n d : ℕ) :
    ∀ (K : Type v) [Field K] [Algebra K E] [FiniteDimensional K E], finrank K E = d →
      ∀ x : degree K n, degreeMap (algebraMap K E) n x = 0 → d • x = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ hd x hx
  by_cases htop : (⊥ : IntermediateField K E) = ⊤
  · -- Here `E = K`, and restriction is injective.
    let φ : E →ₐ[K] K := (botEquiv K E).toAlgHom.comp
      ((equivOfEq htop.symm).toAlgHom.comp (topEquiv (F := K) (E := E)).symm.toAlgHom)
    rw [degreeMap_algebraMap_injective_of_algHom φ n (hx.trans (map_zero _).symm), smul_zero]
  · -- Otherwise adjoin some `a ∉ K`, apply the induction to `E / K⟮a⟯`, then transfer to `K`.
    obtain ⟨a, ha⟩ : ∃ a : E, a ∉ (⊥ : IntermediateField K E) := by
      by_contra! h
      exact htop (eq_top_iff.2 fun a _ ↦ h a)
    have hint : IsIntegral K a := .of_finite K a
    have : FiniteDimensional K K⟮a⟯ := adjoin.finiteDimensional hint
    have h1 : 1 < finrank K K⟮a⟯ := by
      have h0 : 0 < finrank K K⟮a⟯ := finrank_pos
      have hne : finrank K K⟮a⟯ ≠ 1 := fun h ↦ ha <| by
        rw [← finrank_eq_one_iff.1 h]
        exact mem_adjoin_simple_self K a
      omega
    have hlt : finrank K⟮a⟯ E < d := by
      rw [← hd, ← finrank_mul_finrank K K⟮a⟯ E]
      exact lt_mul_left finrank_pos h1
    have hy := ih _ hlt K⟮a⟯ rfl (degreeMap (algebraMap K K⟮a⟯) n x) <| by
      rw [← LinearMap.comp_apply, ← degreeMap_comp, ← IsScalarTower.algebraMap_eq, hx]
    have key := simpleTransfer_degreeMap_algebraMap hint (finrank K⟮a⟯ E • x)
    rw [map_nsmul, hy, map_zero] at key
    rw [← hd, ← finrank_mul_finrank K K⟮a⟯ E, ← smul_smul]
    exact key.symm

/-- The kernel of restriction to a finite field extension `E / F` is killed by `[E : F]`. -/
private theorem finrank_nsmul_eq_zero_of_field {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] {n : ℕ} {x : degree F n} (hx : degreeMap (algebraMap F E) n x = 0) :
    finrank F E • x = 0 := by
  by_cases hfin : FiniteDimensional F E
  swap
  · rw [finrank_of_not_finite hfin, zero_smul]
  -- Replace `F` by its copy `⊥` in `E`, which lives in the universe of `E`.
  apply degreeMap_algebraMap_injective_of_algHom (botEquiv F E).toAlgHom n
  rw [map_nsmul, map_zero, ← finrank_bot' (F := F) (E := E)]
  refine nsmul_eq_zero_of_finrank_eq_of_degreeMap_eq_zero n _ _ rfl _ ?_
  rw [← LinearMap.comp_apply, ← degreeMap_comp, ← IsScalarTower.algebraMap_eq, hx]

/-- Let `E` be a commutative algebra over a field `F`. The `F`-dimension of an `E`-module `M` of
finite `F`-dimension lies in every additive submonoid of `ℕ` that contains the degrees
`[E ⧸ m : F]` of the residue fields at the maximal ideals `m` of `E`: it is a sum of such degrees,
one for each factor of a composition series of `M`. -/
private theorem finrank_mem_of_forall_isMaximal {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] (S : AddSubmonoid ℕ) (hS : ∀ m : Ideal E, m.IsMaximal → finrank F (E ⧸ m) ∈ S)
    (d : ℕ) : ∀ (M : Type v) [AddCommGroup M] [Module E M] [Module F M] [IsScalarTower F E M]
      [Module.Finite F M], finrank F M = d → d ∈ S := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro M _ _ _ _ _ hd
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [← hd, finrank_zero_of_subsingleton]
    exact S.zero_mem
  -- A minimal nonzero submodule `N` is simple, so `N ≅ E ⧸ m` for a maximal ideal `m`.
  have : IsArtinian E M := isArtinian_of_tower F inferInstance
  obtain ⟨N, hN, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule E M)).resolve_left top_ne_bot
  have : IsSimpleModule E N := isSimpleModule_iff_isAtom.2 hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  have hN' : finrank F N = finrank F (E ⧸ m) := (e.restrictScalars F).finrank_eq
  -- `M` is an extension of `M ⧸ N` by `N`, and `M ⧸ N` is smaller.
  have hsum : finrank F (M ⧸ N) + finrank F N = d := by
    rw [← hd, ← (Submodule.Quotient.restrictScalarsEquiv F N).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (N.restrictScalars F)
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN.1
  have : Module.Finite F N := .of_injective (N.subtype.restrictScalars F) Subtype.val_injective
  have hpos : 0 < finrank F N := finrank_pos
  rw [← hsum]
  exact S.add_mem (ih _ (by omega) (M ⧸ N) rfl) (hN' ▸ hS m hm)

/-- **The kernel of restriction to a finite extension is killed by the degree.** Let `E` be a
commutative algebra over a field `F`, for instance a finite field extension of `F`. If the image of
`x ∈ K_nᴹ(F)` in `K_nᴹ(E)` vanishes, then `[E : F] x = 0`, where `[E : F] = finrank F E`. If `E` has
infinite dimension over `F`, then `finrank F E = 0` and the statement is trivial. -/
theorem finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero {F : Type u} {E : Type v} [Field F]
    [CommRing E] [Algebra F E] {n : ℕ} {x : degree F n}
    (hx : degreeMap (algebraMap F E) n x = 0) : finrank F E • x = 0 := by
  by_cases hfin : Module.Finite F E
  swap
  · rw [finrank_of_not_finite hfin, zero_smul]
  -- The integers killing `x` form a submonoid, which contains each residue degree `[E ⧸ m : F]`:
  -- the image of `x` in `K_nᴹ(E ⧸ m)` vanishes, and `E ⧸ m` is a field extension of `F`.
  have hres (m : Ideal E) (hm : m.IsMaximal) :
      finrank F (E ⧸ m) ∈ AddMonoidHom.mker (multiplesHom (degree F n) x) := by
    let := Ideal.Quotient.field m
    refine AddMonoidHom.mem_mker.2 <|
      (multiplesHom_apply x _).trans (finrank_nsmul_eq_zero_of_field ?_)
    rw [IsScalarTower.algebraMap_eq F E (E ⧸ m), degreeMap_comp, LinearMap.comp_apply, hx,
      map_zero]
  exact (multiplesHom_apply x _).symm.trans <| AddMonoidHom.mem_mker.1 <|
    finrank_mem_of_forall_isMaximal (F := F) (E := E) _ hres _ E rfl

/-! ### Algebraic extensions -/

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- For an algebraic extension `L / F`, every element of the kernel of `K_nᴹ(F) → K_nᴹ(L)` is
killed by the degree `[E : F]` of some intermediate field `E` of finite degree over `F`. -/
theorem exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero [Algebra.IsAlgebraic F L]
    {n : ℕ} {x : degree F n} (hx : degreeMap (algebraMap F L) n x = 0) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ finrank F E • x = 0 := by
  obtain ⟨E, hE, hxE⟩ := exists_finiteDimensional_map_algebraMap_eq_zero (L := L)
    (x := (x : MilnorK F)) (by rw [← coe_degreeMap, hx, ZeroMemClass.coe_zero])
  refine ⟨E, hE, finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero ?_⟩
  exact Subtype.ext (by rw [coe_degreeMap, hxE, ZeroMemClass.coe_zero])

/-- **Detection along a `P`-extension.** Let `L / F` be a `P`-extension
(`TauCeti.IsPExtension`): it is algebraic, and its finite subextensions have `P`-numbers as
degrees. Then every element of the kernel of `K_nᴹ(F) → K_nᴹ(L)` is killed by a `P`-number. For a
prime `p` and `P = {p}ᶜ`, as for a prime-to-`p` closure of `F`, the `P`-numbers are the positive
integers prime to `p` (`TauCeti.isPNumber_compl_singleton_iff`). -/
theorem exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero {P : Set ℕ}
    (hL : IsPExtension P F L) {n : ℕ} {x : degree F n}
    (hx : degreeMap (algebraMap F L) n x = 0) : ∃ m : ℕ, IsPNumber P m ∧ m • x = 0 := by
  have := hL.isAlgebraic
  obtain ⟨E, hE, hxE⟩ := exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hx
  exact ⟨_, hL.isPNumber_finrank E, hxE⟩

/-- **The kernel has no `q`-primary torsion for primes `q ∉ P`.** Let `L / F` be a `P`-extension
and `q` a prime not in `P`. If `x ∈ K_nᴹ(F)` is killed by a power of `q` and vanishes in
`K_nᴹ(L)`, then `x = 0`. For a prime-to-`p` closure `L` of `F`, a `{p}ᶜ`-extension, this says that
restriction to `L` is injective on `p`-primary torsion. -/
theorem eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero {P : Set ℕ} {q : ℕ}
    (hq : q.Prime) (hqP : q ∉ P) (hL : IsPExtension P F L) {n k : ℕ} {x : degree F n}
    (hqx : q ^ k • x = 0) (hx : degreeMap (algebraMap F L) n x = 0) : x = 0 := by
  obtain ⟨m, hm, hmx⟩ := exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hL hx
  -- The order of `x` divides both `q ^ k` and `m`, which are coprime since `q ∤ m`.
  have hqm : ¬q ∣ m := fun h ↦ hqP (hm.mem_of_prime_of_dvd hq h)
  have h := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hqx) (addOrderOf_dvd_of_nsmul_eq_zero hmx)
  rwa [((hq.coprime_iff_not_dvd.2 hqm).pow_left k).gcd_eq_one, Nat.dvd_one,
    AddMonoid.addOrderOf_eq_one_iff] at h

end TauCeti.MilnorK
