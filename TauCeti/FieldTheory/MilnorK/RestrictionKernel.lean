/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
public import TauCeti.FieldTheory.PExtension.Basic
public import TauCeti.RingTheory.MilnorK.Grading

import TauCeti.RingTheory.CompositionSeries.Finrank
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
`E ⧸ m` at maximal ideals `m` as factors, so `d` is a sum of their degrees over `F`
(`TauCeti.finrank_mem_of_forall_isMaximal`), and each of them kills `x`.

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

For an arbitrary field extension `L / F`, the kernel of `K_nᴹ(F) → K_nᴹ(L)` is torsion
(`TauCeti.MilnorK.isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero`). A class that vanishes in
`K_nᴹ(L)` already vanishes in `K_nᴹ(E)` for a finitely generated intermediate field `E`
(`TauCeti.MilnorK.exists_fg_map_algebraMap_eq_zero`), and `E` is reached from `F` by adjoining
finitely many elements one at a time. Adjoining an algebraic element `a` gives a finite extension,
along which the kernel is killed by `[F⟮a⟯ : F]`. Adjoining a transcendental element gives the
rational function field `F(t)`, and `K_nᴹ(F) → K_nᴹ(F(t))` is injective
(`TauCeti.MilnorK.degreeMap_ratFunc_C_injective`). The same holds for a nonzero commutative
`F`-algebra in place of `L`, by passing to one of its residue fields.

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
* `TauCeti.MilnorK.isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero`: for every field extension
  `L / F`, and more generally every nonzero commutative `F`-algebra `L`, the kernel of
  `K_nᴹ(F) → K_nᴹ(L)` is torsion.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7: Corollary 7.5.3, and the paragraph after Theorem 7.6.1;
  Chapter III, Example 6.1.3, for the arbitrary extensions.
-/

public section

open IntermediateField Module
open scoped IntermediateField

universe u v

namespace TauCeti.MilnorK

/-! ### Finite extensions -/

/-- The kernel of restriction to a field extension `E / K` is killed by `[E : K]`, for a base field
`K` in the universe of `E`: the induction on the degree. -/
private theorem nsmul_eq_zero_of_finrank_eq_of_degreeMap_eq_zero {E : Type v} [Field E] (n d : ℕ) :
    ∀ (K : Type v) [Field K] [Algebra K E], finrank K E = d →
      ∀ x : degree K n, degreeMap (algebraMap K E) n x = 0 → d • x = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ hd x hx
  by_cases hfin : FiniteDimensional K E
  swap
  · rw [← hd, finrank_of_not_finite hfin, zero_smul]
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
      rw [degreeMap_algebraMap_degreeMap_algebraMap, hx]
    have key := simpleTransfer_degreeMap_algebraMap hint (finrank K⟮a⟯ E • x)
    rw [map_nsmul, hy, map_zero] at key
    rw [← hd, ← finrank_mul_finrank K K⟮a⟯ E, ← smul_smul]
    exact key.symm

/-- The kernel of restriction to a field extension `E / F` is killed by `[E : F]`. -/
private theorem finrank_nsmul_eq_zero_of_field {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] {n : ℕ} {x : degree F n} (hx : degreeMap (algebraMap F E) n x = 0) :
    finrank F E • x = 0 := by
  -- Replace `F` by its copy `⊥` in `E`, which lives in the universe of `E`.
  apply degreeMap_algebraMap_injective_of_algHom (botEquiv F E).toAlgHom n
  rw [map_nsmul, map_zero, ← finrank_bot' (F := F) (E := E)]
  refine nsmul_eq_zero_of_finrank_eq_of_degreeMap_eq_zero n _ _ rfl _ ?_
  rw [degreeMap_algebraMap_degreeMap_algebraMap, hx]

/-- **The kernel of restriction to a finite extension is killed by the degree.** Let `E` be a
commutative algebra over a field `F`, for instance a finite field extension of `F`. If the image of
`x ∈ K_nᴹ(F)` in `K_nᴹ(E)` vanishes, then `[E : F] x = 0`, where `[E : F] = finrank F E`. If `E` has
infinite dimension over `F`, then `finrank F E = 0` and the statement is trivial. -/
theorem finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero {F : Type u} {E : Type v} [Field F]
    [CommRing E] [Algebra F E] {n : ℕ} {x : degree F n}
    (hx : degreeMap (algebraMap F E) n x = 0) : finrank F E • x = 0 := by
  -- The integers killing `x` form a submonoid, which contains each residue degree `[E ⧸ m : F]`:
  -- the image of `x` in `K_nᴹ(E ⧸ m)` vanishes, and `E ⧸ m` is a field extension of `F`.
  have hres (m : Ideal E) (hm : m.IsMaximal) :
      finrank F (E ⧸ m) ∈ AddMonoidHom.mker (multiplesHom (degree F n) x) := by
    let := Ideal.Quotient.field m
    refine AddMonoidHom.mem_mker.2 <|
      (multiplesHom_apply x _).trans (finrank_nsmul_eq_zero_of_field ?_)
    rw [← degreeMap_algebraMap_degreeMap_algebraMap E, hx, map_zero]
  exact (multiplesHom_apply x _).symm.trans <| AddMonoidHom.mem_mker.1 <|
    finrank_mem_of_forall_isMaximal E hres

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

/-! ### Arbitrary extensions -/

/-- **Adjoining one element.** For a field extension `M / K` and `a ∈ M`, the kernel of
`K_nᴹ(K) → K_nᴹ(K⟮a⟯)` is torsion. If `a` is algebraic over `K`, it is killed by `[K⟮a⟯ : K]`; if
`a` is transcendental, then `K⟮a⟯` is the rational function field `K(t)` and restriction is
injective. -/
private theorem isOfFinAddOrder_of_degreeMap_algebraMap_adjoin_simple_eq_zero {K M : Type*}
    [Field K] [Field M] [Algebra K M] (a : M) {n : ℕ} {x : degree K n}
    (hx : degreeMap (algebraMap K K⟮a⟯) n x = 0) : IsOfFinAddOrder x := by
  by_cases ha : IsIntegral K a
  · have := adjoin.finiteDimensional ha
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨finrank K K⟮a⟯, finrank_pos, finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hx⟩
  · have ht : Transcendental K a := fun h ↦ ha h.isIntegral
    -- `K⟮a⟯ ≃ K(t)` over `K`, and `K_nᴹ(K) → K_nᴹ(K(t))` is injective.
    let e : K⟮a⟯ ≃ₐ[K] RatFunc K := (RatFunc.algEquivOfTranscendental a ht).symm
    suffices x = 0 by rw [this]; exact IsOfFinAddOrder.zero
    refine degreeMap_ratFunc_C_injective n ?_
    rw [map_zero, ← RatFunc.algebraMap_eq_C, ← e.toAlgHom.comp_algebraMap, ← degreeMap_degreeMap,
      hx, map_zero]

/-- The kernel of `K_nᴹ(F) → K_nᴹ(E)` is torsion for a finitely generated intermediate field `E`
of `L / F`: by induction on the generators, adjoining one element at a time. -/
private theorem isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero_of_fg {E : IntermediateField F L}
    (hE : E.FG) {n : ℕ} {x : degree F n} (hx : degreeMap (algebraMap F E) n x = 0) :
    IsOfFinAddOrder x := by
  refine IntermediateField.induction_on_adjoin_fg (motive := fun E : IntermediateField F L ↦
    ∀ x : degree F n, degreeMap (algebraMap F E) n x = 0 → IsOfFinAddOrder x) ?_ ?_ E hE x hx
  · intro x hx
    suffices x = 0 by rw [this]; exact IsOfFinAddOrder.zero
    exact degreeMap_algebraMap_injective_of_algHom (botEquiv F L).toAlgHom n
      (hx.trans (map_zero _).symm)
  · intro K a ih x hx
    -- The field `K⟮a⟯.restrictScalars F` is `K⟮a⟯`, read as an extension of `F`: both are
    -- subfields of `L` with the same carrier (`mem_restrictScalars` is `Iff.rfl`) and the same
    -- operations, so the identity on elements is a `K`-algebra map.
    let φ : K⟮a⟯.restrictScalars F →ₐ[K] K⟮a⟯ :=
      { toFun y := ⟨y, y.property⟩
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl
        commutes' _ := rfl }
    have hy : degreeMap (algebraMap K K⟮a⟯) n (degreeMap (algebraMap F K) n x) = 0 := by
      rw [← φ.comp_algebraMap, ← degreeMap_degreeMap, degreeMap_algebraMap_degreeMap_algebraMap,
        hx, map_zero]
    obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
      (isOfFinAddOrder_of_degreeMap_algebraMap_adjoin_simple_eq_zero a hy)
    exact (ih (x := m • x) (by rw [map_nsmul, hmx])).of_nsmul hm.ne'

/-- The kernel of restriction to a field extension `L / F` is torsion: reduce to a finitely
generated intermediate field. -/
private theorem isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero_of_field {n : ℕ}
    {x : degree F n} (hx : degreeMap (algebraMap F L) n x = 0) : IsOfFinAddOrder x := by
  obtain ⟨E, hE, hxE⟩ := exists_fg_map_algebraMap_eq_zero (L := L) (x := (x : MilnorK F))
    (by rw [← coe_degreeMap, hx, ZeroMemClass.coe_zero])
  refine isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero_of_fg hE ?_
  exact Subtype.ext (by rw [coe_degreeMap, hxE, ZeroMemClass.coe_zero])

/-- **The kernel of restriction to any field extension is torsion.** Let `A` be a nonzero
commutative algebra over a field `F`, for instance a field extension of `F`. If the image in
`K_nᴹ(A)` of a class `x ∈ K_nᴹ(F)` vanishes, then `x` has finite order. For a general `A`, the
image of `x` also vanishes in `K_nᴹ(A ⧸ m)` for a maximal ideal `m`, and `A ⧸ m` is a field
extension of `F`. -/
theorem isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero {A : Type*} [CommRing A] [Nontrivial A]
    [Algebra F A] {n : ℕ} {x : degree F n} (hx : degreeMap (algebraMap F A) n x = 0) :
    IsOfFinAddOrder x := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  refine isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero_of_field (L := A ⧸ m) ?_
  rw [← degreeMap_algebraMap_degreeMap_algebraMap A, hx, map_zero]

end TauCeti.MilnorK
