/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.PExtension.Basic
import Mathlib.FieldTheory.Galois.Sylow
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-!
# Prime-to-`p` closures of a field

Fix a field extension `E / F` and a set `P` of natural numbers. By Zorn's lemma, every
`P`-subextension of `E / F` (`TauCeti.IsPExtension`: algebraic, and every finite subextension has
a `P`-number as its degree) lies in a maximal one (`TauCeti.exists_le_maximal_isPExtension`), and
a maximal `P`-subextension `K` has no proper `P`-extension inside `E`
(`TauCeti.eq_bot_of_maximal_isPExtension`).

For a prime `p` and `P = {p}ᶜ`, the `P`-numbers are the positive numbers prime to `p`, and a
maximal `{p}ᶜ`-subextension of `E / F` is a *prime-to-`p` closure* of `F` in `E`: a maximal
algebraic extension of `F` inside `E` whose finite subextensions all have degree prime to `p`. The
main theorem is that, when `E / F` is normal, every finite extension of a prime-to-`p` closure `K`
inside `E` has `p`-power degree; when `E` is an algebraic closure of `F` this holds for every
finite field extension of `K`. Together with prime-to-`p` degree this characterizes the
prime-to-`p` closures. Transfer arguments use these fields to reduce statements about
`p`-primary phenomena over `F` to extensions of `p`-power degree, since every finite
subextension of a prime-to-`p` closure has degree prime to `p` over `F`.

## Main results

* `TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension`: if `E / F` is normal, every
  finite extension of a prime-to-`p` closure inside `E` has `p`-power degree.
* `TauCeti.mem_of_maximal_isPExtension_of_aeval_eq_zero`: a prime-to-`p` closure in `E` contains the
  roots in `E` of its nonzero polynomials of degree less than `p`.
* `TauCeti.exists_pow_eq_of_maximal_isPExtension`: a prime-to-`p` closure in a separably closed
  field contains `n`-th roots of its elements when `n < p` is nonzero in the field.
* `TauCeti.maximal_isPExtension_compl_singleton_iff`: for a prime `p` and `E / F` normal, the
  prime-to-`p` closures are exactly the `{p}ᶜ`-subextensions all of whose finite extensions in `E`
  have `p`-power degree.
* `TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`: inside an
  algebraic closure, every finite field extension of a prime-to-`p` closure has `p`-power degree.
* `TauCeti.exists_natDegree_eq_pow_of_forall_finrank_eq_pow`: if every finite extension of `F` has
  `p`-power degree, so has every irreducible polynomial over `F`.
* `TauCeti.isAlgClosed_of_forall_finrank_eq_pow`,
  `TauCeti.exists_isPrimitiveRoot_of_forall_finrank_eq_pow`: if every finite extension of `F` has
  `p`-power degree, then `F` is algebraically closed unless `p` is prime, and `F` contains a
  primitive `p`-th root of unity if `p` is invertible in `F`.
* `TauCeti.exists_natDegree_eq_pow_of_maximal_isPExtension_of_isAlgClosure`: equivalently, every
  irreducible polynomial over such a closure has `p`-power degree.
* `TauCeti.irreducible_map_of_isPExtension_compl_singleton`: an irreducible polynomial of degree
  `p` stays irreducible over a `{p}ᶜ`-extension whose irreducible polynomials have `p`-power
  degree, such as a prime-to-`p` closure.
* `TauCeti.prime_of_forall_finrank_eq_pow`: if every finite extension of `F` has `p`-power degree
  and some finite extension is nontrivial, then `p` is prime.
* `TauCeti.exists_normal_finrank_eq_of_forall_finrank_eq_pow`: if every finite extension of `F` has
  `p`-power degree, every nontrivial one contains a normal extension of `F` of degree `p`.
* `TauCeti.exists_finrank_eq_pow_of_forall_finrank_eq_pow`: this condition on `F` passes to the
  finite extensions of `F`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter III, the paragraph
  after Theorem 7.6.1 (p. 249), where these fields are used for Milnor K-theory.
-/

public section

open Module IntermediateField
open scoped Polynomial

namespace TauCeti

universe u

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

section Maximal

variable {P : Set ℕ} {K : IntermediateField F E}

/-- Over a maximal `P`-subextension `K`, a subextension `H` of an extension `M / K` inside `E`
whose degree is a `P`-number is trivial. -/
private theorem finrank_eq_one_of_maximal_isPExtension
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension P F M) K)
    {M : IntermediateField K E} (H : IntermediateField K M) (hH : IsPNumber P (finrank K H)) :
    finrank K H = 1 := by
  have : FiniteDimensional K H := Module.finite_of_finrank_pos hH.pos
  have hbot : lift H = ⊥ := eq_bot_of_maximal_isPExtension hK <|
    (isPExtension_congr (liftAlgEquiv H)).1 (isPExtension_iff_isPNumber_finrank.2 hH)
  rw [(liftAlgEquiv H).toLinearEquiv.finrank_eq, hbot, IntermediateField.finrank_bot]

/-- **Roots of polynomials of degree less than `p`.** If `K` is a prime-to-`p` closure of `F` in
`E`, then `K` contains every root in `E` of a nonzero polynomial over `K` of degree less than
`p`. -/
theorem mem_of_maximal_isPExtension_of_aeval_eq_zero {p : ℕ}
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K) {f : K[X]}
    (hf : f ≠ 0) (hdeg : f.natDegree < p) {x : E} (hx : Polynomial.aeval x f = 0) : x ∈ K := by
  have hint : IsIntegral K x := isAlgebraic_iff_isIntegral.1 ⟨f, hf, hx⟩
  have := adjoin.finiteDimensional hint
  have hlt : finrank K K⟮x⟯ < p := (adjoin.finrank hint).trans_lt
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hf).trans_lt hdeg)
  have hbot : K⟮x⟯ = ⊥ := eq_bot_of_maximal_isPExtension hK <|
    isPExtension_iff_isPNumber_finrank.2 <| isPNumber_iff.2
      ⟨finrank_pos, fun q _ hq ↦ ((Nat.le_of_dvd finrank_pos hq).trans_lt hlt).ne⟩
  obtain ⟨y, rfl⟩ := mem_bot.1 (adjoin_simple_eq_bot_iff.1 hbot)
  exact y.property

/-- **Roots of order less than `p`.** If `K` is a prime-to-`p` closure of `F` in a separably closed
field `E`, and `n < p` is nonzero in `E`, then every element of `K` has an `n`-th root in `K`. -/
theorem exists_pow_eq_of_maximal_isPExtension [IsSepClosed E] {p n : ℕ} [NeZero (n : E)]
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K) (hn : n < p) (c : K) :
    ∃ d : K, d ^ n = c := by
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (c : E) n
  have hzK : z ∈ K := mem_of_maximal_isPExtension_of_aeval_eq_zero hK
    (Polynomial.X_pow_sub_C_ne_zero (NeZero.pos_of_neZero_natCast E) c)
    (by rwa [Polynomial.natDegree_X_pow_sub_C]) (by simp [hz])
  exact ⟨⟨z, hzK⟩, Subtype.ext (by simpa using hz)⟩

end Maximal

section Normal

variable [Normal F E] {p : ℕ} {K : IntermediateField F E}

/-- The Sylow step: a finite separable extension of a prime-to-`p` closure inside a normal
extension has `p`-power degree. In the Galois closure `M`, a field `O` with `[M : O]` the
`p`-part of `[M : K]` has degree prime to `p` over `K`, so it is `K`. -/
private theorem exists_finrank_eq_pow_of_isSeparable (hp : p.Prime)
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K)
    (N : IntermediateField K E) [FiniteDimensional K N] [Algebra.IsSeparable K N] :
    ∃ n, finrank K N = p ^ n := by
  have : Normal K E := Normal.tower_top_of_normal F K E
  let M := normalClosure K N E
  obtain ⟨O, hO⟩ :=
    IsGalois.exists_intermediateField_finrank_pow_prime hp (Nat.ordProj_dvd (finrank K M) p)
  have hmul := Module.finrank_mul_finrank K O M
  rw [hO] at hmul
  have hO1 : finrank K O = 1 := finrank_eq_one_of_maximal_isPExtension hK O <| by
    rw [isPNumber_compl_singleton_iff hp,
      Nat.eq_div_of_mul_eq_left (pow_pos hp.pos _).ne' hmul]
    exact ⟨Nat.ordCompl_pos p finrank_pos.ne', Nat.not_dvd_ordCompl hp finrank_pos.ne'⟩
  rw [hO1, one_mul] at hmul
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 <|
    hmul ▸ finrank_dvd_of_le_right (le_normalClosure N)
  exact ⟨m, hm⟩

/-- If the exponential characteristic of a prime-to-`p` closure `K` is not `p`, every finite
extension of `K` inside a normal extension is separable: the purely inseparable part of its
normal closure has degree prime to `p`, so it is trivial. -/
private theorem isSeparable_of_maximal_isPExtension
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K) (q : ℕ) [ExpChar K q]
    (hqp : q ≠ p) (L : IntermediateField K E) [FiniteDimensional K L] :
    Algebra.IsSeparable K L := by
  have : Normal K E := Normal.tower_top_of_normal F K E
  let M := normalClosure K L E
  let I := fixedField (⊤ : Subgroup Gal(M/K))
  have := IntermediateField.isPurelyInseparable_fixedField_top K M
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow K I q
  have hq : IsPNumber {p}ᶜ q := (expChar_is_prime_or_one K q).elim
    (fun hq ↦ (isPNumber_prime_iff hq).2 hqp) fun hq ↦ hq ▸ isPNumber_one
  have hI : I = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    exact finrank_eq_one_of_maximal_isPExtension hK I (hn ▸ hq.pow n)
  have := IsGalois.of_fixedField_eq_bot K M hI
  exact Algebra.IsSeparable.of_algHom K M (inclusion (le_normalClosure L))

/-- **Finite extensions of a prime-to-`p` closure have `p`-power degree.** If `E / F` is normal
and `K` is a prime-to-`p` closure of `F` in `E`, then every finite extension of `K` inside `E` has
degree a power of `p`. For `p` not prime, `{p}ᶜ` contains every prime, so `K` has no proper finite
extension inside `E` at all. -/
theorem exists_finrank_eq_pow_of_maximal_isPExtension
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K)
    (L : IntermediateField K E) [FiniteDimensional K L] : ∃ n, finrank K L = p ^ n := by
  by_cases hp : p.Prime
  swap
  · -- Every prime lies in `{p}ᶜ`, so `L` is a `{p}ᶜ`-extension of `K`, hence trivial.
    obtain rfl := eq_bot_of_maximal_isPExtension hK (N := L) <|
      isPExtension_iff_isPNumber_finrank.2 <|
        isPNumber_iff.2 ⟨finrank_pos, fun q hq _ ↦
          Set.mem_compl_singleton_iff.2 fun hqp ↦ hp (hqp ▸ hq)⟩
    exact ⟨0, by simp⟩
  obtain ⟨q, _⟩ : ∃ q, ExpChar K q := ⟨ringExpChar K, inferInstance⟩
  by_cases hqp : q = p
  · -- The separable part has `p`-power degree, and so does the purely inseparable part.
    subst hqp
    let S := separableClosure K L
    have : FiniteDimensional K (lift S) := (liftAlgEquiv S).toLinearEquiv.finiteDimensional
    have : Algebra.IsSeparable K (lift S) := AlgEquiv.Algebra.isSeparable (liftAlgEquiv S)
    obtain ⟨a, ha⟩ := exists_finrank_eq_pow_of_isSeparable hp hK (lift S)
    obtain ⟨b, hb⟩ := IsPurelyInseparable.finrank_eq_pow S L q
    refine ⟨a + b, ?_⟩
    rw [← Module.finrank_mul_finrank K S L, (liftAlgEquiv S).toLinearEquiv.finrank_eq, ha, hb,
      pow_add]
  · have := isSeparable_of_maximal_isPExtension hK q hqp L
    exact exists_finrank_eq_pow_of_isSeparable hp hK L

/-- **Characterization of prime-to-`p` closures.** In a normal extension `E / F`, an
intermediate field is a prime-to-`p` closure of `F` exactly when it is a `{p}ᶜ`-extension of `F`
each of whose finite extensions inside `E` has `p`-power degree. -/
theorem maximal_isPExtension_compl_singleton_iff (hp : p.Prime) :
    Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K ↔ IsPExtension {p}ᶜ F K ∧
      ∀ L : IntermediateField K E, FiniteDimensional K L → ∃ n, finrank K L = p ^ n := by
  refine ⟨fun hK ↦ ⟨hK.prop, fun L _ ↦ exists_finrank_eq_pow_of_maximal_isPExtension hK L⟩,
    fun ⟨hK, hpow⟩ ↦ ⟨hK, fun K' hK' hle x hx ↦ ?_⟩⟩
  -- `K⟮x⟯ ⊆ K'` is a `{p}ᶜ`-extension of `K` of `p`-power degree, so it is `K`.
  have hle' : K⟮x⟯.restrictScalars F ≤ K' := by
    rw [restrictScalars_adjoin, adjoin_le_iff, Set.union_subset_iff, Set.singleton_subset_iff]
    exact ⟨hle, hx⟩
  have hKx : IsPExtension {p}ᶜ K K⟮x⟯ :=
    ((isPExtension_congr (restrictScalarsAlgEquiv F K⟮x⟯)).1 (hK'.of_le hle')).tower_top
  have := hKx.isAlgebraic
  have := adjoin.finiteDimensional (isIntegral_iff.1 (Algebra.IsIntegral.isIntegral
    (AdjoinSimple.gen K x)))
  obtain ⟨n, hn⟩ := hpow K⟮x⟯ inferInstance
  have hP := isPExtension_iff_isPNumber_finrank.1 hKx
  rw [hn, isPNumber_pow_iff, isPNumber_prime_iff hp] at hP
  rw [hP.resolve_right (Set.notMem_compl_iff.2 (Set.mem_singleton p)), pow_zero,
    IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff] at hn
  obtain ⟨y, rfl⟩ := mem_bot.1 hn
  exact y.property

end Normal

variable {p : ℕ} {K : IntermediateField F E}

/-- **Finite extensions of a prime-to-`p` closure in an algebraic closure.** If `E` is an
algebraic closure of `F` and `K` is a prime-to-`p` closure of `F` in `E`, then every finite field
extension of `K` has degree a power of `p`. -/
theorem exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure [IsAlgClosure F E]
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] : ∃ n, finrank K L = p ^ n := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  let φ : L →ₐ[K] E := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K φ.fieldRange := e.toLinearEquiv.finiteDimensional
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_of_maximal_isPExtension hK φ.fieldRange
  exact ⟨n, e.toLinearEquiv.finrank_eq.trans hn⟩

open Polynomial in
/-- If every finite extension of `F` has degree a power of `p`, then so does every irreducible
polynomial over `F`. -/
theorem exists_natDegree_eq_pow_of_forall_finrank_eq_pow {F : Type u} [Field F]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    {f : F[X]} (hf : Irreducible f) : ∃ k, f.natDegree = p ^ k := by
  have := Fact.mk hf
  have := (AdjoinRoot.powerBasis hf.ne_zero).finite
  simpa [(AdjoinRoot.powerBasis hf.ne_zero).finrank] using hF (AdjoinRoot f)

open Polynomial in
/-- **Irreducible polynomials over a prime-to-`p` closure in an algebraic closure** have `p`-power
degree. -/
theorem exists_natDegree_eq_pow_of_maximal_isPExtension_of_isAlgClosure [IsAlgClosure F E]
    (hK : Maximal (fun M : IntermediateField F E ↦ IsPExtension {p}ᶜ F M) K) {f : K[X]}
    (hf : Irreducible f) : ∃ n, f.natDegree = p ^ n :=
  exists_natDegree_eq_pow_of_forall_finrank_eq_pow
    (fun L _ _ _ ↦ exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure hK L) hf

open Polynomial in
/-- **Irreducible polynomials of degree `p` stay irreducible over a prime-to-`p` extension.** Let
`L / F` be a `{p}ᶜ`-extension for a prime `p`, over which every irreducible polynomial has
`p`-power degree, as over a prime-to-`p` closure of `F` in an algebraic closure
(`TauCeti.exists_natDegree_eq_pow_of_maximal_isPExtension_of_isAlgClosure`). Then an irreducible
polynomial over `F` of degree `p` stays irreducible over `L`. -/
theorem irreducible_map_of_isPExtension_compl_singleton {L : Type*} [Field L] [Algebra F L]
    (hp : p.Prime) (hL : IsPExtension {p}ᶜ F L)
    (hpow : ∀ g : L[X], Irreducible g → ∃ k, g.natDegree = p ^ k) {f : F[X]} (hf : Irreducible f)
    (hdeg : f.natDegree = p) : Irreducible (f.map (algebraMap F L)) := by
  have hg0 : f.map (algebraMap F L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F L).injective).2 hf.ne_zero
  have hgdeg : (f.map (algebraMap F L)).natDegree = p := by rw [natDegree_map, hdeg]
  have hgu : ¬IsUnit (f.map (algebraMap F L)) := fun h ↦
    hp.ne_zero (hgdeg ▸ natDegree_eq_zero_of_isUnit h)
  obtain ⟨r, hr, u, hu⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  obtain ⟨k, hk⟩ := hpow r hr
  have hu0 : u ≠ 0 := by rintro rfl; exact hg0 (by rw [hu, mul_zero])
  have hdeg' : (r * u).natDegree = p := hu ▸ hgdeg
  rw [natDegree_mul hr.ne_zero hu0] at hdeg'
  rcases k with _ | k
  · -- `r` is linear, so `f` has a root `c` in `L`, and `F⟮c⟯` is a subextension of degree `p`.
    exfalso
    obtain ⟨c, hc⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 (by rw [hk, pow_zero]))
    have hfc : aeval c f = 0 := by
      rw [← eval_map_algebraMap, hu, eval_mul, hc.eq_zero, zero_mul]
    have := hL.isAlgebraic
    have hint : IsIntegral F c := Algebra.IsIntegral.isIntegral c
    have hmin : (minpoly F c).natDegree = p := by
      rw [← minpoly.eq_of_irreducible hf hfc,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hf.ne_zero)), hdeg]
    have := adjoin.finiteDimensional hint
    have h := hL.isPNumber_finrank F⟮c⟯
    rw [adjoin.finrank hint, hmin, isPNumber_prime_iff hp] at h
    exact h rfl
  · -- `r` has degree at least `p`, so the cofactor `u` is a nonzero constant.
    have hu1 : u.natDegree = 0 := by
      have : p ≤ r.natDegree := hk ▸ Nat.le_self_pow (Nat.succ_ne_zero k) p
      omega
    have hunit : IsUnit u := isUnit_iff_degree_eq_zero.2 <| by
      rw [degree_eq_natDegree hu0, hu1, Nat.cast_zero]
    rw [hu]
    exact (irreducible_mul_isUnit hunit).2 hr

/-! ### Subextensions of degree `p` -/

section DegreeP

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E] {p : ℕ}

/-- If every finite extension of `F` has degree a power of `p` and `F` has a finite extension
`E ≠ F`, then `p` is prime. -/
theorem prime_of_forall_finrank_eq_pow [FiniteDimensional F E]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (h : finrank F E ≠ 1) : p.Prime := by
  by_cases hs : separableClosure F E = ⊥
  · have : IsPurelyInseparable F E := separableClosure.eq_bot_iff.1 hs
    obtain ⟨M, hM, -⟩ :=
      TauCeti.IsPurelyInseparable.exists_prime_finrank_eq_expChar F E (ringExpChar F) h
    obtain ⟨k, hk⟩ := hF M
    rw [hk] at hM
    simpa [hM.eq_one_of_pow] using hM
  -- The normal closure `N` of the separable part is a nontrivial Galois extension of `F`. For a
  -- prime divisor `q` of its degree there is a subextension `O` with `[N : O] = q`. Both `[N : F]`
  -- and `[O : F]` are powers of `p`, so `q` is one as well, and hence `q = p`.
  let S := separableClosure F E
  let N := normalClosure F S (AlgebraicClosure S)
  have : IsGalois F N := inferInstance
  have hN : finrank F N ≠ 1 := fun hN ↦ by
    have hS : finrank F S ∣ 1 := Dvd.intro _ ((finrank_mul_finrank F S N).trans hN)
    exact hs (IntermediateField.finrank_eq_one_iff.1 (Nat.dvd_one.1 hS))
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN
  obtain ⟨O, hO⟩ := IsGalois.exists_intermediateField_finrank_pow_prime hq (n := 1)
    (by simpa using hqN)
  obtain ⟨j, hj⟩ := hF O
  obtain ⟨k, hk⟩ := hF N
  have hmul : p ^ j * q = p ^ k := by
    rw [← hj, ← hk, ← finrank_mul_finrank F O N, hO, pow_one]
  have hpk : p ^ j ∣ p ^ k := Dvd.intro _ hmul
  have hp : 1 < p := by
    have hpos : 0 < finrank F N := finrank_pos
    rw [hk] at hN hpos
    exact not_le.1 fun hp ↦ hN (le_antisymm (pow_le_one₀ p.zero_le hp) hpos)
  have hqp : q = p ^ (k - j) := by
    rw [← Nat.pow_div ((Nat.pow_dvd_pow_iff_le_right hp).1 hpk) (zero_lt_one.trans hp), ← hmul,
      Nat.mul_div_cancel_left q (pow_pos (zero_lt_one.trans hp) j)]
  rw [hqp] at hq
  simpa [hq.eq_one_of_pow] using hq

/-- The separable case: the Galois group of the normal closure `N` of `E / F` is a `p`-group, and
the fixed field of a maximal subgroup containing `Gal(N/E)` is normal of degree `p`. -/
private theorem exists_isGalois_finrank_eq_of_isSeparable [FiniteDimensional F E]
    [Algebra.IsSeparable F E]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (h : finrank F E ≠ 1) : ∃ M : IntermediateField F E, IsGalois F M ∧ finrank F M = p := by
  have := Fact.mk (prime_of_forall_finrank_eq_pow hF h)
  let N := normalClosure F E (AlgebraicClosure E)
  have : IsGalois F N := inferInstance
  obtain ⟨k, hk⟩ := hF N
  have hG : IsPGroup p Gal(N/F) := .of_card (by rw [IsGalois.card_aut_eq_finrank, hk])
  let φ : E →ₐ[F] N := IsScalarTower.toAlgHom F E N
  have hne : φ.fieldRange.fixingSubgroup ≠ ⊤ := fun htop ↦ h <| by
    rw [φ.equivFieldRange.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_one_iff,
      ← IsGalois.fixedField_fixingSubgroup φ.fieldRange, htop, IsGalois.fixedField_top]
  obtain ⟨H, hH, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  have : Group.IsNilpotent Gal(N/F) := hG.isNilpotent
  have hidx : H.index = p := hG.isCoatom_iff_index_eq_prime.1 hH
  have : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    Group.normalizerCondition_of_isNilpotent hH
  have hM : fixedField H ≤ φ.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup φ.fieldRange]
    exact fixedField_antitone hle
  let e := (((fixedField H).comap φ).equivMap φ).trans (equivOfEq (map_comap_eq_self hM))
  refine ⟨(fixedField H).comap φ, .of_algEquiv e.symm, ?_⟩
  rw [e.toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, hidx]

/-- **Normal subextensions of degree `p`.** Suppose that every finite extension of `F` has degree a
power of `p`, as over a prime-to-`p` closure in an algebraic closure
(`TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`). Then every finite
extension `E / F` with `E ≠ F` contains a normal extension of `F` of degree `p`. -/
theorem exists_normal_finrank_eq_of_forall_finrank_eq_pow [FiniteDimensional F E]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (h : finrank F E ≠ 1) : ∃ M : IntermediateField F E, Normal F M ∧ finrank F M = p := by
  by_cases hs : separableClosure F E = ⊥
  · have : IsPurelyInseparable F E := separableClosure.eq_bot_iff.1 hs
    obtain ⟨M, hM, -⟩ :=
      TauCeti.IsPurelyInseparable.exists_prime_finrank_eq_expChar F E (ringExpChar F) h
    obtain ⟨k, hk⟩ := hF M
    rw [hk] at hM
    exact ⟨M, inferInstance, by rw [hk, hM.eq_one_of_pow, pow_one]⟩
  · obtain ⟨M, _, hM⟩ := exists_isGalois_finrank_eq_of_isSeparable (E := separableClosure F E) hF
      (mt IntermediateField.finrank_eq_one_iff.1 hs)
    exact ⟨lift M, .of_algEquiv (liftAlgEquiv M),
      (liftAlgEquiv M).toLinearEquiv.finrank_eq.symm.trans hM⟩

/-- If every finite extension of `F` has degree a power of `p`, and `p` is not prime, then `F` is
algebraically closed. -/
theorem isAlgClosed_of_forall_finrank_eq_pow {F : Type u} [Field F]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (hp : ¬p.Prime) : IsAlgClosed F :=
  .of_finiteDimensional_imp_finrank_eq_one F fun E _ _ _ ↦
    not_imp_comm.1 (prime_of_forall_finrank_eq_pow (E := E) hF) hp

open Polynomial in
/-- If every finite extension of `F` has degree a power of `p`, and `p` is invertible in `F`, then
`F` contains a primitive `p`-th root of unity: the cyclotomic polynomial of a prime `p` has degree
`p - 1`, so it splits over `F`. -/
theorem exists_isPrimitiveRoot_of_forall_finrank_eq_pow {F : Type u} [Field F]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (hpF : IsUnit (p : F)) : ∃ ζ : F, IsPrimitiveRoot ζ p := by
  have : NeZero (p : F) := ⟨hpF.ne_zero⟩
  by_cases hp : p.Prime
  · have hdeg : (cyclotomic p F).natDegree = p - 1 := by
      rw [natDegree_cyclotomic, Nat.totient_prime hp]
    have hs : (cyclotomic p F).Splits :=
      .of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow
        (fun _ ↦ exists_natDegree_eq_pow_of_forall_finrank_eq_pow hF) (by have := hp.pos; omega)
    obtain ⟨ζ, hζ⟩ := hs.exists_eval_eq_zero
      (natDegree_pos_iff_degree_pos.1 (by have := hp.two_le; omega)).ne'
    exact ⟨ζ, isRoot_cyclotomic_iff.1 hζ⟩
  · have := isAlgClosed_of_forall_finrank_eq_pow hF hp
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot F p

/-- The condition that every finite extension has `p`-power degree passes to finite extensions. -/
theorem exists_finrank_eq_pow_of_forall_finrank_eq_pow [FiniteDimensional F E]
    (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)
    (K : Type u) [Field K] [Algebra E K] [FiniteDimensional E K] : ∃ k, finrank E K = p ^ k := by
  let := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq' rfl
  have : FiniteDimensional F K := .trans F E K
  have hdvd : finrank E K ∣ finrank F K := Dvd.intro_left _ (finrank_mul_finrank F E K)
  by_cases h : finrank F K = 1
  · exact ⟨0, (Nat.dvd_one.1 (h ▸ hdvd)).trans (pow_zero p).symm⟩
  obtain ⟨k, hk⟩ := hF K
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (prime_of_forall_finrank_eq_pow hF h)).1 (hk ▸ hdvd)
  exact ⟨j, hj⟩

end DegreeP

end TauCeti
