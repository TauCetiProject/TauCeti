/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PHilbertClassField.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PHilbertClassField.Decomposition
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.ClassGroup.GaloisInvariant
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.SplitsCompletely.FixedPrime
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Primes above `p` fixed by complex conjugation in the `p`-Hilbert class field

Let `p` be an odd prime, `q = p ^ n` with `n ≥ 1`, and `K = ℚ(ζ_q)`, with maximal real subfield
`K⁺`. Let `H_q = pHilbertClassField p K` be the `p`-Hilbert class field of `K`, the maximal abelian
`p`-extension of `K` unramified at every place, and `A = Gal(H_q/K)`, which the Artin map
identifies with the `p`-primary part of the class group of `K`. This file proves the criterion of
Feng, Galatius and Venkatesh for the primes of `H_q` above `p` fixed by an automorphism `σ` of
`H_q` restricting to complex conjugation on `K`: exactly one of them is fixed by `σ` if and only if
`p` does not divide the class number of `K⁺`
(`TauCeti.ClassFieldTheory.existsUnique_conj_fixed_prime_iff_not_dvd_classNumber`). The source
takes `σ` to be an involution, which is not needed.

The proof runs as follows.

* The only prime of `K` above `p` is the principal prime `(ζ - 1)`
  (`IsPrimitiveRoot.mem_primesOver_span_zeta_sub_one_iff`). Being principal, it splits
  completely in `H_q`
  (`IntermediateField.ncard_primesOver_hilbertClassField_eq_finrank_of_isPrincipal`), so `A`
  acts freely and transitively on the primes of `H_q` above `p`.
* `σ` permutes these primes, with `σ (a P) = (σ a σ⁻¹) (σ P)` for `a ∈ A`. So it fixes exactly one
  of them exactly when conjugation by `σ` fixes no element of `A` other than the identity
  (`TauCeti.NumberField.existsUnique_mem_primesOver_map_eq_self_iff_fixedSubgroup_eq_bot`).
* Through the Artin isomorphism, conjugation by `σ` on `A` is the action of complex conjugation on
  the `p`-primary part of the class group of `K` (`pHilbertClassArtinEquiv_conj`). As `p` is odd,
  complex conjugation fixes no nontrivial class of `p`-power order exactly when `p` does not divide
  the class number of `K⁺`
  (`TauCeti.NumberField.IsCMField.not_dvd_classNumber_maximalRealSubfield_iff`). These two steps
  hold for every CM field `K`
  (`TauCeti.ClassFieldTheory.fixedSubgroup_algAutCongr_complexConj_eq_bot_iff`).

By Iwasawa theory, the condition `p ∤ h(K⁺)` at every level `q = p ^ n` is equivalent to
Vandiver's conjecture for `p`. For example, `ℚ(ζ₃₇)` has class number `37` and its maximal real
subfield has class number `1`, so of the `37` primes of `H_{37}` above `37` exactly one is fixed by
`σ`, although they are not all fixed.

The number of primes of `H_q` above `p` is a power of `p`, hence odd, so an involution of `H_q`
fixes at least one of them, whatever its restriction to `K`
(`TauCeti.ClassFieldTheory.exists_isPrime_natCast_mem_smul_eq_self_of_sq_eq_one`). This also holds
for `n = 0`.

## Main results

* `TauCeti.ClassFieldTheory.fixedSubgroup_algAutCongr_complexConj_eq_bot_iff`: for a CM field `K`
  and an odd prime `p`, conjugation by an extension of complex conjugation to the `p`-Hilbert class
  field fixes only the identity of its Galois group over `K` exactly when `p` does not divide the
  class number of `K⁺`.
* `TauCeti.ClassFieldTheory.existsUnique_conj_fixed_prime_iff_not_dvd_classNumber`: the criterion
  for conjugation-fixed primes above `p`.
* `TauCeti.ClassFieldTheory.exists_isPrime_natCast_mem_smul_eq_self_of_sq_eq_one`: an involution of
  the `p`-Hilbert class field fixes a prime above `p`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, Remark 7.9.
-/

public section

open NumberField
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

/-- **Conjugation-fixed elements of the Galois group of the `p`-Hilbert class field.** Let `K` be a
CM field, `p` an odd prime, and `σ` a ring automorphism of the `p`-Hilbert class field of `K`
restricting to complex conjugation on `K`. Conjugation by `σ` fixes no element of
`Gal(pHilbertClassField p K/K)` other than the identity exactly when `p` does not divide the class
number of the maximal real subfield of `K`. -/
theorem fixedSubgroup_algAutCongr_complexConj_eq_bot_iff {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) {K : Type} [Field K] [NumberField K] [IsCMField K]
    {σ : pHilbertClassField p K ≃+* pHilbertClassField p K}
    (hσ : ∀ x : K, σ (algebraMap K (pHilbertClassField p K) x) =
      algebraMap K (pHilbertClassField p K) ((IsCMField.complexConj K : K ≃+* K) x)) :
    fixedSubgroup (RingEquiv.algAutCongr (IsCMField.complexConj K : K ≃+* K) σ hσ :
        Gal(pHilbertClassField p K/K) →* Gal(pHilbertClassField p K/K)) = ⊥ ↔
      ¬ p ∣ classNumber (maximalRealSubfield K) := by
  let ψ := pHilbertClassArtinEquiv p K
  -- Complex conjugation `κ` on the classes of `p`-power order corresponds to conjugation by `σ`.
  let κ := (ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K))).primaryComponent p
  have hψ : (ψ : CommGroup.primaryComponent (ClassGroup (𝓞 K)) p →*
        Gal(pHilbertClassField p K/K)).comp (κ : CommGroup.primaryComponent (ClassGroup (𝓞 K)) p →*
        CommGroup.primaryComponent (ClassGroup (𝓞 K)) p) =
      (RingEquiv.algAutCongr (IsCMField.complexConj K : K ≃+* K) σ hσ :
        Gal(pHilbertClassField p K/K) →* Gal(pHilbertClassField p K/K)).comp
        (ψ : CommGroup.primaryComponent (ClassGroup (𝓞 K)) p →* Gal(pHilbertClassField p K/K)) :=
    MonoidHom.ext fun c ↦ pHilbertClassArtinEquiv_conj hσ c
  rw [← map_fixedSubgroup_eq ψ hψ, Subgroup.map_eq_bot_iff_of_injective _
    (f := (ψ : CommGroup.primaryComponent (ClassGroup (𝓞 K)) p →* Gal(pHilbertClassField p K/K)))
    ψ.injective, Subgroup.eq_bot_iff_forall,
    NumberField.IsCMField.not_dvd_classNumber_maximalRealSubfield_iff hodd]
  constructor
  · intro h c hc hfix
    exact congrArg Subtype.val (h ⟨c, hc⟩ (mem_fixedSubgroup.mpr
      (Subtype.ext ((MulEquiv.coe_primaryComponent_apply _ p _).trans hfix))))
  · intro h c hc
    exact Subtype.ext (h c c.property ((MulEquiv.coe_primaryComponent_apply _ p c).symm.trans
      (congrArg Subtype.val (mem_fixedSubgroup.mp hc))))

/-- **Conjugation-fixed primes above `p` in the `p`-Hilbert class field** (Feng, Galatius and
Venkatesh, Remark 7.9). Let `p` be an odd prime, `n ≥ 1`, and `K` a `p ^ n`-th cyclotomic field
over `ℚ`. For every ring automorphism `σ` of the `p`-Hilbert class field of `K` restricting to
complex conjugation on `K`, exactly one prime of the `p`-Hilbert class field above `p` is mapped to
itself by `σ` if and only if `p` does not divide the class number of the maximal real subfield of
`K`.

The source states this for involutions `σ`. That assumption is not needed: for any `σ` restricting
to complex conjugation, either side of the equivalence provides a prime above `p` fixed by `σ`. -/
theorem existsUnique_conj_fixed_prime_iff_not_dvd_classNumber
    (p n : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hn : 0 < n)
    (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension ({p ^ n} : Set ℕ) ℚ K] [IsCMField K]
    (σ : pHilbertClassField p K ≃+* pHilbertClassField p K)
    (hK : ∀ x : K, σ (algebraMap K (pHilbertClassField p K) x) =
      algebraMap K (pHilbertClassField p K) (IsCMField.complexConj K x)) :
    (∃! P : Ideal (𝓞 (pHilbertClassField p K)), P.IsPrime ∧
        (p : 𝓞 (pHilbertClassField p K)) ∈ P ∧
        P.map (RingOfIntegers.mapRingEquiv σ) = P) ↔
      ¬ p ∣ classNumber (maximalRealSubfield K) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ (k + 1)) ℚ K
  -- The primes containing `p` are the primes above `(ζ - 1)`, the only prime of `K` above `p`.
  have hX (P : Ideal (𝓞 (pHilbertClassField p K))) :
      P ∈ (Ideal.span {hζ.toInteger - 1}).primesOver (𝓞 (pHilbertClassField p K)) ↔
        P.IsPrime ∧ (p : 𝓞 (pHilbertClassField p K)) ∈ P :=
    hζ.mem_primesOver_span_zeta_sub_one_iff
  -- Complex conjugation maps `ζ - 1` to an associate, so it preserves the ideal `(ζ - 1)`.
  have h𝔭 : (Ideal.span {hζ.toInteger - 1}).map
      (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K) : 𝓞 K →+* 𝓞 K) =
        Ideal.span {hζ.toInteger - 1} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton]
    exact (hζ.toInteger_isPrimitiveRoot.associated_sub_one_map_sub_one
      (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K)).toIntAlgEquiv).symm
  -- Being principal, `(ζ - 1)` splits completely in the `p`-Hilbert class field.
  have hsplit :=
    (pHilbertClassField p K).ncard_primesOver_hilbertClassField_eq_finrank_of_isPrincipal _
      (IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot p k hζ) ⟨⟨_, rfl⟩⟩
  rw [← fixedSubgroup_algAutCongr_complexConj_eq_bot_iff hodd hK,
    ← TauCeti.NumberField.existsUnique_mem_primesOver_map_eq_self_iff_fixedSubgroup_eq_bot hK
      h𝔭 hsplit]
  simp only [hX, and_assoc]

/-- **An involution fixes a prime above `p`.** Let `p` be an odd prime and `H` the `p`-Hilbert class
field of `ℚ(ζ_{p ^ n})`. As the number of primes of `H` above `p` is a power of `p`, every
automorphism `σ` of `H` with `σ ^ 2 = 1` fixes one of them. -/
theorem exists_isPrime_natCast_mem_smul_eq_self_of_sq_eq_one {p : ℕ} (n : ℕ) [Fact p.Prime]
    (hodd : p ≠ 2) {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K]
    {F H : Type*} [Field F] [Field H] [Algebra K H] [Algebra F H]
    (e : pHilbertClassField p K ≃ₐ[K] H) {σ : Gal(H/F)} (hσ : σ ^ 2 = 1) :
    ∃ P : Ideal (𝓞 H), P.IsPrime ∧ (p : 𝓞 H) ∈ P ∧ σ • P = P := by
  obtain ⟨π, hπ, hp⟩ := IsCyclotomicExtension.Rat.exists_prime_forall_natCast_mem_iff p n K
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  -- The primes above `p` are those above the principal prime `(π)` of `K`.
  let X := (Ideal.span {π}).primesOver (𝓞 H)
  have hX (P : Ideal (𝓞 H)) : P ∈ X ↔ P.IsPrime ∧ (p : 𝓞 H) ∈ P := by
    refine and_congr_right fun _ ↦ (Ideal.liesOver_iff _ _).trans (eq_comm.trans ?_)
    rw [← hp _ inferInstance, Ideal.mem_comap, map_natCast]
  have hcard : X.ncard = p ^ (classNumber K).factorization p := by
    rw [← finrank_pHilbertClassField p K Fact.out, e.toLinearEquiv.finrank_eq]
    exact ncard_primesOver_pHilbertClassField_eq_finrank_of_isPrincipal e _
      (by simpa using hπ.ne_zero) ⟨⟨π, rfl⟩⟩
  have := (Set.finite_of_ncard_ne_zero (hcard ▸ pow_ne_zero _ (NeZero.ne p))).fintype
  have hmem (P : Ideal (𝓞 H)) (hP : P ∈ X) : σ • P ∈ X := by
    rw [hX] at hP ⊢
    have := hP.1
    exact ⟨inferInstance, Ideal.natCast_mem_pointwise_smul_iff.2 hP.2⟩
  have hinv (P : Ideal (𝓞 H)) : σ • σ • P = P := by rw [smul_smul, ← sq, hσ, one_smul]
  let f : Equiv.Perm X :=
    Function.Involutive.toPerm (fun P ↦ ⟨σ • P.val, hmem _ P.property⟩) fun P ↦ Subtype.ext (hinv P)
  obtain ⟨P, hP⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (σ := f)
    (by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hcard, ← even_iff_two_dvd,
        Nat.not_even_iff_odd]
      exact ((Fact.out : p.Prime).odd_of_ne_two hodd).pow)
    (Equiv.ext fun P ↦ Subtype.ext (by rw [pow_one, sq]; exact hinv P))
  exact ⟨P, ((hX _).1 P.property).1, ((hX _).1 P.property).2, congrArg Subtype.val hP⟩

end TauCeti.ClassFieldTheory
