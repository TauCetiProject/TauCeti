/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.Chebotarev.RationalRamifiedPrimes
import TauCeti.NumberTheory.Multiquadratic.Quadratic.ResidueCongruence
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Quadratic characters of `G_ℚ` at Frobenius elements

Let `ε : G_ℚ → {±1}` be a character with open kernel, and let `q ≡ 1 (mod 8)` be a prime at
which `ε` is unramified. If every prime `s` at which `ε` ramifies satisfies `q ≡ 1 (mod s)`, then
`ε` is trivial at every arithmetic Frobenius element above `q`.

Indeed, a nontrivial `ε` cuts out a quadratic field `E = ℚ(√d)` with `d` squarefree; its odd
ramified primes are the primes dividing `d`, so `q ≡ 1` modulo every odd prime factor of `d`, and
`q ∤ d` since `q` is unramified. As `q ≡ 1 (mod 8)`, quadratic reciprocity makes `d` a square
modulo `q` (`TauCeti.isSquare_intCast_zmod_of_forall_mod_eq_one`), so a Frobenius element at
`q` fixes `√d` and hence `E`, which says `ε` is trivial on it.

Khare and Wintenberger use this to show that the image of a residual representation with a
good-dihedral prime `q` is not solvable: the congruences they impose on `q` make it split in every
quadratic field cut out by the representation in which it does not ramify.

## Main results

* `TauCeti.GaloisRep.mem_fixingSubgroup_of_isArithFrobAtIntegralPrime_of_isSquare`: a Frobenius
  element above an odd prime `q ∤ d` modulo which `d` is a square fixes `ℚ(√d) ⊆ ℚ^alg`.
* `TauCeti.GaloisRep.apply_eq_one_of_isArithFrobAtIntegralPrime_of_mod_eq_one`: a quadratic
  character of `G_ℚ`, unramified at a prime `q ≡ 1 (mod 8)` and ramified only at primes `s` with
  `q ≡ 1 (mod s)`, is trivial at every Frobenius element above `q`.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), proof of Lemma 6.3(i).
-/

public section

open NumberField IsDedekindDomain IntermediateField Polynomial

namespace TauCeti.GaloisRep

/-- **Frobenius elements fix `ℚ(√d)` above a prime modulo which `d` is a nonzero square.** Let `E`
be a normal subfield of `ℚ^alg` generated over `ℚ` by a square root `θ` of an integer `d`, and let
`Q` be a prime of `O` above the place `v` of an odd prime `q` with `q ∤ d` and `d` a square modulo
`q`. Then every arithmetic Frobenius element at `Q` fixes `E` pointwise. -/
theorem mem_fixingSubgroup_of_isArithFrobAtIntegralPrime_of_isSquare
    {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [Normal ℚ E] {θ : E} {d : ℤ}
    (hθ : θ ^ 2 = algebraMap ℤ E d) (hgen : Algebra.adjoin ℚ {θ} = ⊤)
    {v : HeightOneSpectrum (𝓞 ℚ)} {q : ℕ} (hv : Ideal.absNorm v.asIdeal = q) (hq2 : q ≠ 2)
    (hqd : ¬ (q : ℤ) ∣ d) (hsq : IsSquare (d : ZMod q))
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    σ ∈ E.fixingSubgroup := by
  have : Fact q.Prime := ⟨hv ▸ Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
  -- The restriction of `σ` to `E` is a Frobenius element at the prime `P` of `𝓞 E` below `Q`.
  set P := Q.comap (ringOfIntegersToIntegralClosure E : 𝓞 E →+* _)
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have : P.LiesOver v.asIdeal := Ideal.comap_liesOver Q v.asIdeal _
  have : P.LiesOver (Ideal.span {(q : ℤ)}) := hv ▸ Rat.HeightOneSpectrum.liesOver_span_absNorm v P
  have hfrob : IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom E σ) P :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ P).1 (hσ.restrictNormalHom E)
  -- It fixes `θ`, as `(d / q) = 1`, and `θ` generates `E`.
  have hleg : legendreSym q d = 1 :=
    (legendreSym.eq_one_iff q (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])).2 hsq
  have hθσ := (isArithFrobAt_apply_sqrt_eq_self_iff hq2 hqd hθ P hfrob).2 hleg
  rw [← E.restrictNormalHom_ker]
  exact AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top hgen fun x hx ↦ by
    rw [Set.mem_singleton_iff.1 hx]
    exact hθσ)

/-- **A quadratic character at a Frobenius element.** Let `ε : G_ℚ →* ℤˣ` have open kernel, let
`v` be the place of `ℚ` of a prime `q ≡ 1 (mod 8)`, and `Q` a prime ideal of `O` above `v`
whose inertia group lies in the kernel of `ε`. Suppose that at every other place `w` at which `ε`
ramifies (some inertia group above `w` is not in the kernel), `q ≡ 1` modulo the prime `N(w)`.
Then `ε σ = 1` for every arithmetic Frobenius element `σ` at `Q`. -/
theorem apply_eq_one_of_isArithFrobAtIntegralPrime_of_mod_eq_one
    {ε : Field.absoluteGaloisGroup ℚ →* ℤˣ}
    (hε : IsOpen (ε.ker : Set (Field.absoluteGaloisGroup ℚ))) {q : ℕ} (hq : q % 8 = 1)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : Ideal.absNorm v.asIdeal = q)
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hεQ : inertiaGroup ℚ Q ≤ ε.ker)
    (hram : ∀ (w : HeightOneSpectrum (𝓞 ℚ))
      (Q' : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))), Q'.IsMaximal →
        Q'.under (𝓞 ℚ) = w.asIdeal → ¬ inertiaGroup ℚ Q' ≤ ε.ker → w ≠ v →
          q % Ideal.absNorm w.asIdeal = 1)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsArithFrobAtIntegralPrime σ Q) : ε σ = 1 := by
  have hqp : q.Prime := hv ▸ Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have : Fact q.Prime := ⟨hqp⟩
  -- The field `E` cut out by `ε`, a Galois extension of `ℚ`.
  set E := fixedField ε.ker
  have hfix : E.fixingSubgroup = ε.ker := fixingSubgroup_fixedField_of_isOpen hε
  have : FiniteDimensional ℚ E := finiteDimensional_fixedField_of_isOpen hε
  have : Normal ℚ E := normal_fixedField (hH := ε.normal_ker) _
  have : NumberField E := NumberField.of_module_finite ℚ E
  -- `v` is unramified in `E`, as the inertia groups above `v` are conjugate.
  have hvE : v ∉ Chebotarev.ramifiedPrimes ℚ E :=
    (forall_inertiaGroup_le_fixingSubgroup_iff E v).1 fun Q' hQ' hQ'v ↦ by
      have := hQ'.isPrime
      exact hfix ▸ inertiaGroup_le_of_under_eq (hQv.trans hQ'v.symm) hεQ
  -- Every place `w` ramified in `E` has `q ≡ 1 (mod N(w))`.
  have hramE (w : HeightOneSpectrum (𝓞 ℚ)) (hw : w ∈ Chebotarev.ramifiedPrimes ℚ E) :
      q % Ideal.absNorm w.asIdeal = 1 := by
    have hwv : w ≠ v := fun h ↦ hvE (h ▸ hw)
    rw [← not_not (a := w ∈ _), ← forall_inertiaGroup_le_fixingSubgroup_iff E w, hfix] at hw
    push Not at hw
    obtain ⟨Q', hQ', hQ'w, hle⟩ := hw
    exact hram w Q' hQ' hQ'w hle hwv
  -- It suffices that `σ` fixes `E`, which is clear if `E = ℚ`. Otherwise `E` is quadratic.
  rw [← ε.mem_ker, ← hfix]
  have hidx : ε.ker.index ≤ 2 := by
    rw [Subgroup.index_ker, ← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _
  have hdeg : Module.finrank ℚ E ≤ 2 := (finrank_fixedField_of_isOpen hε).trans_le hidx
  rcases hdeg.lt_or_eq with hlt | h2
  · have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
    have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.1 (by omega)
    rw [hE, fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  -- Write `E = ℚ(θ)` with `θ² = d` squarefree; then `q ∤ d`, as `q` is unramified in `E`, and
  -- `d` is a square modulo `q`, as `q ≡ 1` modulo every prime ramified in `E`.
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top h2
  have hq2 : ¬ (q : ℤ) ∣ 2 := fun h ↦ by
    have := hqp.two_le
    have := Int.le_of_dvd two_pos h
    omega
  rw [Chebotarev.mem_ramifiedPrimes_rat_iff, hv, NumberField.mem_ramifiedPrimes_iff, not_and,
    not_not] at hvE
  refine mem_fixingSubgroup_of_isArithFrobAtIntegralPrime_of_isSquare
    (NumberField.coe_gen_sq hmin) hgen hv (by omega)
    ((Multiquadratic.isUnramifiedIn_iff_not_dvd_of_not_dvd_two hmin hgen hsf
      (Nat.prime_iff_prime_int.1 hqp) hq2).1 (hvE hqp))
    (Multiquadratic.isSquare_intCast_zmod_of_forall_mem_ramifiedPrimes hmin hgen hsf hq
      fun s hs _ ↦ ?_) hQv hσ
  obtain ⟨w, rfl⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ)
    (NumberField.prime_of_mem_ramifiedPrimes hs)
  exact hramE w ((Chebotarev.mem_ramifiedPrimes_rat_iff w).2 hs)

end TauCeti.GaloisRep
