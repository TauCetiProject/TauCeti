/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.InformationTheory.SecretSharing
import TauCeti.InformationTheory.Coding.ReedSolomon
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Shamir's threshold scheme

For a semiring `F`, a secret `s : F` and coefficients `a : Fin t → F`, Shamir's polynomial is
`shamirPoly s a = s + ∑_{j < t} a_j X^(j+1)`, a polynomial of degree less than `t + 1` with
constant term `s`. For a finite field `F`, evaluation points `α : P → F` and `t : ℕ`, Shamir's
scheme `shamirScheme F α t` draws the coefficients `a : Fin t → F` uniformly at random and gives
party `i` the value of `shamirPoly s a` at `α i`.

If the points are distinct and nonzero, the scheme realizes the family of sets of more than `t`
parties. Only the number of distinct points of a set of parties matters:

* on a set `B` of parties with more than `t` distinct points, Shamir's polynomial is the Lagrange
  interpolant of the shares on these points, so its value at `0` recovers the secret;
* on a set `T` of parties with nonzero points, at most `t` of them distinct, the random part
  `a ↦ (∑_j a_j α_i^(j+1))_{i ∈ T}` of the shares takes every constant value (a generalized
  Reed–Solomon code of length at most `t` is the whole space). A translation of the random
  strings then carries the share vectors of one secret to those of another, and the uniform law
  does not see the translation;
* on a set `T` of at most `t` parties with distinct nonzero points, the random part is a
  surjective linear map onto `T → F`, so every share vector of `T` arises from exactly
  `#F ^ (t - #T)` random strings, whatever the secret.

Over a finite field with `q` elements, distinct nonzero points exist for at most `q - 1` parties:
this is `Nat.card_lt_card_of_injective_of_notMem` with the missed point `0`.

## Main definitions

* `TauCeti.shamirPoly s a`: the polynomial `s + ∑_{j < t} a_j X^(j+1)`.
* `TauCeti.shamirScheme F α t`: Shamir's scheme with `t` uniform random coefficients and
  evaluation points `α`.

## Main statements

* `TauCeti.eval_zero_interpolate_eq_of_eval_shamirPoly_eq`: on more than `t` distinct nodes, the
  Lagrange interpolant of the values of `shamirPoly s a` takes the value `s` at `0`.
* `TauCeti.isCorrectOn_shamirScheme`: the scheme is correct on every set of parties with more
  than `t` distinct points.
* `TauCeti.isPrivateOn_shamirScheme`: the scheme is perfectly private on every set of parties with
  nonzero points, at most `t` of them distinct.
* `TauCeti.natCard_setOfPred_sharesOn_shamirScheme`: for `#T ≤ t` and points distinct and nonzero
  on `T`, every share vector of `T` arises from exactly `#F ^ (t - #T)` random strings.
* `TauCeti.realizes_shamirScheme`: with distinct nonzero points, the scheme realizes the family
  of sets of more than `t` parties.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011), LNCS 6639;
  numbering of the author's copy: Section 3.1, pp. 7-8 (Shamir's scheme, with threshold `t + 1`).
-/

open Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal

public section

namespace TauCeti

/-! ### Shamir's polynomial -/

section Poly

variable {R : Type*} [Semiring R] {t : ℕ}

/-- Shamir's polynomial `s + ∑_{j < t} a_j X^(j+1)` for the secret `s` and the coefficients
`a`. -/
noncomputable def shamirPoly (s : R) (a : Fin t → R) : R[X] :=
  C s + ∑ j : Fin t, C (a j) * X ^ ((j : ℕ) + 1)

/-- Unfolding lemma for `shamirPoly`. -/
theorem shamirPoly_def (s : R) (a : Fin t → R) :
    shamirPoly s a = C s + ∑ j : Fin t, C (a j) * X ^ ((j : ℕ) + 1) :=
  (rfl)

/-- The constant coefficient of Shamir's polynomial is the secret. -/
@[simp]
theorem coeff_shamirPoly_zero (s : R) (a : Fin t → R) : (shamirPoly s a).coeff 0 = s := by
  simp [shamirPoly_def]

/-- The coefficient of `X ^ (j + 1)` in Shamir's polynomial is `a j`. -/
@[simp]
theorem coeff_shamirPoly_succ (s : R) (a : Fin t → R) (j : Fin t) :
    (shamirPoly s a).coeff ((j : ℕ) + 1) = a j := by
  simp [shamirPoly_def, Fin.val_inj]

/-- Shamir's polynomial is `C s + X * q`, where `q` is the polynomial of degree less than `t`
with coefficients `a`. -/
theorem shamirPoly_eq_C_add_X_mul (s : R) (a : Fin t → R) :
    shamirPoly s a = C s + X * ((degreeLTEquiv R t).symm a : R[X]) := by
  rw [shamirPoly_def, coe_degreeLTEquiv_symm_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, X_mul, mul_assoc, ← pow_succ']

/-- Shamir's polynomial has degree less than `t + 1`. -/
theorem shamirPoly_mem_degreeLT (s : R) (a : Fin t → R) : shamirPoly s a ∈ degreeLT R (t + 1) := by
  rw [shamirPoly_eq_C_add_X_mul]
  refine add_mem (mem_degreeLT.2 ?_) ?_
  · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos t)
  · exact mul_mem_degreeLT_of_natDegree_le natDegree_X_le
      (by simpa using Submodule.coe_mem ((degreeLTEquiv R t).symm a))

/-- The value of Shamir's polynomial at `x` is `s + ∑_j a_j x^(j+1)`. -/
@[simp]
theorem eval_shamirPoly (s : R) (a : Fin t → R) (x : R) :
    (shamirPoly s a).eval x = s + ∑ j : Fin t, a j * x ^ ((j : ℕ) + 1) := by
  simp only [shamirPoly_def, eval_add, eval_C, eval_finsetSum, eval_C_mul, eval_X_pow]

/-- The value of Shamir's polynomial at `0` is the secret. -/
theorem eval_zero_shamirPoly (s : R) (a : Fin t → R) : (shamirPoly s a).eval 0 = s := by
  simp

end Poly

/-! ### Shamir's scheme -/

variable {P F : Type*}

section Scheme

variable [Semiring F] [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Shamir's scheme with `t` random coefficients: the random strings are the coefficient vectors
`a : Fin t → F` with the uniform law, every share type is `F`, and party `i` receives the value
of `shamirPoly s a` at `α i`. It is an abbreviation, so that its random strings and its share
types are reducibly `Fin t → F` and `F`. -/
noncomputable abbrev shamirScheme (F : Type*) [Semiring F] [Finite F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (α : P → F) (t : ℕ) : DistributionScheme P F where
  Rand := Fin t → F
  law := uniformOn Set.univ
  Share _ := F
  share s a i := (shamirPoly s a).eval (α i)

variable {α : P → F} {t : ℕ}

/-- The law of the random strings of Shamir's scheme is uniform. -/
@[simp]
theorem shamirScheme_law : (shamirScheme F α t).law = uniformOn Set.univ :=
  (rfl)

/-- Party `i` receives the value of Shamir's polynomial at `α i`. -/
theorem shamirScheme_share (s : F) (a : Fin t → F) (i : P) :
    (shamirScheme F α t).share s a i = (shamirPoly s a).eval (α i) :=
  (rfl)

end Scheme

variable [Field F] [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] {α : P → F}
  {t : ℕ}

/-! ### Correctness -/

omit [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- **Reconstruction.** Let the values `r i` be those of Shamir's polynomial at nodes `v i`
distinct on a set `s` of more than `t` indices. Then the Lagrange interpolant of the values takes
the value `c` at `0`. -/
theorem eval_zero_interpolate_eq_of_eval_shamirPoly_eq {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v r : ι → F} (hv : Set.InjOn v s) (hs : t < #s) {c : F} {a : Fin t → F}
    (hr : ∀ i ∈ s, (shamirPoly c a).eval (v i) = r i) :
    (Lagrange.interpolate s v r).eval 0 = c := by
  have hdeg : (shamirPoly c a).degree < #s :=
    (mem_degreeLT.1 (shamirPoly_mem_degreeLT c a)).trans_le (by exact_mod_cast hs)
  rw [← Lagrange.eq_interpolate_of_eval_eq r hv hdeg hr, eval_zero_shamirPoly]

/-- Shamir's scheme is correct on every set `B` of parties with more than `t` distinct points: the
value at `0` of the Lagrange interpolant of the shares on the distinct nodes `α i`, `i ∈ B`, is
the secret. -/
theorem isCorrectOn_shamirScheme [DecidableEq F] {B : Finset P} (hB : t < #(B.image α)) :
    (shamirScheme F α t).IsCorrectOn B := by
  -- At a node `x` the reconstruction reads the share of some party of `B` with point `x`.
  refine DistributionScheme.isCorrectOn_iff.2 ⟨fun w => (Lagrange.interpolate (B.image α) id
    fun x => if h : ∃ i : B, α i = x then w h.choose else 0).eval 0,
    fun s => .of_forall fun a =>
      eval_zero_interpolate_eq_of_eval_shamirPoly_eq (a := a) (Set.injOn_id _) hB ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  have h : ∃ j : B, α j = α i := ⟨⟨i, hi⟩, rfl⟩
  rw [dite_eq_left h, DistributionScheme.sharesOn_apply, shamirScheme_share, h.choose_spec, id_eq]

/-! ### Privacy -/

/-- The random part of the shares of `T`: the coefficient vector `a` goes to the vector
`(α_i * q(α_i))_{i ∈ T}`, where `q` is the polynomial of degree less than `t` with coefficients
`a`. -/
private noncomputable def randomShares (α : P → F) (t : ℕ) (T : Finset P) :
    (Fin t → F) →ₗ[F] T → F :=
  grsEval (fun i : T => α i) (fun i : T => α i) ∘ₗ (degreeLT F t).subtype ∘ₗ
    (degreeLTEquiv F t).symm.toLinearMap

omit [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- The coordinate `i` of the random part is `α_i * q(α_i)`. -/
private theorem randomShares_apply (T : Finset P) (a : Fin t → F) (i : T) :
    randomShares α t T a i = α i * ((degreeLTEquiv F t).symm a : F[X]).eval (α i) := by
  simp [randomShares]

/-- The shares of `T` are the secret plus the random part. -/
private theorem sharesOn_shamirScheme (T : Finset P) (s : F) (a : Fin t → F) :
    (shamirScheme F α t).sharesOn T s a = (fun _ => s) + randomShares α t T a := by
  ext i
  rw [DistributionScheme.sharesOn_apply, shamirScheme_share, shamirPoly_eq_C_add_X_mul,
    Pi.add_apply, randomShares_apply, eval_add, eval_C, eval_mul, eval_X]

/-- The random strings giving the share vector `v` to `T` form a fibre of the random part. -/
private theorem setOfPred_sharesOn_eq_preimage (T : Finset P) (s : F) (v : T → F) :
    {a | (shamirScheme F α t).sharesOn T s a = v} =
      randomShares α t T ⁻¹' {v - fun _ => s} := by
  ext a
  simp [sharesOn_shamirScheme, eq_sub_iff_add_eq']

omit [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- On a set of at most `t` parties with distinct nonzero points, the random part of the shares
takes every value. -/
private theorem surjective_randomShares {T : Finset P} (hα : Set.InjOn α T)
    (hα₀ : ∀ i ∈ T, α i ≠ 0) (hT : #T ≤ t) : Function.Surjective (randomShares α t T) := by
  intro w
  have hinj : Function.Injective fun i : T => α i := fun i j h =>
    Subtype.ext (hα i.property j.property h)
  have hw : w ∈ grsCode (fun i : T => α i) (fun i : T => α i) t := by
    rw [grsCode_eq_top hinj (fun i => hα₀ i i.property) (by rwa [Fintype.card_coe])]
    exact Submodule.mem_top
  obtain ⟨p, hp, rfl⟩ := mem_grsCode_iff.1 hw
  exact ⟨degreeLTEquiv F t ⟨p, hp⟩, funext fun i => by simp [randomShares_apply]⟩

/-- **Privacy in counted form.** On a set `T` of at most `t` parties with distinct nonzero points,
every share vector of `T` arises from exactly `#F ^ (t - #T)` random strings, for every
secret. -/
theorem natCard_setOfPred_sharesOn_shamirScheme {T : Finset P} (hα : Set.InjOn α T)
    (hα₀ : ∀ i ∈ T, α i ≠ 0) (hT : #T ≤ t) (s : F) (v : T → F) :
    Nat.card {a | (shamirScheme F α t).sharesOn T s a = v} = Nat.card F ^ (t - #T) := by
  have hsurj := surjective_randomShares hα hα₀ hT
  -- The kernel of the random part has `#F ^ t / #F ^ #T` elements.
  have hker := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (randomShares α t T).toAddMonoidHom) hsurj
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := T),
    Fintype.card_coe, ← Nat.pow_sub_mul_pow _ hT] at hker
  rw [setOfPred_sharesOn_eq_preimage]
  exact (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective
    (f := (randomShares α t T).toAddMonoidHom) hsurj (v - fun _ => s))).trans
    (Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) hker)

omit [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- On a set `T` of parties with nonzero points, at most `t` of them distinct, the random part of
the shares takes every constant value. -/
private theorem exists_randomShares_eq_const [DecidableEq F] {T : Finset P}
    (hα₀ : ∀ i ∈ T, α i ≠ 0) (hT : #(T.image α) ≤ t) (c : F) :
    ∃ b, randomShares α t T b = fun _ => c := by
  -- The random part on `T` reads the random part on the distinct points `T.image α`.
  have hne : ∀ x ∈ T.image α, id x ≠ 0 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact hα₀ i hi
  obtain ⟨b, hb⟩ := surjective_randomShares (α := id) (Set.injOn_id _) hne hT fun _ => c
  refine ⟨b, funext fun i => ?_⟩
  simpa [randomShares_apply] using congrFun hb ⟨α i, mem_image_of_mem α i.property⟩

/-- Shamir's scheme is perfectly private on every set `T` of parties with nonzero points, at most
`t` of them distinct. -/
theorem isPrivateOn_shamirScheme [DecidableEq F] {T : Finset P} (hα₀ : ∀ i ∈ T, α i ≠ 0)
    (hT : #(T.image α) ≤ t) : (shamirScheme F α t).IsPrivateOn T := by
  refine DistributionScheme.isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  obtain ⟨b, hb⟩ := exists_randomShares_eq_const hα₀ hT (s₁ - s₂)
  -- The translation `a ↦ a - b` carries the random strings of `s₂` to those of `s₁`.
  have hset : {a | (shamirScheme F α t).sharesOn T s₂ a = v} =
      Equiv.subRight b ⁻¹' {a | (shamirScheme F α t).sharesOn T s₁ a = v} := by
    ext a
    have h : (fun _ => s₁) + randomShares α t T (a - b) = (fun _ => s₂) + randomShares α t T a := by
      ext i
      simp only [map_sub, hb, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.subRight_apply, sharesOn_shamirScheme, h]
  rw [hset, shamirScheme_law, (Equiv.measurePreserving_uniformOn_univ (Equiv.subRight b)
    (measurable_of_finite _)).measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]

/-- **Shamir's threshold scheme.** With distinct nonzero evaluation points, Shamir's scheme with
`t` random coefficients realizes the family of sets of more than `t` parties. -/
theorem realizes_shamirScheme (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (t : ℕ) :
    (shamirScheme F α t).Realizes {B | t < #B} := by
  classical
  refine DistributionScheme.realizes_iff.2 ⟨fun B hB => ?_, fun T hT => ?_⟩
  · exact isCorrectOn_shamirScheme (by rwa [card_image_of_injective _ hα])
  · exact isPrivateOn_shamirScheme (fun i _ => hα₀ i)
      (by rw [card_image_of_injective _ hα]; exact not_lt.1 hT)

end TauCeti
