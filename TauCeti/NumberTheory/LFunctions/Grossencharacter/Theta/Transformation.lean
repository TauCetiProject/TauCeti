/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.GaussSum
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice

/-!
# The theta transformation of Hecke's twisted theta series

Let `χ` be a presentation of an algebraic Hecke character of a number field `K`, with finite
conductor `𝔣`, residue character `χ_f` on `𝓞 K ⧸ 𝔣` (that of the primitive presentation),
harmonic polynomial `N(x ^ p)` of degree `Tr p` and theta constant `ε(χ)`. For an integral ideal
`𝔞` prime to `𝔣`, Hecke's twisted theta series is

`θ_χ(𝔞, y) = ε(χ) + ∑_{a ∈ 𝔞} χ_f(a) N(a ^ p) exp(-π ∑_w y_w |a_w|²)`.

This file proves its transformation law under `y ↦ y⁻¹`, with Gauss sums as coefficients:

`θ_χ(𝔞, y) = covol(σ(𝔞𝔣))⁻¹ (-i) ^ Tr p N(y) ^ (-1/2) ∏_w y_w ^ (-P_w)`
`    * ∑_{z ∈ (𝔞𝔣)^∨} τ(χ, α z) N((T σ z) ^ p) exp(-π ∑_w y_w⁻¹ |(T σ z)_w|²)`,

where `(𝔞𝔣)^∨ = (𝔞𝔣𝔡)⁻¹` is the trace dual, `T = traceToEuclidean K` carries it onto the Euclidean
dual of the lattice `σ(𝔞𝔣)`, `τ(χ, ·)` is the Gauss sum of the residue character
(`TauCeti.LFunctions.Grossencharacter.gaussSum`), and `α ∈ 𝔞` is any element with `α ≡ 1 mod 𝔣`,
which exists because `𝔞` is prime to `𝔣`.

The proof is Hecke's. The constant `ε(χ)` is the residue character at the class of `0` times the
harmonic polynomial at `0` (`heckeEpsilon_eq_residueCharacter_zero_mul_harmonicFactor_zero`), so
the twisted series is the sum of `χ_f(a mod 𝔣) N(a ^ p) exp(-π ∑_w y_w |a_w|²)` over all `a ∈ 𝔞`,
the element `0` included. As `𝔞` is prime to `𝔣`, the map `(r, ℓ) ↦ α r + ℓ` is a bijection from
`(𝓞 K ⧸ 𝔣) × 𝔞𝔣` onto `𝔞`, and on the coset of `r` the residue character is constant, equal to
`χ_f(r)`. Poisson summation over the shifted lattice `σ(α r) + σ(𝔞𝔣)` with Hecke's Fourier
eigenfunction lemma puts the Euclidean dual lattice on the other side with the phases
`exp(2πi ⟨σ(α r), T σ z⟩) = exp(2πi Tr(α r z))`, and the sum over `r` of `χ_f(r)` times these phases
is the Gauss sum `τ(χ, α z)`.

## Main results

* `heckeEpsilon_eq_residueCharacter_zero_mul_harmonicFactor_zero`: `ε(χ) = χ_f(0 mod 𝔣) N(0 ^ p)`.
* `heckeTheta_eq_tsum_gaussSum`: the theta transformation.

All names are in the namespace `TauCeti.LFunctions.Grossencharacter`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen.
  Zweite Mitteilung*, Math. Z. 6 (1920), §5.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§6–8.
-/

public section
noncomputable section

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding
open scoped NumberField nonZeroDivisors Real

attribute [local instance] Fintype.ofFinite

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### The theta constant -/

/-- **The theta constant is the residue character at `0` times the harmonic polynomial at `0`**:
`ε(χ) = χ_f(0 mod 𝔣) N(0 ^ p)`. The class of `0` is a unit of `𝓞 K ⧸ 𝔣` exactly when `𝔣 = 𝓞 K`,
and the polynomial is nonzero at `0` exactly when it is constant. -/
theorem heckeEpsilon_eq_residueCharacter_zero_mul_harmonicFactor_zero
    (χ : Grossencharacter K 𝔪) :
    χ.heckeEpsilon = χ.primitive.residueCharacter 0 * χ.harmonicFactor 0 := by
  rw [heckeEpsilon_def, harmonicFactor_zero_right]
  by_cases h : χ.conductor.finitePart = ⊤
  · have : Subsingleton (𝓞 K ⧸ χ.conductor.finitePart) := Ideal.Quotient.subsingleton_iff.mpr h
    rw [Subsingleton.elim (0 : 𝓞 K ⧸ χ.conductor.finitePart) 1, map_one, one_mul]
    simp_all
  · have : Nontrivial (𝓞 K ⧸ χ.conductor.finitePart) := Ideal.Quotient.nontrivial_iff.mpr h
    rw [MulChar.map_nonunit _ not_isUnit_zero, zero_mul]
    simp_all

open scoped Classical in
/-- On an algebraic integer `a`, the coefficient of the twisted theta series, completed by the
theta constant at `a = 0`, is the residue character of `a` times the harmonic polynomial. -/
private theorem finiteCharacterField_mul_harmonicFactor_add_ite (χ : Grossencharacter K 𝔪)
    (a : 𝓞 K) :
    χ.primitive.finiteCharacterField (algebraMap (𝓞 K) K a) *
        χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K a)) +
      (if a = 0 then χ.heckeEpsilon else 0) =
      χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart a) *
        χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K a)) := by
  by_cases ha : a = 0
  · subst ha
    rw [heckeEpsilon_eq_residueCharacter_zero_mul_harmonicFactor_zero]
    simp
  · rw [ite_eq_right ha, add_zero, finiteCharacterField_algebraMap,
      χ.primitive.finiteCharacter_eq_residueCharacter ha]

/-! ### The cosets of `𝔞𝔣` in `𝔞` -/

section Transformation

variable (χ : Grossencharacter K 𝔪) {𝔞 F : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
  (hI : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≤ 1)
  (hF : (F : FractionalIdeal (𝓞 K)⁰ K) = 𝔞 * χ.conductor.finitePart)
  {α : 𝓞 K} (hα : algebraMap (𝓞 K) K α ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K))
  (hα₁ : α - 1 ∈ χ.conductor.finitePart)

/-- A chosen representative in `𝓞 K` of each residue class modulo the finite conductor. -/
private def residueRep : 𝓞 K ⧸ χ.conductor.finitePart → 𝓞 K :=
  Function.surjInv Ideal.Quotient.mk_surjective

private theorem mk_residueRep (r : 𝓞 K ⧸ χ.conductor.finitePart) :
    Ideal.Quotient.mk χ.conductor.finitePart (residueRep χ r) = r :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective r

include hF in
private theorem mem_of_mem_mul {x : K} (hx : x ∈ (F : FractionalIdeal (𝓞 K)⁰ K)) :
    x ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [hF] at hx
  exact mul_le_of_le_one_right' FractionalIdeal.coeIdeal_le_one hx

include hI hF in
private theorem exists_mem_finitePart_of_mem_mul {x : K}
    (hx : x ∈ (F : FractionalIdeal (𝓞 K)⁰ K)) :
    ∃ x' ∈ χ.conductor.finitePart, algebraMap (𝓞 K) K x' = x := by
  rw [hF] at hx
  exact (FractionalIdeal.mem_coeIdeal _).mp (mul_le_of_le_one_left' hI hx)

include hα in
/-- The shift `α r` of a residue class lies in `𝔞`. -/
private theorem algebraMap_mul_residueRep_mem (r : 𝓞 K ⧸ χ.conductor.finitePart) :
    algebraMap (𝓞 K) K (α * residueRep χ r) ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [map_mul, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hα

include hF hα hα₁ in
private theorem mem_mul_of_mem {x' : 𝓞 K}
    (hx : algebraMap (𝓞 K) K x' ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K))
    (hx' : x' ∈ χ.conductor.finitePart) :
    algebraMap (𝓞 K) K x' ∈ (F : FractionalIdeal (𝓞 K)⁰ K) := by
  -- `x' = α x' + x' (1 - α)`, with `α ∈ 𝔞`, `x' ∈ 𝔣` and `x' ∈ 𝔞`, `1 - α ∈ 𝔣`.
  have h1α : 1 - α ∈ χ.conductor.finitePart := by
    rw [← neg_sub]
    exact neg_mem hα₁
  have hsplit : algebraMap (𝓞 K) K x' = algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K x' +
      algebraMap (𝓞 K) K x' * algebraMap (𝓞 K) K (1 - α) := by
    rw [map_sub, map_one]
    ring
  rw [hF, hsplit]
  exact FractionalIdeal.mem_coeToSubmodule.mp (Submodule.add_mem _
    (FractionalIdeal.mem_coeToSubmodule.mpr
      (FractionalIdeal.mul_mem_mul hα (FractionalIdeal.mem_coeIdeal_of_mem _ hx')))
    (FractionalIdeal.mem_coeToSubmodule.mpr
      (FractionalIdeal.mul_mem_mul hx (FractionalIdeal.mem_coeIdeal_of_mem _ h1α))))

include hF hα in
private theorem cosetMap_mem (r : 𝓞 K ⧸ χ.conductor.finitePart)
    (ℓ : (F : Submodule (𝓞 K) K)) :
    algebraMap (𝓞 K) K (α * residueRep χ r) + ℓ ∈ (𝔞 : Submodule (𝓞 K) K) := by
  exact Submodule.add_mem _ (algebraMap_mul_residueRep_mem χ hα r)
    (mem_of_mem_mul χ hF ℓ.property)

/-- The map `(r, ℓ) ↦ α r + ℓ` from `(𝓞 K ⧸ 𝔣) × 𝔞𝔣` to `𝔞`. -/
private def cosetMap (p : (𝓞 K ⧸ χ.conductor.finitePart) × (F : Submodule (𝓞 K) K)) :
    (𝔞 : Submodule (𝓞 K) K) :=
  ⟨algebraMap (𝓞 K) K (α * residueRep χ p.1) + p.2, cosetMap_mem χ hF hα p.1 p.2⟩

include hα₁ in
/-- The residue class of `α r + ℓ` modulo `𝔣` is `r`, read on an integer representing `ℓ`. -/
private theorem mk_mul_residueRep_add {r : 𝓞 K ⧸ χ.conductor.finitePart} {ℓ' : 𝓞 K}
    (hℓ' : ℓ' ∈ χ.conductor.finitePart) :
    Ideal.Quotient.mk χ.conductor.finitePart (α * residueRep χ r + ℓ') = r := by
  have hα' : Ideal.Quotient.mk χ.conductor.finitePart α = 1 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact hα₁
  rw [map_add, map_mul, hα', one_mul, mk_residueRep, Ideal.Quotient.eq_zero_iff_mem.mpr hℓ',
    add_zero]

include hI hα₁ in
private theorem cosetMap_injective : Function.Injective (cosetMap χ hF hα) := by
  rintro ⟨r, ℓ⟩ ⟨r', ℓ'⟩ h
  have hK : algebraMap (𝓞 K) K (α * residueRep χ r) + ℓ =
      algebraMap (𝓞 K) K (α * residueRep χ r') + ℓ' := congrArg Subtype.val h
  obtain ⟨m, hm, hmℓ⟩ := exists_mem_finitePart_of_mem_mul χ hI hF ℓ.property
  obtain ⟨m', hm', hmℓ'⟩ := exists_mem_finitePart_of_mem_mul χ hI hF ℓ'.property
  have hint : α * residueRep χ r + m = α * residueRep χ r' + m' := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_add, map_add, hmℓ, hmℓ', hK]
  have hr : r = r' := by
    rw [← mk_mul_residueRep_add χ hα₁ (r := r) hm, ← mk_mul_residueRep_add χ hα₁ (r := r') hm',
      hint]
  subst hr
  exact Prod.ext rfl (Subtype.ext (add_left_cancel hK))

include hI hα₁ in
private theorem cosetMap_surjective : Function.Surjective (cosetMap χ hF hα) := by
  rintro ⟨a, ha⟩
  obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp (hI ha)
  let r := Ideal.Quotient.mk χ.conductor.finitePart a'
  have hr : Ideal.Quotient.mk χ.conductor.finitePart (α * residueRep χ r) = r := by
    simpa using mk_mul_residueRep_add χ hα₁ (r := r) (zero_mem _)
  have hdiff : a' - α * residueRep χ r ∈ χ.conductor.finitePart :=
    Ideal.Quotient.eq.mp hr.symm
  have hmem : algebraMap (𝓞 K) K (a' - α * residueRep χ r) ∈
      (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [map_sub]
    exact FractionalIdeal.mem_coeToSubmodule.mp (Submodule.sub_mem _ ha
      (FractionalIdeal.mem_coeToSubmodule.mpr (algebraMap_mul_residueRep_mem χ hα r)))
  refine ⟨(r, ⟨_, mem_mul_of_mem χ hF hα hα₁ hmem hdiff⟩), Subtype.ext ?_⟩
  simp [cosetMap]

/-- The bijection `(r, ℓ) ↦ α r + ℓ` from `(𝓞 K ⧸ 𝔣) × 𝔞𝔣` onto `𝔞`. -/
private def cosetEquiv :
    (𝓞 K ⧸ χ.conductor.finitePart) × (F : Submodule (𝓞 K) K) ≃ (𝔞 : Submodule (𝓞 K) K) :=
  Equiv.ofBijective (cosetMap χ hF hα)
    ⟨cosetMap_injective χ hI hF hα hα₁, cosetMap_surjective χ hI hF hα hα₁⟩

private theorem coe_cosetEquiv (p : (𝓞 K ⧸ χ.conductor.finitePart) × (F : Submodule (𝓞 K) K)) :
    (cosetEquiv χ hI hF hα hα₁ p : K) = algebraMap (𝓞 K) K (α * residueRep χ p.1) + p.2 :=
  (rfl)

/-! ### The theta transformation -/

open scoped Classical in
/-- Pointwise on the cosets, the term of the twisted theta series, completed by the theta constant
at `0`, is the residue character of the coset times the harmonic Gaussian. -/
private theorem term_cosetEquiv_add_ite (y : realSpace K)
    (p : (𝓞 K ⧸ χ.conductor.finitePart) × (F : Submodule (𝓞 K) K)) :
    χ.primitive.finiteCharacterField (cosetEquiv χ hI hF hα hα₁ p) *
        χ.harmonicFactor (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) *
        archGaussian y (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) +
      (if p = (cosetEquiv χ hI hF hα hα₁).symm 0 then χ.heckeEpsilon else 0) =
      χ.primitive.residueCharacter p.1 *
        χ.harmonicFactor (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) *
        archGaussian y (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) := by
  set e := cosetEquiv χ hI hF hα hα₁
  obtain ⟨m, hm, hmℓ⟩ := exists_mem_finitePart_of_mem_mul χ hI hF p.2.property
  have he : (e p : K) = algebraMap (𝓞 K) K (α * residueRep χ p.1 + m) := by
    rw [coe_cosetEquiv, map_add, hmℓ]
  have hz : p = e.symm 0 ↔ α * residueRep χ p.1 + m = 0 := by
    rw [Equiv.eq_symm_apply, ← Subtype.coe_inj, he, Submodule.coe_zero,
      map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
  have key := finiteCharacterField_mul_harmonicFactor_add_ite χ (α * residueRep χ p.1 + m)
  rw [mk_mul_residueRep_add χ hα₁ hm, ← he] at key
  rw [← key, add_mul, if_congr hz rfl rfl]
  congr 1
  by_cases h0 : α * residueRep χ p.1 + m = 0
  · have hp0 : (e p : K) = 0 := by rw [he, h0, map_zero]
    rw [hp0, map_zero, archGaussian_zero, mul_one]
  · simp [h0]

/-- On an integral ideal `𝔞` prime to `𝔣`, the twisted theta series is the sum over the cosets
`α r + 𝔞𝔣` of the residue character of `r` times the harmonic Gaussian. -/
private theorem heckeTheta_eq_tsum_cosetEquiv {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta 𝔞 y = ∑' p, χ.primitive.residueCharacter p.1 *
      χ.harmonicFactor (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) *
      archGaussian y (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) := by
  classical
  set e := cosetEquiv χ hI hF hα hα₁
  have hf : Summable fun p ↦ χ.primitive.finiteCharacterField (e p) *
      χ.harmonicFactor (mixedEmbedding K (e p)) * archGaussian y (mixedEmbedding K (e p)) :=
    e.summable_iff.mpr (χ.summable_finiteCharacterField_mul_harmonicFactor_mul_archGaussian 𝔞 hy)
  rw [heckeTheta_def, ← e.tsum_eq, ← tsum_congr (term_cosetEquiv_add_ite χ hI hF hα hα₁ y),
    hf.tsum_add (hasSum_ite_eq _ _).summable, tsum_ite_eq, add_comm]

open scoped Classical in
/-- Poisson summation over the coset `α r + 𝔞𝔣`: Hecke's Fourier eigenfunction lemma puts the
Euclidean dual of `σ(𝔞𝔣)` on the other side, with the phases of the shift `σ(α r)`. -/
private theorem tsum_cosetEquiv_eq_mixedDual (y : realSpace K)
    (r : 𝓞 K ⧸ χ.conductor.finitePart) :
    ∑' ℓ : (F : Submodule (𝓞 K) K), χ.primitive.residueCharacter r *
        χ.harmonicFactor (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ (r, ℓ))) *
        archGaussian y (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ (r, ℓ))) =
      χ.primitive.residueCharacter r * ((ZLattice.covolume (idealLattice K F) : ℂ)⁻¹ *
        (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' m : mixedDual K (idealLattice K F), χ.harmonicFactor m * archGaussian y⁻¹ m *
          cexp (2 * π * I *
            mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r))) m)) := by
  rw [← χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual, ← tsum_mul_left]
  refine ((idealLatticeEquiv F).tsum_eq (fun x : idealLattice K F ↦
    χ.primitive.residueCharacter r *
      (χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r)) + x) *
        archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r)) + x)))).symm ▸
    tsum_congr fun ℓ ↦ ?_
  rw [coe_idealLatticeEquiv, coe_cosetEquiv, map_add, mul_assoc]

/-- The phases of the shifts `σ(α r)` against `T σ z`, summed against the residue character, form
the Gauss sum at `α z`. -/
private theorem sum_residueCharacter_mul_cexp {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (z : (J : Submodule (𝓞 K) K))
    (hz : algebraMap (𝓞 K) K α * z ∈ (FractionalIdeal.dual ℤ ℚ
      (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    ∑ r, χ.primitive.residueCharacter r * cexp (2 * π * I *
        mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r)))
          (traceToEuclidean K (mixedEmbedding K z))) =
      χ.primitive.gaussSum ⟨_, hz⟩ := by
  rw [gaussSum_def, _root_.gaussSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have htr := Ideal.traceAddChar_mk χ.conductor.finitePart ⟨_, hz⟩ (residueRep χ r)
  rw [mk_residueRep] at htr
  have hmul : ((⟨_, hz⟩ : (FractionalIdeal.dual ℤ ℚ
      (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K) *
        algebraMap (𝓞 K) K (residueRep χ r) =
      algebraMap (𝓞 K) K (α * residueRep χ r) * z := by
    rw [Submodule.coe_mk, map_mul]
    ring
  rw [htr, numberFieldTraceChar_apply, Real.fourierChar_apply,
    mixedInner_mixedEmbedding_traceToEuclidean, hmul]
  congr 2
  push_cast
  ring

include hF hα in
open scoped Classical in
/-- Summed against the residue character, the dual sums of the cosets combine into one sum over
the trace dual `J = (𝔞𝔣)^∨`, with the Gauss sums `τ(χ, α z)` as coefficients. -/
private theorem sum_residueCharacter_mul_tsum_mixedDual {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ (F : FractionalIdeal (𝓞 K)⁰ K))
    {y : realSpace K} (hy : ∀ w, 0 < y w) (c : ℂ) :
    ∑ r, χ.primitive.residueCharacter r *
        (c * ∑' m : mixedDual K (idealLattice K F), χ.harmonicFactor m * archGaussian y⁻¹ m *
          cexp (2 * π * I *
            mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r))) m)) =
      c * ∑' z : (J : Submodule (𝓞 K) K),
        χ.primitive.gaussSum ⟨algebraMap (𝓞 K) K α * z, FractionalIdeal.mem_coeToSubmodule.mpr
          (FractionalIdeal.mul_mem_dual_of_mem_dual_mul hα
            (hF ▸ hJ ▸ FractionalIdeal.mem_coeToSubmodule.mp z.property))⟩ *
        χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K z)) *
        archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K z)) := by
  -- Exchange the finite sum over the residue classes with the sum over the dual lattice.
  have hc (t : ℝ) : ‖cexp (2 * π * I * t)‖ = 1 := by
    rw [show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hT : Summable fun m : mixedDual K (idealLattice K F) ↦
      χ.harmonicFactor m * archGaussian y⁻¹ m :=
    χ.summable_harmonicFactor_mul_archGaussian _ y⁻¹ fun w ↦ inv_pos.mpr (hy w)
  have hsum (r : 𝓞 K ⧸ χ.conductor.finitePart) :
      Summable fun m : mixedDual K (idealLattice K F) ↦ χ.primitive.residueCharacter r *
        (χ.harmonicFactor m * archGaussian y⁻¹ m * cexp (2 * π * I *
          mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * residueRep χ r))) m)) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded hT.norm fun m ↦ ?_)
    rw [norm_mul (χ.harmonicFactor m * archGaussian y⁻¹ m), hc, mul_one]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
  congr 1
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun r _ ↦ hsum r]
  -- Reindex the Euclidean dual lattice by the trace dual and recognise the Gauss sums.
  let eJ := (idealLatticeEquiv J).trans (idealLatticeEquivMixedDual hJ)
  have heJ (z : (J : Submodule (𝓞 K) K)) :
      (eJ z : mixedSpace K) = traceToEuclidean K (mixedEmbedding K z) := by
    simp [eJ]
  refine (eJ.tsum_eq _).symm.trans (tsum_congr fun z ↦ ?_)
  rw [heJ, ← sum_residueCharacter_mul_cexp χ z (FractionalIdeal.mem_coeToSubmodule.mpr
    (FractionalIdeal.mul_mem_dual_of_mem_dual_mul hα
      (hF ▸ hJ ▸ FractionalIdeal.mem_coeToSubmodule.mp z.property))), Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

include hI hα₁ in
open scoped Classical in
/-- **The theta transformation of Hecke's twisted theta series** (Hecke; Neukirch VII §§7–8, at
`z = i y`). Let `𝔞` be an integral ideal, `𝔣` the finite conductor of `χ`, `α ∈ 𝔞` with
`α ≡ 1 mod 𝔣` (so that `𝔞` is prime to `𝔣`), `F = 𝔞𝔣` and `J = F^∨` its trace dual. For every
positive parameter `y`,

`θ_χ(𝔞, y) = covol(σ(𝔞𝔣))⁻¹ (-i) ^ Tr p N(y) ^ (-1/2) ∏_w y_w ^ (-P_w)`
`    * ∑_{z ∈ (𝔞𝔣)^∨} τ(χ, α z) N((T σ z) ^ p) exp(-π ∑_w y_w⁻¹ |(T σ z)_w|²)`,

with `τ(χ, ·)` the Gauss sum of the residue character of `χ` modulo `𝔣`
(`TauCeti.LFunctions.Grossencharacter.gaussSum`), and `T = traceToEuclidean K`, which carries the
trace dual `σ((𝔞𝔣)^∨)` onto the Euclidean dual of `σ(𝔞𝔣)`. The theta constant `ε(χ)` of the left
side is absorbed: it is the term `a = 0` of the sum of the residue character over `𝔞`. -/
theorem heckeTheta_eq_tsum_gaussSum {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ (F : FractionalIdeal (𝓞 K)⁰ K))
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta 𝔞 y =
      (ZLattice.covolume (idealLattice K F) : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' z : (J : Submodule (𝓞 K) K),
          χ.primitive.gaussSum ⟨algebraMap (𝓞 K) K α * z, FractionalIdeal.mem_coeToSubmodule.mpr
            (FractionalIdeal.mul_mem_dual_of_mem_dual_mul hα
              (hF ▸ hJ ▸ FractionalIdeal.mem_coeToSubmodule.mp z.property))⟩ *
          χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K z)) *
          archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K z)) := by
  -- Split the sum over `𝔞` into the cosets of `𝔞𝔣` and apply Poisson summation on each coset.
  have hg : Summable fun p ↦ χ.primitive.residueCharacter p.1 *
      χ.harmonicFactor (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) *
        archGaussian y (mixedEmbedding K (cosetEquiv χ hI hF hα hα₁ p)) :=
    (((cosetEquiv χ hI hF hα hα₁).summable_iff.mpr
      (χ.summable_finiteCharacterField_mul_harmonicFactor_mul_archGaussian 𝔞 hy)).add
        (hasSum_ite_eq ((cosetEquiv χ hI hF hα hα₁).symm 0) χ.heckeEpsilon).summable).congr
      (term_cosetEquiv_add_ite χ hI hF hα hα₁ y)
  rw [heckeTheta_eq_tsum_cosetEquiv χ hI hF hα hα₁ hy, hg.tsum_prod, tsum_fintype]
  simp_rw [tsum_cosetEquiv_eq_mixedDual χ hI hF hα hα₁ y]
  exact sum_residueCharacter_mul_tsum_mixedDual χ hF hα hJ hy _

end Transformation

end TauCeti.LFunctions.Grossencharacter
