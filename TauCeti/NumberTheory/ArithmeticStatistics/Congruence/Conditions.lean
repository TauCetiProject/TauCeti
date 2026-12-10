/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.Congruence.Weight

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Topology.Metrizable.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.NumberTheory.EulerProduct.ZetaTwo
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Congruence conditions on coefficient lattices

A function `φ : ℤⁿ → [0, 1]` is *defined by congruence conditions* when it is the Euler product
of local factors `φ_p : ℤ_pⁿ → [0, 1]`, one at each prime `p`, evaluated at the image of the
coefficient vector in `ℤ_pⁿ`, and each `φ_p` is locally constant off a closed null set. Given a
polynomial `f ∈ ℤ[x₁, …, xₙ]`, such as the discriminant of binary cubic or quartic forms in their
coefficients, the presentation is *acceptable* when, for all large `p`, `φ_p(x) = 1` whenever
`p² ∤ f(x)`. These are the weights of the squarefree sieves of Bhargava and Shankar, and the local
mass `∫ φ_p dμ_p` of each factor against the Haar probability `μ_p` on `ℤ_pⁿ` is the local factor
of the resulting density.

`TauCeti.CongruenceConditions n` is the specialization of `TauCeti.CongruenceWeight` to the
localization maps `TauCeti.padicCoeffLoc n : ℤⁿ → ℤ_pⁿ`. Condition (1) of the definition, the
convergence of the Euler product, holds for every presentation
(`TauCeti.CongruenceWeight.convergesTo_weight`), and condition (2) is
`TauCeti.CongruenceWeight.IsLocallyConstantAE`. Local masses are computed for every
translation-invariant probability measure on `ℤ_pⁿ` with a Borel σ-algebra, which is the
normalized additive Haar measure; no particular σ-algebra on `ℤ_[p]` is fixed.

## Main declarations

* `TauCeti.CongruenceConditions.sqDvdLocus f p`: the bad locus `{x ∈ ℤ_pⁿ : p² ∣ f(x)}`, a clopen
  set determined modulo `p²`.
* `TauCeti.CongruenceConditions.isAcceptable_sqDvdLocus_iff`: acceptability for `f` means that
  there is `p₀` with `φ_p(x) = 1` for every prime `p > p₀` and every `x` with `p² ∤ f(x)`.
* `TauCeti.CongruenceConditions.eventually_one_sub_localMass_le`: for an acceptable presentation
  and all but finitely many `p`, `1 - ∫ φ_p dμ_p ≤ μ_p{p² ∣ f}`.
* `TauCeti.CongruenceConditions.squarefreeConditions f`: the local conditions `p² ∤ f` at every
  prime; they cut out `{v ∈ ℤⁿ : f(v) squarefree}` (`family_squarefreeConditions`).
* `TauCeti.CongruenceConditions.squarefree f`: the presentation `φ_p = 1_{p² ∤ f}` of the
  characteristic function of `{v : f(v) squarefree}` (`weight_squarefree`); it is acceptable.
* `TauCeti.CongruenceConditions.residueConditions k A` and `ofResidues k A`: the local conditions,
  and the presentation, whose factor at `p` is the characteristic function of a set `A p` of
  residue classes modulo `p ^ k p`; the presentation is acceptable for every polynomial when only
  finitely many conditions are proper (`isAcceptable_ofResidues`).
* `TauCeti.CongruenceConditions.localMass_ofResidues`: the local mass of such a factor is
  `#(A p) / p ^ (k p * n)`.
* `TauCeti.CongruenceConditions.localMass_squarefree`: the local mass of the squarefree
  presentation is the proportion of residues modulo `p²` at which `f` does not vanish; for
  `f = x` it is `1 - 1/p²` (`localMass_squarefree_X`), whose product over the primes is `6/π²`
  (`hasProd_localMass_squarefree_X`).

Products of presentations are presentations, acceptable when both factors are
(`TauCeti.CongruenceWeight.IsAcceptable.mul`, `TauCeti.CongruenceWeight.IsLocallyConstantAE.mul`).

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §2.7
  (arXiv:1006.1002v3).
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. 193 (2013), §1, the definition before Theorem 7
  (arXiv:1005.0672v3).
-/

public section

open Filter MeasureTheory MvPolynomial Set
open scoped unitInterval

namespace TauCeti

variable {n : ℕ}

/-- The image of an integral coefficient vector in `ℤ_pⁿ`, the localization of `ℤⁿ` at the prime
`p`. -/
noncomputable def padicCoeffLoc (n : ℕ) (p : Nat.Primes) (v : Fin n → ℤ) : Fin n → ℤ_[p] :=
  fun i ↦ v i

/-- The coordinates of the localization are the casts of the integer coordinates. -/
@[simp] theorem padicCoeffLoc_apply (p : Nat.Primes) (v : Fin n → ℤ) (i : Fin n) :
    padicCoeffLoc n p v i = v i := (rfl)

/-- A presentation of a function `ℤⁿ → [0, 1]` by local factors `φ_p : ℤ_pⁿ → [0, 1]` at the
primes, evaluated along `TauCeti.padicCoeffLoc n`. Its global function is the Euler product
`TauCeti.CongruenceWeight.weight`, which always converges
(`TauCeti.CongruenceWeight.convergesTo_weight`). -/
abbrev CongruenceConditions (n : ℕ) := CongruenceWeight (padicCoeffLoc n)

namespace CongruenceConditions

section Locus

variable (f : MvPolynomial (Fin n) ℤ) (p : Nat.Primes)

/-- The bad locus `{x ∈ ℤ_pⁿ : p² ∣ f(x)}` of a polynomial with integer coefficients. -/
def sqDvdLocus : Set (Fin n → ℤ_[p]) := {x | (p : ℤ_[p]) ^ 2 ∣ aeval x f}

/-- Membership in the bad locus is divisibility of the value by `p²`. -/
@[simp] theorem mem_sqDvdLocus {x : Fin n → ℤ_[p]} :
    x ∈ sqDvdLocus f p ↔ (p : ℤ_[p]) ^ 2 ∣ aeval x f := (Iff.rfl)

/-- Divisibility of `f(x)` by `p²` depends only on `x` modulo `p²`. -/
theorem sqDvdLocus_eq_preimage :
    sqDvdLocus f p = (fun x i ↦ PadicInt.toZModPow 2 (x i)) ⁻¹' {a | aeval a f = 0} := by
  ext x
  rw [mem_sqDvdLocus, ← PadicInt.toZModPow_eq_zero_iff_dvd, mem_preimage, mem_ofPred_eq]
  exact iff_of_eq (congrArg (· = 0) (comp_aeval_apply x (PadicInt.toZModPow 2).toIntAlgHom f))

/-- The bad locus is open and closed, since it is a union of residue classes modulo `p²`. -/
theorem isClopen_sqDvdLocus : IsClopen (sqDvdLocus f p) := by
  rw [sqDvdLocus_eq_preimage]
  exact (isClopen_discrete _).preimage
    (continuous_pi fun i ↦ (PadicInt.continuous_toZModPow 2).comp (continuous_apply i))

/-- An integral vector lies in the bad locus at `p` exactly when `p²` divides `f(v)` in `ℤ`. -/
theorem padicCoeffLoc_mem_sqDvdLocus_iff (v : Fin n → ℤ) :
    padicCoeffLoc n p v ∈ sqDvdLocus f p ↔ (p : ℤ) ^ 2 ∣ eval v f := by
  have h : aeval (padicCoeffLoc n p v) f = ((eval v f : ℤ) : ℤ_[p]) := by
    have h := aeval_algebraMap_apply ℤ_[p] v f
    simp only [algebraMap_int_eq, eq_intCast] at h
    exact h
  rw [mem_sqDvdLocus, h, PadicInt.pow_p_dvd_int_iff]

end Locus

/-- **Acceptability.** A presentation is acceptable for `f` exactly when there is `p₀` such that
for every prime `p > p₀`, the factor at `p` is `1` at every `x ∈ ℤ_pⁿ` with `p² ∤ f(x)`. -/
theorem isAcceptable_sqDvdLocus_iff (w : CongruenceConditions n) (f : MvPolynomial (Fin n) ℤ) :
    w.IsAcceptable (sqDvdLocus f) ↔ ∃ p₀ : ℕ, ∀ p : Nat.Primes, p₀ < p →
      ∀ x : Fin n → ℤ_[p], ¬ (p : ℤ_[p]) ^ 2 ∣ aeval x f → w.factor p x = 1 := by
  rw [CongruenceWeight.isAcceptable_iff, eventually_cofinite]
  constructor
  · intro h
    obtain ⟨p₀, hp₀⟩ := (h.image ((↑) : Nat.Primes → ℕ)).bddAbove
    refine ⟨p₀, fun p hp ↦ ?_⟩
    by_contra hbad
    exact (hp₀ (mem_image_of_mem _ hbad)).not_gt hp
  · rintro ⟨p₀, hp₀⟩
    refine ((finite_le_nat p₀).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
    by_contra hle
    exact hp (hp₀ p (not_le.mp hle))

/-- **The tail of the local masses.** If a presentation is acceptable for `f` and locally constant
off closed null sets, then for all but finitely many primes `p`,
`1 - ∫ φ_p dμ_p ≤ μ_p{x : p² ∣ f(x)}` for the local probability measures `μ_p`. -/
theorem eventually_one_sub_localMass_le [∀ p : Nat.Primes, MeasurableSpace (Fin n → ℤ_[p])]
    [∀ p : Nat.Primes, OpensMeasurableSpace (Fin n → ℤ_[p])] {w : CongruenceConditions n}
    {f : MvPolynomial (Fin n) ℤ} (hw : w.IsAcceptable (sqDvdLocus f))
    (μ : (p : Nat.Primes) → Measure (Fin n → ℤ_[p])) [∀ p, IsProbabilityMeasure (μ p)]
    (hc : w.IsLocallyConstantAE μ) :
    ∀ᶠ p in cofinite, 1 - w.localMass p (μ p) ≤ (μ p).real (sqDvdLocus f p) :=
  hw.eventually_one_sub_localMass_le (fun p ↦ (isClopen_sqDvdLocus f p).isOpen.measurableSet) μ
    hc.aestronglyMeasurable

section Squarefree

variable (f : MvPolynomial (Fin n) ℤ)

/-- The local conditions `p² ∤ f` at every prime `p`. -/
def squarefreeConditions : LocalConditions (padicCoeffLoc n) := ⟨fun p ↦ (sqDvdLocus f p)ᶜ⟩

/-- The allowed set at `p` is the complement of the bad locus. -/
@[simp] theorem cond_squarefreeConditions (p : Nat.Primes) :
    (squarefreeConditions f).cond p = (sqDvdLocus f p)ᶜ := (rfl)

/-- The conditions `p² ∤ f` at every prime cut out the integral vectors at which `f` takes a
squarefree value. -/
@[simp] theorem family_squarefreeConditions :
    (squarefreeConditions f).family = {v | Squarefree (eval v f)} := by
  ext v
  simp only [LocalConditions.mem_family, cond_squarefreeConditions, mem_compl_iff,
    padicCoeffLoc_mem_sqDvdLocus_iff, mem_ofPred_eq, Int.squarefree_iff_prime_sq_not_dvd]
  exact ⟨fun h p hp ↦ h ⟨p, hp⟩, fun h p ↦ h p p.property⟩

/-- The presentation `φ_p = 1_{p² ∤ f}` of the characteristic function of the integral vectors
`v` at which `f(v)` is squarefree. -/
noncomputable def squarefree : CongruenceConditions n := (squarefreeConditions f).indicatorWeight

/-- The factor of the squarefree presentation at `p` is the indicator of `p² ∤ f`. -/
@[simp] theorem factor_squarefree (p : Nat.Primes) (x : Fin n → ℤ_[p]) :
    (squarefree f).factor p x = (sqDvdLocus f p)ᶜ.indicator 1 x := by
  rw [squarefree, LocalConditions.indicatorWeight_factor, cond_squarefreeConditions]

/-- The squarefree presentation converges to the characteristic function of
`{v ∈ ℤⁿ : f(v) squarefree}`. -/
theorem convergesTo_squarefree :
    (squarefree f).ConvergesTo ({v | Squarefree (eval v f)}.indicator 1) :=
  family_squarefreeConditions f ▸ (squarefreeConditions f).convergesTo_indicatorWeight

/-- The Euler product of the squarefree presentation is the characteristic function of
`{v ∈ ℤⁿ : f(v) squarefree}`. -/
@[simp] theorem weight_squarefree :
    (squarefree f).weight = {v | Squarefree (eval v f)}.indicator 1 :=
  (CongruenceWeight.convergesTo_iff_weight_eq _).mp (convergesTo_squarefree f)

/-- The squarefree presentation is acceptable for `f`, at every prime. -/
theorem isAcceptable_squarefree : (squarefree f).IsAcceptable (sqDvdLocus f) := by
  rw [squarefree, LocalConditions.indicatorWeight_isAcceptable_iff]
  exact Eventually.of_forall fun p ↦ (cond_squarefreeConditions f p).symm.subset

/-- The factors of the squarefree presentation are locally constant, for any local measures. -/
theorem isLocallyConstantAE_squarefree [∀ p : Nat.Primes, MeasurableSpace (Fin n → ℤ_[p])]
    (μ : (p : Nat.Primes) → Measure (Fin n → ℤ_[p])) : (squarefree f).IsLocallyConstantAE μ :=
  LocalConditions.indicatorWeight_isLocallyConstantAE_of_null_frontier _ fun p ↦ by
    rw [cond_squarefreeConditions, (isClopen_sqDvdLocus f p).compl.frontier_eq, measure_empty]

end Squarefree

section Residues

variable (k : Nat.Primes → ℕ) (A : (p : Nat.Primes) → Set (Fin n → ZMod ((p : ℕ) ^ k p)))

/-- The local conditions requiring the residues modulo `p ^ k p` to lie in `A p`, at every prime
`p`. When only finitely many `A p` are proper (`LocalConditions.FinitelyMany`), they define a set
by finitely many congruence conditions. -/
noncomputable def residueConditions : LocalConditions (padicCoeffLoc n) :=
  ⟨fun p ↦ (fun x i ↦ PadicInt.toZModPow (k p) (x i)) ⁻¹' A p⟩

/-- The allowed set at `p` is the preimage of `A p` under reduction modulo `p ^ k p`. -/
@[simp] theorem cond_residueConditions (p : Nat.Primes) :
    (residueConditions k A).cond p = (fun x i ↦ PadicInt.toZModPow (k p) (x i)) ⁻¹' A p := (rfl)

/-- The residue conditions cut out the integral vectors whose residues modulo `p ^ k p` lie in
`A p` for every prime `p`. -/
@[simp] theorem family_residueConditions : (residueConditions k A).family =
    {v | ∀ p : Nat.Primes, (fun i ↦ (v i : ZMod ((p : ℕ) ^ k p))) ∈ A p} := by
  ext v
  simp only [LocalConditions.mem_family, cond_residueConditions, mem_preimage, padicCoeffLoc_apply,
    map_intCast, mem_ofPred_eq]

/-- The residue conditions are open and closed. -/
theorem isClopen_cond_residueConditions (p : Nat.Primes) :
    IsClopen ((residueConditions k A).cond p) :=
  (isClopen_discrete (A p)).preimage
    (continuous_pi fun i ↦ (PadicInt.continuous_toZModPow (k p)).comp (continuous_apply i))

/-- The presentation whose factor at `p` is the characteristic function of the set `A p` of
residue classes modulo `p ^ k p`. -/
noncomputable def ofResidues : CongruenceConditions n := (residueConditions k A).indicatorWeight

/-- The factor at `p` of the residue presentation tests the residue class modulo `p ^ k p`. -/
@[simp] theorem factor_ofResidues (p : Nat.Primes) (x : Fin n → ℤ_[p]) :
    (ofResidues k A).factor p x =
      ((fun x i ↦ PadicInt.toZModPow (k p) (x i)) ⁻¹' A p).indicator 1 x := by
  rw [ofResidues, LocalConditions.indicatorWeight_factor, cond_residueConditions]

/-- The residue presentation converges to the characteristic function of the integral vectors
whose residues modulo `p ^ k p` lie in `A p` for every prime `p`. -/
theorem convergesTo_ofResidues : (ofResidues k A).ConvergesTo
    ({v | ∀ p : Nat.Primes, (fun i ↦ (v i : ZMod ((p : ℕ) ^ k p))) ∈ A p}.indicator 1) :=
  family_residueConditions k A ▸ (residueConditions k A).convergesTo_indicatorWeight

/-- The Euler product of the residue presentation is the characteristic function of the integral
vectors whose residues modulo `p ^ k p` lie in `A p` for every prime `p`. -/
@[simp] theorem weight_ofResidues : (ofResidues k A).weight =
    {v | ∀ p : Nat.Primes, (fun i ↦ (v i : ZMod ((p : ℕ) ^ k p))) ∈ A p}.indicator 1 :=
  (CongruenceWeight.convergesTo_iff_weight_eq _).mp (convergesTo_ofResidues k A)

/-- The factors of the residue presentation are locally constant, for any local measures. -/
theorem isLocallyConstantAE_ofResidues [∀ p : Nat.Primes, MeasurableSpace (Fin n → ℤ_[p])]
    (μ : (p : Nat.Primes) → Measure (Fin n → ℤ_[p])) : (ofResidues k A).IsLocallyConstantAE μ :=
  LocalConditions.indicatorWeight_isLocallyConstantAE_of_null_frontier _ fun p ↦ by
    rw [(isClopen_cond_residueConditions k A p).frontier_eq, measure_empty]

/-- **Finitely many congruence conditions are acceptable.** If only finitely many of the residue
conditions are proper, the residue presentation is acceptable for every family of bad loci, in
particular for `TauCeti.CongruenceConditions.sqDvdLocus f` for every polynomial `f`. -/
theorem isAcceptable_ofResidues (h : (residueConditions k A).FinitelyMany)
    (B : (p : Nat.Primes) → Set (Fin n → ℤ_[p])) : (ofResidues k A).IsAcceptable B := by
  rw [ofResidues, LocalConditions.indicatorWeight_isAcceptable_iff]
  exact (eventually_cofinite.mpr ((residueConditions k A).finitelyMany_iff.mp h)).mono
    fun p hp ↦ by rw [hp]; exact subset_univ _

/-- **The local mass of a residue condition.** For every translation-invariant probability measure
`μ` on `ℤ_pⁿ`, such as its normalized Haar measure, the factor at `p` of the residue presentation
has local mass `#(A p) / p ^ (k p * n)`: the residue classes modulo `p ^ k p` are the cosets of a
subgroup of index `p ^ (k p * n)`, and all have the same measure. -/
theorem localMass_ofResidues (p : Nat.Primes) [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (Fin n → ℤ_[p])) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (ofResidues k A).localMass p μ = Nat.card (A p) / (p : ℝ) ^ (k p * n) := by
  let φ : (Fin n → ℤ_[p]) →+ (Fin n → ZMod ((p : ℕ) ^ k p)) :=
    AddMonoidHom.mk' (fun x i ↦ PadicInt.toZModPow (k p) (x i)) fun x y ↦ by ext; simp
  have hφ : Function.Surjective φ := fun a ↦
    ⟨fun i ↦ ((a i).val : ℤ_[p]), funext fun i ↦ by simp [φ]⟩
  have hcont : Continuous φ :=
    continuous_pi fun i ↦ (PadicInt.continuous_toZModPow (k p)).comp (continuous_apply i)
  have hker : MeasurableSet (φ.ker : Set (Fin n → ℤ_[p])) := by
    rw [AddMonoidHom.coe_ker]
    exact ((isClopen_discrete {0}).preimage hcont).isClosed.measurableSet
  have hpre : (residueConditions k A).cond p = φ ⁻¹' A p := by
    ext x
    simp [φ]
  have hcard : Nat.card (Fin n → ZMod ((p : ℕ) ^ k p)) = (p : ℕ) ^ (k p * n) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]
  rw [ofResidues, LocalConditions.localMass_indicatorWeight _ _ _
    (isClopen_cond_residueConditions k A p).isClosed.measurableSet, hpre, measureReal_def,
    measure_preimage_addMonoidHom μ φ hφ hker, hcard, measure_univ, mul_one, ENNReal.toReal_div]
  simp

/-- The squarefree presentation is the residue presentation modulo `p²` by the residues at which
`f` does not vanish. -/
theorem squarefree_eq_ofResidues (f : MvPolynomial (Fin n) ℤ) :
    squarefree f = ofResidues (fun _ ↦ 2) (fun _ ↦ {a | aeval a f ≠ 0}) := by
  ext p x
  simp only [factor_squarefree, factor_ofResidues, sqDvdLocus_eq_preimage]
  rfl

/-- **The local mass of the squarefree presentation** is the proportion of residues modulo `p²` at
which `f` does not vanish, for every translation-invariant probability measure on `ℤ_pⁿ`. -/
theorem localMass_squarefree (f : MvPolynomial (Fin n) ℤ) (p : Nat.Primes)
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure (Fin n → ℤ_[p]))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (squarefree f).localMass p μ =
      Nat.card {a : Fin n → ZMod ((p : ℕ) ^ 2) | aeval a f ≠ 0} / (p : ℝ) ^ (2 * n) := by
  rw [squarefree_eq_ofResidues, localMass_ofResidues]

end Residues

/-- For the coordinate `f = x` on `ℤ`, the squarefree presentation has local mass `1 - 1/p²`. -/
theorem localMass_squarefree_X (p : Nat.Primes) [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (Fin 1 → ℤ_[p])) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (squarefree (X 0 : MvPolynomial (Fin 1) ℤ)).localMass p μ = 1 - 1 / (p : ℝ) ^ 2 := by
  have e : {a : Fin 1 → ZMod ((p : ℕ) ^ 2) | aeval a (X 0 : MvPolynomial (Fin 1) ℤ) ≠ 0} ≃
      {z : ZMod ((p : ℕ) ^ 2) // z ≠ 0} :=
    (Equiv.funUnique (Fin 1) _).subtypeEquiv fun a ↦ by simp
  have hcard : Nat.card {a : Fin 1 → ZMod ((p : ℕ) ^ 2) |
      aeval a (X 0 : MvPolynomial (Fin 1) ℤ) ≠ 0} = (p : ℕ) ^ 2 - 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card,
      Fintype.card_subtype_eq]
  have hp : (1 : ℕ) ≤ (p : ℕ) ^ 2 := Nat.one_le_pow _ _ p.property.pos
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [localMass_squarefree, hcard, Nat.cast_sub hp]
  field_simp
  push_cast
  ring

/-- For the coordinate `f = x` on `ℤ`, the local masses of the squarefree presentation multiply to
`∏_p (1 - 1/p²) = 6/π²`, the density of the squarefree integers. -/
theorem hasProd_localMass_squarefree_X {_ : ∀ p : Nat.Primes, MeasurableSpace ℤ_[p]}
    [∀ p : Nat.Primes, BorelSpace ℤ_[p]] (μ : (p : Nat.Primes) → Measure (Fin 1 → ℤ_[p]))
    [∀ p, (μ p).IsAddLeftInvariant] [∀ p, IsProbabilityMeasure (μ p)] :
    HasProd (fun p ↦ (squarefree (X 0 : MvPolynomial (Fin 1) ℤ)).localMass p (μ p))
      (6 / Real.pi ^ 2) := by
  simpa only [localMass_squarefree_X] using hasProd_one_sub_one_div_prime_sq

end CongruenceConditions

end TauCeti
