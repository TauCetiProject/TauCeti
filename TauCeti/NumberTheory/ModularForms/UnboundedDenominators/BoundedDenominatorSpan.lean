/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.LambdaField
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.ModularLambda.WeakForm
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# The bounded-denominator span `R₂N`

For `N ≥ 1` put `t = exp (2 π i τ / (2 N))`. Calegari, Dimitrov and Tang's proof of the unbounded
denominators theorem compares two spans over the field `ℚ(λ)` at level `2 N`
(`TauCeti.ModularForm.lambdaField N`) inside the Laurent series in `t`. This file defines the larger
one, the bounded-denominator span `R₂N` (`TauCeti.ModularForm.boundedDenominatorSpan N`).

Its generators (`TauCeti.ModularForm.IsBoundedDenominatorGenerator N f`) are the weight-zero weak
forms `f` whose Laurent expansion in `t` has rational coefficients with bounded denominators (one
integer `D ≥ 1` makes every coefficient integral), and which are weak forms on some finite-index
subgroup `H` of `SL₂(ℤ)` containing `-I` and every `SL₂(ℤ)`-conjugate of `T ^ (2 N)`. Since
`-I ∈ H`, the last condition says that the geometric level of `H` divides `2 N`. The subgroup `H`
may depend on `f`, and is not required to be a congruence subgroup: the unbounded denominators
theorem is the statement that `R₂N` is spanned by expansions of congruence modular functions. A
generator is `2 N`-periodic and meromorphic at `i∞`, but may have poles at every cusp; general
elements of the span, rational functions of `λ` times generators, may also have poles in the upper
half-plane.

The conjugates of `T ^ (2 N)` cannot be replaced by `T ^ (2 N)` alone: `Γ₀(3)` contains `-I` and
`T`, but has width `3` at the cusp `0`, and its Hauptmodul has integral coefficients in `t` at
`N = 1` without being a rational function of `λ`.

## Main declarations

* `TauCeti.ModularForm.IsBoundedDenominatorGenerator`: the generators of `R₂N`.
* `TauCeti.ModularForm.boundedDenominatorSpan`: the `ℚ(λ)`-span `R₂N` of their expansions, with
  its universal property `TauCeti.ModularForm.boundedDenominatorSpan_le_iff`.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.mul`: generators are closed under products,
  on the intersection of their subgroups, so `R₂N` is closed under multiplication
  (`TauCeti.ModularForm.mul_mem_boundedDenominatorSpan`) and contains `ℚ(λ)`
  (`TauCeti.ModularForm.coe_mem_boundedDenominatorSpan`).
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.add`,
  `TauCeti.ModularForm.IsBoundedDenominatorGenerator.aeval`: sums of generators, and polynomials
  with rational coefficients in a generator, are generators.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.exists_forall_isWeakForm`: finitely many
  generators are weak forms on one finite-index subgroup.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.eq_of_laurentQExpansion_eq`: a generator is
  determined by its expansion.
* `TauCeti.ModularForm.mem_coeffSubfield_bot_of_mem_boundedDenominatorSpan`: the elements of `R₂N`
  have rational coefficients.
* `TauCeti.ModularForm.isBoundedDenominatorGenerator_modularLambda`: `λ` is a generator.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.laurentQExpansion_aeval_modularLambda_mul`:
  the expansion of a polynomial in `λ` times a generator.
* `TauCeti.ModularForm.exists_isBoundedDenominatorGenerator_laurentQExpansion_eq_aeval_mul`:
  finitely many elements of `R₂N` become expansions of generators after multiplication with one
  nonzero polynomial in `λ` over `ℚ`.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.exists_modularLambda_pow_mul`: multiplying
  a generator by a power of `λ` gives a generator without pole at `i∞`, spanning the same line
  (`TauCeti.ModularForm.IsBoundedDenominatorGenerator.span_singleton_modularLambda_pow_mul`).
* `TauCeti.ModularForm.expand_mem_boundedDenominatorSpan`: the substitution `t ↦ t ^ d` maps
  `R₂N` into `R₂dN`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, Definition 4.2.1(2), p. 655, and Proposition 3.0.1,
  p. 650.
-/

public noncomputable section

open Polynomial UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups ModularForm

namespace TauCeti.ModularForm

/-- A **generator of the bounded-denominator span** at level `2 N`: a function `f` on the upper
half-plane that is a weak form of weight `0` on some finite-index subgroup `H` of `SL₂(ℤ)`
containing `-I` whose geometric level divides `2 N` (so `H` contains every conjugate of
`T ^ (2 N)`), and whose Laurent expansion in `exp (2 π i τ / (2 N))` has rational coefficients
with bounded denominators. -/
def IsBoundedDenominatorGenerator (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ (-1 : SL(2, ℤ)) ∈ H ∧ H.geometricLevel ∣ 2 * N ∧
    IsWeakForm H 0 f ∧
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).HasBoundedDenominators ℤ

/-- Unfolding `TauCeti.ModularForm.IsBoundedDenominatorGenerator`. -/
theorem isBoundedDenominatorGenerator_iff {N : ℕ} {f : ℍ → ℂ} :
    IsBoundedDenominatorGenerator N f ↔
      ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ (-1 : SL(2, ℤ)) ∈ H ∧ H.geometricLevel ∣ 2 * N ∧
        IsWeakForm H 0 f ∧
        (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).HasBoundedDenominators ℤ :=
  Iff.rfl

/-- **The bounded-denominator span** `R₂N`: the `ℚ(λ)`-span, inside the Laurent series in
`t = exp (2 π i τ / (2 N))`, of the expansions of the generators
`TauCeti.ModularForm.IsBoundedDenominatorGenerator N`. -/
def boundedDenominatorSpan (N : ℕ) : Submodule (lambdaField N) (LaurentSeries ℂ) :=
  Submodule.span (lambdaField N)
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) '' {f | IsBoundedDenominatorGenerator N f})

/-- `R₂N` is the span over `lambdaField N` of the expansions of the generators. -/
theorem boundedDenominatorSpan_def (N : ℕ) :
    boundedDenominatorSpan N = Submodule.span (lambdaField N)
      (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) ''
        {f | IsBoundedDenominatorGenerator N f}) :=
  (rfl)

/-- The expansion of a generator lies in `R₂N`. -/
theorem laurentQExpansion_mem_boundedDenominatorSpan {N : ℕ} {f : ℍ → ℂ}
    (hf : IsBoundedDenominatorGenerator N f) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ boundedDenominatorSpan N :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- `R₂N` is the smallest `ℚ(λ)`-subspace containing the expansions of the generators. -/
theorem boundedDenominatorSpan_le_iff {N : ℕ} {p : Submodule (lambdaField N) (LaurentSeries ℂ)} :
    boundedDenominatorSpan N ≤ p ↔ ∀ f, IsBoundedDenominatorGenerator N f →
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ p := by
  rw [boundedDenominatorSpan, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]

/-- The rational constant functions are generators of `R₂N`, on `SL₂(ℤ)`. -/
theorem isBoundedDenominatorGenerator_const (N : ℕ) {c : ℂ} (hc : c ∈ (⊥ : Subfield ℂ)) :
    IsBoundedDenominatorGenerator N fun _ ↦ c :=
  ⟨⊤, inferInstance, Subgroup.mem_top _, by rw [Subgroup.geometricLevel_top]; exact one_dvd _,
    isWeakForm_const c, by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_const, HahnSeries.C_apply]
    exact HahnSeries.hasBoundedDenominators_single_of_mem_bot 0 hc⟩

/-- The constant function `1` is a generator of `R₂N`, on `SL₂(ℤ)`. -/
@[simp]
theorem isBoundedDenominatorGenerator_one (N : ℕ) : IsBoundedDenominatorGenerator N 1 := by
  rw [Pi.one_def]
  exact isBoundedDenominatorGenerator_const N (one_mem _)

/-- The zero function is a generator of `R₂N`, on `SL₂(ℤ)`. -/
@[simp]
theorem isBoundedDenominatorGenerator_zero (N : ℕ) : IsBoundedDenominatorGenerator N 0 := by
  rw [Pi.zero_def]
  exact isBoundedDenominatorGenerator_const N (zero_mem _)

namespace IsBoundedDenominatorGenerator

variable {N : ℕ} {f g : ℍ → ℂ}

/-- A generator of `R₂N` is `2 N`-periodic. -/
theorem periodic (hf : IsBoundedDenominatorGenerator N f) :
    Function.Periodic (f ∘ ofComplex) (2 * N : ℝ) := by
  obtain ⟨H, _, hH, hHN, hfH, -⟩ := hf
  rw [Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem hH] at hHN
  exact_mod_cast hfH.periodic_of_strictLevel_dvd hHN

/-- The cusp function of a generator of `R₂N` at period `2 N` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction (hf : IsBoundedDenominatorGenerator N f) :
    MeromorphicAt (cuspFunction (2 * (N : ℝ)) f) 0 := by
  have hper := hf.periodic
  obtain ⟨H, -, -, -, hfH, -⟩ := hf
  exact hfH.meromorphicAt_cuspFunction hper

/-- The expansion of a generator of `R₂N` has rational coefficients. -/
theorem laurentQExpansion_mem_coeffSubfield_bot (hf : IsBoundedDenominatorGenerator N f) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ TauCeti.LaurentSeries.coeffSubfield ⊥ := by
  obtain ⟨-, -, -, -, -, hfd⟩ := hf
  exact TauCeti.LaurentSeries.mem_coeffSubfield.mpr hfd.coeff_mem_bot

/-- **A generator of `R₂N` is determined by its expansion.** -/
theorem eq_of_laurentQExpansion_eq {N : ℕ+} (hf : IsBoundedDenominatorGenerator N f)
    (hg : IsBoundedDenominatorGenerator N g)
    (h : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) g) : f = g := by
  obtain ⟨_, _, _, _, hfH, _⟩ := id hf
  obtain ⟨_, _, _, _, hgH, _⟩ := id hg
  exact TauCeti.UpperHalfPlane.eq_of_laurentQExpansion_eq (by positivity) hfH.mdifferentiable
    hgH.mdifferentiable hf.meromorphicAt_cuspFunction hg.meromorphicAt_cuspFunction h

/-- Sums of generators are generators, on the intersection of the two subgroups. -/
theorem add (hf : IsBoundedDenominatorGenerator N f)
    (hg : IsBoundedDenominatorGenerator N g) : IsBoundedDenominatorGenerator N (f + g) := by
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_add hf.meromorphicAt_cuspFunction
    hg.meromorphicAt_cuspFunction
  obtain ⟨H, _, hH, hHN, hfH, hfd⟩ := hf
  obtain ⟨K, _, hK, hKN, hgK, hgd⟩ := hg
  refine ⟨H ⊓ K, inferInstance, ⟨hH, hK⟩, ?_, (hfH.mono inf_le_left).add (hgK.mono inf_le_right),
    ?_⟩
  · rw [Subgroup.geometricLevel_inf_of_neg_one_mem hH]
    exact Nat.lcm_dvd hHN hKN
  · rw [hexp]
    exact hfd.add hgd

/-- Negatives of generators are generators. -/
theorem neg (hf : IsBoundedDenominatorGenerator N f) :
    IsBoundedDenominatorGenerator N (-f) := by
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_neg hf.meromorphicAt_cuspFunction
  obtain ⟨H, hfin, hH, hHN, hfH, hfd⟩ := hf
  exact ⟨H, hfin, hH, hHN, hfH.neg, hexp ▸ hfd.neg⟩

/-- Finite sums of generators are generators. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, IsBoundedDenominatorGenerator N (f i)) :
    IsBoundedDenominatorGenerator N (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (isBoundedDenominatorGenerator_zero N) hf

/-- **Products of generators are generators**, on the intersection of the two subgroups, whose
geometric level is the least common multiple of theirs. -/
theorem mul (hf : IsBoundedDenominatorGenerator N f)
    (hg : IsBoundedDenominatorGenerator N g) : IsBoundedDenominatorGenerator N (f * g) := by
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_mul hf.meromorphicAt_cuspFunction
    hg.meromorphicAt_cuspFunction
  obtain ⟨H, _, hH, hHN, hfH, hfd⟩ := hf
  obtain ⟨K, _, hK, hKN, hgK, hgd⟩ := hg
  refine ⟨H ⊓ K, inferInstance, ⟨hH, hK⟩, ?_, ?_, ?_⟩
  · rw [Subgroup.geometricLevel_inf_of_neg_one_mem hH]
    exact Nat.lcm_dvd hHN hKN
  · simpa using (hfH.mono inf_le_left).mul (hgK.mono inf_le_right)
  · rw [hexp]
    exact hfd.mul hgd

/-- Powers of generators are generators. -/
theorem pow (hf : IsBoundedDenominatorGenerator N f) (m : ℕ) :
    IsBoundedDenominatorGenerator N (f ^ m) := by
  induction m with
  | zero => exact pow_zero f ▸ isBoundedDenominatorGenerator_one N
  | succ m ih => exact pow_succ f m ▸ ih.mul hf

/-- Polynomials with rational coefficients in a generator of `R₂N` are generators. -/
protected theorem aeval (hf : IsBoundedDenominatorGenerator N f) (p : ℚ[X]) :
    IsBoundedDenominatorGenerator N (aeval f p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact map_add (aeval f) p q ▸ hp.add hq
  | monomial n a =>
    rw [aeval_monomial, Pi.algebraMap_def]
    exact (isBoundedDenominatorGenerator_const N (by simp)).mul (hf.pow n)

/-- **Finitely many generators of `R₂N` are weak forms on one subgroup**, which has finite index,
contains `-I` and has geometric level dividing `2 N`: the intersection of their subgroups. -/
theorem exists_forall_isWeakForm (s : Finset (ℍ → ℂ))
    (hs : ∀ f ∈ s, IsBoundedDenominatorGenerator N f) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ (-1 : SL(2, ℤ)) ∈ H ∧ H.geometricLevel ∣ 2 * N ∧
      ∀ f ∈ s, IsWeakForm H 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, Subgroup.mem_top _, by simp, by simp⟩
  | insert f s _ ih =>
    obtain ⟨H, _, hH, hHN, hHs⟩ := ih fun g hg ↦ hs g (Finset.mem_insert_of_mem hg)
    obtain ⟨K, _, hK, hKN, hfK, -⟩ := hs f (Finset.mem_insert_self f s)
    refine ⟨H ⊓ K, inferInstance, ⟨hH, hK⟩, ?_, fun g hg ↦ ?_⟩
    · rw [Subgroup.geometricLevel_inf_of_neg_one_mem hH]
      exact Nat.lcm_dvd hHN hKN
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hfK.mono inf_le_right
      · exact (hHs g hg).mono inf_le_left

/-- The substitution `t ↦ t ^ d`: the expansion of a generator of `R₂N` at period `2 d N` is its
expansion at period `2 N` in the variable `t ^ d`. -/
theorem laurentQExpansion_pnat_mul (hf : IsBoundedDenominatorGenerator N f) (d : ℕ+) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * ((d : ℕ) * N : ℕ)) f =
      LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f) := by
  rw [show (2 * (((d : ℕ) * N : ℕ) : ℝ)) = (d : ℕ) * (2 * (N : ℝ)) by push_cast; ring]
  exact TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hf.periodic
    hf.meromorphicAt_cuspFunction d

/-- A generator of `R₂N` is a generator of `R₂dN`. -/
theorem pnat_mul (hf : IsBoundedDenominatorGenerator N f) (d : ℕ+) :
    IsBoundedDenominatorGenerator ((d : ℕ) * N) f := by
  have hbd := TauCeti.UpperHalfPlane.hasBoundedDenominators_laurentQExpansion_pnat_mul_iff
    (R := ℤ) hf.periodic hf.meromorphicAt_cuspFunction d
  obtain ⟨H, hfin, hH, hHN, hfH, hfd⟩ := hf
  refine ⟨H, hfin, hH, hHN.trans ⟨d, by ring⟩, hfH, ?_⟩
  rw [show (2 * (((d : ℕ) * N : ℕ) : ℝ)) = (d : ℕ) * (2 * (N : ℝ)) by push_cast; ring]
  exact hbd.mpr hfd

end IsBoundedDenominatorGenerator

/-- **`λ` is a generator of `R₂N`**, on `Γ(2)`: its expansion `16 t ^ N - 128 t ^ (2 N) + ⋯` is
integral, and `Γ(2)` contains `-I` and has geometric level `2`. -/
@[simp]
theorem isBoundedDenominatorGenerator_modularLambda (N : ℕ+) :
    IsBoundedDenominatorGenerator N fun τ ↦ modularLambda τ := by
  refine ⟨CongruenceSubgroup.Gamma 2, inferInstance,
    CongruenceSubgroup.neg_one_mem_Gamma_iff.mpr dvd_rfl, ?_, isWeakForm_modularLambda, ?_⟩
  · rw [Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem
      (CongruenceSubgroup.neg_one_mem_Gamma_iff.mpr dvd_rfl), CongruenceSubgroup.strictLevel_Gamma]
    exact dvd_mul_right 2 _
  · exact .of_isInteger <| TauCeti.LaurentSeries.mem_coeffSubring.mp <|
      laurentQExpansion_modularLambda_mem_coeffSubring N (algebraMap ℤ ℂ).range

/-- `1 ∈ R₂N`. -/
@[simp]
theorem one_mem_boundedDenominatorSpan (N : ℕ) : 1 ∈ boundedDenominatorSpan N := by
  have := laurentQExpansion_mem_boundedDenominatorSpan (isBoundedDenominatorGenerator_one N)
  rwa [TauCeti.UpperHalfPlane.laurentQExpansion_one] at this

/-- **`ℚ(λ) ⊆ R₂N`**: every element of `ℚ(λ)` at level `2 N` lies in `R₂N`. -/
@[simp]
theorem coe_mem_boundedDenominatorSpan (N : ℕ) (x : lambdaField N) :
    (x : LaurentSeries ℂ) ∈ boundedDenominatorSpan N := by
  have := (boundedDenominatorSpan N).smul_mem x (one_mem_boundedDenominatorSpan N)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

/-- **The elements of `R₂N` have rational coefficients.** Unlike the expansions of the generators,
they may have unbounded denominators. -/
theorem mem_coeffSubfield_bot_of_mem_boundedDenominatorSpan {N : ℕ+} {x : LaurentSeries ℂ}
    (hx : x ∈ boundedDenominatorSpan N) : x ∈ TauCeti.LaurentSeries.coeffSubfield ⊥ := by
  have hle : boundedDenominatorSpan N ≤ (Subfield.extendScalars
      (lambdaField_le_coeffSubfield_bot N)).toSubalgebra.toSubmodule :=
    boundedDenominatorSpan_le_iff.mpr fun _ hf ↦ by
      rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
        Subfield.mem_extendScalars]
      exact hf.laurentQExpansion_mem_coeffSubfield_bot
  have h := hle hx
  rwa [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
    Subfield.mem_extendScalars] at h

/-- **`R₂N` is closed under multiplication**, since products of generators are generators. -/
theorem mul_mem_boundedDenominatorSpan {N : ℕ} {x y : LaurentSeries ℂ}
    (hx : x ∈ boundedDenominatorSpan N) (hy : y ∈ boundedDenominatorSpan N) :
    x * y ∈ boundedDenominatorSpan N := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [boundedDenominatorSpan, Submodule.span_mul_span] at hxy
  refine Submodule.span_le.mpr ?_ hxy
  rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
  beta_reduce
  rw [← TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hf)
    (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hg)]
  exact laurentQExpansion_mem_boundedDenominatorSpan (IsBoundedDenominatorGenerator.mul hf hg)

/-- **The substitution `t ↦ t ^ d` maps `R₂N` into `R₂dN`.** -/
theorem expand_mem_boundedDenominatorSpan {N : ℕ+} (d : ℕ+) {x : LaurentSeries ℂ}
    (hx : x ∈ boundedDenominatorSpan N) :
    LaurentSeries.expand ℂ d x ∈ boundedDenominatorSpan ((d : ℕ) * N) := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← IsBoundedDenominatorGenerator.laurentQExpansion_pnat_mul hf d]
    exact laurentQExpansion_mem_boundedDenominatorSpan (IsBoundedDenominatorGenerator.pnat_mul hf d)
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx =>
    have hc : LaurentSeries.expand ℂ d c ∈ lambdaField ((d : ℕ) * N) := by
      rw [← map_expand_lambdaField]
      exact Subfield.mem_map.mpr ⟨c, c.property, rfl⟩
    rw [Subfield.smul_def, smul_eq_mul, map_mul]
    have := (boundedDenominatorSpan ((d : ℕ) * N)).smul_mem ⟨_, hc⟩ hx
    rwa [Subfield.smul_def, smul_eq_mul] at this

namespace IsBoundedDenominatorGenerator

variable {N : ℕ+} {f : ℍ → ℂ}

/-- The expansion of `q(λ) f`, for a polynomial `q` with rational coefficients and a generator `f`
of `R₂N`, is `q` evaluated at the expansion of `λ`, times the expansion of `f`. -/
theorem laurentQExpansion_aeval_modularLambda_mul (hf : IsBoundedDenominatorGenerator N f)
    (q : ℚ[X]) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
        (aeval (fun τ : ℍ ↦ modularLambda τ) q * f) =
      aeval (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) fun τ : ℍ ↦ modularLambda τ) q *
        TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f := by
  have hlam := (isBoundedDenominatorGenerator_modularLambda N).meromorphicAt_cuspFunction
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_aeval hlam q)
      hf.meromorphicAt_cuspFunction, TauCeti.UpperHalfPlane.laurentQExpansion_aeval hlam]

/-- Multiplying by a power of `λ` multiplies the expansion of a generator by the corresponding
power of the expansion of `λ`, a nonzero element of `ℚ(λ)`, so it does not change the line it
spans over `ℚ(λ)`. -/
theorem span_singleton_modularLambda_pow_mul (hf : IsBoundedDenominatorGenerator N f) (m : ℕ) :
    Submodule.span (lambdaField N)
        {TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
          ((fun τ : ℍ ↦ modularLambda τ) ^ m * f)} =
      Submodule.span (lambdaField N)
        {TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f} := by
  have hL : (⟨_, laurentQExpansion_modularLambda_mem_lambdaField N⟩ : lambdaField N) ≠ 0 :=
    fun h ↦ (transcendental_laurentQExpansion_modularLambda N).ne_zero (congrArg Subtype.val h)
  have hsmul : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) =
      (⟨_, laurentQExpansion_modularLambda_mem_lambdaField N⟩ : lambdaField N) ^ m •
        TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f := by
    rw [Subfield.smul_def, smul_eq_mul, SubmonoidClass.coe_pow]
    simpa only [map_pow, aeval_X] using hf.laurentQExpansion_aeval_modularLambda_mul (X ^ m)
  rw [hsmul, Submodule.span_singleton_smul_eq (pow_ne_zero m hL).isUnit]

/-- **Clearing the pole at `i∞` with a power of `λ`.** For every generator `f` of `R₂N` there is
`m` such that `λ ^ m f` is a generator whose expansion has no negative powers of `t`. -/
theorem exists_modularLambda_pow_mul (hf : IsBoundedDenominatorGenerator N f) :
    ∃ m : ℕ, IsBoundedDenominatorGenerator N ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) ∧
      0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
        ((fun τ : ℍ ↦ modularLambda τ) ^ m * f)).orderTop := by
  have hgen (m : ℕ) := ((isBoundedDenominatorGenerator_modularLambda N).pow m).mul hf
  obtain ⟨L, hLdef⟩ : ∃ L, TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      (fun τ ↦ modularLambda τ) = L := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F, TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f = F :=
    ⟨_, rfl⟩
  have hexp (m : ℕ) : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ))
      ((fun τ : ℍ ↦ modularLambda τ) ^ m * f) = L ^ m * F := by
    simpa only [map_pow, aeval_X, hLdef, hFdef] using
      hf.laurentQExpansion_aeval_modularLambda_mul (X ^ m)
  rcases eq_or_ne F 0 with hF | hF
  · refine ⟨0, hgen 0, ?_⟩
    rw [hexp, hF, mul_zero, HahnSeries.orderTop_zero]
    exact le_top
  have hL : L ≠ 0 := hLdef ▸ (transcendental_laurentQExpansion_modularLambda N).ne_zero
  have hLo : L.order = ((N : ℕ) : ℤ) := hLdef ▸ order_laurentQExpansion_modularLambda N
  have hLm (m : ℕ) : (L ^ m).orderTop = ((m * N : ℤ) : WithTop ℤ) := by
    rw [TauCeti.laurentSeries_orderTop_pow_of_ne_zero m hL, hLo]
  refine ⟨(-F.order).toNat, hgen _, ?_⟩
  rw [hexp, HahnSeries.orderTop_mul, hLm, ← HahnSeries.order_eq_orderTop_of_ne_zero hF,
    ← WithTop.coe_add, WithTop.coe_nonneg]
  have hN : (1 : ℤ) ≤ (N : ℕ) := by
    have := N.pos
    omega
  nlinarith [Int.self_le_toNat (-F.order), Int.natCast_nonneg (-F.order).toNat]

end IsBoundedDenominatorGenerator

/-- **Clearing denominators in `R₂N`.** Finitely many elements of `R₂N` become expansions of
generators after multiplication with one nonzero polynomial in `λ` with rational coefficients. -/
theorem exists_isBoundedDenominatorGenerator_laurentQExpansion_eq_aeval_mul {N : ℕ+} {ι : Type*}
    (s : Finset ι) {x : ι → LaurentSeries ℂ} (hx : ∀ i ∈ s, x i ∈ boundedDenominatorSpan N) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∀ i ∈ s, ∃ g, IsBoundedDenominatorGenerator N g ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g =
        aeval (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ))
          fun τ ↦ modularLambda τ) q * x i := by
  refine exists_aeval_mul_mem_of_mem_span_lambdaField N
    (S := TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) ''
      {g | IsBoundedDenominatorGenerator N g})
    ⟨0, isBoundedDenominatorGenerator_zero N, TauCeti.UpperHalfPlane.laurentQExpansion_zero _⟩
    ?_ ?_ s fun i hi ↦ boundedDenominatorSpan_def N ▸ hx i hi
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact ⟨f + g, IsBoundedDenominatorGenerator.add hf hg,
      TauCeti.UpperHalfPlane.laurentQExpansion_add
        (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hf)
        (IsBoundedDenominatorGenerator.meromorphicAt_cuspFunction hg)⟩
  · rintro p _ ⟨f, hf, rfl⟩
    exact ⟨_, ((isBoundedDenominatorGenerator_modularLambda N).aeval p).mul hf,
      IsBoundedDenominatorGenerator.laurentQExpansion_aeval_modularLambda_mul hf p⟩

end TauCeti.ModularForm
