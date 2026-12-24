/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.LinearDisjoint
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.BoundedDenominatorSpan
import Mathlib.FieldTheory.PrimeField
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.ModularLambda.WeakForm
import TauCeti.NumberTheory.ModularForms.WeakForm.BoundedDenominators
import TauCeti.NumberTheory.ModularForms.WeakForm.FunctionField

/-!
# The congruence field `M₂N`

For `N ≥ 1` put `t = exp (2 π i τ / (2 N))`. Calegari, Dimitrov and Tang's proof of the unbounded
denominators theorem compares two spans over the field `ℚ(λ)` at level `2 N`
(`TauCeti.ModularForm.lambdaField N`) inside the Laurent series in `t`. This file studies the
smaller one, the congruence span `M₂N` (`TauCeti.ModularForm.congruenceSpan N`). Its generators
(`TauCeti.ModularForm.IsCongruenceGenerator N f`) are the weight-zero weak forms `f` on `Γ(2 N)`
whose Laurent expansion in `t` has rational coefficients. They have no poles in the upper
half-plane, but may have poles at every cusp.

The main result identifies `M₂N` with a function field: it consists of the expansions of *all*
meromorphic functions on the modular curve `X(2 N)` whose expansion at `∞` has rational coefficients
(`TauCeti.ModularForm.mem_congruenceSpan_iff`). Indeed such a function `F` is algebraic over `ℚ(λ)`,
so `y F` is integral over `ℚ[λ]` for some nonzero `y ∈ ℚ[λ]`. Since `λ` has no poles in the upper
half-plane, neither does `y F`, which is therefore a generator, and `y` is invertible in `ℚ(λ)`.

It follows that `M₂N` is a field (`TauCeti.ModularForm.congruenceField`), of finite degree over
`ℚ(λ)`. It is contained in the bounded-denominator span `R₂N`
(`TauCeti.ModularForm.congruenceSpan_le_boundedDenominatorSpan`), because weak forms on congruence
subgroups with rational coefficients have bounded denominators; the unbounded denominators theorem
rests on the equality of the two spans.

## Main declarations

* `TauCeti.ModularForm.IsCongruenceGenerator`: the generators of `M₂N`; they are the functions on
  `X(2 N)` with rational expansion and no poles in the upper half-plane
  (`TauCeti.ModularForm.isCongruenceGenerator_iff_exists`).
* `TauCeti.ModularForm.IsCongruenceGenerator.of_isWeakForm`: a generator of `M₂dN` invariant under
  a subgroup of geometric level dividing `2 N` is a generator of `M₂N`.
* `TauCeti.ModularForm.congruenceSpan`: the `ℚ(λ)`-span `M₂N` of their expansions, with its
  universal property `TauCeti.ModularForm.congruenceSpan_le_iff`.
* `TauCeti.ModularForm.congruenceLaurentQExpansionRingHom`: the expansion at `∞`, as a
  homomorphism from the field of functions on `X(2 N)` with rational expansion there to the Laurent
  series; its range is `M₂N` (`TauCeti.ModularForm.fieldRange_congruenceLaurentQExpansionRingHom`).
* `TauCeti.ModularForm.mem_congruenceSpan_iff`: `M₂N` is the set of expansions of the meromorphic
  functions on `X(2 N)` with rational coefficients.
* `TauCeti.ModularForm.congruenceField`: `M₂N` as an intermediate field of `ℂ⸨t⸩ / ℚ(λ)`, finite
  over `ℚ(λ)`; its underlying subfield is `TauCeti.ModularForm.toSubfield_congruenceField`.
* `TauCeti.ModularForm.expand_mem_congruenceSpan`,
  `TauCeti.ModularForm.map_expand_congruenceField_le`: the substitution `t ↦ t ^ d` maps `M₂N` into
  `M₂dN`.
* `TauCeti.ModularForm.congruenceSpan_le_boundedDenominatorSpan`: `M₂N ⊆ R₂N`.
* `TauCeti.ModularForm.exists_isCongruenceGenerator_laurentQExpansion_eq_aeval_mul`,
  `TauCeti.ModularForm.exists_isBoundedDenominatorGenerator_laurentQExpansion_eq_aeval_mul`:
  finitely many elements of `M₂N`, respectively `R₂N`, become expansions of generators after
  multiplication with one nonzero polynomial in `λ` over `ℚ`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, Definition 4.2.1(1) and Lemmas 4.2.2–4.2.3,
  pp. 655–656.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped IntermediateField MatrixGroups ModularForm Polynomial UpperHalfPlane

namespace TauCeti.ModularForm

/-! ### The generators -/

/-- A **generator of the congruence span** at level `2 N`: a weak form `f` of weight `0` on
`Γ(2 N)` whose Laurent expansion at `i∞` at period `2 N` has rational coefficients, that is
coefficients in the prime subfield `⊥` of `ℂ`. For `N ≥ 1` this is the expansion in
`exp (2 π i τ / (2 N))`; for `N = 0` it is a constant series. -/
def IsCongruenceGenerator (N : ℕ) (f : ℍ → ℂ) : Prop :=
  IsWeakForm (Gamma (2 * N)) 0 f ∧
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ TauCeti.LaurentSeries.coeffSubfield ⊥

/-- Unfolding `TauCeti.ModularForm.IsCongruenceGenerator`. -/
theorem isCongruenceGenerator_def {N : ℕ} {f : ℍ → ℂ} :
    IsCongruenceGenerator N f ↔ IsWeakForm (Gamma (2 * N)) 0 f ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈
        TauCeti.LaurentSeries.coeffSubfield ⊥ :=
  Iff.rfl

/-- A generator of `M₂N` is a weight-zero weak form on `Γ(2 N)` each of whose Laurent coefficients
is a rational number. -/
theorem isCongruenceGenerator_iff {N : ℕ} {f : ℍ → ℂ} :
    IsCongruenceGenerator N f ↔ IsWeakForm (Gamma (2 * N)) 0 f ∧
      ∀ n, ∃ r : ℚ, (r : ℂ) = (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).coeff n := by
  simp only [isCongruenceGenerator_def, TauCeti.LaurentSeries.mem_coeffSubfield,
    Subfield.bot_eq_of_charZero, RingHom.mem_fieldRange, eq_ratCast]

/-- The zero function is a generator of `M₂N`. -/
@[simp]
theorem isCongruenceGenerator_zero (N : ℕ) : IsCongruenceGenerator N 0 :=
  ⟨isWeakForm_zero, by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    exact zero_mem _⟩

/-- The constant function `1` is a generator of `M₂N`. -/
@[simp]
theorem isCongruenceGenerator_one (N : ℕ) : IsCongruenceGenerator N 1 :=
  ⟨isWeakForm_const 1, by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_one]
    exact one_mem _⟩

/-- **`λ` is a generator of `M₂N`**: it is a weak form on `Γ(2) ⊇ Γ(2 N)` with an integral
expansion. -/
@[simp]
theorem isCongruenceGenerator_modularLambda (N : ℕ+) :
    IsCongruenceGenerator N fun τ ↦ modularLambda τ :=
  ⟨isWeakForm_modularLambda.mono (Gamma_le_Gamma_of_dvd (dvd_mul_right 2 _)),
    TauCeti.LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr
      (laurentQExpansion_modularLambda_mem_coeffSubring N _)⟩

/-- **The generators of `M₂N` are functions on `X(2 N)`**: they are the pullbacks to the upper
half-plane of the meromorphic functions on `X(2 N)` that have no pole there and whose expansion at
`∞` has rational coefficients. -/
theorem isCongruenceGenerator_iff_exists (N : ℕ+) {f : ℍ → ℂ} :
    IsCongruenceGenerator N f ↔
      ∃ F ∈ coeffSubfield (cuspDatumInftyGamma (2 * N)) ⊥,
        ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = f τ := by
  constructor
  · rintro ⟨hf, hrat⟩
    refine ⟨hf.meromorphicFunction, ?_, hf.meromorphicFunction_ofQuotient_mk⟩
    rw [mem_coeffSubfield, ← TauCeti.LaurentSeries.mem_coeffSubfield,
      hf.laurentQExpansion_meromorphicFunction]
    simpa using hrat
  · rintro ⟨F, hF, hFf⟩
    obtain rfl : (fun τ ↦ F.finitePart (ofQuotient (Quotient.mk _ τ))) = f :=
      funext fun τ ↦ finitePart_of_eq_coe (hFf τ)
    refine ⟨isWeakForm_finitePart_ofQuotient_mk fun τ ↦ by simp [hFf], ?_⟩
    have h := TauCeti.LaurentSeries.mem_coeffSubfield.mpr ((mem_coeffSubfield _).mp hF)
    rwa [laurentQExpansion_cuspDatumInftyGamma, Nat.cast_mul, Nat.cast_ofNat] at h

namespace IsCongruenceGenerator

variable {N : ℕ} {f g : ℍ → ℂ}

/-- Sums of generators of `M₂N` are generators. -/
theorem add (hf : IsCongruenceGenerator N f) (hg : IsCongruenceGenerator N g) :
    IsCongruenceGenerator N (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_add
    (by simpa using hf.1.meromorphicAt_cuspFunction_level)
    (by simpa using hg.1.meromorphicAt_cuspFunction_level)]
  exact add_mem hf.2 hg.2

/-- Negatives of generators of `M₂N` are generators. -/
theorem neg (hf : IsCongruenceGenerator N f) : IsCongruenceGenerator N (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_neg
    (by simpa using hf.1.meromorphicAt_cuspFunction_level)]
  exact neg_mem hf.2

/-- Products of generators of `M₂N` are generators. -/
theorem mul (hf : IsCongruenceGenerator N f) (hg : IsCongruenceGenerator N g) :
    IsCongruenceGenerator N (f * g) := by
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (by simpa using hf.1.meromorphicAt_cuspFunction_level)
    (by simpa using hg.1.meromorphicAt_cuspFunction_level)]
  exact mul_mem hf.2 hg.2

/-- Polynomials with rational coefficients in a generator of `M₂N` are generators. -/
theorem aeval (hf : IsCongruenceGenerator N f) (p : ℚ[X]) :
    IsCongruenceGenerator N (Polynomial.aeval f p) := by
  refine ⟨hf.1.aeval p, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_aeval
    (by simpa using hf.1.meromorphicAt_cuspFunction_level), Polynomial.aeval_eq_sum_range]
  refine sum_mem fun n _ ↦ ?_
  rw [Algebra.smul_def, eq_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (pow_mem hf.2 n)

/-- **Lowering the level of a generator.** A generator of `M₂dN` that is also a weak form on some
subgroup of geometric level dividing `2 N`, congruence or not, is a generator of `M₂N`. -/
theorem of_isWeakForm {N d : ℕ+} (hf : IsCongruenceGenerator (d * N : ℕ+) f)
    {H : Subgroup SL(2, ℤ)} (hHN : H.geometricLevel ∣ 2 * N)
    (hfH : IsWeakForm H 0 f) : IsCongruenceGenerator N f := by
  obtain ⟨hfM, hrat⟩ := hf
  rw [Subgroup.geometricLevel_def] at hHN
  have hfN : IsWeakForm (Gamma (2 * N)) 0 f :=
    hfM.Gamma_of_isCongruenceSubgroup ⟨_, (2 * (d * N)).ne_zero, le_rfl⟩
      (hfH.adjoinNegOne Even.zero) hHN
  refine ⟨hfN, ?_⟩
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hfN.periodic_level
    hfN.meromorphicAt_cuspFunction_level d
  rw [show ((d : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) = 2 * ((d * N : ℕ+) : ℕ) by push_cast; ring] at hexp
  rw [hexp, TauCeti.LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring,
    TauCeti.LaurentSeries.expand_mem_coeffSubring_iff,
    ← TauCeti.LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring] at hrat
  simpa using hrat

/-- **Generators of `M₂N` are generators of `R₂N`**, on the subgroup `±Γ(2 N)` of geometric level
`2 N`: a weak form on `Γ(2 N)` with rational coefficients has bounded denominators. -/
theorem isBoundedDenominatorGenerator {N : ℕ+} (hf : IsCongruenceGenerator N f) :
    IsBoundedDenominatorGenerator N f := by
  refine isBoundedDenominatorGenerator_iff.mpr ⟨(Gamma (2 * N)).adjoinNegOne, inferInstance,
    Subgroup.neg_one_mem_adjoinNegOne _, ?_, hf.1.adjoinNegOne Even.zero, ?_⟩
  · rw [Subgroup.geometricLevel_adjoinNegOne, geometricLevel_Gamma]
  · have h := hf.1.hasBoundedDenominators_laurentQExpansion
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h hf.2

end IsCongruenceGenerator

/-! ### The span -/

/-- **The congruence span** `M₂N`: the span over `TauCeti.ModularForm.lambdaField N`, inside
`ℂ⸨t⸩`, of the Laurent expansions at period `2 N` of the weight-zero weak forms on `Γ(2 N)` with
rational coefficients (`TauCeti.ModularForm.IsCongruenceGenerator N`). For `N ≥ 1` the variable is
`t = exp (2 π i τ / (2 N))` and `lambdaField N` is the field `ℚ(λ)`; for `N = 0` the expansions are
constant series. -/
def congruenceSpan (N : ℕ) : Submodule (lambdaField N) (LaurentSeries ℂ) :=
  Submodule.span (lambdaField N)
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) '' {f | IsCongruenceGenerator N f})

/-- `M₂N` is the span over `lambdaField N` of the expansions of the generators. -/
theorem congruenceSpan_def (N : ℕ) :
    congruenceSpan N = Submodule.span (lambdaField N)
      (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) '' {f | IsCongruenceGenerator N f}) :=
  (rfl)

/-- The expansion of a generator lies in `M₂N`. -/
theorem laurentQExpansion_mem_congruenceSpan {N : ℕ} {f : ℍ → ℂ}
    (hf : IsCongruenceGenerator N f) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ congruenceSpan N :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- `M₂N` is the smallest `lambdaField N`-subspace containing the expansions of the generators. -/
theorem congruenceSpan_le_iff {N : ℕ} {p : Submodule (lambdaField N) (LaurentSeries ℂ)} :
    congruenceSpan N ≤ p ↔ ∀ f, IsCongruenceGenerator N f →
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ p := by
  rw [congruenceSpan, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]

/-- **`M₂N ⊆ R₂N`**: the generators of `M₂N`, which are weight-zero weak forms, have bounded
denominators, so their `ℚ(λ)`-span lies in `R₂N`. -/
theorem congruenceSpan_le_boundedDenominatorSpan (N : ℕ+) :
    congruenceSpan N ≤ boundedDenominatorSpan N :=
  congruenceSpan_le_iff.mpr fun _ hf ↦
    laurentQExpansion_mem_boundedDenominatorSpan hf.isBoundedDenominatorGenerator

/-- `1 ∈ M₂N`. -/
@[simp]
theorem one_mem_congruenceSpan (N : ℕ) : 1 ∈ congruenceSpan N := by
  have := laurentQExpansion_mem_congruenceSpan (isCongruenceGenerator_one N)
  rwa [TauCeti.UpperHalfPlane.laurentQExpansion_one] at this

/-- **`ℚ(λ) ⊆ M₂N`**: every element of `lambdaField N` lies in `M₂N`. -/
@[simp]
theorem coe_mem_congruenceSpan (N : ℕ) (x : lambdaField N) :
    (x : LaurentSeries ℂ) ∈ congruenceSpan N := by
  have := (congruenceSpan N).smul_mem x (one_mem_congruenceSpan N)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

/-- **Clearing denominators in `M₂N`.** Finitely many elements of `M₂N` become expansions of
generators after multiplication with one nonzero polynomial in `λ` with rational coefficients. -/
theorem exists_isCongruenceGenerator_laurentQExpansion_eq_aeval_mul {N : ℕ+} {ι : Type*}
    (s : Finset ι) {x : ι → LaurentSeries ℂ} (hx : ∀ i ∈ s, x i ∈ congruenceSpan N) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∀ i ∈ s, ∃ g, IsCongruenceGenerator N g ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g =
        Polynomial.aeval (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ))
          fun τ ↦ modularLambda τ) q * x i := by
  have hmer {f : ℍ → ℂ} (hf : IsCongruenceGenerator N f) :=
    hf.isBoundedDenominatorGenerator.meromorphicAt_cuspFunction
  refine exists_aeval_mul_mem_of_mem_span_lambdaField N
    (S := TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) '' {g | IsCongruenceGenerator N g})
    ⟨0, isCongruenceGenerator_zero N, TauCeti.UpperHalfPlane.laurentQExpansion_zero _⟩ ?_ ?_ s hx
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, TauCeti.UpperHalfPlane.laurentQExpansion_add (hmer hf) (hmer hg)⟩
  · rintro p _ ⟨f, hf, rfl⟩
    have hΛ := isCongruenceGenerator_modularLambda N
    exact ⟨_, (hΛ.aeval p).mul hf,
      hf.isBoundedDenominatorGenerator.laurentQExpansion_aeval_modularLambda_mul p⟩

/-- **Clearing denominators in `R₂N`.** Finitely many elements of `R₂N` become expansions of
generators after multiplication with one nonzero polynomial in `λ` with rational coefficients. -/
theorem exists_isBoundedDenominatorGenerator_laurentQExpansion_eq_aeval_mul {N : ℕ+} {ι : Type*}
    (s : Finset ι) {x : ι → LaurentSeries ℂ} (hx : ∀ i ∈ s, x i ∈ boundedDenominatorSpan N) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∀ i ∈ s, ∃ g, IsBoundedDenominatorGenerator N g ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g =
        Polynomial.aeval (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ))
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
    have hp := ((isCongruenceGenerator_modularLambda N).aeval p).isBoundedDenominatorGenerator
    exact ⟨_, hp.mul hf,
      IsBoundedDenominatorGenerator.laurentQExpansion_aeval_modularLambda_mul hf p⟩

/-! ### `M₂N` as a function field -/

/-- `λ`, as an element of the field of functions on `X(2 N)` with rational expansion at `∞`. -/
private def lambdaFunction (N : ℕ+) : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥ :=
  ⟨(isCongruenceGenerator_modularLambda N).1.meromorphicFunction, by
    rw [mem_coeffIntermediateField, mem_coeffSubfield, ← TauCeti.LaurentSeries.mem_coeffSubfield,
      IsWeakForm.laurentQExpansion_meromorphicFunction]
    simpa using (isCongruenceGenerator_modularLambda N).2⟩

/-- The expansion at `∞` on the field of functions on `X(2 N)` with rational expansion there. Its
range is the field `M₂N` (`TauCeti.ModularForm.fieldRange_congruenceLaurentQExpansionRingHom`). -/
def congruenceLaurentQExpansionRingHom (N : ℕ+) :
    coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥ →+* LaurentSeries ℂ :=
  (laurentQExpansion (cuspDatumInftyGamma (2 * N)) :
    MeromorphicFunction ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient →+*
      LaurentSeries ℂ).comp
        (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥).toSubfield.subtype

/-- `TauCeti.ModularForm.congruenceLaurentQExpansionRingHom` sends a function to its Laurent
expansion at `∞`. -/
@[simp]
theorem congruenceLaurentQExpansionRingHom_apply (N : ℕ+)
    (F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
    congruenceLaurentQExpansionRingHom N F = laurentQExpansion (cuspDatumInftyGamma (2 * N)) F :=
  (rfl)

private theorem congruenceLaurentQExpansionRingHom_lambdaFunction (N : ℕ+) :
    congruenceLaurentQExpansionRingHom N (lambdaFunction N) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) fun τ ↦ modularLambda τ := by
  rw [congruenceLaurentQExpansionRingHom_apply, lambdaFunction,
    IsWeakForm.laurentQExpansion_meromorphicFunction]
  simp

private theorem lambdaField_le_fieldRange_congruenceLaurentQExpansionRingHom (N : ℕ+) :
    lambdaField N ≤ (congruenceLaurentQExpansionRingHom N).fieldRange :=
  lambdaField_le_iff.mpr ⟨lambdaFunction N, congruenceLaurentQExpansionRingHom_lambdaFunction N⟩

/-- The expansion maps the subfield `ℚ(λ)` of the function field of `X(2 N)` onto
`lambdaField N`. -/
private theorem map_congruenceLaurentQExpansionRingHom_adjoin (N : ℕ+) :
    ((⊥ : Subfield ℂ)⟮lambdaFunction N⟯).toSubfield.map (congruenceLaurentQExpansionRingHom N) =
      lambdaField N := by
  rw [IntermediateField.adjoin_toSubfield_of_subsingleton, RingHom.map_field_closure,
    Set.image_singleton, congruenceLaurentQExpansionRingHom_lambdaFunction]
  exact le_antisymm (Subfield.closure_le.mpr <| Set.singleton_subset_iff.mpr <|
    laurentQExpansion_modularLambda_mem_lambdaField N)
    (lambdaField_le_iff.mpr <| Subfield.subset_closure rfl)

private theorem transcendental_lambdaFunction (N : ℕ+) :
    Transcendental (⊥ : Subfield ℂ) (lambdaFunction N) := by
  intro h
  refine (transcendental_laurentQExpansion_modularLambda N).restrictScalars (R := (⊥ : Subfield ℂ))
    (algebraMap (⊥ : Subfield ℂ) ℂ).injective ?_
  rw [← congruenceLaurentQExpansionRingHom_lambdaFunction, congruenceLaurentQExpansionRingHom_apply]
  simpa only [AlgHom.restrictScalars_apply, IntermediateField.coe_val] using
    (h.algHom (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥).val).algHom
      ((laurentQExpansion (cuspDatumInftyGamma (2 * N))).restrictScalars (⊥ : Subfield ℂ))

/-- The functions on `X(2 N)` with rational expansion at `∞` form a finite extension of `ℚ(λ)`: they
are finite over `ℚ(j)`, and `λ` is transcendental. -/
private theorem finiteDimensional_adjoin_lambdaFunction (N : ℕ+) :
    FiniteDimensional (⊥ : Subfield ℂ)⟮lambdaFunction N⟯
      (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :=
  (IsFunctionField.of_finiteDimensional_adjoin
    (transcendental_modularFunctionJ (2 * N) ⊥)).finiteDimensional_adjoin
      (transcendental_lambdaFunction N)

/-- Polynomials in `λ` with rational coefficients have no poles in the upper half-plane. -/
private theorem coe_mem_holomorphicSubalgebra_of_mem_adjoin (N : ℕ+)
    {a : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥}
    (ha : a ∈ Algebra.adjoin (⊥ : Subfield ℂ) {lambdaFunction N}) :
    (a : MeromorphicFunction ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient) ∈
      holomorphicSubalgebra (Set.range ofQuotient) := by
  let S : Subalgebra ℂ (MeromorphicFunction
      ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient) :=
    holomorphicSubalgebra (Set.range ofQuotient)
  have h : lambdaFunction N ∈ (S.restrictScalars (⊥ : Subfield ℂ)).comap
      (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥).val := by
    rw [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, mem_holomorphicSubalgebra,
      Set.forall_mem_range]
    refine fun p ↦ Quotient.inductionOn p fun τ ↦ ?_
    simp [lambdaFunction]
  simpa only [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, IntermediateField.coe_val] using
    Algebra.adjoin_singleton_le h ha

/-- **Clearing the poles in the upper half-plane.** For every function `F` on `X(2 N)` with rational
expansion at `∞` there is a nonzero polynomial `y` in `λ` with rational coefficients such that
`y F` has no poles in the upper half-plane. -/
private theorem exists_mul_mem_holomorphicSubalgebra (N : ℕ+)
    (F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
    ∃ y ∈ Algebra.adjoin (⊥ : Subfield ℂ) {lambdaFunction N}, y ≠ 0 ∧
      ((y * F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
        MeromorphicFunction ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient) ∈
          holomorphicSubalgebra (Set.range ofQuotient) := by
  have := finiteDimensional_adjoin_lambdaFunction N
  -- `F` is algebraic over `ℚ[λ]`, so some `y F` with `y ∈ ℚ[λ]` nonzero is integral over `ℚ[λ]`
  obtain ⟨y, hy, hint⟩ := (IntermediateField.isAlgebraic_adjoin_iff.mp
    (Algebra.IsAlgebraic.isAlgebraic (R := (⊥ : Subfield ℂ)⟮lambdaFunction N⟯) F)
    ).exists_integral_multiple
  refine ⟨y, y.property, by simpa using hy, ?_⟩
  -- so `y F` is integral over the functions without poles in the upper half-plane
  exact mem_holomorphicSubalgebra_of_isIntegral le_rfl
    (hint.map_of_comp_eq
      (((algebraMap (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) _).comp
        (Algebra.adjoin (⊥ : Subfield ℂ) {lambdaFunction N}).val.toRingHom).codRestrict
          (holomorphicSubalgebra (Set.range ofQuotient))
          fun a ↦ coe_mem_holomorphicSubalgebra_of_mem_adjoin N a.property)
      (algebraMap _ _) (RingHom.ext fun a ↦ by
        simp [IntermediateField.algebraMap_apply]))

private theorem congruenceLaurentQExpansionRingHom_mem_congruenceSpan (N : ℕ+)
    (F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
    congruenceLaurentQExpansionRingHom N F ∈ congruenceSpan N := by
  obtain ⟨y, hy, hy₀, hyF⟩ := exists_mul_mem_holomorphicSubalgebra N F
  have hgen : IsCongruenceGenerator N _ := (isCongruenceGenerator_iff_exists N).mpr
    ⟨_, mem_coeffIntermediateField.mp (y * F).property, fun τ ↦
      (coe_finitePart (mem_holomorphicSubalgebra.mp hyF _ ⟨Quotient.mk _ τ, rfl⟩)).symm⟩
  have hspan : congruenceLaurentQExpansionRingHom N (y * F) ∈ congruenceSpan N := by
    rw [congruenceLaurentQExpansionRingHom_apply, laurentQExpansion_cuspDatumInftyGamma,
      Nat.cast_mul, Nat.cast_ofNat]
    exact laurentQExpansion_mem_congruenceSpan hgen
  have hyl : congruenceLaurentQExpansionRingHom N y ∈ lambdaField N := by
    rw [← map_congruenceLaurentQExpansionRingHom_adjoin]
    exact Subfield.mem_map.mpr ⟨y, IntermediateField.algebra_adjoin_le_adjoin _ _ hy, rfl⟩
  have hsmul : (⟨_, hyl⟩ : lambdaField N)⁻¹ • congruenceLaurentQExpansionRingHom N (y * F) =
      congruenceLaurentQExpansionRingHom N F := by
    rw [map_mul, Subfield.smul_def, smul_eq_mul, Subfield.coe_inv]
    exact inv_mul_cancel_left₀ (by simpa using hy₀) _
  exact hsmul ▸ (congruenceSpan N).smul_mem _ hspan

/-- **`M₂N` is the function field of `X(2 N)` over `ℚ`.** A Laurent series lies in `M₂N` exactly
when it is the expansion at `∞` of a meromorphic function on `X(2 N)` and has rational coefficients.
Such a function may have poles in the upper half-plane, unlike the generators of `M₂N`. -/
theorem mem_congruenceSpan_iff (N : ℕ+) {x : LaurentSeries ℂ} :
    x ∈ congruenceSpan N ↔ ∃ F ∈ coeffSubfield (cuspDatumInftyGamma (2 * N)) ⊥,
      laurentQExpansion (cuspDatumInftyGamma (2 * N)) F = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨F, hF, hx⟩ ↦
    hx ▸ congruenceLaurentQExpansionRingHom_mem_congruenceSpan N
      ⟨F, mem_coeffIntermediateField.mpr hF⟩⟩
  have hspan : congruenceSpan N ≤ (Subfield.extendScalars
      (lambdaField_le_fieldRange_congruenceLaurentQExpansionRingHom N)
        ).toSubalgebra.toSubmodule := by
    refine congruenceSpan_le_iff.mpr fun f hf ↦ ?_
    obtain ⟨F, hF, hFf⟩ := (isCongruenceGenerator_iff_exists N).mp hf
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra, Subfield.mem_extendScalars,
      RingHom.mem_fieldRange]
    refine ⟨⟨F, mem_coeffIntermediateField.mpr hF⟩, ?_⟩
    rw [congruenceLaurentQExpansionRingHom_apply, laurentQExpansion_cuspDatumInftyGamma,
      Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg _ (funext fun τ ↦ finitePart_of_eq_coe (hFf τ))
  have hx' := hspan hx
  rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra, Subfield.mem_extendScalars,
    RingHom.mem_fieldRange] at hx'
  obtain ⟨F, hF⟩ := hx'
  exact ⟨F, mem_coeffIntermediateField.mp F.property,
    (congruenceLaurentQExpansionRingHom_apply N F).symm.trans hF⟩

/-- **The substitution `t ↦ t ^ d` maps `M₂N` into `M₂dN`**: it is the pullback of functions along
`X(2 d N) → X(2 N)`. -/
theorem expand_mem_congruenceSpan {N : ℕ+} (d : ℕ+) {x : LaurentSeries ℂ}
    (hx : x ∈ congruenceSpan N) :
    LaurentSeries.expand ℂ d x ∈ congruenceSpan ((d : ℕ) * N) := by
  obtain ⟨F, hF, rfl⟩ := (mem_congruenceSpan_iff N).mp hx
  have hle : (Gamma (2 * (d * N : ℕ+))).map sl2zToPSL2R ≤ (Gamma (2 * N)).map sl2zToPSL2R :=
    Subgroup.map_mono (Gamma_le_Gamma_of_dvd (mul_dvd_mul_left 2 (by simp)))
  have hscaling : (cuspDatumInftyGamma (2 * (d * N : ℕ+))).scaling =
      (cuspDatumInftyGamma (2 * N)).scaling := by
    rw [cuspDatumInftyGamma_scaling, cuspDatumInftyGamma_scaling]
  refine (mem_congruenceSpan_iff (d * N)).mpr ⟨Subgroup.compactifiedQuotientComap hle F,
    (compactifiedQuotientComap_mem_coeffSubfield_iff hle hscaling).mpr hF,
    laurentQExpansion_compactifiedQuotientComap hle hscaling ?_ F⟩
  rw [cuspDatumInftyGamma_width, cuspDatumInftyGamma_width]
  push_cast
  ring

/-! ### The field `M₂N` -/

/-- **The congruence field** `M₂N`, as an intermediate field of `ℂ⸨t⸩` over `ℚ(λ)`: the image, under
the expansion at `∞`, of the field of meromorphic functions on `X(2 N)` with rational expansion. Its
elements are those of the span `TauCeti.ModularForm.congruenceSpan N`
(`TauCeti.ModularForm.mem_congruenceField`). -/
def congruenceField (N : ℕ+) : IntermediateField (lambdaField N) (LaurentSeries ℂ) :=
  ((coeffSubfield (cuspDatumInftyGamma (2 * N)) ⊥).map
    (laurentQExpansion (cuspDatumInftyGamma (2 * N)) :
      MeromorphicFunction _ →+* LaurentSeries ℂ)).toIntermediateField fun x ↦
    Subfield.mem_map.mpr ((mem_congruenceSpan_iff N).mp (coe_mem_congruenceSpan N x))

/-- The underlying subfield of `M₂N` is the image, under the expansion at `∞`, of the field of
meromorphic functions on `X(2 N)` with rational expansion. -/
theorem toSubfield_congruenceField (N : ℕ+) :
    (congruenceField N).toSubfield = (coeffSubfield (cuspDatumInftyGamma (2 * N)) ⊥).map
      (laurentQExpansion (cuspDatumInftyGamma (2 * N)) :
        MeromorphicFunction _ →+* LaurentSeries ℂ) := by
  rw [congruenceField, Subfield.toIntermediateField_toSubfield]

/-- The range of `TauCeti.ModularForm.congruenceLaurentQExpansionRingHom N` is the field `M₂N`. -/
@[simp]
theorem fieldRange_congruenceLaurentQExpansionRingHom (N : ℕ+) :
    (congruenceLaurentQExpansionRingHom N).fieldRange = (congruenceField N).toSubfield := by
  rw [toSubfield_congruenceField, congruenceLaurentQExpansionRingHom, ← RingHom.map_fieldRange,
    Subfield.fieldRange_subtype, toSubfield_coeffIntermediateField]

/-- The elements of the field `M₂N` are those of the span `M₂N`. -/
@[simp]
theorem mem_congruenceField (N : ℕ+) {x : LaurentSeries ℂ} :
    x ∈ congruenceField N ↔ x ∈ congruenceSpan N := by
  rw [← IntermediateField.mem_toSubfield, toSubfield_congruenceField, Subfield.mem_map,
    mem_congruenceSpan_iff]
  simp only [RingHom.coe_coe]

/-- As a `ℚ(λ)`-subspace of the Laurent series, the field `M₂N` is the span `M₂N`. -/
@[simp]
theorem toSubmodule_congruenceField (N : ℕ+) :
    (congruenceField N).toSubalgebra.toSubmodule = congruenceSpan N := by
  ext x
  rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra, mem_congruenceField]

/-- **Raising the level.** The substitution `t ↦ t ^ d` maps the field `M₂N` into the field
`M₂dN`. -/
theorem map_expand_congruenceField_le (N d : ℕ+) :
    (congruenceField N).toSubfield.map (LaurentSeries.expand ℂ d).toRingHom ≤
      (congruenceField (d * N)).toSubfield := by
  refine Subfield.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  rw [IntermediateField.mem_toSubfield, mem_congruenceField] at hx
  rw [Subfield.mem_comap, IntermediateField.mem_toSubfield, mem_congruenceField, PNat.mul_coe]
  exact expand_mem_congruenceSpan d hx

/-- **`M₂N` is a finite extension of `ℚ(λ)`.** -/
instance finiteDimensional_congruenceField (N : ℕ+) :
    FiniteDimensional (lambdaField N) (congruenceField N) := by
  have := finiteDimensional_adjoin_lambdaFunction N
  -- `M₂N` is the image, under the expansion at `∞`, of the functions with rational expansion
  have hrange : congruenceField N =
      Subfield.extendScalars (lambdaField_le_fieldRange_congruenceLaurentQExpansionRingHom N) := by
    refine IntermediateField.toSubfield_injective ?_
    rw [Subfield.extendScalars_toSubfield, fieldRange_congruenceLaurentQExpansionRingHom]
  -- so its degree over `ℚ(λ)` is the degree of that field of functions
  refine FiniteDimensional.of_finrank_pos ?_
  rw [hrange, ← Subfield.relfinrank_eq_finrank_of_le, ← Subfield.finrank_comap,
    ← map_congruenceLaurentQExpansionRingHom_adjoin, Subfield.comap_map]
  exact Module.finrank_pos

/-- The span `M₂N` is finite-dimensional over `ℚ(λ)`. -/
instance finiteDimensional_congruenceSpan (N : ℕ+) :
    FiniteDimensional (lambdaField N) (congruenceSpan N) :=
  toSubmodule_congruenceField N ▸ finiteDimensional_congruenceField N

end TauCeti.ModularForm
