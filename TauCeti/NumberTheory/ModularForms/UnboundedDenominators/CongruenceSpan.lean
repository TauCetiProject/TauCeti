/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.BoundedDenominatorSpan
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QExpansion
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
  (`TauCeti.ModularForm.isCongruenceGenerator_iff_exists`), and are determined by their expansion
  (`TauCeti.ModularForm.IsCongruenceGenerator.eq_of_laurentQExpansion_eq`).
* `TauCeti.ModularForm.congruenceSpan`: the `ℚ(λ)`-span `M₂N` of their expansions, with its
  universal property `TauCeti.ModularForm.congruenceSpan_le_iff`.
* `TauCeti.ModularForm.mem_congruenceSpan_iff`: `M₂N` is the set of expansions of the meromorphic
  functions on `X(2 N)` with rational coefficients.
* `TauCeti.ModularForm.congruenceField`: `M₂N` as an intermediate field of `ℂ⸨t⸩ / ℚ(λ)`, finite
  over `ℚ(λ)`.
* `TauCeti.ModularForm.expand_mem_congruenceSpan`: the substitution `t ↦ t ^ d` maps `M₂N` into
  `M₂dN`.
* `TauCeti.ModularForm.congruenceSpan_le_boundedDenominatorSpan`: `M₂N ⊆ R₂N`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, Definition 4.2.1(1) and Lemmas 4.2.2–4.2.3,
  pp. 655–656.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped IntermediateField MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.ModularForm

/-! ### The generators -/

/-- A **generator of the congruence span** at level `2 N`: a weak form `f` of weight `0` on
`Γ(2 N)` whose Laurent expansion in `exp (2 π i τ / (2 N))` has rational coefficients, that is
coefficients in the prime subfield `⊥` of `ℂ`. -/
def IsCongruenceGenerator (N : ℕ) (f : ℍ → ℂ) : Prop :=
  IsWeakForm (Gamma (2 * N)) 0 f ∧
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ TauCeti.LaurentSeries.coeffSubfield ⊥

/-- A generator of `M₂N` is a weight-zero weak form on `Γ(2 N)` each of whose Laurent coefficients
is a rational number. -/
theorem isCongruenceGenerator_iff {N : ℕ} {f : ℍ → ℂ} :
    IsCongruenceGenerator N f ↔ IsWeakForm (Gamma (2 * N)) 0 f ∧
      ∀ n, ∃ r : ℚ, (r : ℂ) = (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f).coeff n := by
  rw [IsCongruenceGenerator, TauCeti.LaurentSeries.mem_coeffSubfield]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨a, b, -, hb, h⟩ := Subfield.exists_isCoprime_of_mem_bot h
    exact ⟨a / b, by push_cast; exact (eq_div_of_mul_eq hb h).symm⟩
  · exact hr ▸ SubfieldClass.ratCast_mem _ r

/-- The constant function `1` is a generator of `M₂N`. -/
theorem isCongruenceGenerator_one (N : ℕ) : IsCongruenceGenerator N 1 :=
  ⟨isWeakForm_const 1, by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_one]
    exact one_mem _⟩

/-- **`λ` is a generator of `M₂N`**: it is a weak form on `Γ(2) ⊇ Γ(2 N)` with an integral
expansion. -/
theorem isCongruenceGenerator_modularLambda (N : ℕ+) :
    IsCongruenceGenerator N fun τ ↦ modularLambda τ :=
  ⟨isWeakForm_modularLambda.mono (Gamma_le_Gamma_of_dvd (dvd_mul_right 2 _)),
    laurentQExpansion_modularLambda_mem_coeffSubfield N ⊥⟩

/-- The Laurent expansion at `∞` of a function on `X(2 N)` is the expansion in
`exp (2 π i τ / (2 N))` of its pullback to the upper half-plane. -/
private theorem laurentQExpansion_eq (N : ℕ+)
    (F : MeromorphicFunction ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient) :
    laurentQExpansion (cuspDatumInftyGamma (2 * N)) F =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ))
        fun τ ↦ F.finitePart (ofQuotient (Quotient.mk _ τ)) := by
  rw [laurentQExpansion_cuspDatumInftyGamma, Nat.cast_mul, Nat.cast_ofNat]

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
    rw [← laurentQExpansion_eq]
    exact TauCeti.LaurentSeries.mem_coeffSubfield.mpr ((mem_coeffSubfield _).mp hF)

namespace IsCongruenceGenerator

variable {N : ℕ} {f g : ℍ → ℂ}

/-- The cusp function of a generator of `M₂N` at period `2 N` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction (hf : IsCongruenceGenerator N f) :
    _root_.MeromorphicAt (cuspFunction (2 * (N : ℝ)) f) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zero_period
  · have : NeZero N := ⟨hN⟩
    simpa using hf.1.meromorphicAt_cuspFunction_level

/-- Products of generators of `M₂N` are generators. -/
theorem mul (hf : IsCongruenceGenerator N f) (hg : IsCongruenceGenerator N g) :
    IsCongruenceGenerator N (f * g) := by
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hf.meromorphicAt_cuspFunction
    hg.meromorphicAt_cuspFunction]
  exact mul_mem hf.2 hg.2

/-- **The `q`-expansion principle**: a generator of `M₂N` is determined by its expansion. -/
theorem eq_of_laurentQExpansion_eq {N : ℕ+} (hf : IsCongruenceGenerator N f)
    (hg : IsCongruenceGenerator N g)
    (h : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) f =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g) : f = g := by
  have hFG : hf.1.meromorphicFunction = hg.1.meromorphicFunction :=
    laurentQExpansion_injective (cuspDatumInftyGamma (2 * N)) (by simpa using h)
  funext τ
  rw [← hf.1.finitePart_meromorphicFunction_ofQuotient_mk, hFG,
    hg.1.finitePart_meromorphicFunction_ofQuotient_mk]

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

/-- **The congruence span** `M₂N`: the `ℚ(λ)`-span, inside the Laurent series in
`t = exp (2 π i τ / (2 N))`, of the expansions of the weight-zero weak forms on `Γ(2 N)` with
rational coefficients (`TauCeti.ModularForm.IsCongruenceGenerator N`). -/
def congruenceSpan (N : ℕ) : Submodule (lambdaField N) (LaurentSeries ℂ) :=
  Submodule.span (lambdaField N)
    (TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) '' {f | IsCongruenceGenerator N f})

/-- The expansion of a generator lies in `M₂N`. -/
theorem laurentQExpansion_mem_congruenceSpan {N : ℕ} {f : ℍ → ℂ}
    (hf : IsCongruenceGenerator N f) :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ congruenceSpan N :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- `M₂N` is the smallest `ℚ(λ)`-subspace containing the expansions of the generators. -/
theorem congruenceSpan_le_iff {N : ℕ} {p : Submodule (lambdaField N) (LaurentSeries ℂ)} :
    congruenceSpan N ≤ p ↔ ∀ f, IsCongruenceGenerator N f →
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ p := by
  rw [congruenceSpan, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]

/-- **`M₂N ⊆ R₂N`**: congruence modular functions with rational coefficients have bounded
denominators. -/
theorem congruenceSpan_le_boundedDenominatorSpan (N : ℕ+) :
    congruenceSpan N ≤ boundedDenominatorSpan N :=
  congruenceSpan_le_iff.mpr fun _ hf ↦
    laurentQExpansion_mem_boundedDenominatorSpan hf.isBoundedDenominatorGenerator

/-- `1 ∈ M₂N`. -/
@[simp]
theorem one_mem_congruenceSpan (N : ℕ) : 1 ∈ congruenceSpan N := by
  have := laurentQExpansion_mem_congruenceSpan (isCongruenceGenerator_one N)
  rwa [TauCeti.UpperHalfPlane.laurentQExpansion_one] at this

/-- **`ℚ(λ) ⊆ M₂N`**: every element of `ℚ(λ)` at level `2 N` lies in `M₂N`. -/
@[simp]
theorem coe_mem_congruenceSpan (N : ℕ) (x : lambdaField N) :
    (x : LaurentSeries ℂ) ∈ congruenceSpan N := by
  have := (congruenceSpan N).smul_mem x (one_mem_congruenceSpan N)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

/-! ### `M₂N` as a function field -/

/-- `λ`, as an element of the field of functions on `X(2 N)` with rational expansion at `∞`. -/
private def lambdaFunction (N : ℕ+) : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥ :=
  ⟨(isCongruenceGenerator_modularLambda N).1.meromorphicFunction, by
    rw [mem_coeffIntermediateField, mem_coeffSubfield, ← TauCeti.LaurentSeries.mem_coeffSubfield,
      IsWeakForm.laurentQExpansion_meromorphicFunction]
    simpa using (isCongruenceGenerator_modularLambda N).2⟩

/-- The expansion at `∞` on the field of functions on `X(2 N)` with rational expansion there. -/
private def expansionHom (N : ℕ+) :
    coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥ →+* LaurentSeries ℂ :=
  (laurentQExpansion (cuspDatumInftyGamma (2 * N)) :
    MeromorphicFunction ((Gamma (2 * N)).map sl2zToPSL2R).CompactifiedQuotient →+*
      LaurentSeries ℂ).comp (algebraMap _ _)

private theorem expansionHom_apply (N : ℕ+)
    (F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
    expansionHom N F = laurentQExpansion (cuspDatumInftyGamma (2 * N)) F :=
  rfl

private theorem expansionHom_lambdaFunction (N : ℕ+) :
    expansionHom N (lambdaFunction N) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) fun τ ↦ modularLambda τ := by
  rw [expansionHom_apply, lambdaFunction, IsWeakForm.laurentQExpansion_meromorphicFunction]
  simp

/-- The expansion maps the subfield `ℚ(λ)` of the function field of `X(2 N)` onto
`lambdaField N`. -/
private theorem map_expansionHom_adjoin (N : ℕ+) :
    ((⊥ : Subfield ℂ)⟮lambdaFunction N⟯).toSubfield.map (expansionHom N) = lambdaField N := by
  rw [IntermediateField.adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, expansionHom_lambdaFunction]
  refine le_antisymm (Subfield.closure_le.mpr ?_) (lambdaField_le_iff.mpr <|
    Subfield.subset_closure (Or.inr rfl))
  rintro _ (⟨_, ⟨c, rfl⟩, rfl⟩ | rfl)
  · have h : ((expansionHom N).comp (algebraMap (⊥ : Subfield ℂ) _)) c ∈
        (⊥ : Subfield (LaurentSeries ℂ)) := by
      rw [← Subfield.map_bot ((expansionHom N).comp (algebraMap (⊥ : Subfield ℂ) _)),
        Subsingleton.elim (⊥ : Subfield (⊥ : Subfield ℂ)) ⊤]
      exact Subfield.mem_map.mpr ⟨c, Subfield.mem_top c, rfl⟩
    exact bot_le (a := lambdaField N) h
  · exact laurentQExpansion_modularLambda_mem_lambdaField N

private theorem transcendental_lambdaFunction (N : ℕ+) :
    Transcendental (⊥ : Subfield ℂ) (lambdaFunction N) := by
  intro h
  refine (transcendental_laurentQExpansion_modularLambda N).restrictScalars (R := (⊥ : Subfield ℂ))
    (algebraMap (⊥ : Subfield ℂ) ℂ).injective ?_
  rw [← expansionHom_lambdaFunction]
  exact (h.algHom (coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥).val).algHom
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
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rw [Set.mem_singleton_iff.mp ha, mem_holomorphicSubalgebra, Set.forall_mem_range]
    refine fun p ↦ Quotient.inductionOn p fun τ ↦ ?_
    simp [lambdaFunction]
  | algebraMap c => exact (holomorphicSubalgebra _).algebraMap_mem (c : ℂ)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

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
      (algebraMap _ _) rfl)

private theorem expansionHom_mem_congruenceSpan (N : ℕ+)
    (F : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥) :
    expansionHom N F ∈ congruenceSpan N := by
  obtain ⟨y, hy, hy₀, hyF⟩ := exists_mul_mem_holomorphicSubalgebra N F
  have hgen : IsCongruenceGenerator N _ := (isCongruenceGenerator_iff_exists N).mpr
    ⟨_, mem_coeffIntermediateField.mp (y * F).property, fun τ ↦
      (coe_finitePart (mem_holomorphicSubalgebra.mp hyF _ ⟨Quotient.mk _ τ, rfl⟩)).symm⟩
  have hspan : expansionHom N (y * F) ∈ congruenceSpan N := by
    rw [expansionHom_apply, laurentQExpansion_eq]
    exact laurentQExpansion_mem_congruenceSpan hgen
  have hyl : expansionHom N y ∈ lambdaField N := by
    rw [← map_expansionHom_adjoin]
    exact Subfield.mem_map.mpr ⟨y, IntermediateField.algebra_adjoin_le_adjoin _ _ hy, rfl⟩
  have hsmul : (⟨_, hyl⟩ : lambdaField N)⁻¹ • expansionHom N (y * F) = expansionHom N F := by
    rw [map_mul, Subfield.smul_def, smul_eq_mul, Subfield.coe_inv]
    exact inv_mul_cancel_left₀ (by simpa using hy₀) _
  exact hsmul ▸ (congruenceSpan N).smul_mem _ hspan

/-- **`M₂N` is the function field of `X(2 N)` over `ℚ`.** A Laurent series lies in `M₂N` exactly
when it is the expansion at `∞` of a meromorphic function on `X(2 N)` and has rational coefficients.
Such a function may have poles in the upper half-plane, unlike the generators of `M₂N`. -/
theorem mem_congruenceSpan_iff (N : ℕ+) {x : LaurentSeries ℂ} :
    x ∈ congruenceSpan N ↔ ∃ F ∈ coeffSubfield (cuspDatumInftyGamma (2 * N)) ⊥,
      laurentQExpansion (cuspDatumInftyGamma (2 * N)) F = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨F, hF, hx⟩ ↦ hx ▸ expansionHom_mem_congruenceSpan N
    ⟨F, mem_coeffIntermediateField.mpr hF⟩⟩
  have hle : lambdaField N ≤ (expansionHom N).fieldRange :=
    lambdaField_le_iff.mpr ⟨lambdaFunction N, expansionHom_lambdaFunction N⟩
  have hspan : congruenceSpan N ≤ ((expansionHom N).fieldRange.toIntermediateField
      fun a : lambdaField N ↦ hle a.property).toSubmodule := by
    refine congruenceSpan_le_iff.mpr fun f hf ↦ ?_
    obtain ⟨F, hF, hFf⟩ := (isCongruenceGenerator_iff_exists N).mp hf
    refine ⟨⟨F, mem_coeffIntermediateField.mpr hF⟩, ?_⟩
    rw [expansionHom_apply, laurentQExpansion_eq]
    exact congrArg _ (funext fun τ ↦ finitePart_of_eq_coe (hFf τ))
  obtain ⟨F, hF⟩ := hspan hx
  exact ⟨F, mem_coeffIntermediateField.mp F.property, hF⟩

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

/-- The elements of the field `M₂N` are those of the span `M₂N`. -/
@[simp]
theorem mem_congruenceField (N : ℕ+) {x : LaurentSeries ℂ} :
    x ∈ congruenceField N ↔ x ∈ congruenceSpan N :=
  Subfield.mem_map.trans (mem_congruenceSpan_iff N).symm

/-- As a `ℚ(λ)`-subspace of the Laurent series, the field `M₂N` is the span `M₂N`. -/
@[simp]
theorem toSubmodule_congruenceField (N : ℕ+) :
    (congruenceField N).toSubalgebra.toSubmodule = congruenceSpan N :=
  Submodule.ext fun _ ↦ mem_congruenceField N

/-- **`M₂N` is a finite extension of `ℚ(λ)`.** -/
instance finiteDimensional_congruenceField (N : ℕ+) :
    FiniteDimensional (lambdaField N) (congruenceField N) := by
  have := finiteDimensional_adjoin_lambdaFunction N
  -- the expansion is semilinear along the isomorphism from `ℚ(λ)` onto `lambdaField N`
  let σ : (⊥ : Subfield ℂ)⟮lambdaFunction N⟯ →+* lambdaField N :=
    ((expansionHom N).comp (algebraMap _ _)).codRestrict (lambdaField N) fun a ↦
      map_expansionHom_adjoin N ▸ Subfield.mem_map.mpr ⟨a, a.property, rfl⟩
  have : RingHomSurjective σ := ⟨fun ⟨x, hx⟩ ↦ by
    rw [← map_expansionHom_adjoin] at hx
    obtain ⟨a, ha, hax⟩ := Subfield.mem_map.mp hx
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩
  let φ : coeffIntermediateField (cuspDatumInftyGamma (2 * N)) ⊥ →ₛₗ[σ] congruenceField N :=
    { toFun F :=
        ⟨expansionHom N F, (mem_congruenceField N).mpr (expansionHom_mem_congruenceSpan N F)⟩
      map_add' F G := Subtype.ext (map_add _ F G)
      map_smul' a F := Subtype.ext <|
        (congrArg (expansionHom N) (Algebra.smul_def a F)).trans (map_mul _ _ _) }
  refine Module.Finite.of_surjective φ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨F, hF, hFx⟩ := (mem_congruenceSpan_iff N).mp ((mem_congruenceField N).mp hx)
  exact ⟨⟨F, mem_coeffIntermediateField.mpr hF⟩, Subtype.ext hFx⟩

/-- The span `M₂N` is finite-dimensional over `ℚ(λ)`. -/
instance finiteDimensional_congruenceSpan (N : ℕ+) :
    FiniteDimensional (lambdaField N) (congruenceSpan N) :=
  toSubmodule_congruenceField N ▸ finiteDimensional_congruenceField N

end TauCeti.ModularForm
