/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The infinite places of a quadratic field `ℚ(√d)`

The signature of `ℚ(√d)` is read off the sign of `d`: for `d < 0` the field is totally complex
and for `0 ≤ d` it is totally real. Both are special cases of the generic square-root criteria
`NumberField.isTotallyComplex_of_sq_ratCast_of_neg` and
`NumberField.isTotallyReal_of_sq_ratCast_of_nonneg`, applied to the generator `θ` with `θ² = d`.
Total reality needs the generator hypothesis as well, since a real square root only forces the
embeddings fixed on `ℚ(θ)` to be real. Combining them,
`NumberField.isTotallyComplex_iff_neg_of_sq_ratCast` shows that `ℚ(√d)` is totally complex exactly
when `d < 0`, both for a presented field and for the model `QuadraticAlgebra ℚ a 0` of a nonsquare
rational `a`.

A field of degree two with two distinct real embeddings `v₁ ≠ v₂` has no further real
embeddings, so an element is totally positive exactly when it is positive at `v₁` and at `v₂`. If
a field of degree two contains a square root `α` of a nonsquare rational number `a = s²` with `s`
real, it has two real places, at which `α` is `s` and `-s`.

An imaginary quadratic field, a totally complex field of degree `2`, has a single infinite place,
the place of either of its two complex embeddings `σ`. Hence its norm and trace are read off `σ`:
`|N(x)| = |σ x|²` and `Tr x = 2 Re (σ x)`.

## Main results

* `NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg`.
* `NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg`.
* `NumberField.isTotallyComplex_iff_neg_of_minpoly_eq_X_sq_sub_C`: `ℚ(θ)` with `θ² = d` is totally
  complex exactly when `d < 0`.
* `NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex`: an imaginary
  quadratic field has a presentation with negative squarefree radicand.
* `QuadraticAlgebra.isTotallyComplex_iff`: `QuadraticAlgebra ℚ a 0` is totally complex exactly
  when `a < 0`.
* `NumberField.eq_or_eq_of_finrank_eq_two`, `NumberField.isTotallyPositive_iff_of_finrank_eq_two`:
  a field of degree two with distinct real embeddings `v₁ ≠ v₂` has no other real embeddings, and
  an element is totally positive exactly when it is positive at `v₁` and at `v₂`.
* `TauCeti.NumberField.exists_realPlaces_of_sq_eq`,
  `TauCeti.NumberField.prod_realPlace_eq_mul_of_finrank_eq_two`: the two real places of a real
  quadratic field, and the product over them.
* `TauCeti.NumberField.infinitePlace_eq_mk_of_finrank_eq_two`: an imaginary quadratic field has a
  single infinite place. Hence (`NumberField.ComplexEmbedding.eq_or_eq_star_of_finrank_eq_two`)
  its complex embeddings are any one of them and its conjugate, with values as in
  `NumberField.ComplexEmbedding.apply_eq_ite_of_finrank_eq_two`, and
  (`NumberField.ComplexEmbedding.prod_eq_mul_star_of_finrank_eq_two`) a product over them has
  these two factors.
* `TauCeti.NumberField.abs_norm_eq_norm_sq_of_finrank_eq_two`,
  `TauCeti.NumberField.trace_eq_two_mul_re_of_finrank_eq_two`: the norm and the trace of an
  imaginary quadratic field through a complex embedding.

## Provenance

`NumberField.ComplexEmbedding.eq_or_eq_star_of_finrank_eq_two`,
`NumberField.ComplexEmbedding.apply_eq_ite_of_finrank_eq_two` and
`NumberField.ComplexEmbedding.prod_eq_mul_star_of_finrank_eq_two` are adapted from
`New.Variety.conjugate_eq_iff_ne`, `New.Variety.apply_eq_ite_comp_eq` and
`New.Variety.pair_star_eq_univ` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from `https://github.com/lsernau/grh-lean`.
-/

public section

open Polynomial NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- **An imaginary quadratic field is totally complex.** Any number field `K` containing an
algebraic integer `θ` with `minpoly ℤ θ = X² - d` and `d < 0` is totally complex — in particular the
imaginary quadratic field `ℚ(√d)`. -/
theorem isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hd : d < 0) : IsTotallyComplex K :=
  isTotallyComplex_of_sq_ratCast_of_neg (x := (θ : K)) (r := (d : ℚ))
    (coe_gen_sq_ratCast hmin) (by exact_mod_cast hd)

/-- **A real quadratic field is totally real.** A number field `K` generated over `ℚ` by an
algebraic integer `θ` with `minpoly ℤ θ = X² - d` and `0 ≤ d` is totally real — in particular
the real quadratic field `ℚ(√d)`. -/
theorem isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) : IsTotallyReal K :=
  isTotallyReal_of_sq_ratCast_of_nonneg (x := (θ : K)) (r := (d : ℚ))
    (coe_gen_sq_ratCast hmin) hgen (by exact_mod_cast hd)

/-- **A quadratic field `ℚ(√d)` is imaginary exactly when `d < 0`.** For a number field generated
by an algebraic integer `θ` with `minpoly ℤ θ = X² - d`, total complexity is equivalent to the
negativity of the radicand. -/
theorem isTotallyComplex_iff_neg_of_minpoly_eq_X_sq_sub_C (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsTotallyComplex K ↔ d < 0 := by
  rw [isTotallyComplex_iff_neg_of_sq_ratCast (coe_gen_sq_ratCast hmin) hgen, Int.cast_lt_zero]

/-- **Imaginary quadratic fields have negative squarefree radicands.** A totally complex number
field of degree `2` over `ℚ` is generated by an algebraic integer `θ` with minimal polynomial
`X² - d` for a negative squarefree integer `d`. -/
theorem exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    ∃ (θ : 𝓞 K) (d : ℤ), minpoly ℤ θ = X ^ 2 - C d ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      Squarefree d ∧ d < 0 := by
  obtain ⟨θ, d, hmin, hgen, hd⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  exact ⟨θ, d, hmin, hgen, hd,
    (isTotallyComplex_iff_neg_of_minpoly_eq_X_sq_sub_C hmin hgen).mp inferInstance⟩

/-- A field of degree two over `ℚ` with two distinct real embeddings `v₁ ≠ v₂` has no other real
embeddings. -/
theorem eq_or_eq_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) {v₁ v₂ : K →+* ℝ} (hv : v₁ ≠ v₂)
    (φ : K →+* ℝ) : φ = v₁ ∨ φ = v₂ := by
  -- Composed with `ℝ → ℂ`, the three embeddings would be distinct complex embeddings of `K`, of
  -- which there are only `finrank ℚ K = 2`.
  by_contra! hφ
  have hι : Function.Injective fun σ : K →+* ℝ ↦ Complex.ofRealHom.comp σ := fun σ τ e ↦
    RingHom.ext fun x ↦ Complex.ofReal_injective (RingHom.congr_fun e x)
  have h3 : 2 < Fintype.card (K →+* ℂ) := Fintype.two_lt_card_iff.2
    ⟨_, _, _, hι.ne hv, hι.ne hφ.1.symm, hι.ne hφ.2.symm⟩
  rw [Embeddings.card, hK] at h3
  exact lt_irrefl _ h3

/-- In a field of degree two over `ℚ` with distinct real embeddings `v₁ ≠ v₂`, an element is
totally positive exactly when it is positive at `v₁` and at `v₂`. -/
theorem isTotallyPositive_iff_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) {v₁ v₂ : K →+* ℝ}
    (hv : v₁ ≠ v₂) {x : K} : IsTotallyPositive x ↔ 0 < v₁ x ∧ 0 < v₂ x := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ isTotallyPositive_iff.2 fun w hw ↦ ?_⟩
  · obtain ⟨w₁, hw₁, e₁⟩ := InfinitePlace.exists_embedding_of_isReal_eq v₁
    obtain ⟨w₂, hw₂, e₂⟩ := InfinitePlace.exists_embedding_of_isReal_eq v₂
    exact ⟨e₁ ▸ isTotallyPositive_iff.1 h w₁ hw₁, e₂ ▸ isTotallyPositive_iff.1 h w₂ hw₂⟩
  · rcases eq_or_eq_of_finrank_eq_two hK hv (InfinitePlace.embedding_of_isReal hw) with e | e <;>
      rw [e] <;> assumption

end NumberField

open NumberField.InfinitePlace

namespace TauCeti.NumberField

section RealPlaces

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- In a number field of degree two with two distinct real places `w ≠ w'`, a product over the real
places is the product of the factors at `w` and `w'`. -/
theorem prod_realPlace_eq_mul_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) {M : Type*}
    [CommMonoid M] {w w' : {w : InfinitePlace K // w.IsReal}} (h : w ≠ w')
    (f : {w : InfinitePlace K // w.IsReal} → M) : ∏ v, f v = f w * f w' := by
  have hinj {u u' : {w : InfinitePlace K // w.IsReal}}
      (hu : embedding_of_isReal u.property = embedding_of_isReal u'.property) : u = u' :=
    Subtype.ext <| InfinitePlace.ext _ _ fun k ↦ by
      rw [← norm_embedding_of_isReal u.property, ← norm_embedding_of_isReal u'.property, hu]
  exact Fintype.prod_eq_mul _ _ h fun v hv ↦
    absurd (NumberField.eq_or_eq_of_finrank_eq_two hK (mt hinj h) (embedding_of_isReal v.property))
      (not_or.mpr ⟨mt hinj hv.1, mt hinj hv.2⟩)

/-- **The real places of a real quadratic field.** Let `K` be a number field of degree two that
contains a square root `α` of a nonsquare rational number `a`, and let `s` be a real square root of
`a`. Then `K` has two distinct real places, at which `α` is `s` and `-s`. -/
theorem exists_realPlaces_of_sq_eq (hK : Module.finrank ℚ K = 2) {a : ℚ} {α : K}
    (hα : α ^ 2 = algebraMap ℚ K a) (ha : ¬IsSquare a) {s : ℝ} (hs : s ^ 2 = a) :
    ∃ w w' : {w : InfinitePlace K // w.IsReal}, w ≠ w' ∧
      embedding_of_isReal w.property α = s ∧ embedding_of_isReal w'.property α = -s := by
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hK hα ha
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simpa using hs.symm⟩
  have : IsTotallyReal K := NumberField.isTotallyReal_of_sq_ratCast_of_nonneg hα
    (IntermediateField.adjoin_eq_top_iff.mp htop) (Rat.cast_nonneg.mp (hs ▸ sq_nonneg s))
  -- Composing a real embedding with the conjugation of `K` changes the sign of the image of `α`.
  obtain ⟨φ, φ', hφ, hφ'⟩ : ∃ φ φ' : K →+* ℝ, φ α = s ∧ φ' α = -s := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let φ := embedding_of_isReal (IsTotallyReal.isReal w)
    obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hK htop hα
    have hφτ : (φ.comp (τ : K →+* K)) α = -φ α := by simp [hτ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show φ α ^ 2 = s ^ 2 by rw [← map_pow, hα, hs]; simp)
      with h | h
    · exact ⟨φ, _, h, by rw [hφτ, h]⟩
    · exact ⟨_, φ, by rw [hφτ, h, neg_neg], h⟩
  obtain ⟨w, hw, rfl⟩ := exists_embedding_of_isReal_eq φ
  obtain ⟨w', hw', rfl⟩ := exists_embedding_of_isReal_eq φ'
  refine ⟨⟨w, hw⟩, ⟨w', hw'⟩, fun h ↦ ?_, hφ, hφ'⟩
  cases h
  exact hs0 (self_eq_neg.mp (hφ.symm.trans hφ'))

end RealPlaces

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- An imaginary quadratic field has a single infinite place: every infinite place is the place of
either complex embedding `σ`. -/
theorem infinitePlace_eq_mk_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ)
    (w : InfinitePlace K) : w = InfinitePlace.mk σ := by
  refine Fintype.card_le_one_iff.mp ?_ _ _
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    nrComplexPlaces_eq_one_of_finrank_eq_two hK]

/-- In an imaginary quadratic field the absolute value of the norm of `x` is `|σ x|²`, for either
complex embedding `σ`. -/
theorem abs_norm_eq_norm_sq_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ)
    (x : K) : |(Algebra.norm ℚ x : ℝ)| = ‖σ x‖ ^ 2 := by
  rw [← Rat.cast_abs, ← prod_eq_abs_norm, Fintype.prod_eq_single (InfinitePlace.mk σ)
    fun w hw ↦ (hw (infinitePlace_eq_mk_of_finrank_eq_two hK σ w)).elim, apply,
    IsTotallyComplex.mult_eq]

/-- In an imaginary quadratic field the trace of `x` is `2 Re (σ x)`, for either complex
embedding `σ`. -/
theorem trace_eq_two_mul_re_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ)
    (x : K) : (Algebra.trace ℚ K x : ℝ) = 2 * (σ x).re := by
  classical
  rw [← InfinitePlace.sum_mult_mul_re_embedding_eq_trace, Fintype.sum_eq_single (InfinitePlace.mk σ)
    fun w hw ↦ (hw (infinitePlace_eq_mk_of_finrank_eq_two hK σ w)).elim,
    IsTotallyComplex.mult_eq]
  rcases embedding_mk_eq σ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

end TauCeti.NumberField

namespace NumberField.ComplexEmbedding

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- The complex embeddings of an imaginary quadratic field are `σ` and its conjugate. -/
theorem eq_or_eq_star_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) (σ τ : K →+* ℂ) :
    τ = σ ∨ τ = star σ :=
  (InfinitePlace.mk_eq_iff.1
    (TauCeti.NumberField.infinitePlace_eq_mk_of_finrank_eq_two hK τ (InfinitePlace.mk σ))).imp
      Eq.symm Eq.symm

/-- The value at `x` of a complex embedding `τ` of an imaginary quadratic field is `σ x` if `τ = σ`,
and the conjugate of `σ x` otherwise. -/
theorem apply_eq_ite_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) (σ τ : K →+* ℂ)
    [Decidable (τ = σ)] (x : K) : τ x = if τ = σ then σ x else star (σ x) := by
  split_ifs with h
  · rw [h]
  · rw [(eq_or_eq_star_of_finrank_eq_two hK σ τ).resolve_left h, RingHom.star_apply]

/-- A product over the complex embeddings of an imaginary quadratic field is the product of the
factors at `σ` and at its conjugate. -/
theorem prod_eq_mul_star_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) {M : Type*} [CommMonoid M]
    (σ : K →+* ℂ) (f : (K →+* ℂ) → M) : ∏ τ, f τ = f σ * f (star σ) :=
  Fintype.prod_eq_mul σ (star σ)
    (fun h ↦ IsTotallyComplex.complexEmbedding_not_isReal σ (isReal_iff.2 h.symm))
    fun τ hτ ↦ absurd (eq_or_eq_star_of_finrank_eq_two hK σ τ) (not_or.2 hτ)

end NumberField.ComplexEmbedding

namespace QuadraticAlgebra

/-- **The model `ℚ(√a)` is imaginary exactly when `a < 0`.** For a nonsquare rational `a`, the
number field `QuadraticAlgebra ℚ a 0`, generated by `ω` with `ω² = a`, is totally complex exactly
when `a` is negative. -/
@[simp] theorem isTotallyComplex_iff {a : ℚ} [Fact (¬ IsSquare a)] :
    IsTotallyComplex (QuadraticAlgebra ℚ a 0) ↔ a < 0 := by
  have hω : (ω : QuadraticAlgebra ℚ a 0) ^ 2 = algebraMap ℚ _ a := by
    simp [sq, omega_mul_omega_eq_algebraMap]
  exact isTotallyComplex_iff_neg_of_sq_ratCast hω adjoin_omega_eq_top

end QuadraticAlgebra
