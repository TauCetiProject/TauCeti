/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport

/-!
# Cyclotomic extensions and subfields of CM fields

A field algebraic over `ℚ` is totally real or CM exactly when every product `c₁ c₂` of two
complex conjugations of an algebraic closure of `ℚ` fixes it pointwise
(`TauCeti.NumberField.isTotallyReal_or_isCMField_iff`). Two consequences follow.

* A field embedded in a totally real or CM field is totally real or CM, since the products `c₁ c₂`
  fixing the larger field fix the smaller one. If the smaller field is totally complex, for
  instance because it contains a CM field, it is CM. In particular every intermediate field of an
  extension of CM fields is CM.
* A cyclotomic extension `L` of a totally real or CM field `K` is totally real or CM, and it is CM
  when `K` is. Every complex conjugation inverts roots of unity, so each `c₁ c₂` fixes the roots of
  unity, as well as `K`, and hence the field `L` they generate over `K`. The set of orders of the
  adjoined roots of unity may be infinite.
* For a CM field `E` in a normal extension `Ω` of `ℚ`, a subgroup of `Gal(Ω/E)` fixes a CM field
  as soon as it contains every composite `c₁ ∘ c` of a complex conjugation `c₁` of `Ω` with one
  fixed ring automorphism `c` restricting to the complex conjugation of `E`. On the fixed field
  every complex conjugation then acts as `c` does, so the products `c₁ c₂` fix it.

## Main results

* `TauCeti.NumberField.isTotallyReal_or_isCMField_of_algebra`: a field embedded in a totally real
  or CM field is totally real or CM.
* `NumberField.IsCMField.of_algebra`: a totally complex field embedded in a CM field is CM.
* `IntermediateField.isCMField`: an intermediate field of a CM field over a totally complex base,
  for instance an intermediate field of an extension of CM fields, is CM.
* `TauCeti.NumberField.isTotallyReal_or_isCMField_of_isCyclotomicExtension`: a cyclotomic
  extension of a totally real or CM field is totally real or CM.
* `NumberField.IsCMField.of_isCyclotomicExtension`: a cyclotomic extension of a CM field is CM.
* `TauCeti.NumberField.isCMField_fixedField`: the fixed field of a subgroup of `Gal(Ω/E)`
  containing every `c₁ ∘ c`, `c₁` a complex conjugation, is CM.
* `TauCeti.NumberField.IsCMField.induction_on_type`: a statement about a CM field follows from its
  proof for the CM fields in `Type` isomorphic to it.

## References

* J. S. Milne, *Complex Multiplication*, Chapter I, Corollary 1.5 and Remark 1.6.
-/

public section

open NumberField

namespace TauCeti.NumberField

/-- **A field embedded in a totally real or CM field is totally real or CM.** Every product of
two complex conjugations fixing the image of `L` fixes the image of `F`. -/
theorem isTotallyReal_or_isCMField_of_algebra (F L : Type*) [Field F] [CharZero F] [Field L]
    [CharZero L] [Algebra.IsIntegral ℚ L] [Algebra F L] (h : IsTotallyReal L ∨ IsCMField L) :
    IsTotallyReal F ∨ IsCMField F := by
  let τ : L →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : L →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  rw [isTotallyReal_or_isCMField_iff (τ.comp (algebraMap F L))]
  exact fun c₁ hc₁ c₂ hc₂ x ↦ (isTotallyReal_or_isCMField_iff τ).mp h c₁ hc₁ c₂ hc₂ _

/-- **A cyclotomic extension of a totally real or CM field is totally real or CM.** Every product
of two complex conjugations fixes the image of `K` and the roots of unity, which generate `L` over
`K`. -/
theorem isTotallyReal_or_isCMField_of_isCyclotomicExtension (S : Set ℕ) (K L : Type*) [Field K]
    [CharZero K] [Algebra.IsIntegral ℚ K] [Field L] [CharZero L] [Algebra K L]
    [IsCyclotomicExtension S K L] (h : IsTotallyReal K ∨ IsCMField K) :
    IsTotallyReal L ∨ IsCMField L := by
  have := IsCyclotomicExtension.integral S K L
  have : Algebra.IsIntegral ℚ L := Algebra.IsIntegral.trans K
  let τ : L →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : L →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  have hK := (isTotallyReal_or_isCMField_iff (τ.comp (algebraMap K L))).mp h
  rw [isTotallyReal_or_isCMField_iff τ]
  intro c₁ hc₁ c₂ hc₂ x
  induction IsCyclotomicExtension.adjoin_roots (S := S) (A := K) x using
    Algebra.adjoin_induction with
  | mem y hy =>
    -- A complex conjugation inverts the root of unity `τ y`, which has absolute value one
    -- under every embedding into `ℂ`; so `c₁ c₂` fixes it.
    obtain ⟨n, -, hn, hy⟩ := hy
    have hτy : τ y ^ n = 1 := by rw [← map_pow, hy, map_one]
    have hinv {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ complexConjugations _) :
        c (τ y) = (τ y)⁻¹ := by
      obtain ⟨ι, hι⟩ := mem_complexConjugations_iff.mp hc
      apply ι.injective
      rw [hι.eq, map_inv₀, Complex.star_def]
      exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow, hτy, map_one]) hn)).symm
    rw [hinv hc₂, map_inv₀, hinv hc₁, inv_inv]
  | algebraMap r => exact hK c₁ hc₁ c₂ hc₂ r
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | mul y z _ _ hy hz => simp only [map_mul, hy, hz]

open IntermediateField in
/-- **A fixed field containing the conjugations over a CM field is CM.** Let `E` be a CM field in a
normal extension `Ω` of `ℚ` and `c` a ring automorphism of `Ω` restricting to the complex
conjugation of `E`. If a subgroup `H` of `Gal(Ω/E)` contains every automorphism `c₁ ∘ c` with `c₁` a
complex conjugation of `Ω`, then the fixed field of `H` is CM. -/
theorem isCMField_fixedField {E Ω : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E]
    [IsCMField E] [Field Ω] [CharZero Ω] [Normal ℚ Ω] [Algebra E Ω] {c : Ω ≃+* Ω}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (IsCMField.complexConj E x))
    {H : Subgroup (Ω ≃ₐ[E] Ω)}
    (hH : ∀ g : Ω ≃ₐ[E] Ω, (∃ c₁ ∈ complexConjugations Ω, ∀ x, g x = c₁ (c x)) → g ∈ H) :
    IsCMField (fixedField H) := by
  have : IsTotallyComplex (fixedField H) := isTotallyComplex_of_algebra E _
  have : Algebra.IsIntegral ℚ (fixedField H) :=
    .of_injective (IsScalarTower.toAlgHom ℚ (fixedField H) Ω) (fixedField H).val.injective
  -- A complex conjugation `c₁` composed with `c` fixes `E`, so it lies in `H`.
  have hfix {c₁ : Gal(Ω/ℚ)} (hc₁ : c₁ ∈ complexConjugations Ω) (y : fixedField H) :
      c₁ (c y) = y := by
    refine (mem_fixedField_iff H _).mp y.prop
      (AlgEquiv.ofCommutes (c.trans (c₁ : Ω ≃+* Ω)) fun e ↦ ?_) (hH _ ⟨c₁, hc₁, fun _ ↦ rfl⟩)
    simp [hc, apply_eq_complexConj_of_isCMField hc₁ (algebraMap E Ω)]
  refine ((isTotallyReal_or_isCMField_iff (fixedField H).val.toRingHom).mpr
    fun c₁ hc₁ c₂ hc₂ y ↦ ?_).resolve_left IsTotallyComplex.not_isTotallyReal
  -- `c₂ y = c y`, since `c₂` sends `c y` back to `y`.
  have h₂ : c₂ (y : Ω) = c y := apply_eq_of_apply_eq_of_mem_complexConjugations hc₂ (hfix hc₂ y)
  simpa [h₂] using hfix hc₁ y

end TauCeti.NumberField

namespace NumberField.IsCMField

/-- **A totally complex field embedded in a CM field is CM.** It is totally real or CM
(`TauCeti.NumberField.isTotallyReal_or_isCMField_of_algebra`), and not totally real. -/
theorem of_algebra (F L : Type*) [Field F] [CharZero F] [IsTotallyComplex F] [Field L]
    [CharZero L] [Algebra.IsIntegral ℚ L] [IsCMField L] [Algebra F L] : IsCMField F := by
  have : Algebra.IsIntegral ℚ F :=
    Algebra.IsIntegral.of_injective (IsScalarTower.toAlgHom ℚ F L) (algebraMap F L).injective
  exact (TauCeti.NumberField.isTotallyReal_or_isCMField_of_algebra F L (.inr ‹_›)).resolve_left
    IsTotallyComplex.not_isTotallyReal

/-- **A cyclotomic extension of a CM field is CM.** For any set `S` of orders of roots of unity,
an extension `L` of a CM field `K` with `IsCyclotomicExtension S K L` is CM. -/
theorem of_isCyclotomicExtension (S : Set ℕ) (K L : Type*) [Field K] [CharZero K]
    [Algebra.IsIntegral ℚ K] [IsCMField K] [Field L] [CharZero L] [Algebra K L]
    [IsCyclotomicExtension S K L] : IsCMField L := by
  have := IsCyclotomicExtension.integral S K L
  have : Algebra.IsIntegral ℚ L := Algebra.IsIntegral.trans K
  have : IsTotallyComplex L := isTotallyComplex_of_algebra K L
  exact (TauCeti.NumberField.isTotallyReal_or_isCMField_of_isCyclotomicExtension S K L
    (.inr ‹_›)).resolve_left IsTotallyComplex.not_isTotallyReal

end NumberField.IsCMField

namespace TauCeti.NumberField.IsCMField

/-- **Reduction to CM fields in `Type`.** A proposition `P` about a CM field `L : Type*` follows
from its proof for every CM field `L' : Type` with a ring isomorphism `L' ≃+* L`. Such a field
exists, namely the copy `Shrink L` of `L`; this transports results that rely on the norm index
theorem, which is available for fields in `Type`. -/
theorem induction_on_type (L : Type*) [Field L] [NumberField L] [IsCMField L] {P : Prop}
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [IsCMField L'], (L' ≃+* L) → P) : P := by
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let e : Shrink.{0} L ≃+* L := Shrink.ringEquiv L
  have : NumberField (Shrink.{0} L) := .of_ringEquiv L (Shrink.{0} L) e.symm
  have : IsTotallyComplex (Shrink.{0} L) := ⟨fun w ↦
    (InfinitePlace.isComplex_equivOfRingEquiv_iff e w).mp (IsTotallyComplex.isComplex _)⟩
  let : Algebra (Shrink.{0} L) L := e.toRingHom.toAlgebra
  have : IsCMField (Shrink.{0} L) := NumberField.IsCMField.of_algebra _ L
  exact h _ e

end TauCeti.NumberField.IsCMField

namespace IntermediateField

variable {K L : Type*} [Field K] [IsTotallyComplex K] [Field L] [CharZero L]
  [Algebra.IsIntegral ℚ L] [IsCMField L] [Algebra K L]

/-- **An intermediate field of a CM field over a totally complex base is CM.** It is totally
complex, as an extension of the totally complex field `K`, and it embeds in the CM field `L`. In
particular every intermediate field of an extension of CM fields is CM. -/
instance isCMField (K' : IntermediateField K L) : IsCMField K' :=
  have : IsTotallyComplex K' := isTotallyComplex_of_algebra K K'
  IsCMField.of_algebra K' L

end IntermediateField
