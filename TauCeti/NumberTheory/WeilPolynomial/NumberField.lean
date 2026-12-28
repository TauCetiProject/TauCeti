/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.WeilPolynomial.Basic
import TauCeti.NumberTheory.WeilPolynomial.SplittingField
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# The number field of an irreducible Weil polynomial

For `P : ℤ[X]` with `P` irreducible over `ℚ`, the field `ℚ(π) = ℚ[X]/(P)` is a number field of
degree `natDegree P`. It is the field in which the Frobenius `π` of a Weil polynomial lives. If `P`
is a Weil `q`-polynomial, then the maximal real subfield of `ℚ(π)` is `ℚ(π + q/π)`. If in addition
`P` has no real root, then `ℚ(π)` is a CM field, and `ℚ(π + q/π)` has degree `natDegree P / 2` over
`ℚ`.

## Main definitions

* `TauCeti.weilNumberField`: the `ℚ`-algebra `ℚ[X]/(P)`, a number field if `P` is irreducible
  over `ℚ`.

## Main results

* `TauCeti.finrank_weilNumberField`: its degree over `ℚ` is `natDegree P`.
* `TauCeti.IsWeilPolynomial.isCMField_weilNumberField`: if `P` is a Weil
  `q`-polynomial without real root, then `ℚ(π)` is a CM field.
* `TauCeti.IsWeilPolynomial.maximalRealSubfield_weilNumberField`: for a Weil `q`-polynomial
  `P`, the maximal real subfield of `ℚ(π)` is `ℚ(π + q/π)`.
* `TauCeti.IsWeilPolynomial.two_mul_finrank_adjoin_root_add_div`: for a Weil `q`-polynomial
  `P` without real root, twice the degree of `ℚ(π + q/π)` over `ℚ` is `natDegree P`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, exposé 352, 1968/69.
-/

public section

open Polynomial NumberField

namespace TauCeti

/-- The quotient `ℚ`-algebra `ℚ(π) = ℚ[X]/(P)` of a polynomial `P : ℤ[X]`, where `π` is
`AdjoinRoot.root`. If `P` is irreducible over `ℚ`, then it is a field and a number field. -/
abbrev weilNumberField (P : ℤ[X]) : Type := AdjoinRoot (P.map (Int.castRingHom ℚ))

/-- The generator `π` of `ℚ(π)` is a root of `P`. -/
@[simp]
theorem aeval_root_weilNumberField (P : ℤ[X]) :
    aeval (AdjoinRoot.root (P.map (Int.castRingHom ℚ))) P = 0 :=
  (aeval_map_algebraMap ℚ _ P).symm.trans (AdjoinRoot.eval₂_root _)

/-- The degree of `ℚ[X]/(P)` over `ℚ` is the degree of `P`. Both sides are zero for `P = 0`. -/
theorem finrank_weilNumberField (P : ℤ[X]) :
    Module.finrank ℚ (weilNumberField P) = P.natDegree :=
  finrank_quotient_span_eq_natDegree.trans
    (natDegree_map_eq_of_injective (RingHom.injective_int _) P)

/-- The complex roots of a Weil `q`-polynomial `P`, seen over `ℚ`,
lie on the circle `star z * z = q`. -/
private theorem IsWeilPolynomial.star_mul_self_of_mem_roots_map {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (σ : ℚ →+* ℂ) (r : ℂ)
    (hr : r ∈ ((P.map (Int.castRingHom ℚ)).map σ).roots) : star r * r = σ q := by
  have hr' : r ∈ P.aroots ℂ := by
    rwa [Polynomial.map_map, RingHom.ext_int (σ.comp _) (algebraMap ℤ ℂ)] at hr
  rw [map_natCast]
  exact hP.star_mul_self_of_mem_aroots hr'

variable {P : ℤ[X]} [hirr : Fact (Irreducible (P.map (Int.castRingHom ℚ)))]

variable {q : ℕ}

/-- If `P` is a Weil `q`-polynomial without real root, irreducible over `ℚ`, then `ℚ(π)` is a CM
field. -/
theorem IsWeilPolynomial.isCMField_weilNumberField (hP : IsWeilPolynomial q P)
    (hreal : ∀ x : ℝ, aeval x P ≠ 0) : IsCMField (weilNumberField P) := by
  have : IsTotallyComplex (weilNumberField P) :=
    isTotallyComplex_of_aeval_eq_zero_of_forall_aeval_ne_zero (AdjoinRoot.eval₂_root _)
      fun x ↦ by simpa only [← algebraMap_int_eq, aeval_map_algebraMap] using hreal x
  have hL : IntermediateField.adjoin ℚ (P.rootSet (weilNumberField P)) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_of_algebra
    rw [eq_top_iff]
    exact AdjoinRoot.adjoinRoot_eq_top.symm.trans_le (Algebra.adjoin_mono
      (Set.singleton_subset_iff.mpr
        (mem_rootSet.mpr ⟨hP.monic.ne_zero, aeval_root_weilNumberField P⟩)))
  exact (hP.isTotallyReal_or_isCMField hL).resolve_left IsTotallyComplex.not_isTotallyReal

/-- If `P` is a Weil `q`-polynomial, irreducible over `ℚ`, then the maximal real subfield of `ℚ(π)`
is `ℚ(π + q/π)`. If `P` has a real root, this is all of `ℚ(π)`. -/
theorem IsWeilPolynomial.maximalRealSubfield_weilNumberField (hP : IsWeilPolynomial q P) :
    maximalRealSubfield (weilNumberField P) =
      (IntermediateField.adjoin ℚ {(AdjoinRoot.root (P.map (Int.castRingHom ℚ)) +
         q / AdjoinRoot.root (P.map (Int.castRingHom ℚ)) : weilNumberField P)}).toSubfield := by
  rw [← map_natCast (algebraMap ℚ (weilNumberField P)) q]
  exact maximalRealSubfield_eq_toSubfield_adjoin_add_div (E := ℚ) hirr.out.ne_zero
    ((aeval_map_algebraMap ℚ _ P).trans (aeval_root_weilNumberField P)) AdjoinRoot.adjoinRoot_eq_top
    hP.star_mul_self_of_mem_roots_map

/-- If `P` is a Weil `q`-polynomial without real root, irreducible over `ℚ`, then twice the degree
of `ℚ(π + q/π)` over `ℚ` is the degree of `P`. -/
theorem IsWeilPolynomial.two_mul_finrank_adjoin_root_add_div (hP : IsWeilPolynomial q P)
    (hreal : ∀ x : ℝ, aeval x P ≠ 0) :
    2 * Module.finrank ℚ (IntermediateField.adjoin ℚ
      {(AdjoinRoot.root (P.map (Int.castRingHom ℚ)) +
         q / AdjoinRoot.root (P.map (Int.castRingHom ℚ)) : weilNumberField P)}) = P.natDegree := by
  have := hP.isCMField_weilNumberField hreal
  have h : Module.finrank ℚ (maximalRealSubfield (weilNumberField P)) =
      Module.finrank ℚ (IntermediateField.adjoin ℚ
        {(AdjoinRoot.root (P.map (Int.castRingHom ℚ)) +
           q / AdjoinRoot.root (P.map (Int.castRingHom ℚ)) : weilNumberField P)}) := by
    rw [hP.maximalRealSubfield_weilNumberField, IntermediateField.finrank_toSubfield_left]
  rw [← h, ← finrank_weilNumberField P,
    IsCMField.finrank_eq_two_mul_finrank_maximalRealSubfield (weilNumberField P)]

end TauCeti
