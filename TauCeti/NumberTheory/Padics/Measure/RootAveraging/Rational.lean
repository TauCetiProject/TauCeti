/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.RootAveraging.Integral
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Root averaging for integral rational series

An integral series represented by `P / Q`, with `Q(0)` a unit, remains a rational function
under every root translation. Its integral root average therefore becomes a finite sum of
rational functions in the fraction field of `ℂ_p⟦X⟧`. This identifies the bounded psi
operator on these series without substituting an arbitrary rational function into a formal
series with nonzero constant term.

The identity descends to any coefficient domain `R` containing a primitive `p`-th root of
unity and embedded in `ℂ_p` compatibly with `ℤ_p`, for example a cyclotomic extension of `ℚ_p`
or its ring of integers. There the translated denominators are still nonzero, and the average
is computed in the fraction field of `R⟦X⟧`, so no coefficients beyond `R` are needed.

## Main results

* `IsPrimitiveRoot.mul_map_subst_psiSeries_eq_sum_div`: rational root averaging over `ℂ_p`.
* `TauCeti.IwasawaAveraging.eval₂_mul_one_add_X_sub_one_ne_zero`: the translated denominators
  over a coefficient ring mapping to `ℂ_p` are nonzero.
* `IsPrimitiveRoot.mul_map_subst_psiSeries_eq_sum_div_of_injective`: rational root averaging
  over a coefficient domain embedded in `ℂ_p`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.3–3.5.5, equations (3-5), (3-6), and (3-9).
-/

public section

open PowerSeries TauCeti TauCeti.IwasawaAveraging
open PadicComplex (continuous_integralCoefficientMap isTopologicallyNilpotent_sub_one)

variable {p : ℕ} [Fact p.Prime]

local notation "κ" =>
  RingHom.comp C (RingHom.comp (algebraMap ℚ_[p] ℂ_[p]) PadicInt.Coe.ringHom)
local notation "ι" => algebraMap (PowerSeries ℂ_[p]) (FractionRing (PowerSeries ℂ_[p]))

namespace TauCeti.IwasawaAveraging

/-- If `Q * F = P` as integral power series and `Q` has unit constant coefficient,
translation by a power of a `p`-th root of unity sends `F` to the quotient of the
translated polynomials `P` and `Q` in the fraction field of `ℂ_p⟦X⟧`. -/
theorem cyclotomicTranslate_eq_div (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (F : PowerSeries ℤ_[p]) (hF : (Q : PowerSeries ℤ_[p]) * F = P) :
    ι (PowerSeries.map (𝓞_ℂ_[p]).subtype (cyclotomicTranslate
      (continuous_integralCoefficientMap p) (isTopologicallyNilpotent_sub_one p ζ hζ) i F)) =
      ι (P.eval₂ κ (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1)) /
        ι (Q.eval₂ κ (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1)) := by
  apply (eq_div_iff ((isUnit_eval₂_cyclotomicTranslate p ζ hζ i Q hQ).map ι).ne_zero).2
  have h := congrArg
    (fun S ↦ ι (PowerSeries.map (𝓞_ℂ_[p]).subtype (cyclotomicTranslate
      (continuous_integralCoefficientMap p) (isTopologicallyNilpotent_sub_one p ζ hζ) i S))) hF
  simpa only [map_mul, map_cyclotomicTranslate_coe p ζ hζ, mul_comm] using h

/-- Extending coefficients along a map `e : R → ℂ_p` compatible with the inclusions of `ℤ_p`
sends a translated polynomial over `R` to the translated polynomial over `ℂ_p`. -/
private theorem map_eval₂_mul_one_add_X_sub_one {R : Type*} [CommRing R] (ζ : R) (i : ℕ)
    (j : ℤ_[p] →+* R) (e : R →+* ℂ_[p])
    (hj : e.comp j = (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
    (S : Polynomial ℤ_[p]) :
    PowerSeries.map e (S.eval₂ (C.comp j) (C (ζ ^ i) * (1 + X) - 1)) =
      S.eval₂ κ (C (e ζ ^ i) * (1 + X) - 1) := by
  have hcoeff : (PowerSeries.map e).comp (C.comp j) = κ := by
    ext a : 1
    simp [← hj]
  rw [Polynomial.hom_eval₂, hcoeff]
  simp

/-- Descent of the nonvanishing of translated denominators: if a ring `R` maps to `ℂ_p`
compatibly with the coefficient maps from `ℤ_p`, then a polynomial with unit constant term
remains nonzero after translation by a `p`-th root of unity of `R` and extension of
coefficients to `R`. -/
theorem eval₂_mul_one_add_X_sub_one_ne_zero {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ p = 1)
    (i : ℕ) (j : ℤ_[p] →+* R) (e : R →+* ℂ_[p])
    (hj : e.comp j = (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
    (Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    Q.eval₂ (C.comp j) (C (ζ ^ i) * (1 + X) - 1) ≠ 0 := by
  have hζ' : e ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
  have hmem : e ζ ∈ 𝓞_ℂ_[p] := PadicComplexInt.mem_iff_norm_le_one.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, hζ'⟩).norm_eq_one.le
  have hunit := isUnit_eval₂_cyclotomicTranslate p ⟨e ζ, hmem⟩ (Subtype.ext (by simpa using hζ'))
    i Q hQ
  intro h
  have h' := congrArg (PowerSeries.map e) h
  rw [map_eval₂_mul_one_add_X_sub_one ζ i j e hj, map_zero] at h'
  exact hunit.ne_zero h'

end TauCeti.IwasawaAveraging

namespace IsPrimitiveRoot

/-- For every primitive `p`-th root in `ℂ_p`, the bounded psi projection of an integral
rational series is its finite root average, expressed as rational functions. -/
theorem mul_map_subst_psiSeries_eq_sum_div {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (F : PowerSeries ℤ_[p]) (hF : (Q : PowerSeries ℤ_[p]) * F = P) :
    (p : FractionRing (PowerSeries ℂ_[p])) *
        ι (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          ((psiSeries p F).subst ((1 + X) ^ p - 1))) =
      ∑ i : Fin p, ι (P.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
        ι (Q.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  have hnorm : ‖ζ‖ = 1 := (hζ.isOfFinOrder (Fact.out : p.Prime).ne_zero).norm_eq_one
  have hmem : ζ ∈ 𝓞_ℂ_[p] := PadicComplexInt.mem_iff_norm_le_one.2 hnorm.le
  let ζ₀ : 𝓞_ℂ_[p] := ⟨ζ, hmem⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ p :=
    hζ.of_map_of_injective (f := (𝓞_ℂ_[p]).subtype) Subtype.val_injective
  have h := congrArg (fun S ↦ ι (PowerSeries.map (𝓞_ℂ_[p]).subtype S))
    (hζ₀.sum_cyclotomicTranslate F).symm
  simp only [map_mul, map_natCast, map_sum,
    cyclotomicTranslate_eq_div ζ₀ hζ₀.pow_eq_one _ P Q hQ F hF] at h
  convert h using 1
  congr 2
  ext n
  simp

/-- Rational root averaging over a coefficient domain `R` containing a primitive `p`-th root
of unity, such as a cyclotomic extension of `ℚ_p` or its ring of integers. Given a ring map
`j : ℤ_p → R` and an embedding `e : R → ℂ_p` compatible with the inclusion of `ℤ_p`, the
bounded psi projection of an integral rational series `P / Q`, with `Q(0)` a unit, is its
finite root average, computed in the fraction field of `R⟦X⟧`. -/
theorem mul_map_subst_psiSeries_eq_sum_div_of_injective {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (j : ℤ_[p] →+* R) {e : R →+* ℂ_[p]}
    (he : Function.Injective e)
    (hj : e.comp j = (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
    (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (F : PowerSeries ℤ_[p]) (hF : (Q : PowerSeries ℤ_[p]) * F = P) :
    (p : FractionRing (PowerSeries R)) *
        algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
          (PowerSeries.map j ((psiSeries p F).subst ((1 + X) ^ p - 1))) =
      ∑ i : Fin p,
        algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
          (P.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
        algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
          (Q.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  have hg : Function.Injective
      ((algebraMap (PowerSeries ℂ_[p]) (FractionRing (PowerSeries ℂ_[p]))).comp
        (PowerSeries.map e)) :=
    (IsFractionRing.injective _ _).comp (PowerSeries.map_injective e he)
  have hmap (G : PowerSeries ℤ_[p]) : PowerSeries.map e (PowerSeries.map j G) =
      PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) G := by
    rw [← hj, PowerSeries.map_comp, RingHom.comp_apply]
  apply (IsFractionRing.lift hg).injective
  simp only [map_mul, map_natCast, map_sum, map_div₀, IsFractionRing.lift_algebraMap,
    RingHom.comp_apply, map_eval₂_mul_one_add_X_sub_one _ _ j e hj, hmap]
  exact (hζ.map_of_injective he).mul_map_subst_psiSeries_eq_sum_div P Q hQ F hF

end IsPrimitiveRoot

namespace TauCeti

-- Over `ℤ_2`, which contains the primitive square root `-1`, the dyadic average keeps the
-- factor two and the translated constant term of `-2 - X`.
example (P Q : Polynomial ℤ_[2]) (hQ : IsUnit (Q.coeff 0)) (F : ℤ_[2]⟦X⟧)
    (hF : (Q : ℤ_[2]⟦X⟧) * F = P) :
    (2 : FractionRing ℤ_[2]⟦X⟧) *
        algebraMap ℤ_[2]⟦X⟧ (FractionRing ℤ_[2]⟦X⟧) ((psiSeries 2 F).subst ((1 + X) ^ 2 - 1)) =
      algebraMap ℤ_[2]⟦X⟧ (FractionRing ℤ_[2]⟦X⟧) (P.eval₂ C X) /
          algebraMap ℤ_[2]⟦X⟧ (FractionRing ℤ_[2]⟦X⟧) (Q.eval₂ C X) +
        algebraMap ℤ_[2]⟦X⟧ (FractionRing ℤ_[2]⟦X⟧) (P.eval₂ C (-2 - X)) /
          algebraMap ℤ_[2]⟦X⟧ (FractionRing ℤ_[2]⟦X⟧) (Q.eval₂ C (-2 - X)) := by
  have hζ : IsPrimitiveRoot (-1 : ℤ_[2]) 2 :=
    IsPrimitiveRoot.neg_one_iff.2 (by norm_num)
  have he : Function.Injective ((algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom) :=
    (algebraMap ℚ_[2] ℂ_[2]).injective.comp Subtype.val_injective
  have h := hζ.mul_map_subst_psiSeries_eq_sum_div_of_injective (RingHom.id ℤ_[2]) he
    (RingHom.comp_id _) P Q hQ F hF
  have ht : C (-1 : ℤ_[2]) * (1 + X) - 1 = (-2 - X : ℤ_[2]⟦X⟧) := by
    simp only [map_neg, map_one]
    ring
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_one, one_mul,
    add_sub_cancel_left, ht, RingHom.comp_id, PowerSeries.map_id] at h
  exact_mod_cast h

end TauCeti
