/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Perfect.ValuationRing

/-!
# The perfect affine line and its point at infinity

The affine line, as a functor on perfect algebras of characteristic `p` over a commutative ring `R`,
sends `S` to its underlying set (`TauCeti.CommAlgCat.PerfectFpAlgCat.affineLine`). Natural maps from
a functor `X` to the affine line are the regular functions on `X`.

Over a perfect field `k` of characteristic `p`, the perfect affine line is the spectrum of the
perfection `A` of `k[t]`, and the germ of the perfect projective line at infinity is the spectrum of
the perfection `V` of `k⟦s⟧`, with `s = t⁻¹`. The ring `V` is a valuation ring, and `t ↦ s⁻¹` maps
`A` to its field of fractions `E`. The projective line has only constant functions: if `x ∈ A` and
`y ∈ V` agree in `E`, then the value of `x` at `t = 0` is the value of `y` at `s = 0`
(`TauCeti.CommAlgCat.PerfectFpAlgCat.exists_affineLine_germ_infinity`). So a regular function on a
functor `X` takes the same value at the two ends of a map from the projective line to `X`, given by
a family over `A` and an extension of its generic fibre to `V`.

## Main definitions

* `TauCeti.CommAlgCat.PerfectFpAlgCat.affineLine`: the affine line on perfect algebras.

## Main results

* `Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq`: a polynomial in `s⁻¹` which is a power series
  in `s` has the same constant coefficient as that power series.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_affineLine_germ_infinity`: the same for the perfect
  affine line and the germ of the perfect projective line at infinity.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §3, for perfect schemes.
-/

public section

open CategoryTheory CommAlgCat
open scoped Polynomial PowerSeries

universe w u

/-- Let `φ` be an injective ring map out of `k⟦X⟧` for which `φ X` has an inverse `t`. If a
polynomial `P`, evaluated at `t`, is the image of a power series `B`, then `P` and `B` have the same
constant coefficient. This says that the projective line has only constant functions. -/
theorem Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq {k E : Type*} [CommRing k] [CommRing E]
    {φ : k⟦X⟧ →+* E} (hφ : Function.Injective φ) {t : E} (ht : t * φ PowerSeries.X = 1)
    {P : k[X]} {B : k⟦X⟧} (h : P.eval₂ (φ.comp PowerSeries.C) t = φ B) :
    P.eval 0 = PowerSeries.constantCoeff B := by
  let _ : Invertible t := .mk (φ PowerSeries.X) (mul_comm t _ ▸ ht) ht
  have hcoe (Q : k[X]) : φ Q = Q.eval₂ (φ.comp PowerSeries.C) (φ PowerSeries.X) := by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  -- The reversed polynomial is `X ^ n * B`, where `n` is the degree of `P`.
  have key : (P.reverse : k⟦X⟧) = PowerSeries.X ^ P.natDegree * B := by
    have hrev := Polynomial.eval₂_reverse_mul_pow (φ.comp PowerSeries.C) t P
    rw [show ⅟t = φ PowerSeries.X from invOf_eq_right_inv ht] at hrev
    refine hφ ?_
    rw [hcoe, map_mul, ← h, ← hrev, map_pow, mul_left_comm, ← mul_pow, mul_comm _ t, ht, one_pow,
      mul_one]
  have := congrArg (PowerSeries.coeff P.natDegree) key
  rw [PowerSeries.coeff_X_pow_mul'] at this
  simpa [Polynomial.coeff_reverse, Polynomial.coeff_zero_eq_eval_zero] using this

/-- The version of `Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq` for the perfections `A` of
`k[X]` and `V` of `k⟦X⟧`: if `x : A`, evaluated at `t`, and `y : V` have the same image in `E`, then
`x` and `y` have the same value at `X = 0`. -/
private theorem lift_evalRingHom_eq_lift_constantCoeff {p : ℕ} [Fact p.Prime] {k E A V : Type*}
    [CommRing k] [CharP k p] [PerfectRing k p] [CommRing E] [CommRing A] [CharP A p]
    [CommRing V] [CharP V p] (iA : k[X] →+* A) (iV : k⟦X⟧ →+* V) [CharP k⟦X⟧ p]
    [IsPRadical iA p] [IsPRadical iV p] {α : A →+* E} {β : V →+* E}
    (hβ : Function.Injective (β.comp iV)) (hα : α (iA Polynomial.X) * β (iV PowerSeries.X) = 1)
    (hαβ : ∀ c, α (iA (Polynomial.C c)) = β (iV (PowerSeries.C c))) {x : A} {y : V}
    (h : α x = β y) :
    PerfectRing.lift iA (Polynomial.evalRingHom 0) p x =
      PerfectRing.lift iV PowerSeries.constantCoeff p y := by
  -- A common `p`-power of `x` and `y` comes from a polynomial `P` and a power series `B`.
  obtain ⟨n, P, hP⟩ := IsPRadical.pow_mem iA p x
  obtain ⟨m, B, hB⟩ := IsPRadical.pow_mem iV p y
  have hx : x ^ p ^ (n + m) = iA (P ^ p ^ m) := by rw [map_pow, hP, pow_add, pow_mul]
  have hy : y ^ p ^ (n + m) = iV (B ^ p ^ n) := by
    rw [map_pow, hB, pow_add, mul_comm, pow_mul]
  have hPB : (P ^ p ^ m).eval₂ ((β.comp iV).comp PowerSeries.C) (α (iA Polynomial.X)) =
      β.comp iV (B ^ p ^ n) := calc
    _ = α.comp iA (P ^ p ^ m) := by
      rw [← Polynomial.coe_eval₂RingHom]
      exact RingHom.congr_fun (Polynomial.ringHom_ext (by simp [hαβ]) (by simp)) _
    _ = _ := by rw [RingHom.comp_apply, RingHom.comp_apply, ← hx, ← hy, map_pow, map_pow, h]
  refine (PerfectRing.bijective_frobenius (R := k) (p := p ^ (n + m))).1 ?_
  dsimp only
  rw [← map_pow, ← map_pow, hx, hy,
    PerfectRing.lift_comp_apply, PerfectRing.lift_comp_apply]
  exact Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq hβ hα hPB

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable (p : ℕ)

/-- The affine line on perfect `R`-algebras of characteristic `p`: it sends an algebra to its
underlying set. Natural maps `X ⟶ affineLine p R` are the regular functions on `X`. -/
abbrev affineLine (R : Type u) [CommRing R] : PerfectFpAlgCat.{w} p R ⥤ Type w :=
  ObjectProperty.ι _ ⋙ forget _

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- `k` as a perfect algebra over itself. -/
local notation "k₀" => ofPerfectRing (p := p) (S := k) (CharP.cast_eq_zero k p)

/-- **The perfect affine line and its point at infinity.** Let `k` be a perfect field of
characteristic `p`. There are perfect `k`-algebras `A` and `V` with `p`-radical maps
`iA : k[X] → A` and `iV : k⟦X⟧ → V`, so that `A` is the perfection of `k[t]` for `t = iA X`, and `V`
is the perfection of `k⟦s⟧` for `s = iV X`. The ring `V` is a valuation ring, with field of
fractions `E`. There are a map `α : A → E` with `α t * s = 1`, and points `a₀ : A → k` and
`v₀ : V → k` with `a₀ t = 0` and `v₀ s = 0`, such that whenever `x ∈ A` and `y ∈ V` agree in `E`,
then `a₀ x = v₀ y`. -/
theorem exists_affineLine_germ_infinity :
    ∃ (A V : PerfectFpAlgCat.{u} p k) (E : PerfectFpAlgCat.{u} p V.obj)
      (α : A ⟶ (perfectRestrictScalars (algebraMap k V.obj)).obj E)
      (a₀ : A ⟶ k₀) (v₀ : V ⟶ k₀) (iA : k[X] →ₐ[k] A.obj) (iV : k⟦X⟧ →ₐ[k] V.obj)
      (_ : IsDomain V.obj), IsPRadical (iA : k[X] →+* A.obj) p ∧
        IsPRadical (iV : k⟦X⟧ →+* V.obj) p ∧ ValuationRing V.obj ∧ IsFractionRing V.obj E.obj ∧
        α.hom.hom (iA Polynomial.X) * (perfectStructureMap E).hom.hom (iV PowerSeries.X) = 1 ∧
        a₀.hom.hom (iA Polynomial.X) = 0 ∧ v₀.hom.hom (iV PowerSeries.X) = 0 ∧
        ∀ x y, α.hom.hom x = (perfectStructureMap E).hom.hom y →
          a₀.hom.hom x = v₀.hom.hom y := by
  -- The characteristic `p` is not zero, because `x ↦ x ^ p` is injective on `k`.
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right fun h ↦
    zero_ne_one <| (PerfectRing.bijective_frobenius (R := k) (p := p)).1 (by simp [h])⟩
  -- The rings `V₀`, `A₀` and `E₀` underlying `V`, `A` and `E`.
  have : CharP k⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  let V₀ := PerfectClosure k⟦X⟧ p
  let A₀ := PerfectClosure k[X] p
  let iV : k⟦X⟧ →+* V₀ := PerfectClosure.of _ p
  let iA : k[X] →+* A₀ := PerfectClosure.of _ p
  have : IsDomain V₀ := IsPRadical.isDomain iV p
  have : ValuationRing V₀ := IsPRadical.valuationRing iV p
  let E₀ := FractionRing V₀
  have : PerfectRing E₀ p := IsFractionRing.perfectRing V₀ p
  let β : V₀ →+* E₀ := algebraMap V₀ E₀
  have hβ : Function.Injective β := IsFractionRing.injective V₀ E₀
  have : CharP E₀ p := charP_of_injective_ringHom hβ p
  have hβV : Function.Injective (β.comp iV) := hβ.comp (IsPRadical.injective iV p)
  have hs : β (iV PowerSeries.X) ≠ 0 :=
    (map_ne_zero_iff (β.comp iV) hβV).2 PowerSeries.X_ne_zero
  let α₀ : A₀ →+* E₀ := PerfectRing.lift iA (Polynomial.eval₂RingHom
    ((β.comp iV).comp PowerSeries.C) (β (iV PowerSeries.X))⁻¹) p
  have hαX : α₀ (iA Polynomial.X) = (β (iV PowerSeries.X))⁻¹ :=
    (PerfectRing.lift_comp_apply iA _ p _).trans (Polynomial.eval₂_X _ _)
  have hαC (c : k) : α₀ (iA (Polynomial.C c)) = β (iV (PowerSeries.C c)) :=
    (PerfectRing.lift_comp_apply iA _ p _).trans (Polynomial.eval₂_C _ _)
  have hα : α₀ (iA Polynomial.X) * β (iV PowerSeries.X) = 1 := by rw [hαX, inv_mul_cancel₀ hs]
  -- The same rings and maps in the category of perfect `k`-algebras.
  let _ : Algebra k V₀ := (iV.comp PowerSeries.C).toAlgebra
  let _ : Algebra k A₀ := (iA.comp Polynomial.C).toAlgebra
  let a₀ : A₀ →ₐ[k] k := { PerfectRing.lift iA (Polynomial.evalRingHom 0) p with
    commutes' _ := (PerfectRing.lift_comp_apply iA _ p _).trans Polynomial.eval_C }
  let v₀ : V₀ →ₐ[k] k := { PerfectRing.lift iV PowerSeries.constantCoeff p with
    commutes' c := (PerfectRing.lift_comp_apply iV _ p _).trans (PowerSeries.constantCoeff_C c) }
  let V : PerfectFpAlgCat.{u} p k := ⟨.of k V₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing V₀ p), CharP.cast_eq_zero V₀ p⟩⟩
  let A : PerfectFpAlgCat.{u} p k := ⟨.of k A₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing A₀ p), CharP.cast_eq_zero A₀ p⟩⟩
  let E : PerfectFpAlgCat.{u} p V.obj := ⟨.of V₀ E₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing E₀ p), CharP.cast_eq_zero E₀ p⟩⟩
  let α : A.obj →ₐ[k] ((perfectRestrictScalars (algebraMap k V.obj)).obj E).obj :=
    { α₀ with commutes' := hαC }
  have hE (y : V₀) : (perfectStructureMap E).hom.hom y = β y :=
    perfectStructureMap_hom_hom_apply E y
  exact ⟨A, V, E, ObjectProperty.homMk
      (ofHom (Y := ((perfectRestrictScalars (algebraMap k V.obj)).obj E).obj) α),
    ObjectProperty.homMk (ofHom a₀), ObjectProperty.homMk (ofHom v₀),
    { iA with commutes' _ := rfl }, { iV with commutes' _ := rfl }, inferInstanceAs (IsDomain V₀),
    inferInstanceAs (IsPRadical iA p), inferInstanceAs (IsPRadical iV p),
    inferInstanceAs (ValuationRing V₀), inferInstanceAs (IsFractionRing V₀ E₀),
    (congrArg (α₀ (iA Polynomial.X) * ·) (hE _)).trans hα,
    (PerfectRing.lift_comp_apply iA _ p _).trans Polynomial.eval_X,
    (PerfectRing.lift_comp_apply iV _ p _).trans PowerSeries.constantCoeff_X,
    fun _ y hxy ↦ lift_evalRingHom_eq_lift_constantCoeff iA iV hβV hα hαC (hxy.trans (hE y))⟩

end TauCeti.CommAlgCat.PerfectFpAlgCat
