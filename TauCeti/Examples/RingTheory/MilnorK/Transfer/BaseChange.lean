/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.MilnorK.Transfer.BaseChange
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.CoefficientMap

/-!
# Checks for the base change of the simple transfer

For a field extension `F' / F` and a monic irreducible polynomial `π = ∏ᵢ πᵢ ^ eᵢ` over `F`, the
base change formula `res_{F'/F} ∘ N_π = Σᵢ eᵢ · N_{πᵢ} ∘ resᵢ`
(`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`) is checked here as follows.

* In degree zero, where each transfer is multiplication by a degree, it is the identity
  `deg π = Σᵢ eᵢ deg πᵢ`.
* If the minimal polynomial of `a` stays irreducible over `F'`, then
  `res ∘ N_{a/F} = N_{a/F'} ∘ res`.
* Over the transcendental extension `ℚ(u)` of `ℚ`, the polynomial `t² − 2` stays irreducible, so
  base change compares the transfers at `t² − 2` over `ℚ` and over `ℚ(u)`; here `ℚ(u)(t)` is not
  finite over `ℚ(t)`. The place `t − u` of `ℚ(u)(t)` lies over no finite place of `ℚ(t)`: its order
  is trivial on `ℚ(t)`, and its residue vanishes on the image of `K_*ᴹ(ℚ(t))`.
* Over the field `ℚ_p` of `p`-adic numbers, the completion of `ℚ` at `p`, infinite over `ℚ`, every
  `π` is separable, so all the multiplicities `eᵢ` are one.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.MilnorK.BaseChangeChecks

/-! ### Degree zero -/

/-- **Degree zero.** On `K_0ᴹ = ℤ` the transfer at `π` is multiplication by `deg π`, so base change
along `F' / F` reads `deg π = Σᵢ eᵢ deg πᵢ`. -/
example {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) :
    ((π : F[X]).natDegree : ℤ) = ∑ᶠ q : ((π : F[X]).map (algebraMap F F')).Factors,
      (multiplicity (q : F'[X]) ((π : F[X]).map (algebraMap F F')) : ℤ) *
        (q : F'[X]).natDegree := by
  have := Factors.finite ((Polynomial.map_ne_zero_iff (algebraMap F F').injective).2
    π.property.2.ne_zero)
  let _ := Fintype.ofFinite ((π : F[X]).map (algebraMap F F')).Factors
  -- The class `1` of `K_0ᴹ` comes from `K_0ᴹ(F)` and from `K_0ᴹ(F')`.
  have h₁ : (degreeZeroEquiv 1 : degree (F[X] ⧸ Ideal.span {(π : F[X])}) 0) =
      degreeMap (algebraMap F _) 0 (degreeZeroEquiv 1) :=
    Subtype.ext (by simp only [coe_degreeMap, coe_degreeZeroEquiv, Int.cast_one, map_one])
  have h₂ (q : ((π : F[X]).map (algebraMap F F')).Factors) :
      degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) 0 (degreeZeroEquiv 1) =
        degreeMap (algebraMap F' _) 0 (degreeZeroEquiv 1) :=
    Subtype.ext (by simp only [coe_degreeMap, coe_degreeZeroEquiv, Int.cast_one, map_one])
  have h₃ : degreeMap (algebraMap F F') 0 (degreeZeroEquiv 1) = degreeZeroEquiv 1 :=
    Subtype.ext (by simp only [coe_degreeMap, coe_degreeZeroEquiv, Int.cast_one, map_one])
  have h := degreeMap_algebraMap_ratFuncPlaceTransfer (F' := F') π (degreeZeroEquiv 1)
  simp only [h₂, ratFuncPlaceTransfer_degreeMap_algebraMap, finsum_eq_sum_of_fintype] at h
  rw [h₁, ratFuncPlaceTransfer_degreeMap_algebraMap, map_nsmul, h₃] at h
  apply_fun degreeZeroEquiv.symm at h
  simp only [map_nsmul, map_sum, smul_smul, LinearEquiv.symm_apply_apply,
    Nat.smul_one_eq_cast] at h
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast h

/-! ### A minimal polynomial that stays irreducible -/

/-- **A minimal polynomial that stays irreducible.** If the minimal polynomial `π` of `a` stays
irreducible over `F'`, then `res ∘ N_{a/F} = N_{a/F'} ∘ res`, where `N_{a/F'}` is the transfer at
the place `π` of `F'(t)`. -/
example {F F' E : Type*} [Field F] [Field F'] [Field E] [Algebra F F'] [Algebra F E] {a : E}
    (h : IsIntegral F a) (hπ : Irreducible ((minpoly F a).map (algebraMap F F'))) {n : ℕ}
    (x : degree F⟮a⟯ n) :
    degreeMap (algebraMap F F') n (simpleTransfer h n x) =
      ratFuncPlaceTransfer F' n ⟨(minpoly F a).map (algebraMap F F'), (minpoly.monic h).map _, hπ⟩
        (degreeMap (Ideal.quotientMap (Ideal.span {(minpoly F a).map (algebraMap F F')})
          (mapRingHom (algebraMap F F'))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)) n
          (degreeMap ((IntermediateField.adjoinRootEquivAdjoin F h).symm :
            F⟮a⟯ →+* AdjoinRoot (minpoly F a)) n x)) := by
  rw [simpleTransfer_apply]
  exact degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible (minpolyPlace h) hπ _

/-! ### A transcendental extension -/

/-- `2` is not the square of a rational number. -/
theorem sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := fun hb ↦
  Rat.isSquare_ofNat_iff.not.2 Nat.prime_two.not_isSquare ⟨b, by rw [← hb, sq]⟩

/-- The polynomial `t² − 2` is monic and irreducible over `ℚ`. -/
theorem monic_irreducible_X_sq_sub_two :
    (X ^ 2 - C 2 : ℚ[X]).Monic ∧ Irreducible (X ^ 2 - C 2 : ℚ[X]) :=
  ⟨monic_X_pow_sub_C _ two_ne_zero, irreducible_X_pow_sub_C_of_prime Nat.prime_two sq_ne_two⟩

/-- The polynomial `t² − 2` stays irreducible over `ℚ(u)`: the leading coefficient of a square root
of `2` in `ℚ(u)` would be a square root of `2` in `ℚ`. -/
theorem irreducible_X_sq_sub_two_map_ratFunc :
    Irreducible ((X ^ 2 - C 2 : ℚ[X]).map (algebraMap ℚ (RatFunc ℚ))) := by
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
    sq_ne_two (RatFunc.leadingCoeffHom b) ?_
  rw [← map_pow, hb, ← map_ofNat RatFunc.C 2, RatFunc.leadingCoeffHom_C]

/-- **A transcendental extension.** Over `ℚ(u)` the polynomial `t² − 2` stays irreducible, and
base change compares the transfers at `t² − 2` over `ℚ` and over `ℚ(u)`, although `ℚ(u)(t)` is not
finite over `ℚ(t)`. -/
example {n : ℕ} (x : degree (ℚ[X] ⧸ Ideal.span {X ^ 2 - C 2}) n) :
    degreeMap (algebraMap ℚ (RatFunc ℚ)) n
        (ratFuncPlaceTransfer ℚ n ⟨X ^ 2 - C 2, monic_irreducible_X_sq_sub_two⟩ x) =
      ratFuncPlaceTransfer (RatFunc ℚ) n ⟨(X ^ 2 - C 2 : ℚ[X]).map (algebraMap ℚ (RatFunc ℚ)),
          monic_irreducible_X_sq_sub_two.1.map _, irreducible_X_sq_sub_two_map_ratFunc⟩
        (degreeMap (Ideal.quotientMap
          (Ideal.span {(X ^ 2 - C 2 : ℚ[X]).map (algebraMap ℚ (RatFunc ℚ))})
          (mapRingHom (algebraMap ℚ (RatFunc ℚ)))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)) n x) :=
  degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible
    ⟨X ^ 2 - C 2, monic_irreducible_X_sq_sub_two⟩ irreducible_X_sq_sub_two_map_ratFunc x

/-- The variable `u` of `ℚ(u)` is transcendental over `ℚ`, for the `ℚ`-algebra structure of a field
of characteristic zero. -/
theorem transcendental_ratFunc_X : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  -- The `ℚ`-algebra structures on `ℚ(u)` agree.
  convert RatFunc.transcendental_X (K := ℚ)
  exact Subsingleton.elim _ _

/-- The place `t − u` of `ℚ(u)(t)` lies over no finite place of `ℚ(t)`: `t − u` divides the image of
no nonzero polynomial over `ℚ`, since `u` is transcendental over `ℚ`. -/
theorem not_X_sub_C_X_dvd_map (p : ℚ[X]) (hp : p ≠ 0) :
    ¬(X - C (RatFunc.X : RatFunc ℚ)) ∣ p.map (algebraMap ℚ (RatFunc ℚ)) := fun h ↦
  hp (transcendental_iff.1 transcendental_ratFunc_X p
    (by rwa [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap] at h))

/-- **The place `t − u` is trivial on `ℚ(t)`**: its order vanishes on the image of `ℚ(t)`. -/
example (r : RatFunc ℚ) :
    (Place.adicOfIrreducible (irreducible_X_sub_C (RatFunc.X : RatFunc ℚ))).ord
      (ratFuncMapRingHom ℚ (RatFunc ℚ) r) = 0 := by
  rw [ratFuncMapRingHom_eq_mapRingHom]
  exact Place.ord_adicOfIrreducible_mapRingHom_eq_zero _ _ _
    (fun p hp ↦ not_X_sub_C_X_dvd_map p hp.ne_zero) r

/-- **The residue at `t − u` vanishes on the image of `K_*ᴹ(ℚ(t))`.** -/
example (y : MilnorK (RatFunc ℚ)) :
    ratFuncResidue (RatFunc ℚ) (irreducible_X_sub_C (RatFunc.X : RatFunc ℚ))
      (map (ratFuncMapRingHom ℚ (RatFunc ℚ)) y) = 0 :=
  ratFuncResidue_map_ratFuncMapRingHom_eq_zero _ fun p hp ↦
    (not_X_sub_C_X_dvd_map p p.property.2.ne_zero hp).elim

/-! ### A completion -/

/-- **A completion.** Over `ℚ_p`, infinite over `ℚ`, every monic irreducible `π` over `ℚ` is
separable, so its factors over `ℚ_p` have multiplicity one and `res ∘ N_π = Σᵢ N_{πᵢ} ∘ resᵢ`. -/
example (p : ℕ) [Fact p.Prime] (π : {π : ℚ[X] // π.Monic ∧ Irreducible π}) {n : ℕ}
    (x : degree (ℚ[X] ⧸ Ideal.span {(π : ℚ[X])}) n) :
    degreeMap (algebraMap ℚ ℚ_[p]) n (ratFuncPlaceTransfer ℚ n π x) =
      ∑ᶠ q : ((π : ℚ[X]).map (algebraMap ℚ ℚ_[p])).Factors,
        ratFuncPlaceTransfer ℚ_[p] n ⟨q, q.monic, q.irreducible⟩
          (degreeMap (Ideal.quotientMap (Ideal.span {(q : ℚ_[p][X])})
            (mapRingHom (algebraMap ℚ ℚ_[p]))
            (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x) :=
  degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable π π.property.2.separable x

end TauCeti.MilnorK.BaseChangeChecks
