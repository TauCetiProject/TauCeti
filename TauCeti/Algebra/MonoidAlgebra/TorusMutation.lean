/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Localization

/-!
# Localized torus mutation

An exponent `v` and an integer weight `w` with `w v = 0` give the
character substitution `z^a ↦ z^a (1 + z^v)^(w a)` after inverting
`1 + z^v`. The two binomials at `v` and `-v` differ by a monomial
unit, so the substitution and its inverse identify the two localizations.
The substitution is built from the twisted evaluation `TauCeti.torusMutationEval`, which sends
`z^a` to `z^a u^(w a)` for any unit `u` of an `R[L]`-algebra.
The construction works over a commutative semiring, including when a binomial
vanishes.

This is the localized algebra underlying the character formulas of Gross,
Hacking and Keel, [*Birational geometry of cluster algebras*](https://arxiv.org/abs/1309.2573),
(2.5) and (2.6).
-/

public section

open AddMonoidAlgebra Multiplicative
open scoped AddMonoidAlgebra

namespace TauCeti

variable (R : Type*) [CommSemiring R] {L : Type*} [AddCommGroup L]

/-- The exchange binomial for an exponent `v` in the group algebra. -/
noncomputable def torusExchangeFactor (v : L) : AddMonoidAlgebra R L :=
  1 + single v 1

/-- The exchange binomial is the sum of the constant and the given monomial. -/
theorem torusExchangeFactor_def (v : L) :
    torusExchangeFactor R v = 1 + single v 1 :=
  (rfl)

/-- Reversing the exchange exponent multiplies the binomial by the inverse monomial. -/
theorem torusExchangeFactor_neg (v : L) :
    torusExchangeFactor R (-v) = torusExchangeFactor R v * single (-v) 1 := by
  simp [torusExchangeFactor_def, add_mul, single_mul_single, one_def, add_comm]

/-- A nonzero exponent gives a nonzero exchange binomial over every nontrivial scalar semiring. -/
theorem torusExchangeFactor_ne_zero [Nontrivial R] {v : L} (hv : v ≠ 0) :
    torusExchangeFactor R v ≠ 0 := by
  rw [torusExchangeFactor_def]
  intro h
  have he := congrArg (toMultiplicativeAlgEquiv R R L) h
  rw [map_add, map_one, toMultiplicativeAlgEquiv_single, map_zero] at he
  exact one_add_single_ne_zero (R := R) (M := Multiplicative L) hv 1 he

/-- Reversing the exchange exponent preserves nonvanishing of the exchange binomial. -/
theorem torusExchangeFactor_neg_ne_zero {v : L} (hfactor : torusExchangeFactor R v ≠ 0) :
    torusExchangeFactor R (-v) ≠ 0 := by
  rw [torusExchangeFactor_neg, ← val_groupAlgebraUnit]
  simpa only [zero_mul] using
    (groupAlgebraUnit R (-v)).isUnit.mul_left_injective.ne hfactor

/-- The zero exponent gives the constant exchange binomial `2`. -/
@[simp]
theorem torusExchangeFactor_zero : torusExchangeFactor R (0 : L) = 2 := by
  rw [torusExchangeFactor_def, ← one_def, one_add_one_eq_two]

variable {R}

variable {S T U : Type*} [CommSemiring S] [CommSemiring T] [CommSemiring U]
  [Algebra R[L] S] [Algebra R[L] T]
  [Algebra R[L] U]
  [Algebra R S] [Algebra R T] [Algebra R U]
  [IsScalarTower R R[L] S] [IsScalarTower R R[L] T]

/-- The unit represented by the exchange binomial in a localization at that binomial. -/
noncomputable def torusExchangeUnit (v : L) [IsLocalization.Away (torusExchangeFactor R v) S] :
    Sˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := S) (torusExchangeFactor R v)).unit

omit [Algebra R S] [IsScalarTower R R[L] S] in
/-- The exchange unit is the image of the exchange binomial. -/
@[simp]
theorem val_torusExchangeUnit (v : L) [IsLocalization.Away (torusExchangeFactor R v) S] :
    (torusExchangeUnit (R := R) (S := S) v : S) =
      algebraMap R[L] S (torusExchangeFactor R v) :=
  IsUnit.unit_spec _

/-- The twisted evaluation `R[L] → S` of the characters: for a weight `w` and a unit `u` of an
`R[L]`-algebra `S`, it sends each monomial `z^a` to `z^a u^(w a)`. With `u` the image of the
exchange binomial it is the character formula of the torus mutation. -/
noncomputable def torusMutationEval (w : L →+ ℤ) (u : Sˣ) : R[L] →ₐ[R] S :=
  lift R S L (((algebraMap R[L] S).toMonoidHom.comp (of R L)) *
    ((Units.coeHom S).comp ((zpowersHom Sˣ u).comp w.toMultiplicative)))

omit [IsScalarTower R R[L] S] in
/-- The twisted evaluation multiplies the monomial `r z^a` by `u^(w a)`. -/
@[simp]
theorem torusMutationEval_single (w : L →+ ℤ) (u : Sˣ) (a : L) (r : R) :
    torusMutationEval (R := R) w u (single a r) =
      r • (algebraMap R[L] S (single a 1) * (↑(u ^ w a) : S)) := by
  simp [torusMutationEval]

/-- The twisted evaluation multiplies the monomial `r z^a` by `u^(w a)`, with `r z^a` read in `S`
through `R[L]`. -/
theorem torusMutationEval_single_eq_algebraMap_mul (w : L →+ ℤ) (u : Sˣ) (a : L) (r : R) :
    torusMutationEval (R := R) w u (single a r) = algebraMap R[L] S (single a r) * ↑(u ^ w a) := by
  simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R R[L] S, ← mul_assoc, ← map_mul]

omit [IsScalarTower R R[L] S] in
/-- For a weight vanishing on the exchange exponent `v`, the twisted evaluation fixes the exchange
binomial `1 + z^v`. -/
@[simp]
theorem torusMutationEval_torusExchangeFactor (w : L →+ ℤ) (u : Sˣ) (v : L) (hv : w v = 0) :
    torusMutationEval (R := R) w u (torusExchangeFactor R v) =
      algebraMap R[L] S (torusExchangeFactor R v) := by
  simp [torusExchangeFactor_def, torusMutationEval_single, hv]

variable {v : L}
  [IsLocalization.Away (torusExchangeFactor R v) S]
  [IsLocalization.Away (torusExchangeFactor R v) T]
  [IsLocalization.Away (torusExchangeFactor R v) U]

private noncomputable def torusMutationHom (w : L →+ ℤ) (hv : w v = 0) : S →ₐ[R] T :=
  IsLocalization.Away.liftAlgHom (torusExchangeFactor R v)
    (f := torusMutationEval w (torusExchangeUnit (R := R) v)) (by
      rw [torusMutationEval_torusExchangeFactor _ _ _ hv]
      exact IsLocalization.Away.algebraMap_isUnit _)

omit [IsScalarTower R R[L] T] in
private theorem torusMutationHom_algebraMap (w : L →+ ℤ) (hv : w v = 0) (p : R[L]) :
    torusMutationHom (R := R) (S := S) (T := T) w hv (algebraMap R[L] S p) =
      torusMutationEval w (torusExchangeUnit (R := R) v) p := by
  rw [torusMutationHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

omit [IsScalarTower R R[L] T] in
private theorem torusMutationHom_single (w : L →+ ℤ) (hv : w v = 0) (a : L) :
    torusMutationHom (R := R) (T := T) w hv (algebraMap R[L] S (single a 1)) =
      algebraMap R[L] T (single a 1) * (↑(torusExchangeUnit (R := R) (S := T) v ^ w a) : T) := by
  rw [torusMutationHom_algebraMap, torusMutationEval_single, one_smul]

omit [IsScalarTower R R[L] T] in
private theorem torusMutationHom_unit (w : L →+ ℤ) (hv : w v = 0) :
    Units.map (torusMutationHom (R := R) (S := S) (T := T) w hv).toMonoidHom
        (torusExchangeUnit (R := R) (S := S) v) =
      torusExchangeUnit (R := R) v := by
  have h : torusMutationHom (R := R) (S := S) (T := T) w hv
      (↑(torusExchangeUnit (R := R) (S := S) v) : S) =
      (↑(torusExchangeUnit (R := R) (S := T) v) : T) := by
    rw [val_torusExchangeUnit, val_torusExchangeUnit, torusMutationHom_algebraMap,
      torusMutationEval_torusExchangeFactor _ _ _ hv]
  exact Units.ext h

omit [IsScalarTower R R[L] T] in
private theorem torusMutationHom_exchangeUnit_zpow (w : L →+ ℤ) (hv : w v = 0) (n : ℤ) :
    torusMutationHom (R := R) (S := S) (T := T) w hv
        (↑(torusExchangeUnit (R := R) (S := S) v ^ n) : S) =
      (↑(torusExchangeUnit (R := R) (S := T) v ^ n) : T) := by
  let f := (torusMutationHom (R := R) (S := S) (T := T) w hv).toMonoidHom
  have h := (map_zpow (Units.map f) (torusExchangeUnit (R := R) (S := S) v) n).trans
    (congrArg (fun u : Tˣ ↦ u ^ n) (torusMutationHom_unit w hv))
  exact congrArg Units.val h

private theorem torusMutationHom_comp (w w' : L →+ ℤ) (hv : w v = 0) (hv' : w' v = 0) :
    (torusMutationHom (R := R) (S := T) (T := U) w' hv').comp
        (torusMutationHom (R := R) (S := S) w hv) =
      torusMutationHom (R := R) (v := v) (w' + w) (by simp [hv, hv']) := by
  apply AddMonoidAlgebra.localization_algHom_ext (Submonoid.powers (torusExchangeFactor R v))
  intro a
  simp only [AlgHom.comp_apply, torusMutationHom_single, map_mul, AddMonoidHom.add_apply,
    zpow_add, Units.val_mul]
  rw [torusMutationHom_exchangeUnit_zpow, mul_assoc]

private theorem torusMutationHom_eq_id {w : L →+ ℤ} (hv : w v = 0) (hw : w = 0) :
    torusMutationHom (R := R) (S := S) (T := S) w hv = AlgHom.id R S := by
  subst w
  apply AddMonoidAlgebra.localization_algHom_ext (Submonoid.powers (torusExchangeFactor R v))
  intro a
  simp [torusMutationHom_single]

/-- For two realizations of localization at the exchange binomial, the weight gives the
algebra isomorphism taking each monomial `z^a` to `z^a (1 + z^v)^(w a)`. -/
noncomputable def torusMutationEquiv (w : L →+ ℤ) (hv : w v = 0) : S ≃ₐ[R] T :=
  AlgEquiv.ofAlgHom (torusMutationHom (R := R) w hv)
    (torusMutationHom (R := R) (v := v) (-w) (by simp [hv]))
    (by rw [torusMutationHom_comp]; exact torusMutationHom_eq_id _ (add_neg_cancel w))
    (by rw [torusMutationHom_comp]; exact torusMutationHom_eq_id _ (neg_add_cancel w))

private theorem torusMutationEquiv_toAlgHom (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationEquiv (R := R) (S := S) (T := T) w hv).toAlgHom = torusMutationHom w hv := by
  rw [torusMutationEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- The character formula for localized torus mutation, on a monomial `r z^a`. -/
@[simp]
theorem torusMutationEquiv_single (w : L →+ ℤ) (hv : w v = 0) (a : L) (r : R) :
    torusMutationEquiv (R := R) (T := T) w hv (algebraMap R[L] S (single a r)) =
      algebraMap R[L] T (single a r) * (↑(torusExchangeUnit (R := R) (S := T) v ^ w a) : T) := by
  rw [← AlgEquiv.coe_toAlgHom, torusMutationEquiv_toAlgHom, torusMutationHom_algebraMap,
    torusMutationEval_single_eq_algebraMap_mul]

/-- Negating the weight gives the inverse on the same pair of localizations. -/
theorem torusMutationEquiv_symm (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationEquiv (R := R) (S := S) (T := T) w hv).symm =
      torusMutationEquiv (R := R) (-w) (v := v) (by simp [hv]) := by
  rw [torusMutationEquiv, AlgEquiv.ofAlgHom_symm]
  apply AlgEquiv.coe_toAlgHom_injective
  rw [AlgEquiv.toAlgHom_ofAlgHom, torusMutationEquiv_toAlgHom]

variable [IsScalarTower R R[L] U] in
/-- Composing mutations with the same exchange exponent adds their weights. -/
theorem torusMutationEquiv_trans (w w' : L →+ ℤ) (hv : w v = 0) (hv' : w' v = 0) :
    (torusMutationEquiv (R := R) (S := S) (T := T) w hv).trans
        (torusMutationEquiv (R := R) (T := U) w' hv') =
      torusMutationEquiv (R := R) (v := v) (w' + w) (by simp [hv, hv']) := by
  ext a
  simp only [AlgEquiv.trans_apply, ← AlgEquiv.coe_toAlgHom, torusMutationEquiv_toAlgHom,
    ← AlgHom.comp_apply, torusMutationHom_comp]

/-- Zero weight gives the canonical equivalence between the two localizations. -/
theorem torusMutationEquiv_zero :
    torusMutationEquiv (R := R) (S := S) (T := T) (v := v) (0 : L →+ ℤ) (by simp) =
      (IsLocalization.algEquiv (Submonoid.powers (torusExchangeFactor R v)) S T).restrictScalars
        R := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AddMonoidAlgebra.localization_algHom_ext (Submonoid.powers (torusExchangeFactor R v))
  intro a
  simp [torusMutationEquiv_single]

/-- Zero weight acts as the identity on a fixed localization. -/
@[simp]
theorem torusMutationEquiv_zero_refl :
    torusMutationEquiv (R := R) (S := S) (T := S) (v := v) (0 : L →+ ℤ) (by simp) =
      AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [torusMutationEquiv_toAlgHom, torusMutationHom_eq_id _ rfl, AlgEquiv.refl_toAlgHom]

variable (R) in
/-- The negative-exponent localization also inverts the positive-exponent exchange binomial. -/
theorem isLocalizationAway_torusExchangeFactor_localizationAway_neg (v : L) :
    IsLocalization.Away (torusExchangeFactor R v)
      (Localization.Away (torusExchangeFactor R (-v))) := by
  apply IsLocalization.Away.of_associated (r := torusExchangeFactor R (-v))
  exact ⟨(groupAlgebraUnit R (-v))⁻¹, by
    rw [torusExchangeFactor_neg, ← val_groupAlgebraUnit, mul_assoc, Units.mul_inv, mul_one]⟩

variable (R) in
/-- The mutation pullback from the overlap with exponent `-v` to the overlap with exponent
`v`. Both sides invert the same binomial up to a monomial unit. -/
noncomputable def torusMutationPullback (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    Localization.Away (torusExchangeFactor R (-v)) ≃ₐ[R]
      Localization.Away (torusExchangeFactor R v) :=
  letI := isLocalizationAway_torusExchangeFactor_localizationAway_neg R v
  torusMutationEquiv (R := R) (v := v) w hv

/-- Pulling back a monomial `r z^a` multiplies it by the exchange factor raised to its weight. -/
@[simp]
theorem torusMutationPullback_single (v : L) (w : L →+ ℤ) (hv : w v = 0) (a : L) (r : R) :
    torusMutationPullback R v w hv (algebraMap R[L] _ (single a r)) =
      algebraMap R[L] _ (single a r) *
        (↑(torusExchangeUnit (R := R) (S := Localization.Away (torusExchangeFactor R v)) v ^ w a) :
          Localization.Away (torusExchangeFactor R v)) := by
  let := isLocalizationAway_torusExchangeFactor_localizationAway_neg R v
  exact torusMutationEquiv_single (v := v) w hv a r

/-- The inverse pullback multiplies a monomial `r z^a` by the original exchange unit to the
negative of its weight, viewed in the negative-exponent localization. -/
theorem torusMutationPullback_symm_single (v : L) (w : L →+ ℤ) (hv : w v = 0) (a : L) (r : R) :
    letI := isLocalizationAway_torusExchangeFactor_localizationAway_neg R v
    (torusMutationPullback R v w hv).symm (algebraMap R[L] _ (single a r)) =
      algebraMap R[L] _ (single a r) *
        (↑(torusExchangeUnit (R := R) (S := Localization.Away (torusExchangeFactor R (-v))) v ^
          (-w a)) : Localization.Away (torusExchangeFactor R (-v))) := by
  let := isLocalizationAway_torusExchangeFactor_localizationAway_neg R v
  unfold torusMutationPullback
  rw [torusMutationEquiv_symm, torusMutationEquiv_single, AddMonoidHom.neg_apply]

end TauCeti
