/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Semisimple
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Semisimplicity of the Temperley–Lieb algebras at generic parameters

Over a field, the Temperley–Lieb algebra on `n` strands is a semisimple ring when the quantum
integers `[1], …, [n]` are nonzero (`TauCeti.TemperleyLieb.isSemisimpleRing_of_qInt_ne_zero`).

Write `X_c` for the object cut out by the Jones–Wenzl projection `f_c`. By the Clebsch–Gordan rule
`X_(c+1) ⊗ X_1 ≅ X_c ⊞ X_(c+2)` and induction on `n`, the object `of n`, the `n`-th tensor power of
`X_1`, is a direct summand of a finite biproduct of the objects `X_0, …, X_n`, in the additive and
idempotent envelope `Karoubi (Mat_ (TLCat R δ))` (`TauCeti.TLCat.additiveClosure_jonesWenzlObj`).
There are no nonzero morphisms between distinct `X_c`, and the endomorphisms of each are the
scalars, so the endomorphism ring of `of n` is semisimple; it is the Temperley–Lieb algebra. No Gram
determinant is computed. The argument works over every semisimple commutative ring in which
`[1], …, [n]` are units.

The condition is sufficient and not necessary: at loop value `0` the quantum integer `[2]` vanishes,
but the algebra on three strands is semisimple over every field.

## Main results

* `TauCeti.TLCat.additiveClosure_jonesWenzlObj`: `of n` is a direct summand of a finite biproduct
  of the `X_c` with `c ≤ n`.
* `TauCeti.TLCat.isSemisimpleRing_tlAlg`: the diagram algebra is semisimple.
* `TauCeti.TemperleyLieb.isSemisimpleRing_of_isUnit_qInt` and
  `TauCeti.TemperleyLieb.isSemisimpleRing_of_qInt_ne_zero`: the presented algebra is semisimple.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), arXiv:1204.4505, §4, where
  semisimplicity over `ℂ` is obtained from the Gram determinants.
-/

public section

open CategoryTheory MonoidalCategory Idempotents Limits

namespace TauCeti

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

namespace TLCat

/-- The objects `X_0, …, X_n` in the additive and idempotent envelope. -/
noncomputable abbrev jonesWenzlFamily (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (c : Fin (n + 1)) : Karoubi (Mat_ (TLCat R δ)) :=
  (Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj c (isUnit_qInt_of_le (by omega) h))

/-- `X_c ⊗ X_1` with `c ≤ n` is a direct summand of a finite biproduct of `X_0, …, X_(n+1)`. -/
private theorem additiveClosure_jonesWenzlFamily_tensor
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) (c : ℕ) (hc : c ≤ n) :
    additiveClosure (⨁ jonesWenzlFamily (n + 1) h)
      ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj c (isUnit_qInt_of_le (by omega) h)) ⊗
        (Karoubi.toEnvelope (TLCat R δ)).obj
          (jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h))) := by
  cases c with
  | zero =>
    exact (additiveClosure _).prop_of_iso
      ((Karoubi.toEnvelope (TLCat R δ)).mapIso (jonesWenzlObjZeroTensorIso _ _).symm ≪≫
        (Functor.Monoidal.μIso (Karoubi.toEnvelope (TLCat R δ)) _ _).symm)
      (additiveClosure_biproduct_summand (jonesWenzlFamily _ h) ⟨1, by omega⟩)
  | succ m =>
    refine (additiveClosure _).prop_of_iso
      (clebschGordanIso m (isUnit_qInt_of_le (by omega) h)).symm ?_
    exact (additiveClosure _).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit _ _)
      (additiveClosure_biproduct_summand (jonesWenzlFamily _ h) ⟨m, by omega⟩)
      (additiveClosure_biproduct_summand (jonesWenzlFamily _ h) ⟨m + 2, by omega⟩)

/-- **`of n` is a direct summand of a finite biproduct of the objects `X_0, …, X_n`**, in the
additive and idempotent envelope, when `[1], …, [n]` are units. -/
theorem additiveClosure_jonesWenzlObj (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    additiveClosure (⨁ jonesWenzlFamily n h)
      ((Karoubi.toEnvelope (TLCat R δ)).obj ((toKaroubi (TLCat R δ)).obj (of n))) := by
  induction n with
  | zero =>
    exact (additiveClosure _).prop_of_iso ((Karoubi.toEnvelope (TLCat R δ)).mapIso
      (eqToIso (jonesWenzlObj_zero h) ≪≫ Functor.Monoidal.εIso (toKaroubi (TLCat R δ))))
      (additiveClosure_biproduct_summand (jonesWenzlFamily _ h) 0)
  | succ n ih =>
    have h₁ : ∀ k ∈ Finset.Icc 1 1, IsUnit (qInt R δ k) := isUnit_qInt_of_le (by omega) h
    let G := tensorRight ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj 1 h₁))
    -- Tensoring with `X_1` carries `add (X_0 ⊞ ⋯ ⊞ X_n)` into `add (X_0 ⊞ ⋯ ⊞ X_(n+1))`.
    have hG : additiveClosure (⨁ jonesWenzlFamily (n + 1) h)
        (G.obj (⨁ jonesWenzlFamily n (isUnit_qInt_of_le n.le_succ h))) :=
      (additiveClosure _).prop_of_iso (rightDistributor _ _).symm <|
        (additiveClosure _).prop_of_isLimit_fan (biproduct.isLimit _) fun c ↦
          additiveClosure_jonesWenzlFamily_tensor h c (by omega)
    have := additiveClosure_le_iff.2 hG _
      (G.additiveClosure_le_inverseImage _ _ (ih (isUnit_qInt_of_le n.le_succ h)))
    refine (additiveClosure _).prop_of_iso ?_ this
    exact whiskerLeftIso _ ((Karoubi.toEnvelope (TLCat R δ)).mapIso
        (eqToIso (jonesWenzlObj_one h₁))) ≪≫
      Functor.Monoidal.μIso (Karoubi.toEnvelope (TLCat R δ)) _ _ ≪≫
      (Karoubi.toEnvelope (TLCat R δ)).mapIso
        (Functor.Monoidal.μIso (toKaroubi (TLCat R δ)) (of n) (of 1))

/-- **The diagram algebra on `n` strands over a semisimple commutative ring is a semisimple ring**
when `[1], …, [n]` are units. -/
theorem isSemisimpleRing_tlAlg [IsSemisimpleRing R] (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) : IsSemisimpleRing (TLAlg R δ n) := by
  let F := Karoubi.toEnvelope (TLCat R δ)
  have hF : F.FullyFaithful := Karoubi.fullyFaithfulToEnvelope _
  have (c : Fin (n + 1)) : IsSemisimpleRing (End (jonesWenzlFamily n h c)) :=
    ((endJonesWenzlObjEquiv (c : ℕ) _).toRingEquiv.trans
      (RingEquiv.ofBijective (F.mapEndRingHom _)
        ((F.mapEndRingHom_bijective_iff _).2 (hF.map_bijective _ _)))).isSemisimpleRing
  have o : HomOrthogonal (jonesWenzlFamily n h) := fun a b hab ↦
    ⟨fun g g' ↦ hF.homEquiv.symm.injective <|
      (jonesWenzlObj_hom_eq_zero (Fin.val_ne_of_ne hab) _).trans
        (jonesWenzlObj_hom_eq_zero (Fin.val_ne_of_ne hab) _).symm⟩
  have : IsSemisimpleRing (End (⨁ jonesWenzlFamily n h)) := o.isSemisimpleRing_end_biproduct id
  have : IsSemisimpleRing (End ((toKaroubi (TLCat R δ) ⋙ F).obj (of n))) :=
    isSemisimpleRing_end_of_additiveClosure (additiveClosure_jonesWenzlObj n h)
  exact (RingEquiv.ofBijective ((toKaroubi _ ⋙ F).mapEndRingHom (of n))
    (((toKaroubi _ ⋙ F).mapEndRingHom_bijective_iff _).2
      (((fullyFaithfulToKaroubi _).comp hF).map_bijective _ _))).symm.isSemisimpleRing

end TLCat

namespace TemperleyLieb

/-- **The Temperley–Lieb algebra on `n` strands over a semisimple commutative ring is a semisimple
ring** when `[1], …, [n]` are units. -/
theorem isSemisimpleRing_of_isUnit_qInt [IsSemisimpleRing R] (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) : IsSemisimpleRing (TemperleyLieb R δ n) :=
  have := TLCat.isSemisimpleRing_tlAlg n h
  (presentedTLEquiv R δ n).symm.toRingEquiv.isSemisimpleRing

/-- **The Temperley–Lieb algebra on `n` strands over a field is a semisimple ring** when the quantum
integers `[1], …, [n]` are nonzero. The converse fails: at loop value `0` and `n = 3`. -/
theorem isSemisimpleRing_of_qInt_ne_zero {K : Type u} [Field K] {δ : K} (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, qInt K δ k ≠ 0) : IsSemisimpleRing (TemperleyLieb K δ n) :=
  isSemisimpleRing_of_isUnit_qInt n fun k hk ↦ (h k hk).isUnit

end TemperleyLieb

end TauCeti
