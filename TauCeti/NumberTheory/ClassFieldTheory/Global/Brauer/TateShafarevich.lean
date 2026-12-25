/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# Vanishing of `Sha²(K, μₙ)` for a number field

Let `K` be a number field and `n ≥ 1`. A class in `H²(G_K, μₙ)` whose localizations at all finite
and all infinite places vanish is zero. Indeed `H²(G_K, μₙ)` embeds into `Br K` (`h2MuToBr`). If
the class restricts to zero over a completion, then its image in `Br K` is split there
(`brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero`), and a Brauer class that vanishes at all places
is zero (`brLocalization_injective`).

The localizations are the restriction maps to the completions
`TauCeti.GlobalNumberFields.Place.Completion` of `K` at all its places, finite and infinite. The
theorem holds for `μₙ` as a representation over any ring of scalars, so it applies to
`muNRep n K`, whose scalars are `ZMod n`. Mathlib's `ContinuousCohomology.tateShafarevich` is the
common kernel of these maps for representations over `ℤ`, and it vanishes for `μₙ`.

If `K` contains a primitive `n`th root of unity, then the trivial representation `trivialFp n G_K`
of `ℤ/n` is isomorphic to `μₙ` (`muNRepIsoTrivialFp`), and the same holds for `H²(G_K, ℤ/n)`. This
applies to every number field for `n = 2`. Without the root of unity the statement for `ℤ/n` can
fail for composite `n`.

## Main results

* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_kummerCoeff`: a class in
  `H²(G_K, μₙ)` that vanishes at all places is zero, over any ring of scalars.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_kummerCoeff_eq_bot`: `Sha²(K, μₙ) = 0`.
* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_trivialFp`: a class in
  `H²(G_K, ℤ/n)` that vanishes at all places is zero if `K` contains a primitive `n`th root of
  unity.
* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_trivialFp_two`: a class in
  `H²(G_K, ℤ/2)` that vanishes at all places is zero.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6 and (9.1.3).
-/

public section

open CategoryTheory IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open ContCohomology
open _root_.ContinuousCohomology (resMap tateShafarevich)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- **A class in `H²(G_K, μₙ)` of a number field `K` that vanishes at all places is zero**: if its
restrictions to the completions of `K` at all places, finite and infinite, vanish, then the class
is zero. Here `μₙ` is a representation over any ring `R` of scalars; for `R = ZMod n` it is
`muNRep n K`. -/
theorem eq_zero_of_resMap_completion_eq_zero_kummerCoeff {R : Type*} [Ring R] [TopologicalSpace R]
    [Module R (KummerCoeff K n)] [SMulCommClass (AbsoluteGaloisGroup K) R (KummerCoeff K n)]
    [ContinuousSMul R (KummerCoeff K n)]
    {x : continuousCohomology 2 (galRepOfModule R K (KummerCoeff K n))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := (galRepOfModuleH2Equiv R K (KummerCoeff K n)).surjective x
  -- The Brauer class of `y` vanishes at every place, so it is zero.
  have hbr : h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) y) = 0 := by
    refine brLocalization_injective K (Eq.trans ?_ (map_zero _).symm)
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · exact (brLocalization_fst_apply K _ v).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inl v)))
    · exact (brLocalization_snd_apply K _ w).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inr w)))
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  have hy : y = 0 := (AddEquiv.map_eq_zero_iff _).1 <|
    h2MuToBr_injective n K hn (hbr.trans (map_zero _).symm)
  exact (congrArg _ hy).trans (AddEquiv.map_zero _)

variable (K n) in
/-- **`Sha²(K, μₙ) = 0` for a number field `K`**: Mathlib's Tate–Shafarevich kernel of `μₙ` in
degree two, for the completions at all places, finite and infinite, is trivial. -/
theorem tateShafarevich_two_kummerCoeff_eq_bot :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K (KummerCoeff K n)) 2 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    eq_zero_of_resMap_completion_eq_zero_kummerCoeff
      ((_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx)

/-- **A class in `H²(G_K, ℤ/n)` that vanishes at all places is zero, if the number field `K`
contains a primitive `n`th root of unity**: the group `G_K` acts trivially on `ℤ/n`, and the
restrictions of the class to the completions of `K` at all places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_trivialFp {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {x : continuousCohomology 2 (trivialFp n (Field.absoluteGaloisGroup K))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 := by
  refine (muNRepCohomologyEquivTrivialFp n K hζ 2).symm.map_eq_zero_iff.1
    (eq_zero_of_resMap_completion_eq_zero_kummerCoeff fun v ↦ ?_)
  rw [muNRepCohomologyEquivTrivialFp_symm_apply]
  exact _root_.TauCeti.ContinuousCohomology.resMap_id_coeffMap_eq_zero _ _ 2 (hx v)

/-- **A class in `H²(G_K, ℤ/2)` of a number field `K` that vanishes at all places is zero**: the
group `G_K` acts trivially on `ℤ/2`, and the restrictions of the class to the completions of `K` at
all places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_trivialFp_two
    {x : continuousCohomology 2 (trivialFp 2 (Field.absoluteGaloisGroup K))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 :=
  eq_zero_of_resMap_completion_eq_zero_trivialFp (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) hx

end TauCeti.ClassFieldTheory
