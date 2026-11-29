/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.Algebra.Category.FGModuleCat.Homology
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.EulerCharacteristic.Basic
public import TauCeti.Algebra.Homology.EulerCharacteristic.HomologicalComplex
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic

/-!
# Euler--Poincaré for complexes of finitely generated modules

Mathlib defines the Euler characteristic of a homological complex using `finsum`.  That definition
is intentionally total: it returns zero when the summand has infinite support, and `finrank`
itself is the natural-number conversion of `Module.rank`, so it returns zero for modules of
infinite rank.  This file identifies those totalized definitions with honest finite sums for
bounded cochain complexes of finitely generated modules in `FGModuleCat R`, and proves that the
term and homology Euler characteristics agree
(`HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`).
For complexes in `ModuleCat R` with finitely generated terms, the same identity is given directly
by `HomologicalComplex.eulerChar_eq_homologyEulerChar` together with
`CochainComplex.finite_not_isZero_X`.

The coefficient ring `R` satisfies the strong rank condition (`StrongRankCondition`) and the
rank-nullity theorem (`HasRankNullity`), covering division rings, where finrank is dimension, and
commutative domains such as `ℤ`, where finrank is the rank of the free part of a finitely
generated abelian group, so that torsion in the terms or in the homology contributes nothing.
Rank-nullity makes finrank additive on short exact sequences whose middle term is finitely
generated (`CategoryTheory.ShortComplex.ShortExact.moduleCat_finrank_eq_add`), while
`HomologicalComplex.homologyEulerChar_forgetFG_eq_sum_finrank` additionally assumes `R` is
Noetherian so that homology can be computed inside `FGModuleCat R`.

Finite generation is encoded by taking the original complex in `FGModuleCat R`, with the
characteristics evaluated after applying the forgetful functor to `ModuleCat R` as required by
Mathlib's definitions. Finite generation ensures that every term has finite rank, without requiring
freeness, and boundedness is retained as explicit lower and upper bounds.  Thus neither possible
junk value is used in the Euler--Poincaré identity.

## Main results

* `HomologicalComplex.eulerChar_forgetFG_eq_sum_finrank`: Mathlib's term Euler characteristic is
  the finite sum over any finite set containing the bounding interval.
* `HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`: the Euler--Poincaré identity for a
  bounded complex in `FGModuleCat R`, in Mathlib's Euler-characteristic API.
* `HomologicalComplex.homologyEulerChar_forgetFG_eq_sum_finrank`: Mathlib's homology Euler
  characteristic is the corresponding finite sum of the homology finranks in `FGModuleCat R`
  (when `R` is Noetherian).

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Sections 1.3 and 1.6.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Proposition 6.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

section Ring

variable {R : Type u} [Ring R] [Nontrivial R]

/-- The finrank support of a strictly bounded complex of modules lies in any interval
supplied by its bounds. -/
theorem finrankSupport_X_subset_Icc (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    GradedObject.finrankSupport K.X ⊆ Finset.Icc a b := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro n hn
  exact ModuleCat.finrank_eq_zero_of_isZero
    (K.isZero_X_of_notMem_Icc a b (fun h => hn (Finset.mem_coe.2 h)))

/-- The finrank support of the homology of a cohomologically bounded complex of modules lies
in any interval supplied by its bounds. -/
theorem finrankSupport_homology_subset_Icc
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [K.IsGE a] [K.IsLE b] :
    GradedObject.finrankSupport (fun n => K.homology n) ⊆ Finset.Icc a b := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro n hn
  exact ModuleCat.finrank_eq_zero_of_isZero
    (K.isZero_homology_of_notMem_Icc a b (fun h => hn (Finset.mem_coe.2 h)))

/-- Mathlib's `finsum` Euler characteristic of a bounded complex of finitely generated modules is
the honest finite sum of its term finranks over any finite set containing the bounding interval
`Finset.Icc a b`.
-/
theorem eulerChar_forgetFG_eq_sum_finrank (K : CochainComplex (FGModuleCat.{v} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] {s : Finset ℤ} (hs : Finset.Icc a b ⊆ s) :
    eulerChar (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * Module.finrank R (K.X n) := by
  rw [eulerChar_eq_sum_finSet_of_finrankSupport_subset
    (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) s]
  · simp only [Functor.mapHomologicalComplex_obj_X, ComplexShape.eulerCharSignsUpInt_χ,
      FGModuleCat.finrank_forget₂_obj]
  · exact (finrankSupport_X_subset_Icc
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K)
      a b).trans hs

end Ring

/-- **Euler--Poincaré for a bounded cochain complex of finitely generated modules.**  Over a ring
satisfying the strong rank condition and the rank-nullity property, Mathlib's Euler characteristic
of the terms agrees with its homology Euler characteristic after forgetting a bounded complex from
`FGModuleCat R` to `ModuleCat R`.

The source category makes every term finitely generated, while the explicit bounds make the support
of the forgotten complex finite.  Consequently this equality does not rely on either totalized
junk value.
-/
theorem eulerChar_forgetFG_eq_homologyEulerChar {R : Type u} [Ring R] [StrongRankCondition R]
    [HasRankNullity.{v} R] (K : CochainComplex (FGModuleCat.{v} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    eulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      homologyEulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  let K' := (F.mapHomologicalComplex _).obj K
  -- The forgetful functor `forget₂ FGModuleCat ModuleCat` is the identity on carriers and
  -- `mapHomologicalComplex` acts termwise, so `K'.X i` and `K.X i` are definitionally equal.
  have hrank (i : ℤ) : Module.rank R (K'.X i) < Cardinal.aleph0 := by
    have : Module.Finite R (K'.X i) := inferInstanceAs (Module.Finite R (K.X i))
    exact Module.rank_lt_aleph0 R (K'.X i)
  have hK' : {i : ℤ | ¬ IsZero (K'.X i)}.Finite :=
    (K.finite_not_isZero_X a b).subset fun i hi h ↦ hi (F.map_isZero h)
  exact K'.eulerChar_eq_homologyEulerChar hrank hK'

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- Forgetting an `FGModuleCat` complex before taking homology does not change homology finrank. -/
@[simp]
theorem finrank_homology_forget {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (FGModuleCat.{v} R) c) (i : ι) :
    Module.finrank R
      ((((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj
        K).homology i) =
      Module.finrank R (K.homology i) :=
  ((K.sc i).mapHomologyIso
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).toLinearEquiv.finrank_eq.trans
    (FGModuleCat.finrank_forget₂_obj (K.homology i))

variable (K : CochainComplex (FGModuleCat.{v} R) ℤ)

/-- Mathlib's `finsum` homology Euler characteristic of a bounded complex of finitely generated
modules is the honest finite sum of the finranks of its homology objects.  The homology on the
right is computed in `FGModuleCat R`; exactness of the forgetful functor identifies it with the
homology used on the left. -/
theorem homologyEulerChar_forgetFG_eq_sum_finrank [Nontrivial R] (a b : ℤ) [K.IsGE a]
    [K.IsLE b] {s : Finset ℤ} (hs : Finset.Icc a b ⊆ s) :
    homologyEulerChar
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * Module.finrank R (K.homology n) := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  let _ : CochainComplex.IsGE ((F.mapHomologicalComplex _).obj K) a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    exact (K.exactAt_of_isGE a i hi).map F
  let _ : CochainComplex.IsLE ((F.mapHomologicalComplex _).obj K) b := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    exact (K.exactAt_of_isLE b i hi).map F
  rw [homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
    (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) s]
  · apply Finset.sum_congr rfl
    intro n _
    rw [finrank_homology_forget K n]
    simp only [ComplexShape.eulerCharSignsUpInt_χ]
  · exact (finrankSupport_homology_subset_Icc
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K)
      a b).trans hs

end HomologicalComplex
