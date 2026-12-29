/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Tensor.Coefficients
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import TauCeti.Algebra.Module.Torsion.Ideal.Power

/-!
# Complete Tor-amplitude and cohomology with torsion coefficients

Let `P` be a K-flat complex of flat modules over a commutative ring `A` which has `I`-complete
Tor-amplitude in `[a, b]` for an ideal `I`, that is, `P ⊗_A A/I` has Tor amplitude in `[a, b]` over
`A/I`. Then the cohomology of `P` with coefficients (`HomologicalComplex.homologyCoefficients`) in a
module killed by a power of `I` vanishes outside the degrees `a ≤ n ≤ b`.

If `P` is `I`-completely flat, that is, if `P ⊗_A A/I` is quasi-isomorphic to a flat `A/I`-module in
degree zero, then this cohomology is concentrated in degree zero. This is the
analogue for unbounded complexes, and for modules killed by a power of `I`, of the forward direction
of the criterion `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`.

## Main results

* `CochainComplex.isZero_homologyCoefficients_of_hasCompleteTorAmplitude`: cohomology with
  coefficients in a module killed by a power of `I` vanishes outside `[a, b]` if `P` has
  `I`-complete Tor-amplitude in `[a, b]`.
* `CochainComplex.isZero_homologyCoefficients_of_isCompletelyFlat`: cohomology with coefficients in
  a module killed by a power of `I` is concentrated in degree zero if `P` is `I`-completely flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w w' u

namespace CochainComplex

variable {A : Type u} [CommRing A] {P : CochainComplex (ModuleCat.{u} A) ℤ}

open DerivedCategory TauCeti TauCeti.DerivedDeRham

variable {I : Ideal A} [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]

/-- **Complete Tor-amplitude and torsion coefficients.** Let `P` be a K-flat complex of flat
modules which has `I`-complete Tor-amplitude in `[a, b]`. If `N` is killed by a power of `I`, then
the cohomology of `N ⊗ P`, which computes the derived tensor product of `N` with `P`, vanishes
outside the degrees `a ≤ n ≤ b`. -/
theorem isZero_homologyCoefficients_of_hasCompleteTorAmplitude [P.IsKFlat]
    (hP : ∀ n, Module.Flat A (P.X n)) {a b : ℤ}
    (h : HasCompleteTorAmplitude.{w, w'} I a b (Q.obj P)) {k : ℕ} {N : ModuleCat.{u} A}
    (hN : Module.IsTorsionBySet A N (I ^ k : Ideal A)) {n : ℤ} (hn : n < a ∨ b < n) :
    IsZero ((P.homologyCoefficients n).obj N) := by
  refine hN.induction_pow
    (motive := fun N _ _ ↦ IsZero ((P.homologyCoefficients n).obj (.of A N)))
    (fun N _ _ hN ↦ ?_) fun N _ _ K h₁ h₃ ↦
      P.isZero_homologyCoefficients_X₂ hP (S := K.quotientShortComplex)
        K.shortExact_quotientShortComplex h₁ h₃
  let := hN.module
  have := hN.isScalarTower (S := A)
  let P' := (complexBaseChange (Ideal.Quotient.mk I)).obj P
  let L := (single (ModuleCat.{u} (A ⧸ I)) (.up ℤ) 0).obj (.of (A ⧸ I) N)
  -- Over `A ⧸ I`, the complex `N ⊗ P'` computes the derived tensor product of `P'` with `N`, whose
  -- cohomology vanishes outside `[a, b]` since `P'` has Tor amplitude in `[a, b]`.
  let e : ((derivedTensor _).obj ((derivedReduction I).obj (Q.obj P))).obj
      ((DerivedCategory.singleFunctor _ 0).obj (.of (A ⧸ I) N)) ≅
        Q.obj (P'.tensorCoefficients.obj (.of (A ⧸ I) N)) :=
    ((derivedTensor _).mapIso (derivedExtendScalarsKFlatIso.{u, w, w'} _ P)).app _ ≪≫
      ((derivedTensor _).obj (Q.obj P')).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
      derivedTensorKFlatLeftIso P' L ≪≫
      -- For the bifunctor `F = curriedTensor _`, the complex `L ⊗ P'` is by definition the
      -- totalization of `F`, and `N ⊗ P'` is by definition the image of `P'` under `F.obj N`,
      -- applied to each term.
      Q.mapIso (β_ P' L ≪≫ ((curriedTensor _).mapBifunctorSingleRowZeroNatIso _).app P')
  -- `P'` is the base change along `algebraMap A (A ⧸ I)` too, since `Ideal.Quotient.mk I` is
  -- `algebraMap A (A ⧸ I)` by definition (`Ideal.Quotient.algebraMap_eq`).
  have := (P.isZero_homologyCoefficients_restrictScalars_iff (algebraMap A (A ⧸ I))
    (.of (A ⧸ I) N) n).2 <|
      ((torAmplitude_iff.1 (hasCompleteTorAmplitude_iff.1 h) _ n hn).of_iso
        ((DerivedCategory.homologyFunctor _ n).mapIso e).symm).of_iso
          ((homologyFunctorFactors _ n).app _).symm
  exact this.of_iso ((P.homologyCoefficients n).mapIso
    (ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := A ⧸ I) N).symm)

/-- **Completely flat complexes and torsion coefficients.** Let `P` be a K-flat complex of flat
modules which is `I`-completely flat. If `N` is killed by a power of `I`, then `N ⊗ P`, which
computes the derived tensor product of `N` with `P`, has cohomology only in degree zero. -/
theorem isZero_homologyCoefficients_of_isCompletelyFlat [P.IsKFlat]
    (hP : ∀ n, Module.Flat A (P.X n)) (h : IsCompletelyFlat.{w, w'} I (Q.obj P)) {k : ℕ}
    {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N (I ^ k : Ideal A)) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((P.homologyCoefficients n).obj N) :=
  isZero_homologyCoefficients_of_hasCompleteTorAmplitude hP h.hasCompleteTorAmplitude hN
    (lt_or_gt_of_ne hn)

end CochainComplex
