/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Coefficients
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ProjectionFormula
import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Cohomology with torsion coefficients of a completely flat complex

Let `P` be a K-flat complex of flat modules over a commutative ring `A` which is `I`-completely flat
for an ideal `I`, that is, `P ⊗_A A/I` is quasi-isomorphic to a flat `A/I`-module in degree zero.
Then the cohomology of `P` with coefficients (`CochainComplex.homologyCoefficients`) in a module
killed by a power of `I` is concentrated in degree zero. This is the version for unbounded complexes
of `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`.

## Main results

* `CochainComplex.isZero_homologyCoefficients_of_isCompletelyFlat`: cohomology with coefficients in
  a module killed by a power of `I` is concentrated in degree zero if `P` is `I`-completely flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w u

namespace CochainComplex

variable {A : Type u} [CommRing A] {P : CochainComplex (ModuleCat.{u} A) ℤ}

open DerivedCategory TauCeti TauCeti.DerivedDeRham

variable {I : Ideal A} [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (A ⧸ I))]

/-- The cohomology of `N ⊗ F` is concentrated in degree zero if `F` is isomorphic in the derived
category to a flat module in degree zero. -/
private lemma isZero_homologyCoefficients_of_iso_single {F : ModuleCat.{u} A} [Module.Flat A F]
    [P.IsKFlat] (e : Q.obj P ≅ (DerivedCategory.singleFunctor _ 0).obj F)
    (N : ModuleCat.{u} A) {n : ℤ} (hn : n ≠ 0) : IsZero ((P.homologyCoefficients n).obj N) := by
  let S := HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0
  let e₁ : Q.obj (P.tensorCoefficients.obj N) ≅ Q.obj (S.obj N ⊗ P) :=
    Q.mapIso (P.tensorCoefficientsIsoSingleTensor N)
  let e₂ : Q.obj (S.obj N ⊗ P) ≅ Q.obj (S.obj N ⊗ S.obj F) :=
    (derivedTensorKFlatRightIso (S.obj N) P).symm ≪≫
      ((derivedTensor _).obj (Q.obj (S.obj N))).mapIso
        (e ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app F) ≪≫
      derivedTensorKFlatRightIso (S.obj N) (S.obj F)
  exact ((isZero_homology_tensor_single_single_of_ne N F 0 0 n (by simpa using hn)).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso (e₁ ≪≫ e₂))).of_iso
      ((homologyFunctorFactors (ModuleCat.{u} A) n).app _).symm

/-- **Completely flat complexes and torsion coefficients.** Let `P` be a K-flat complex of flat
modules which is `I`-completely flat. If `N` is killed by a power of `I`, then `N ⊗ P`, which
computes the derived tensor product of `N` with `P`, has cohomology only in degree zero. -/
theorem isZero_homologyCoefficients_of_isCompletelyFlat [P.IsKFlat]
    (hP : ∀ n, Module.Flat A (P.X n)) (h : IsCompletelyFlat.{w, w} I (Q.obj P)) {k : ℕ}
    {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N (I ^ k : Ideal A)) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((P.homologyCoefficients n).obj N) := by
  have key (N : Type u) [AddCommGroup N] [Module A N] (hN : Module.IsTorsionBySet A N I) :
      IsZero ((P.homologyCoefficients n).obj (.of A N)) := by
    let := hN.module
    have := hN.isScalarTower (S := A)
    obtain ⟨F, _, ⟨e⟩⟩ := isCompletelyFlat_iff.1 h
    have := isZero_homologyCoefficients_restrictScalars (algebraMap A (A ⧸ I)) (.of (A ⧸ I) N)
      (isZero_homologyCoefficients_of_iso_single
        ((derivedExtendScalarsKFlatIso.{u, w, w} (Ideal.Quotient.mk I) P).symm ≪≫ e) _ hn)
    exact this.of_iso ((P.homologyCoefficients n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := A ⧸ I) N).symm)
  induction k generalizing N with
  | zero => exact key N (Module.isTorsionBySet_of_subset (by simp) hN)
  | succ k ih =>
    let K : Submodule A N := I • ⊤
    exact P.isZero_homologyCoefficients_X₂ hP
      (ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ (by ext; simp))
        (LinearMap.exact_subtype_mkQ K) K.injective_subtype K.mkQ_surjective)
      (ih (.ideal_smul_top (by rwa [← pow_succ])))
      (key (N ⧸ K) (Module.isTorsionBySet_quotient_ideal_smul N I))

end CochainComplex
