/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
import Mathlib.Algebra.Homology.HomologySequence
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ProjectionFormula
import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Cohomology with coefficients of a complex of flat modules

Let `P` be a cochain complex of modules over a commutative ring `A`. For an `A`-module `N`, the
*cohomology of `P` with coefficients in `N`* is the cohomology of the complex `N ⊗_A P`, whose terms
are `N ⊗_A Pⁿ`. It is an `A`-linear functor of `N`, and `N = A` gives the cohomology of `P`. If the
terms of `P` are flat, a short exact sequence of coefficients gives a long exact sequence. If `P` is
moreover K-flat, then `N ⊗_A P` computes the derived tensor product of `N` with `P`.

Suppose that `P` is K-flat and `I`-completely flat for an ideal `I`, that is, `P ⊗_A A/I` is
quasi-isomorphic to a flat `A/I`-module in degree zero. Then the cohomology of `P` with coefficients
in a module killed by a power of `I` is concentrated in degree zero. This is the version for
unbounded complexes of `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`.

## Main definitions

* `CochainComplex.tensorCoefficients P`: the functor `N ↦ N ⊗_A P`.
* `CochainComplex.homologyCoefficients P n`: the functor `N ↦ Hⁿ(N ⊗_A P)`.
* `CochainComplex.homologyCoefficientsUnitIso`: `Hⁿ(A ⊗_A P) ≅ Hⁿ(P)`.

## Main results

* `CochainComplex.exact_homologyCoefficients` and
  `CochainComplex.exists_exact_exact_homologyCoefficients`: the long exact sequence.
* `CochainComplex.isZero_homologyCoefficients_X₂` and
  `CochainComplex.injective_homologyCoefficients_map_f`: consequences of vanishing.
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

variable {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{u} A) ℤ)

/-- The functor sending an `A`-module `N` to the complex `N ⊗_A P` with terms `N ⊗_A Pⁿ`. -/
@[expose, simps]
def tensorCoefficients : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj N := (((tensoringLeft _).obj N).mapHomologicalComplex (.up ℤ)).obj P
  map f := (NatTrans.mapHomologicalComplex ((tensoringLeft _).map f) (.up ℤ)).app P

instance additive_tensorCoefficients : P.tensorCoefficients.Additive where

instance linear_tensorCoefficients : P.tensorCoefficients.Linear A where

/-- **Cohomology with coefficients**: the functor sending an `A`-module `N` to `Hⁿ(N ⊗_A P)`. -/
abbrev homologyCoefficients (n : ℤ) : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  P.tensorCoefficients ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) n

instance additive_homologyCoefficients (n : ℤ) : (P.homologyCoefficients n).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance linear_homologyCoefficients (n : ℤ) : (P.homologyCoefficients n).Linear A :=
  inferInstanceAs ((_ ⋙ _).Linear A)

/-- The complex `A ⊗_A P` is `P`. -/
def tensorCoefficientsUnitIso : P.tensorCoefficients.obj (𝟙_ _) ≅ P :=
  (NatIso.mapHomologicalComplex (leftUnitorNatIso (ModuleCat.{u} A)) (.up ℤ)).app P ≪≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} A) (.up ℤ)).app P

/-- Cohomology with coefficients in `A` is the cohomology of the complex. -/
def homologyCoefficientsUnitIso (n : ℤ) :
    (P.homologyCoefficients n).obj (𝟙_ _) ≅ P.homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso P.tensorCoefficientsUnitIso

/-! ### The long exact sequence -/

section LongExactSequence

variable (hP : ∀ n, Module.Flat A (P.X n)) {S : ShortComplex (ModuleCat.{u} A)}
  (hS : S.ShortExact)
include hP hS

/-- Tensoring a complex of flat modules with a short exact sequence of modules gives a short exact
sequence of complexes. -/
theorem shortExact_map_tensorCoefficients : (S.map P.tensorCoefficients).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have := hP n
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- The long exact sequence of coefficients at `Hⁿ(X₂ ⊗ P)`. -/
theorem exact_homologyCoefficients (n : ℤ) :
    Function.Exact ((P.homologyCoefficients n).map S.f) ((P.homologyCoefficients n).map S.g) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₂ n)

/-- The long exact sequence of coefficients at `Hⁿ(X₃ ⊗ P)` and `Hᵐ(X₁ ⊗ P)` for `m = n + 1`. -/
theorem exists_exact_exact_homologyCoefficients {n m : ℤ} (h : n + 1 = m) :
    ∃ δ : (P.homologyCoefficients n).obj S.X₃ ⟶ (P.homologyCoefficients m).obj S.X₁,
      Function.Exact ((P.homologyCoefficients n).map S.g) δ ∧
        Function.Exact δ ((P.homologyCoefficients m).map S.f) :=
  have h' := P.shortExact_map_tensorCoefficients hP hS
  ⟨h'.δ n m h, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (h'.homology_exact₃ n m h),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h'.homology_exact₁ n m h)⟩

/-- If cohomology with coefficients in the outer terms of a short exact sequence vanishes in degree
`n`, so does cohomology with coefficients in the middle term. -/
theorem isZero_homologyCoefficients_X₂ {n : ℤ}
    (h₁ : IsZero ((P.homologyCoefficients n).obj S.X₁))
    (h₃ : IsZero ((P.homologyCoefficients n).obj S.X₃)) :
    IsZero ((P.homologyCoefficients n).obj S.X₂) :=
  ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₂ n).isZero_of_both_zeros
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- If cohomology with coefficients in the last term of a short exact sequence vanishes in degree
`n`, then cohomology with coefficients in the first term embeds in that with coefficients in the
middle term in degree `n + 1`. -/
theorem injective_homologyCoefficients_map_f {n m : ℤ} (h : n + 1 = m)
    (h₃ : IsZero ((P.homologyCoefficients n).obj S.X₃)) :
    Function.Injective ((P.homologyCoefficients m).map S.f) := by
  obtain ⟨δ, -, hδ⟩ := P.exists_exact_exact_homologyCoefficients hP hS h
  have := ModuleCat.subsingleton_of_isZero h₃
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := (hδ y).1 hy
  rw [Subsingleton.elim z 0, map_zero]

end LongExactSequence

/-! ### Completely flat complexes -/

section CompletelyFlat

open DerivedCategory TauCeti TauCeti.DerivedDeRham

variable {P}

/-- Cohomology with coefficients in the restriction of an `S`-module along `f : A → S` is computed
over `S`, by the extension of scalars of `P`. -/
private lemma isZero_homologyCoefficients_restrictScalars {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) {n : ℤ}
    (h : IsZero ((((complexBaseChange f).obj P).homologyCoefficients n).obj N)) :
    IsZero ((P.homologyCoefficients n).obj ((ModuleCat.restrictScalars f).obj N)) := by
  -- Termwise, `N ⊗[S] (S ⊗[R] X) ≅ N ⊗[R] X`.
  let e := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsCompTensorLeftIso f N)
    (.up ℤ)).app P
  exact (((HomologicalComplex.exactAt_iff_isZero_homology _ n).2 h).map
    (ModuleCat.restrictScalars f)).of_iso e |>.isZero_homology

variable {I : Ideal A} [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (A ⧸ I))]

/-- The cohomology of `N ⊗ F` is concentrated in degree zero if `F` is isomorphic in the derived
category to a flat module in degree zero. -/
private lemma isZero_homologyCoefficients_of_iso_single {F : ModuleCat.{u} A} [Module.Flat A F]
    [P.IsKFlat] (e : Q.obj P ≅ (DerivedCategory.singleFunctor _ 0).obj F)
    (N : ModuleCat.{u} A) {n : ℤ} (hn : n ≠ 0) : IsZero ((P.homologyCoefficients n).obj N) := by
  let S := HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0
  let e₁ : Q.obj (P.tensorCoefficients.obj N) ≅ Q.obj (S.obj N ⊗ P) :=
    Q.mapIso (((curriedTensor (ModuleCat.{u} A)).mapBifunctorSingleRowZeroNatIso N).app P).symm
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

end CompletelyFlat

end CochainComplex
