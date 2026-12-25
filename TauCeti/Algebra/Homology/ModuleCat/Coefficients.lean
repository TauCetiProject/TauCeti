/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle

/-!
# Cohomology with coefficients of a complex of modules

Let `P` be a cochain complex of modules over a commutative ring `A`. For an `A`-module `N`, the
*cohomology of `P` with coefficients in `N`* is the cohomology of the complex `N ⊗_A P`, whose terms
are `N ⊗_A Pⁿ`. It is an `A`-linear functor of `N`, and `N = A` gives the cohomology of `P`. If the
terms of `P` are flat, a short exact sequence of coefficients gives a long exact sequence. If `P` is
moreover K-flat, then `N ⊗_A P` computes the derived tensor product of `N` with `P`.

## Main definitions

* `CochainComplex.tensorCoefficients P`: the functor `N ↦ N ⊗_A P`.
* `CochainComplex.homologyCoefficients P n`: the functor `N ↦ Hⁿ(N ⊗_A P)`.
* `CochainComplex.homologyCoefficientsUnitIso`: `Hⁿ(A ⊗_A P) ≅ Hⁿ(P)`.
* `CochainComplex.tensorCoefficientsIsoSingleTensor`: `N ⊗_A P` is the tensor product of complexes
  of `N`, placed in degree zero, with `P`.

## Main results

* `CochainComplex.homologyCoefficients_map_smul_id`,
  `CochainComplex.smul_homologyCoefficients_eq_zero`: scalars act on cohomology with coefficients
  through the coefficients.
* `CochainComplex.isZero_homologyCoefficients_restrictScalars`: vanishing under change of rings.
* `CochainComplex.exact_homologyCoefficients` and
  `CochainComplex.exists_exact_exact_homologyCoefficients`: the long exact sequence.
* `CochainComplex.isZero_homologyCoefficients_X₂` and
  `CochainComplex.injective_homologyCoefficients_map_f`: consequences of vanishing.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti

universe u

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

/-- The complex `N ⊗_A P` is the tensor product of `P` with `N` placed in degree zero. -/
def tensorCoefficientsIsoSingleTensor (N : ModuleCat.{u} A) :
    P.tensorCoefficients.obj N ≅ (single (ModuleCat.{u} A) (.up ℤ) 0).obj N ⊗ P :=
  (((curriedTensor (ModuleCat.{u} A)).mapBifunctorSingleRowZeroNatIso N).app P).symm

/-! ### Scalars -/

variable {P} in
/-- A scalar acts on cohomology with coefficients in `N` through its action on `N`. -/
theorem homologyCoefficients_map_smul_id (N : ModuleCat.{u} A) (f : A) {n : ℤ}
    (y : (P.homologyCoefficients n).obj N) :
    (P.homologyCoefficients n).map (f • 𝟙 N) y = f • y := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  simp

variable {P} in
/-- If `f` acts as zero on `N`, it acts as zero on cohomology with coefficients in `N`. -/
theorem smul_homologyCoefficients_eq_zero {N : ModuleCat.{u} A} {f : A}
    (hf : ∀ x : N, f • x = 0) {n : ℤ} (y : (P.homologyCoefficients n).obj N) : f • y = 0 := by
  have h : f • 𝟙 N = 0 := by ext x; exact hf x
  rw [← homologyCoefficients_map_smul_id, h, Functor.map_zero]
  simp

variable {P} in
/-- **Change of rings.** Let `f : A → S` be a ring homomorphism and `N` an `S`-module. If the
cohomology of the extension of scalars of `P` with coefficients in `N` vanishes in degree `n`, so
does the cohomology of `P` with coefficients in the restriction of `N` to `A`. -/
theorem isZero_homologyCoefficients_restrictScalars {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) {n : ℤ}
    (h : IsZero ((((complexBaseChange f).obj P).homologyCoefficients n).obj N)) :
    IsZero ((P.homologyCoefficients n).obj ((ModuleCat.restrictScalars f).obj N)) := by
  -- Termwise, `N ⊗[S] (S ⊗[A] X) ≅ N ⊗[A] X`.
  let e := (Functor.mapHomologicalComplexCompIso
      (Iso.refl ((tensoringLeft _).obj N ⋙ ModuleCat.restrictScalars f)) (.up ℤ)).app
        ((complexBaseChange f).obj P) ≪≫
    (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsCompTensorLeftIso f N)
      (.up ℤ)).app P
  exact (((HomologicalComplex.exactAt_iff_isZero_homology _ n).2 h).map
    (ModuleCat.restrictScalars f)).of_iso e |>.isZero_homology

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

end CochainComplex
