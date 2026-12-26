/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Tensoring a complex of flat modules with a module of coefficients

Let `P` be a complex of modules over a commutative ring `A`, of any shape. If the terms of `P` are
flat, the functor `N ↦ N ⊗_A P` (`HomologicalComplex.tensorCoefficients P`) takes short exact
sequences of modules to short exact sequences of complexes. For any `P`, the complex `N ⊗_A P` for a
module `N` over an `A`-algebra `S` can be computed over `S`, from the extension of scalars of `P`.

## Main definitions

* `HomologicalComplex.tensorCoefficientsRestrictScalarsIso`: `N ⊗_S (S ⊗_A P) ≅ N ⊗_A P`.

## Main results

* `HomologicalComplex.shortExact_map_tensorCoefficients`: exactness for `P` with flat terms.
* `HomologicalComplex.exactAt_tensorCoefficients_restrictScalars_iff`: `N ⊗_A P` is exact in a given
  degree if and only if `N ⊗_S (S ⊗_A P)` is.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex

variable {A : Type u} [CommRing A] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{u} A) c)

/-- Tensoring a complex of flat modules with a short exact sequence of modules gives a short exact
sequence of complexes. -/
theorem shortExact_map_tensorCoefficients (hP : ∀ i, Module.Flat A (P.X i))
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    (S.map P.tensorCoefficients).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have := hP i
  exact hS.map_of_exact (tensorRight (P.X i))

/-- **Change of rings.** For a homomorphism `f : A → S` of commutative rings and an `S`-module `N`,
the complex `N ⊗_S (S ⊗_A P)`, restricted to `A`, is `N ⊗_A P`. -/
def tensorCoefficientsRestrictScalarsIso {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) :
    ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).obj
        ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
          P).tensorCoefficients.obj N) ≅
      P.tensorCoefficients.obj ((ModuleCat.restrictScalars f).obj N) :=
  Hom.isoOfComponents (fun i ↦ (ModuleCat.extendScalarsCompTensorLeftIso f N).app (P.X i))
    fun i j _ ↦ ((ModuleCat.extendScalarsCompTensorLeftIso f N).hom.naturality (P.d i j)).symm

/-- In each degree, `tensorCoefficientsRestrictScalarsIso` is the isomorphism
`ModuleCat.extendScalarsCompTensorLeftIso` of modules. -/
@[simp]
theorem tensorCoefficientsRestrictScalarsIso_hom_f {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficientsRestrictScalarsIso f N).hom.f i =
      (ModuleCat.extendScalarsCompTensorLeftIso f N).hom.app (P.X i) :=
  (rfl)

/-- In each degree, the inverse of `tensorCoefficientsRestrictScalarsIso` is the inverse of
`ModuleCat.extendScalarsCompTensorLeftIso`. -/
@[simp]
theorem tensorCoefficientsRestrictScalarsIso_inv_f {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficientsRestrictScalarsIso f N).inv.f i =
      (ModuleCat.extendScalarsCompTensorLeftIso f N).inv.app (P.X i) :=
  (rfl)

/-- **Exactness under change of rings.** For a homomorphism `f : A → S` of commutative rings and an
`S`-module `N`, the complex `N ⊗_A P` is exact in degree `i` if and only if `N ⊗_S (S ⊗_A P)` is. -/
theorem exactAt_tensorCoefficients_restrictScalars_iff {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficients.obj ((ModuleCat.restrictScalars f).obj N)).ExactAt i ↔
      ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
        P).tensorCoefficients.obj N).ExactAt i := by
  let e := P.tensorCoefficientsRestrictScalarsIso f N
  let K := (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
    P).tensorCoefficients.obj N
  -- Restriction of scalars is exact and faithful, so it neither creates nor destroys exactness.
  have h : (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).obj K).ExactAt i ↔
      K.ExactAt i :=
    (K.sc i).exact_map_iff_of_faithful (ModuleCat.restrictScalars.{u} f)
  exact ⟨fun hP ↦ h.1 (hP.of_iso e.symm), fun hK ↦ (h.2 hK).of_iso e⟩

end HomologicalComplex
