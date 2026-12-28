/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Homology.Bockstein.Representatives
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The coefficient sequence of a cosimplicial algebra

For a scalar acting injectively on each term, the natural quotient of
a cosimplicial algebra induces a short exact sequence of cochains. Its
connecting map followed by reduction defines the Bockstein differential.
The quotient here remains a diagram of algebras over the original ring.
-/

public noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Simplicial

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (r : R) (X : CosimplicialObject (CommAlgCat.{v} R))

theorem toReduction_smul_eq_zero (A : CommAlgCat.{v} R) (x : A) :
    ((toReduction (Ideal.span {r})).app A).hom (r • x) = 0 := by
  erw [toReduction_app, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.map_span, Set.image_singleton, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- Multiplication by the scalar and projection to the quotient on alternating cochains. -/
@[expose] def reductionSequence : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  let F : CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
    forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  let a : X ⋙ F ⟶ (X ⋙ reduction (Ideal.span {r})) ⋙ F :=
    Functor.whiskerRight (Functor.whiskerLeft X (toReduction (Ideal.span {r}))) F
  ShortComplex.mk (r • 𝟙 ((alternatingCofaceMapComplex _).obj (X ⋙ F)))
    ((alternatingCofaceMapComplex _).map a) (by
      ext n x
      exact toReduction_smul_eq_zero r (X.obj ⦋n⦌) x)

variable {X} (hX : ∀ i, IsSMulRegular (X.obj i) r)

include hX in
theorem reductionSequence_shortExact : (reductionSequence r X).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  refine { mono_f := (ModuleCat.mono_iff_injective _).mpr (hX ⦋i⦌)
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_
           exact := (ShortComplex.moduleCat_exact_iff _).mpr ?_ }
  · intro x hx
    change X.obj ⦋i⦌ at x
    change ((toReduction (Ideal.span {r})).app (X.obj ⦋i⦌)).hom x = 0 at hx
    erw [toReduction_app, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (Algebra.smul_def r z).trans hz.symm⟩
  · intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
      (I := (Ideal.span {r}).map (algebraMap R (X.obj ⦋i⦌))) y
    refine ⟨x, ?_⟩
    change ((toReduction (Ideal.span {r})).app (X.obj ⦋i⦌)).hom x = y
    erw [toReduction_app, quotientMk_apply, hx]

/-- The Bockstein differential on the cohomology of ordinary reduction. -/
@[expose] def reductionBockstein (i : ℕ) :
    (reductionSequence r X).X₃.homology i ⟶ (reductionSequence r X).X₃.homology (i + 1) :=
  (reductionSequence_shortExact r hX).bockstein (𝟙 _) i (i + 1) rfl

@[reassoc (attr := simp)]
theorem reductionBockstein_sq (i : ℕ) :
    reductionBockstein r hX i ≫ reductionBockstein r hX (i + 1) = 0 :=
  (reductionSequence_shortExact r hX).bockstein_comp_bockstein (𝟙 _) (𝟙 _) _ _ _ rfl rfl

end CommAlgCat
