/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteProjectiveModel
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.ModuleCat.FreeLocalization

/-!
# Local finite free cohomology models

A bounded finite projective complex that computes higher direct images becomes
finite free over a principal neighborhood of any point of the affine base. In
particular, this applies to finitely presented, base-flat coefficients under a
proper morphism over a Noetherian affine base. The isomorphism exists for each
Cartesian base change and each degree separately.

## References

* D. Mumford, *Abelian Varieties*, §5.
* [The Stacks Project, Lemma 0B91](https://stacks.math.columbia.edu/tag/0B91).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

/-- A bounded finite projective higher direct image model gives a finite free model on a
principal neighborhood of any point of the affine base, with the same degree bounds. -/
theorem exists_finite_free_complex_higherDirectImage_away
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {M : X.Modules}
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (hcoh : P.ComputesHigherDirectImages f M) (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal,
      let g := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
      ∃ Q : CochainComplex (ModuleCat.{u} (Localization.Away s)) ℤ,
        Q.IsStrictlyGE a ∧ Q.IsStrictlyLE b ∧
        (∀ i, Module.Finite (Localization.Away s) (Q.X i) ∧
          Module.Free (Localization.Away s) (Q.X i)) ∧
        Q.ComputesHigherDirectImages (pullback.snd f g)
          ((Scheme.Modules.pullback (pullback.fst f g)).obj M) := by
  obtain ⟨s, hs, hfree⟩ := P.exists_free_tensor_away a b hP p
  let A := Localization.Away s
  let F := ModuleCat.extendScalars (algebraMap R A)
  let Q : CochainComplex (ModuleCat.{u} A) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hQ₀ : Q.IsStrictlyGE a :=
    HomologicalComplex.map_isStrictlySupported P F (ComplexShape.embeddingUpIntGE a)
  have hQ₁ : Q.IsStrictlyLE b :=
    HomologicalComplex.map_isStrictlySupported P F (ComplexShape.embeddingUpIntLE b)
  refine ⟨s, hs, Q, hQ₀, hQ₁, fun i ↦ ?_, ?_⟩
  · have : Module.Finite R (P.X i) := (hP i).1
    have : Module.Free A (A ⊗[R] P.X i) := hfree i
    let e := (ModuleCat.extendScalarsAlgebraMapIso (S := A) (P.X i)).toLinearEquiv.symm
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  · exact hcoh.extendScalars (CommRingCat.ofHom (algebraMap R A))
      (IsPullback.of_hasPullback _ _)

/-- On a principal neighborhood of each point of a Noetherian affine base,
the restricted proper family with pulled-back finitely presented, base-flat coefficients has a
bounded finite free higher direct image model. Its comparison holds separately for each
Cartesian base change and each degree. -/
theorem exists_finite_free_complex_higherDirectImage_away_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation] (p : PrimeSpectrum R)
    (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    ∃ s ∉ p.asIdeal,
      let g := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
      ∃ (P : CochainComplex (ModuleCat.{u} (Localization.Away s)) ℤ) (b : ℤ),
        P.IsStrictlyGE 0 ∧ P.IsStrictlyLE b ∧
        (∀ i, Module.Finite (Localization.Away s) (P.X i) ∧
          Module.Free (Localization.Away s) (P.X i)) ∧
        P.ComputesHigherDirectImages (pullback.snd (X ↘ Spec (.of R)) g)
          ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R)) g)).obj M) := by
  obtain ⟨P, b, hP₀, hP₁, hP, hcoh⟩ :=
    exists_finite_projective_complex_higherDirectImage_of_isProper M hflat
  let : P.IsStrictlyGE 0 := hP₀
  let : P.IsStrictlyLE b := hP₁
  obtain ⟨s, hs, Q, hQ⟩ := exists_finite_free_complex_higherDirectImage_away P 0 b hP hcoh p
  exact ⟨s, hs, Q, b, hQ⟩

end TauCeti.AlgebraicGeometry
