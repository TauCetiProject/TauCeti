/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-!
# Perfect complexes of Tor amplitude `[0, 0]`

A perfect object of the derived category of modules over a commutative ring has Tor amplitude in
`[0, 0]` exactly when it is a finitely generated projective module placed in degree `0`.

The model is a bounded complex `P` of finitely generated projective modules. For a maximal ideal
with residue field `k`, the cohomology of `P ⊗ k` vanishes in the degrees `-1` and `1`. By the
criterion of vanishing in adjacent degrees on the fibres
(`HomologicalComplex.finite_projective_homology_of_adjacent_subsingleton`), `H⁰(P)` is finitely
generated projective, and `P` is `H⁰(P)` placed in degree `0`.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.torAmplitude_zero_zero_iff`: the characterisation.

## References

* The Stacks Project, More on Algebra, Tag 0658.
-/

public section

open CategoryTheory Limits DerivedCategory
open scoped MonoidalCategory

universe w u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {K : DerivedCategory (ModuleCat.{u} A)}

/-- A perfect object of the derived category of modules over a commutative ring has Tor amplitude
in `[0, 0]` exactly when it is a finitely generated projective module placed in degree `0`. -/
theorem IsPerfect.torAmplitude_zero_zero_iff (hK : IsPerfect A K) :
    torAmplitude (ModuleCat.{u} A) 0 0 K ↔
      ∃ M : ModuleCat.{u} A, Module.Finite A M ∧ Module.Projective A M ∧
        Nonempty ((singleFunctor (ModuleCat.{u} A) 0).obj M ≅ K) := by
  refine ⟨fun h ↦ ?_, fun ⟨M, _, _, ⟨e⟩⟩ ↦ ?_⟩
  swap
  · have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).1 inferInstance
    exact (torAmplitude _ 0 0).prop_of_iso e (torAmplitude_singleFunctor_obj_of_flat M 0)
  obtain ⟨P, a, b, _, _, _, _, ⟨e⟩⟩ := (isPerfect_iff K).1 hK
  have hQ := (torAmplitude _ 0 0).prop_of_iso e.symm h
  obtain ⟨_, _⟩ := isGE_and_isLE_of_torAmplitude hQ
  have : P.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b fun _ ↦ inferInstance
  -- the cohomology of the fibres vanishes away from degree `0`
  have hfib (I : Ideal A) [I.IsMaximal] (n : ℤ) (hn : n < 0 ∨ 0 < n) :
      Subsingleton (((complexBaseChange (algebraMap A I.ResidueField)).obj P).homology n) := by
    let f := algebraMap A I.ResidueField
    let N := (ModuleCat.restrictScalars.{u} f).obj (𝟙_ (ModuleCat.{u} I.ResidueField))
    have hT : IsZero ((ModuleCat.restrictScalars.{u} f).obj
        (((complexBaseChange f).obj P).homology n)) :=
      (torAmplitude_iff.1 hQ N n hn).of_iso
        (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplexCompHomologyFunctorIso
              (.up ℤ) n).symm.app ((complexBaseChange f).obj P) ≪≫
          (HomologicalComplex.homologyFunctor _ _ n).mapIso
            ((complexBaseChangeCompRestrictScalarsIso f).app P ≪≫
              HomologicalComplex.tensorBraiding _ P) ≪≫
          ((homologyFunctorFactors (ModuleCat.{u} A) n).app _).symm ≪≫
          (homologyFunctor _ n).mapIso
            ((P.derivedTensorKFlatLeftIso _).symm ≪≫
              ((derivedTensor _).obj (Q.obj P)).mapIso ((singleFunctorIsoCompQ _ 0).app N).symm))
    have := ModuleCat.subsingleton_of_isZero hT
    exact this
  obtain ⟨_, _⟩ := P.finite_projective_homology_of_adjacent_subsingleton
    (i := -1) (j := 0) (k := 1) (k' := 2) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun I _ ↦ hfib I (-1) (.inl (by lia))) fun I _ ↦ hfib I 1 (.inr (by lia))
  exact ⟨P.homology 0, inferInstance, inferInstance,
    ⟨(singleFunctor _ 0).mapIso ((homologyFunctorFactors _ 0).app P).symm ≪≫
      (isoSingleFunctorHomology (Q.obj P) 0).symm ≪≫ e⟩⟩

end TauCeti.DerivedDeRham
