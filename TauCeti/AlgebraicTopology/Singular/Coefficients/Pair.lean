/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Coefficients
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import TauCeti.CategoryTheory.Preadditive.FunctorCategory
import TauCeti.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Reduction modulo `m` of relative singular homology

The coefficient sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/m ⟶ 0`, where the first map is multiplication by `m`,
induces a short exact sequence of relative singular chain complexes of a pair of spaces. So
reduction modulo `m` on relative singular homology is surjective in degree `n` when integral
homology vanishes in degree `n - 1`, and its kernel consists of the multiples of `m`.

## Main results

* `TopPair.surjective_singularHomologyCoefficientMap_zmod`,
  `TopPair.isZero_singularHomology_zmod` and
  `TopPair.singularHomologyCoefficientMap_zmod_eq_zero_iff`: reduction modulo `m`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti

universe w v u

namespace TopPair

variable {P : TopPair.{u}} {m n : ℕ} [NeZero m]

private lemma shortExact_zmodChainSequence (P : TopPair.{u}) (m : ℕ) [NeZero m] :
    ((toSSetPair.obj P).chainComplexCoefficientShortComplex
      (zmodCoefficientSequence.{u} m)).ShortExact :=
  (toSSetPair.obj P).shortExact_chainComplexCoefficientShortComplex
    (zmodCoefficientSequence_shortExact m)

private lemma homologyMap_zmodChainSequence_f (P : TopPair.{u}) (m n : ℕ) :
    HomologicalComplex.homologyMap
        ((toSSetPair.obj P).chainComplexCoefficientShortComplex
          (zmodCoefficientSequence.{u} m)).f n =
      P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).f n :=
  (P.singularHomologyCoefficientMap_def _ n).symm

private lemma homologyMap_zmodChainSequence_g (P : TopPair.{u}) (m n : ℕ) :
    HomologicalComplex.homologyMap
        ((toSSetPair.obj P).chainComplexCoefficientShortComplex
          (zmodCoefficientSequence.{u} m)).g n =
      P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n :=
  (P.singularHomologyCoefficientMap_def _ n).symm

/-- **Reduction modulo `m` is surjective** on relative singular homology in degree `n` when
integral homology vanishes in degree `n - 1`. -/
theorem surjective_singularHomologyCoefficientMap_zmod
    (hvan : ∀ j, j + 1 = n → IsZero (P.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) j)) :
    Function.Surjective
      (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n).hom := by
  have h := (shortExact_zmodChainSequence P m).epi_homologyMap_g n fun j hj ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hvan j hj)
  rw [homologyMap_zmodChainSequence_g] at h
  exact (ModuleCat.epi_iff_surjective _).1 h

/-- **Homology with `ℤ/m` coefficients vanishes** in degree `n` when integral homology vanishes in
degrees `n` and `n - 1`. -/
theorem isZero_singularHomology_zmod
    (hn : IsZero (P.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) n))
    (hvan : ∀ j, j + 1 = n → IsZero (P.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) j)) :
    IsZero (P.singularHomology (ModuleCat.of ℤ (ULift.{u} (ZMod m))) n) := by
  have : Epi (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n) :=
    (ModuleCat.epi_iff_surjective _).2 (surjective_singularHomologyCoefficientMap_zmod hvan)
  exact IsZero.of_epi (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n) hn

/-- **The kernel of reduction modulo `m`** on relative singular homology consists of the multiples
of `m`. -/
theorem singularHomologyCoefficientMap_zmod_eq_zero_iff
    {x : (P.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) n : ModuleCat.{u} ℤ)} :
    (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n).hom x = 0 ↔
      ∃ z, x = m • z := by
  have hf : P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).f n = m • 𝟙 _ := by
    rw [zmodCoefficientSequence_f, natCast_zsmul, singularHomologyCoefficientMap_nsmul,
      singularHomologyCoefficientMap_id]
  have h : (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).g n).hom x = 0 ↔
      x ∈ Set.range (P.singularHomologyCoefficientMap (zmodCoefficientSequence.{u} m).f n).hom := by
    have h' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((shortExact_zmodChainSequence P m).homology_exact₂ n) x
    simpa only [homologyMap_zmodChainSequence_g, homologyMap_zmodChainSequence_f] using h'
  rw [h, hf, Set.mem_range]
  exact exists_congr fun z ↦ by
    rw [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.id_apply, eq_comm]

end TopPair
