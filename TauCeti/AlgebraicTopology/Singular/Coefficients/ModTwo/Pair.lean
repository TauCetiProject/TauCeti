/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import TauCeti.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Reduction modulo two of relative singular homology

For a pair of spaces `P`, multiplication by two and reduction modulo two form a short exact
sequence of relative singular chain complexes `0 ⟶ C(P; ℤ) ⟶ C(P; ℤ) ⟶ C(P; ℤ/2) ⟶ 0`. So when
the integral homology of `P` vanishes below degree `n`, its homology with `ℤ/2` coefficients
vanishes below `n` too, and reduction is surjective in degree `n` with kernel the multiples of two.

## Main results

* `TauCeti.TopPair.isZero_singularHomology_modTwo`,
  `TauCeti.TopPair.surjective_singularHomologyCoefficientMap_modTwo` and
  `TauCeti.TopPair.exists_add_self_of_singularHomologyCoefficientMap_modTwo_eq_zero`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits

namespace TauCeti

namespace TopPair

/-- The integral coefficient module. -/
private abbrev intCoefficient : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Reduction of integral coefficients modulo two. -/
def modTwoCoefficient : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  (zmodCoefficientSequence.{0} 2).g ≫ (ULift.moduleEquiv (R := ℤ) (M := ZMod 2)).toModuleIso.hom

@[simp]
theorem modTwoCoefficient_apply (a : ULift.{0} ℤ) : modTwoCoefficient.hom a = (a.down : ZMod 2) :=
  (rfl)

/-- The coefficient sequence `ℤ ⟶ ℤ ⟶ ℤ/2` of multiplication by two and reduction. -/
private def modTwoSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (𝟙 intCoefficient + 𝟙 intCoefficient) modTwoCoefficient (by
    rw [← two_zsmul, modTwoCoefficient, ← Category.assoc]
    exact (congrArg (· ≫ _) (zmodCoefficientSequence.{0} 2).zero).trans zero_comp)

private theorem shortExact_modTwoSequence : modTwoSequence.ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := zmodCoefficientSequence.{0} 2) (S₂ := modTwoSequence) (Iso.refl _)
      (Iso.refl _) (ULift.moduleEquiv (R := ℤ) (M := ZMod 2)).toModuleIso
      ((Category.id_comp _).trans ((two_zsmul _).symm.trans (Category.comp_id _).symm))
      (Category.id_comp _))
    (zmodCoefficientSequence_shortExact 2)

variable (P : _root_.TopPair.{0})

/-- The relative singular chains of `P` as a functor of the coefficients. -/
private abbrev chainFunctor : ModuleCat.{0} ℤ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).flip.obj (_root_.TopPair.toSSetPair.obj P)

/-- The coefficient sequence on the relative singular chains of a pair. -/
private abbrev chainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  modTwoSequence.map (chainFunctor P)

/-- **The coefficient sequence of a pair is short exact**: it is the cokernel of the map from the
sequence of the subspace to that of the ambient space. -/
private theorem shortExact_chainSequence : (chainSequence P).ShortExact := by
  let Q := _root_.TopPair.toSSetPair.obj P
  let F (X : SSet.{0}) := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).flip.obj X
  let v : modTwoSequence.map (F Q.left) ⟶ modTwoSequence.map (F Q.right) :=
    modTwoSequence.mapNatTrans ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).flip.map Q.hom)
  let q : F Q.right ⟶ chainFunctor P :=
    { app R := Q.chainComplexπ R
      naturality _ _ f := congrArg (fun α ↦ α.app Q)
        ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality f) }
  let π : modTwoSequence.map (F Q.right) ⟶ chainSequence P := modTwoSequence.mapNatTrans q
  have hw : v ≫ π = 0 := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;> exact Q.chainComplex_condition _
  have hA := shortExact_modTwoSequence.map_simplicialChains Q.left
  have hX := shortExact_modTwoSequence.map_simplicialChains Q.right
  have : Epi (modTwoSequence.map (F Q.left)).g := hA.epi_g
  have : Mono v.τ₃ := inferInstanceAs (Mono (SSet.chainComplexMap Q.hom
    (ModuleCat.of ℤ (ZMod 2))))
  refine hX.of_isColimit_cokernelCofork hA.exact v π hw ?_
  apply ShortComplex.isColimitOfIsColimitπ <;>
    apply (CokernelCofork.isColimitMapCoconeEquiv _ _).invFun <;>
    exact Q.isColimitCokernelCoforkChainComplex _

variable {P} {n : ℕ}
  (hvan : ∀ i < n, IsZero (P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) i))

include hvan

/-- **Homology with `ℤ/2` coefficients vanishes** below the degree where integral homology does. -/
theorem isZero_singularHomology_modTwo {i : ℕ} (hi : i < n) :
    IsZero (P.singularHomology (ModuleCat.of ℤ (ZMod 2)) i) := by
  have hS := shortExact_chainSequence P
  rcases i with _ | j
  · have : Epi (P.singularHomologyCoefficientMap modTwoCoefficient 0) := by
      have : Epi ((chainSequence P).g.f 0) :=
        (hS.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
      exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (chainSequence P).g 0 (by simp)
    exact IsZero.of_epi (P.singularHomologyCoefficientMap modTwoCoefficient 0) (hvan 0 hi)
  · exact (hS.homology_exact₃ (j + 1) j rfl).isZero_of_both_zeros
      ((hvan (j + 1) hi).eq_of_src _ _) ((hvan j (by omega)).eq_of_tgt _ _)

/-- **Reduction is surjective** in the first degree where integral homology may not vanish. -/
theorem surjective_singularHomologyCoefficientMap_modTwo :
    Function.Surjective (P.singularHomologyCoefficientMap modTwoCoefficient n).hom := by
  have hS := shortExact_chainSequence P
  refine (ModuleCat.epi_iff_surjective _).1 ?_
  rcases n with _ | m
  · have : Epi ((chainSequence P).g.f 0) :=
      (hS.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
    exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (chainSequence P).g 0 (by simp)
  · exact (hS.homology_exact₃ (m + 1) m rfl).epi_f ((hvan m (by omega)).eq_of_tgt _ _)

omit hvan in
/-- **The kernel of reduction consists of the doubles.** -/
theorem exists_add_self_of_singularHomologyCoefficientMap_modTwo_eq_zero
    {x : (P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)}
    (hx : (P.singularHomologyCoefficientMap modTwoCoefficient n).hom x = 0) : ∃ z, x = z + z := by
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((shortExact_chainSequence P).homology_exact₂ n) x hx
  have h : P.singularHomologyCoefficientMap (𝟙 intCoefficient + 𝟙 intCoefficient) n =
      𝟙 _ + 𝟙 _ := by
    rw [_root_.TopPair.singularHomologyCoefficientMap_add,
      _root_.TopPair.singularHomologyCoefficientMap_id]
  exact ⟨z, hz.symm.trans (ConcreteCategory.congr_hom h z)⟩

end TopPair

end TauCeti
