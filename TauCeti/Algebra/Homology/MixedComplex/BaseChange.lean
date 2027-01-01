/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Periodic
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Pi

/-!
# Base change for negative cyclic and periodic cyclic homology of mixed complexes

Let `M` be a mixed complex of modules over a commutative ring `R` and `S` a commutative
`R`-algebra. Extending the scalars of `M` to `S` gives a mixed complex `S ⊗[R] M` and comparison
maps

`S ⊗[R] HC⁻_n(M) → HC⁻_n(S ⊗[R] M)` and `S ⊗[R] HP_n(M) → HP_n(S ⊗[R] M)`.

If `S` is finitely generated and projective as an `R`-module they are bijective. The negative and
periodic cyclic complexes contain the infinite products `∏ᵢ M_{n + 2 i}`, and `S ⊗[R] -` commutes
with these if `S` is finitely presented as a module; flatness is used to pass to homology. Flatness
of `S` alone is not sufficient: see `TauCeti.Examples.Algebra.Homology.MixedComplex.BaseChange` for
`S = R[t]`. This is different for cyclic homology, whose complex is a direct sum.

The statements on periodic cyclic homology assume that the universe of the modules contains that of
`S`, because they use Mathlib's adjunction `ModuleCat.extendRestrictScalarsAdj`, which has this
restriction, for the colimit in the periodic cyclic complex.

## Main definitions

* `TauCeti.MixedComplex.negativeCyclicHomologyBaseChange`,
  `TauCeti.MixedComplex.periodicCyclicHomologyBaseChange`: the comparison maps.

## Main results

* `TauCeti.MixedComplex.negativeCyclicHomologyBaseChange_bijective`,
  `TauCeti.MixedComplex.periodicCyclicHomologyBaseChange_bijective`: **base change** for algebras
  which are finitely generated projective modules.
* `TauCeti.MixedComplex.negativeCyclicHomologyBaseChange_naturality`,
  `TauCeti.MixedComplex.periodicCyclicHomologyBaseChange_naturality`: naturality in `M`.
* `homologyBaseChange_comp_baseChange_fromNegativeCyclic` and
  `periodicCyclicHomologyBaseChange_comp_baseChange_negativeCyclicToPeriodicCyclic`, in the same
  namespace: compatibility with the maps `HC⁻_n → HH_n` and `HC⁻_n → HP_n`.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.MixedComplex

universe u v w

-- lets `rw` and `simp` see that the terms of `F.mapMixedComplex.obj M` are the images under `F` of
-- those of `M`; `Functor.mapHomologicalComplex` has this attribute in Mathlib
attribute [local implicit_reducible] Functor.mapMixedComplex

section NegativeCyclic

variable {R : Type u} [CommRing R] {M N : MixedComplex (ModuleCat.{w} R)}

variable (M) (S : Type v) [CommRing S] [Algebra R S]

/-- **The base change map on negative cyclic homology**
`S ⊗[R] HC⁻_n(M) → HC⁻_n(S ⊗[R] M)` of a mixed complex `M`. -/
def negativeCyclicHomologyBaseChange (n : ℤ) :
    S ⊗[R] M.negativeCyclic.homology n →ₗ[S]
      ((ModuleCat.extendScalars
        (algebraMap R S)).mapMixedComplex.obj M).negativeCyclic.homology n :=
  (HomologicalComplex.homologyMap
      ((ModuleCat.extendScalars (algebraMap R S)).mapNegativeCyclic M) n).hom ∘ₗ
    M.negativeCyclic.homologyBaseChange rfl rfl S

/-- `negativeCyclicHomologyBaseChange` is the canonical base change map on the homology of the
negative cyclic complex, followed by the map induced by `CategoryTheory.Functor.mapNegativeCyclic`
for extension of scalars. -/
theorem negativeCyclicHomologyBaseChange_def (n : ℤ) :
    M.negativeCyclicHomologyBaseChange S n =
      (HomologicalComplex.homologyMap
          ((ModuleCat.extendScalars (algebraMap R S)).mapNegativeCyclic M) n).hom ∘ₗ
        M.negativeCyclic.homologyBaseChange rfl rfl S :=
  (rfl)

variable {M} in
/-- The base change map on negative cyclic homology is natural in the mixed complex. -/
theorem negativeCyclicHomologyBaseChange_naturality (f : M ⟶ N) (n : ℤ) :
    N.negativeCyclicHomologyBaseChange S n ∘ₗ
        (HomologicalComplex.homologyMap (negativeCyclicMap f) n).hom.baseChange S =
      (HomologicalComplex.homologyMap (negativeCyclicMap
        ((ModuleCat.extendScalars (algebraMap R S)).mapMixedComplex.map f)) n).hom ∘ₗ
          M.negativeCyclicHomologyBaseChange S n := by
  rw [negativeCyclicHomologyBaseChange_def, negativeCyclicHomologyBaseChange_def]
  exact M.negativeCyclic.homologyMap_comp_homologyBaseChange_naturality rfl rfl S
    ((ModuleCat.extendScalars (algebraMap R S)).mapNegativeCyclic_naturality f)

/-- The base change maps on negative cyclic homology and on the `b`-homology are compatible with
the map `HC⁻_n → HH_n` given by the `u ^ 0`-coefficient. -/
theorem homologyBaseChange_comp_baseChange_fromNegativeCyclic (n : ℤ) :
    M.complex.homologyBaseChange rfl rfl S ∘ₗ
        (HomologicalComplex.homologyMap M.fromNegativeCyclic n).hom.baseChange S =
      (HomologicalComplex.homologyMap ((ModuleCat.extendScalars
        (algebraMap R S)).mapMixedComplex.obj M).fromNegativeCyclic n).hom ∘ₗ
          M.negativeCyclicHomologyBaseChange S n := by
  rw [← M.negativeCyclic.homologyBaseChange_naturality, negativeCyclicHomologyBaseChange_def,
    ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    Functor.mapNegativeCyclic_fromNegativeCyclic]

/-- **Base change for negative cyclic homology**: if `S` is finitely generated and projective as an
`R`-module, the map `S ⊗[R] HC⁻_n(M) → HC⁻_n(S ⊗[R] M)` is bijective. -/
theorem negativeCyclicHomologyBaseChange_bijective [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) : Function.Bijective (M.negativeCyclicHomologyBaseChange S n) := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  have := ModuleCat.preservesLimitsOfShape_discrete_extendScalars_algebraMap.{0, u, v, w} R S ℕ
  rw [negativeCyclicHomologyBaseChange_def, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      ((ModuleCat.extendScalars (algebraMap R S)).mapNegativeCyclic M) n)).comp
    (M.negativeCyclic.homologyBaseChange_bijective_of_flat rfl rfl S)

end NegativeCyclic

section PeriodicCyclic

variable {R : Type u} [CommRing R] {M N : MixedComplex (ModuleCat.{max v w} R)}

variable (M) (S : Type v) [CommRing S] [Algebra R S]

/-- **The base change map on periodic cyclic homology**
`S ⊗[R] HP_n(M) → HP_n(S ⊗[R] M)` of a mixed complex `M`. The universe of the modules must contain
that of `S`. -/
def periodicCyclicHomologyBaseChange (n : ℤ) :
    S ⊗[R] M.periodicCyclic.homology n →ₗ[S]
      ((ModuleCat.extendScalars
        (algebraMap R S)).mapMixedComplex.obj M).periodicCyclic.homology n :=
  (HomologicalComplex.homologyMap
      ((ModuleCat.extendScalars (algebraMap R S)).mapPeriodicCyclic M) n).hom ∘ₗ
    M.periodicCyclic.homologyBaseChange rfl rfl S

/-- `periodicCyclicHomologyBaseChange` is the canonical base change map on the homology of the
periodic cyclic complex, followed by the map induced by
`CategoryTheory.Functor.mapPeriodicCyclic` for extension of scalars. -/
theorem periodicCyclicHomologyBaseChange_def (n : ℤ) :
    M.periodicCyclicHomologyBaseChange S n =
      (HomologicalComplex.homologyMap
          ((ModuleCat.extendScalars (algebraMap R S)).mapPeriodicCyclic M) n).hom ∘ₗ
        M.periodicCyclic.homologyBaseChange rfl rfl S :=
  (rfl)

variable {M} in
/-- The base change map on periodic cyclic homology is natural in the mixed complex. -/
theorem periodicCyclicHomologyBaseChange_naturality (f : M ⟶ N) (n : ℤ) :
    N.periodicCyclicHomologyBaseChange S n ∘ₗ
        (HomologicalComplex.homologyMap (periodicCyclicMap f) n).hom.baseChange S =
      (HomologicalComplex.homologyMap (periodicCyclicMap
        ((ModuleCat.extendScalars (algebraMap R S)).mapMixedComplex.map f)) n).hom ∘ₗ
          M.periodicCyclicHomologyBaseChange S n := by
  rw [periodicCyclicHomologyBaseChange_def, periodicCyclicHomologyBaseChange_def]
  exact M.periodicCyclic.homologyMap_comp_homologyBaseChange_naturality rfl rfl S
    ((ModuleCat.extendScalars (algebraMap R S)).mapPeriodicCyclic_naturality f)

/-- The base change maps on negative and periodic cyclic homology are compatible with the canonical
map `HC⁻_n → HP_n`. -/
theorem periodicCyclicHomologyBaseChange_comp_baseChange_negativeCyclicToPeriodicCyclic (n : ℤ) :
    M.periodicCyclicHomologyBaseChange S n ∘ₗ
        (HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n).hom.baseChange S =
      (HomologicalComplex.homologyMap ((ModuleCat.extendScalars
        (algebraMap R S)).mapMixedComplex.obj M).negativeCyclicToPeriodicCyclic n).hom ∘ₗ
          M.negativeCyclicHomologyBaseChange S n := by
  rw [periodicCyclicHomologyBaseChange_def, negativeCyclicHomologyBaseChange_def]
  exact M.negativeCyclic.homologyMap_comp_homologyBaseChange_naturality rfl rfl S
    ((ModuleCat.extendScalars
      (algebraMap R S)).map_negativeCyclicToPeriodicCyclic_mapPeriodicCyclic M)

/-- **Base change for periodic cyclic homology**: if `S` is finitely generated and projective as an
`R`-module, the map `S ⊗[R] HP_n(M) → HP_n(S ⊗[R] M)` is bijective. -/
theorem periodicCyclicHomologyBaseChange_bijective [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) : Function.Bijective (M.periodicCyclicHomologyBaseChange S n) := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  have := ModuleCat.preservesLimitsOfShape_discrete_extendScalars_algebraMap.{0, u, v, max v w}
    R S ℕ
  rw [periodicCyclicHomologyBaseChange_def, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      ((ModuleCat.extendScalars (algebraMap R S)).mapPeriodicCyclic M) n)).comp
    (M.periodicCyclic.homologyBaseChange_bijective_of_flat rfl rfl S)

end PeriodicCyclic

end TauCeti.MixedComplex
