/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.SmallSets
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Idele classes of the local units above a place

Let `L/K` be an extension of number fields and `v` a finite place of `K`. The product of the local
unit groups `𝒪_{L_w}ˣ` over the places `w` of `L` above `v` maps to the idele class group `C_L`,
with component `1` at all other places. This file defines the image of this map and proves that it
is contained in any given neighbourhood of `1` for all but finitely many `v`.

The motivation is the relative Weil group `W_{L/K}` of a finite Galois extension, an extension of
`Gal(L/K)` by `C_L`. Let `w` be a place of `L` above `v`, unramified over `v`. The inertia subgroup
`TauCeti.ClassFieldTheory.relativeLocalWeilInertia` of the relative local Weil group `W_{L_w/K_v}`,
mapped into `W_{L/K}` by a local Weil map, lands in the image of the local units above `v`
(`TauCeti.ClassFieldTheory.map_relativeLocalWeilInertia_le`). With it, the result says that the
images of these subgroups in `W_{L/K}` shrink to `1`.

## Main definitions

* `TauCeti.GlobalNumberFields.unitIdeleClassesAbove`: the subgroup of `C_L` of the classes of the
  local units at the places above `v`.

## Main results

* `TauCeti.GlobalNumberFields.ofAdicCompletion_mem_unitIdeleClassesAbove`: the class of a local unit
  at a place above `v` belongs to the subgroup.
* `TauCeti.GlobalNumberFields.tendsto_unitIdeleClassesAbove`: the subgroups shrink to `1`.

## References

* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} (L : Type*) [Field K] [Field L] [NumberField L] [Algebra K L]

/-- The image in the idele class group `C_L` of the product of the local unit groups `𝒪_{L_w}ˣ` over
the places `w` of `L` above a finite place `v` of `K`. -/
def unitIdeleClassesAbove (v : HeightOneSpectrum (𝓞 K)) : Subgroup (IdeleClassGroup (𝓞 L) L) :=
  (((QuotientGroup.mk' _).comp (integralUnitIdele (𝓞 L) L)).comp
    (extendByOneIntegralUnits L (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) {v}))).range

variable {L}

/-- An idele class lies in `unitIdeleClassesAbove L v` exactly when it is represented by a tuple of
local units at the places above `v`, extended by `1`. -/
theorem mem_unitIdeleClassesAbove_iff {v : HeightOneSpectrum (𝓞 K)} {x : IdeleClassGroup (𝓞 L) L} :
    x ∈ unitIdeleClassesAbove L v ↔
      ∃ u : ∀ w : HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) {v},
          (w.val.adicCompletionIntegers L)ˣ,
        QuotientGroup.mk (integralUnitIdele (𝓞 L) L (extendByOneIntegralUnits L _ u)) = x :=
  .rfl

/-- The class of an idele that is concentrated at a place `w` above `v` and whose component there is
a local unit lies in `unitIdeleClassesAbove L v`. -/
theorem ofAdicCompletion_mem_unitIdeleClassesAbove (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (u : (w.adicCompletionIntegers L)ˣ) :
    IdeleClassGroup.ofAdicCompletion (𝓞 L) L w
      (Units.map (algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) :
        w.adicCompletionIntegers L →* w.adicCompletion L) u) ∈ unitIdeleClassesAbove L v := by
  classical
  have hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) {v} := by
    simpa using HeightOneSpectrum.under_eq_iff_liesOver.2 ‹_›
  refine mem_unitIdeleClassesAbove_iff.2 ⟨Pi.mulSingle ⟨w, hw⟩ u, congrArg _ ?_⟩
  rw [HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele, integralUnitIdele_apply]
  refine congrArg _ (Units.ext (DFunLike.ext _ _ fun w' ↦ ?_))
  rw [Units.coe_map, coe_unitsOfAdicCompletion_apply]
  by_cases hw' : w' ∈ HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) {v}
  · refine (extendByOneIntegralUnits_apply_of_mem _ hw').trans ?_
    obtain rfl | h := eq_or_ne w' w
    · simp
    · rw [Pi.mulSingle_eq_of_ne (by simpa using h)]
      simp [h]
  · refine (extendByOneIntegralUnits_apply_of_notMem _ hw').trans ?_
    have h : w' ≠ w := by rintro rfl; exact hw' hw
    simp [h]

variable (K L) in
/-- **The classes of the local units above `v` shrink to `1`.** Every neighbourhood of `1` in the
idele class group `C_L` contains the classes of all tuples of local units at the places above `v`,
for all but finitely many finite places `v` of `K`. -/
theorem tendsto_unitIdeleClassesAbove :
    Tendsto (fun v : HeightOneSpectrum (𝓞 K) ↦
      (unitIdeleClassesAbove L v : Set (IdeleClassGroup (𝓞 L) L))) cofinite (𝓝 1).smallSets := by
  -- A place `w` of `L` lies above at most one place of `K`.
  have h (w : HeightOneSpectrum (𝓞 L)) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      w ∉ HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) {v} := by
    simp [eq_comm]
  have hf : Continuous ((QuotientGroup.mk' _).comp (integralUnitIdele (𝓞 L) L) :
      (integralAdeles (𝓞 L) L)ˣ →* IdeleClassGroup (𝓞 L) L) :=
    QuotientGroup.continuous_mk.comp continuous_integralUnitIdele
  have := (tendsto_image_smallSets.mpr (hf.tendsto' 1 1 (map_one _))).comp
    (tendsto_range_extendByOneIntegralUnits (K := L) h)
  refine this.congr fun v ↦ ?_
  rw [Function.comp_apply, unitIdeleClassesAbove, MonoidHom.coe_range,
    MonoidHom.coe_comp _ (extendByOneIntegralUnits L _), Set.range_comp]

end TauCeti.GlobalNumberFields
