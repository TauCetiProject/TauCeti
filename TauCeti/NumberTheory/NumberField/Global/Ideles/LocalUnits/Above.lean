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

/-!
# Idele classes of the local units above a place

Let `L/K` be an extension of number fields and `v` a finite place of `K`. The product of the local
unit groups `𝒪_{L_w}ˣ` over the places `w` of `L` above `v` maps to the idele class group `C_L`,
with component `1` at all other places. This file defines the image of this map and proves that it
is contained in any given neighbourhood of `1` for all but finitely many `v`.

The motivation is the relative Weil group `W_{L/K}` of a finite Galois extension, an extension of
`Gal(L/K)` by `C_L`. By local class field theory the inertia group of a place `v` that is unramified
in `L` maps into the image of the local units above `v`; this is not proved here. With it, the
result says that the images of these inertia groups shrink to `1`.

## Main definitions

* `TauCeti.GlobalNumberFields.unitsAboveIdeleClass`: the subgroup of `C_L` of the classes of the
  local units at the places above `v`.

## Main results

* `TauCeti.GlobalNumberFields.tendsto_unitsAboveIdeleClass`: the subgroups shrink to `1`.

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
def unitsAboveIdeleClass (v : HeightOneSpectrum (𝓞 K)) : Subgroup (IdeleClassGroup (𝓞 L) L) :=
  (((QuotientGroup.mk' _).comp (integralUnitIdele (𝓞 L) L)).comp
    (extendByOneIntegralUnits L
      {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 K) = v.asIdeal})).range

variable {L}

/-- An idele class lies in `unitsAboveIdeleClass L v` exactly when it is represented by a tuple of
local units at the places above `v`, extended by `1`. -/
theorem mem_unitsAboveIdeleClass_iff {v : HeightOneSpectrum (𝓞 K)} {x : IdeleClassGroup (𝓞 L) L} :
    x ∈ unitsAboveIdeleClass L v ↔
      ∃ u : ∀ w : {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 K) = v.asIdeal},
          (w.val.adicCompletionIntegers L)ˣ,
        QuotientGroup.mk (integralUnitIdele (𝓞 L) L (extendByOneIntegralUnits L _ u)) = x :=
  .rfl

variable (K L) in
/-- **The classes of the local units above `v` shrink to `1`.** Every neighbourhood of `1` in the
idele class group `C_L` contains the classes of all tuples of local units at the places above `v`,
for all but finitely many finite places `v` of `K`. -/
theorem tendsto_unitsAboveIdeleClass :
    Tendsto (fun v : HeightOneSpectrum (𝓞 K) ↦
      (unitsAboveIdeleClass L v : Set (IdeleClassGroup (𝓞 L) L))) cofinite (𝓝 1).smallSets := by
  -- A place `w` of `L` lies above at most one place of `K`.
  have h (w : HeightOneSpectrum (𝓞 L)) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      w ∉ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 K) = v.asIdeal} := by
    refine eventually_cofinite.mpr (Set.Subsingleton.finite fun v hv v' hv' ↦ ?_)
    exact HeightOneSpectrum.ext ((not_not.mp hv).symm.trans (not_not.mp hv'))
  have hf : Continuous ((QuotientGroup.mk' _).comp (integralUnitIdele (𝓞 L) L) :
      (integralAdeles (𝓞 L) L)ˣ →* IdeleClassGroup (𝓞 L) L) :=
    QuotientGroup.continuous_mk.comp continuous_integralUnitIdele
  have := (tendsto_image_smallSets.mpr (hf.tendsto' 1 1 (map_one _))).comp
    (tendsto_range_extendByOneIntegralUnits (K := L) h)
  refine this.congr fun v ↦ ?_
  rw [Function.comp_apply, unitsAboveIdeleClass, MonoidHom.coe_range,
    MonoidHom.coe_comp _ (extendByOneIntegralUnits L _), Set.range_comp]

end TauCeti.GlobalNumberFields
