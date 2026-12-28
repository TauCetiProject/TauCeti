/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.DirectSum
import Mathlib.Algebra.Group.Ext

/-!
# Direct sums of injective comodules

Let `C` be a flat coalgebra over a commutative ring `k`. The coaction of an injective
comodule `V` has a retraction. The retractions of a family of injective comodules `Vᵢ`
give a retraction for `⨁ Vᵢ` because tensor products commute with direct sums. If the
underlying direct sum is injective as a `k`-module, its cofree comodule is injective.
Hence the retract `⨁ Vᵢ` is injective as a `C`-comodule.

## Main results

* `TauCeti.ComoduleCat.injective_directSum`: the direct sum is injective under these hypotheses.
* `TauCeti.ComoduleCat.injective_directSum_of_isSemisimpleRing`: over a semisimple ring,
  flatness and injectivity of the underlying module are automatic.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.9 and I.3.10.
-/

public section

open CategoryTheory Limits
open scoped DirectSum TensorProduct

universe u v w x

namespace TauCeti

attribute [local instance] Comodule.cofree

namespace ComoduleCat

attribute [local instance] Comodule.directSum

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Over a flat coalgebra, a direct sum of injective comodules is injective if its
underlying module is injective. -/
theorem injective_directSum [Module.Flat k C] {ι : Type w} [DecidableEq ι]
    (V : ι → ComoduleCat.{u, v, max v w x} k C)
    [∀ i, Injective (V i)] [hV : Injective (ModuleCat.of k (⨁ i, V i))] :
    Injective (of k C (⨁ i, V i)) := by
  choose r hr using fun i ↦ exists_retraction_of_injective.{u, v, max w x} (V i)
  let s := Comodule.directSumCofreeDesc (R := k) (C := C) (fun i ↦ V i)
    (fun i ↦ (Comodule.directSumLof (R := k) (C := C) (fun j ↦ V j) i).comp (r i))
  have hs : s.comp (Comodule.Hom.cofreeUnit (R := k) (C := C) (⨁ i, V i)) =
      Comodule.Hom.id k C (⨁ i, V i) := by
    refine Comodule.directSum_hom_ext (fun i ↦ V i) fun i m ↦ ?_
    rw [Comodule.Hom.comp_apply, Comodule.Hom.cofreeUnit_apply, Comodule.directSum_coact,
      Comodule.directSumCoact_lof, Comodule.Hom.id_apply]
    dsimp only [s]
    rw [Comodule.directSumCofreeDesc_rTensor_lof, Comodule.Hom.comp_apply,
      Comodule.directSumLof_apply, hr]
  refine @injective_of_exists_retraction.{u, v, max w x} k _ C _ _ _ _
    (of k C (⨁ i, V i)) ?_
    ⟨s, fun m ↦ by
      simpa only [Comodule.Hom.comp_apply, Comodule.Hom.cofreeUnit_apply,
        Comodule.Hom.id_apply] using DFunLike.congr_fun hs m⟩
  -- The direct sum and the bundled comodule have the same addition.
  convert hV using 2
  exact AddCommGroup.ext rfl

/-- Over a commutative semisimple ring, any direct sum of injective comodules is injective. -/
theorem injective_directSum_of_isSemisimpleRing [IsSemisimpleRing k] {ι : Type w}
    [DecidableEq ι] (V : ι → ComoduleCat.{u, v, max v w x} k C) [∀ i, Injective (V i)] :
    Injective (of k C (⨁ i, V i)) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k C := Module.projective_of_isSemisimpleRing k C
  have : Module.Flat k C := Module.Flat.of_projective
  exact injective_directSum.{u, v, w, x} V

end ComoduleCat

end TauCeti
