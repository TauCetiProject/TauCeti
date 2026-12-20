/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Cofree

/-!
# Direct sums of injective comodules

Let `C` be a coalgebra over a commutative semisimple ring `k`. The coaction
`V → V ⊗ C` embeds a `C`-comodule `V` into
the cofree comodule on `V`, and the cofree comodule is injective. So `V` is injective if and only
if this embedding has a retraction. The retractions of a family of injective comodules `Vᵢ` fit
together to a retraction for `⨁ Vᵢ`, because the tensor product commutes with direct sums. Thus
every direct sum of injective comodules is injective, also for an infinite index set. For modules
over a ring this is true only over a Noetherian ring.

## Main definitions

* `TauCeti.Comodule.directSumCofreeDesc`: the morphism `(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ` of a family of
  morphisms `Mᵢ ⊗ C → Mᵢ`.

## Main results

* `TauCeti.ComoduleCat.injective_directSum`: a direct sum of injective comodules is injective.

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

variable {k : Type u} [CommRing k] [IsSemisimpleRing k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- **A direct sum of injective comodules over a commutative semisimple ring is injective.**
No finiteness condition on the index set is necessary. -/
theorem injective_directSum {ι : Type w} [DecidableEq ι]
    (V : ι → ComoduleCat.{u, v, max v w x} k C)
    [∀ i, Injective (V i)] : Injective (of k C (⨁ i, V i)) := by
  choose r hr using fun i ↦ (injective_iff_exists_retraction.{u, v, max w x} (V i)).mp inferInstance
  refine (injective_iff_exists_retraction.{u, v, max w x} (of k C (⨁ i, V i))).mpr
    ⟨Comodule.directSumCofreeDesc (R := k) (C := C) (fun i ↦ V i)
      (fun i ↦ (Comodule.directSumLof (R := k) (C := C) (fun j ↦ V j) i).comp (r i)),
      fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i m =>
    rw [← DirectSum.lof_eq_of k, Comodule.directSum_coact, Comodule.directSumCoact_lof,
      Comodule.directSumCofreeDesc_rTensor_lof, Comodule.Hom.comp_apply,
      Comodule.directSumLof_apply, hr]

end ComoduleCat

end TauCeti
