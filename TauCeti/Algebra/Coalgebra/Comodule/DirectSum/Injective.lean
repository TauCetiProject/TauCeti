/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.DirectSum

/-!
# Direct sums of injective comodules

Let `C` be a coalgebra over a commutative semisimple ring `k`. The coaction
`V → V ⊗ C` embeds a `C`-comodule `V` into
the cofree comodule on `V`, and the cofree comodule is injective. So `V` is injective if and only
if this embedding has a retraction. The retractions of a family of injective comodules `Vᵢ` fit
together to a retraction for `⨁ Vᵢ`, because the tensor product commutes with direct sums. Thus
every direct sum of injective comodules is injective, also for an infinite index set. For modules
over a ring this is true only over a Noetherian ring.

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
  exact (injective_iff_exists_retraction.{u, v, max w x} (of k C (⨁ i, V i))).mpr
    ⟨s, fun m ↦ by
      simpa only [Comodule.Hom.comp_apply, Comodule.Hom.cofreeUnit_apply,
        Comodule.Hom.id_apply] using DFunLike.congr_fun hs m⟩

end ComoduleCat

end TauCeti
