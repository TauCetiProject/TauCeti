/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Abelian
public import TauCeti.Algebra.Category.HopfModuleCat.Projective
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.Algebra.Category.FGModuleCat.Projective

/-!
# Enough projectives for finite-dimensional modules over a finite-dimensional algebra

A finite-dimensional `H`-module that is projective over `H` is categorically projective.
When `H` is finite-dimensional over `k`, a finitely generated `H`-module is finite-dimensional
over `k` by restriction of scalars. The fully faithful inclusion `toFGModuleCat k H` is then
an equivalence. It gives the converse to categorical projectivity and transports
`FGModuleCat.enoughProjectives` from `TauCeti.Algebra.Category.FGModuleCat.Projective`.

No Hopf structure is used, only the algebra structure, as for the abelian structure of
`FiniteHopfModuleCat k H`.
-/

public section

open CategoryTheory

namespace TauCeti

namespace FiniteHopfModuleCat

universe u v w

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- A finite-dimensional module that is projective over `H` is a projective object of
`FiniteHopfModuleCat k H`. -/
theorem projective_of_moduleProjective (M : FiniteHopfModuleCat k H)
    [Module.Projective H M] : Projective M := by
  apply (toHopfModuleCat k H).projective_of_map_projective
  have : Module.Projective H M.obj := inferInstanceAs (Module.Projective H M)
  exact HopfModuleCat.projective_of_module_projective M.obj

/-- A finite-dimensional module that is projective over `H`, bundled using `ofShrink`, is a
projective object. -/
theorem projective_ofShrink_of_projective (V : Type w) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [Module.Finite k V] [Module.Projective H V] :
    Projective (ofShrink k H V) := by
  let _ : Module.Projective H (ofShrink k H V) :=
    Module.Projective.of_equiv (ofShrinkEquiv k H V).symm
  exact projective_of_moduleProjective _

variable (k H) [Module.Finite k H]

/-- Over a finite-dimensional algebra, the comparison with finitely generated modules
is an equivalence. -/
instance : (toFGModuleCat k H).IsEquivalence where
  essSurj := by
    rw [toFGModuleCat_eq_ιOfLE, ObjectProperty.essSurj_ιOfLE_iff]
    rintro (M : HopfModuleCat k H) hM
    let _ : Module.Finite H M := (ModuleCat.isFG_iff M).mp hM
    exact (HopfModuleCat.isFinite k H).le_isoClosure M (Module.Finite.trans H M)

/-- A projective object of `FiniteHopfModuleCat k H` is projective as an `H`-module. -/
theorem moduleProjective_of_projective (M : FiniteHopfModuleCat k H) [Projective M] :
    Module.Projective H M := by
  let _ : Small.{u} H := Module.Finite.small k H
  let _ : Projective ((toFGModuleCat k H).obj M) := by
    simpa only [Functor.asEquivalence_functor] using
      ((toFGModuleCat k H).asEquivalence.map_projective_iff M).mpr inferInstance
  let _ : Module.Projective H ((toFGModuleCat k H).obj M).obj :=
    FGModuleCat.moduleProjective_of_projective ((toFGModuleCat k H).obj M)
  -- The comparison changes the full-subcategory witness, so use its explicit underlying-object
  -- identification to transport module projectivity back to the original object.
  exact Module.Projective.of_equiv (eqToIso (toFGModuleCat_obj_obj k H M)).toLinearEquiv

variable {k H}

/-- A finite-dimensional module over a finite-dimensional algebra is a projective object exactly
when it is projective as a module. -/
theorem projective_iff_moduleProjective {M : FiniteHopfModuleCat k H} :
    Projective M ↔ Module.Projective H M :=
  ⟨fun _ ↦ moduleProjective_of_projective k H M,
    fun _ ↦ projective_of_moduleProjective M⟩

variable (k H)

/-- Finite-dimensional modules over a finite-dimensional algebra have enough projectives. -/
instance enoughProjectives : EnoughProjectives (FiniteHopfModuleCat k H) := by
  let _ : Small.{u} H := Module.Finite.small k H
  exact (toFGModuleCat k H).asEquivalence.enoughProjectives_iff.mpr inferInstance

end FiniteHopfModuleCat

end TauCeti
