/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Covering finitely generated submodules by finite comodules

Let `C` be a coalgebra over a commutative ring `R` which is projective as an `R`-module, and let `M`
be a right `C`-comodule. Every finitely generated submodule of `M` lies in the range of an injective
comodule morphism `Y → M` from a finite comodule `Y`. The carrier of `Y` can be chosen in any
universe that contains the universe of `R`.

## Main declarations

* `TauCeti.Comodule.exists_fgComoduleCat_injective_hom`: the finite comodule that covers a
  finitely generated submodule.
-/

public section

namespace TauCeti.Comodule

universe u v w x

variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Let `C` be projective over `R` and let `P` be a finitely generated submodule of a `C`-comodule
`M`. There are a finite `C`-comodule `Y`, with carrier in the universe `max u x`, and an injective
comodule morphism `Y → M` whose range contains `P`. -/
theorem exists_fgComoduleCat_injective_hom [Module.Projective R C] (P : Submodule R M)
    (hP : P.FG) :
    ∃ (Y : FGComoduleCat.{u, v, max u x} R C) (i : Hom R C Y M),
      Function.Injective i ∧ P ≤ i.toLinearMap.range := by
  obtain ⟨N, hN, hPN⟩ := Subcomodule.exists_finite_subcomodule_of_fg (R := R) (C := C) P hP
  -- The type of elements of `N` is by definition that of the underlying submodule.
  have : Module.Finite R N := hN
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  -- Transport `N` to the requested universe.
  have : Small.{max u x} R := small_max.{x} R
  have : Small.{max u x} N := Module.Finite.small R N
  let t : N ≃ₗ[R] Shrink.{max u x} N := (Shrink.linearEquiv R N).symm
  let _ := Transport (C := C) t
  refine ⟨⟨ComoduleCat.transport R C t, Module.Finite.equiv t⟩,
    (Subcomodule.subtype N).comp (transportInvHom t), fun a b hab ↦ ?_,
    fun m hm ↦ ⟨t ⟨m, hPN hm⟩, ?_⟩⟩
  · exact t.symm.injective (Subcomodule.subtype_injective N (by
      simpa only [Hom.comp_apply, transportInvHom_apply] using hab))
  · change Subcomodule.subtype N (transportInvHom t (t ⟨m, hPN hm⟩)) = m
    rw [transportInvHom_apply, t.symm_apply_apply, Subcomodule.subtype_apply]

end TauCeti.Comodule
