/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Finite projective comodules over Prüfer domains

Over a Prüfer domain, for example a Dedekind domain, a finitely generated module is projective if
it is torsion-free. So a finitely generated comodule that embeds into a torsion-free comodule has a
projective underlying module (`TauCeti.FGComoduleCat.isProjective_of_hom_injective`). An example of
a torsion-free comodule is the regular comodule of a flat coalgebra.
-/

public section

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]
  {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.IsTorsionFree R M]

/-- Over a Prüfer domain, a finitely generated comodule that embeds into a torsion-free comodule has
a projective underlying module. -/
theorem isProjective_of_hom_injective (U : FGComoduleCat.{u, v, w} R C) (i : Comodule.Hom R C U M)
    (hi : Function.Injective i) : isProjective.{u, v, w} R C U := by
  have : Module.IsTorsionFree R U := Function.Injective.moduleIsTorsionFree i hi (map_smul i)
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup R
  exact (isProjective_iff U).mpr inferInstance

end TauCeti.FGComoduleCat
