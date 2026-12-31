/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.Projective

/-!
# Extension of scalars for representations of `GLₙ`

Let `A` be an algebra over a commutative ring `R`. A representation `V` of `GLₙ` over `R` gives the
representation `A ⊗ V` of `GLₙ` over `A`. In terms of comodules, `A ⊗ V` is a comodule over
`A ⊗ O`, for the coordinate ring `O` of `GLₙ` over `R`, and `A ⊗ O` is the coordinate ring of `GLₙ`
over `A`. This file defines the resulting monoidal functor. No flatness of `A` is needed.

## Main definitions

* `TauCeti.GeneralLinear.extendScalars`: extension of scalars for finitely generated
  representations of `GLₙ`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.7 and §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- Extension of scalars from `R` to `A` for finitely generated representations of `GLₙ`: the
comodule `A ⊗ V` over `A ⊗ O`, regarded as a comodule over the coordinate ring of `GLₙ` over `A` by
`coordinateHopfAlgebraBaseChangeBialgEquiv`. -/
-- `abbrev`: instance search finds the monoidal structure of the composite.
noncomputable abbrev extendScalars :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n) :=
  FGComoduleCat.baseChange R (coordinateHopfAlgebra R n) A ⋙
    FGComoduleCat.corestrict (D := coordinateHopfAlgebra A n)
      (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom

/-- Extension of scalars preserves the representations on finite projective modules. -/
theorem isProjective_extendScalars_obj
    {V : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)}
    (hV : FGComoduleCat.isProjective R _ V) :
    FGComoduleCat.isProjective A _ ((extendScalars R A n).obj V) :=
  -- `extendScalars` is base change followed by corestriction, by definition.
  ((coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom.corestrictProjective.obj
    ⟨_, FGComoduleCat.isProjective_baseChange_obj A hV⟩).property

end TauCeti.GeneralLinear
