/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Quasi-coherent direct-image algebras

For a quasi-compact quasi-separated morphism `f : X ⟶ S`, the actual direct image
`f_* 𝒪_X`, with its canonical algebra structure, is a quasi-coherent `𝒪_S`-algebra.
This bundle supplies the regular-function algebra to constructions requiring quasi-coherence,
such as algebra pullback and relative spectra.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_pushforwardStructureAlgebra`: the function
  algebra of a quasi-compact quasi-separated (e.g. affine) morphism is quasi-coherent;
* `AlgebraicGeometry.Scheme.Hom.isFiniteType_pushforwardStructureAlgebra` and
  `AlgebraicGeometry.Scheme.Hom.isFinitePresentation_pushforwardStructureAlgebra`: the function
  algebra of a finite morphism is of finite type, and of finite presentation when the morphism is
  moreover locally of finite presentation;
* `AlgebraicGeometry.Scheme.Hom.pushforwardAlgebra`: that algebra as a quasi-coherent algebra.

## References

* The Stacks Project, Lemma 26.24.1 (01LC), quasi-coherence of direct images.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- The function algebra `f_* 𝒪_X` of a quasi-compact quasi-separated (e.g. affine) morphism
`f : X ⟶ S` is quasi-coherent (Stacks Project, Tag 01LC). -/
instance isQuasicoherent_pushforwardStructureAlgebra (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] : f.pushforwardStructureAlgebra.X.IsQuasicoherent :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsQuasicoherent

/-- The function algebra `f_* 𝒪_X` of a finite morphism `f : X ⟶ S` is of finite type. -/
instance isFiniteType_pushforwardStructureAlgebra (f : X ⟶ S) [IsFinite f] :
    f.pushforwardStructureAlgebra.X.IsFiniteType :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsFiniteType

/-- The function algebra `f_* 𝒪_X` of a finite morphism `f : X ⟶ S` that is locally of finite
presentation is of finite presentation (see Stacks, Lemma 10.36.23 (0564) for the affine case). -/
instance isFinitePresentation_pushforwardStructureAlgebra (f : X ⟶ S) [IsFinite f]
    [LocallyOfFinitePresentation f] : f.pushforwardStructureAlgebra.X.IsFinitePresentation :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsFinitePresentation

/-- The quasi-coherent direct-image algebra of a quasi-compact quasi-separated morphism,
carried by the actual direct image of its structure sheaf. -/
def pushforwardAlgebra (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    QuasicoherentAlgebra S :=
  ⟨f.pushforwardStructureAlgebra, inferInstance⟩

/-- Forgetting quasi-coherence recovers the canonical direct-image structure algebra. -/
@[simp]
lemma pushforwardAlgebra_obj (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    f.pushforwardAlgebra.obj = f.pushforwardStructureAlgebra :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
