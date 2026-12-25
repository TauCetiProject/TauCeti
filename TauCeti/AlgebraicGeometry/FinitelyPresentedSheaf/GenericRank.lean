/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Reduced
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The rank of coherent sheaves

On a locally Noetherian integral scheme `X`, the generic rank
(`AlgebraicGeometry.Scheme.Modules.genericRank`) is additive in short exact sequences of coherent
sheaves. So it is a homomorphism from the Grothendieck group of coherent sheaves on `X` to the
integers. A coherent subsheaf of a vector bundle has rank zero only if it is zero.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.rankHom`: the generic rank as a homomorphism on
  the Grothendieck group.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.genericRank_eq_add_of_shortExact`: additivity of
  the generic rank in short exact sequences.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isZero_of_mono_of_genericRank_eq_zero`: a
  coherent subsheaf of rank zero of a vector bundle is zero.
-/

public section

open CategoryTheory AlgebraicGeometry

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

section Additive

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The generic rank is additive in short exact sequences of coherent sheaves on a locally
Noetherian integral scheme. -/
theorem genericRank_eq_add_of_shortExact {S : ShortComplex (FinitelyPresentedSheaf X)}
    (hS : S.ShortExact) :
    ((toModules X).obj S.X₂).genericRank =
      ((toModules X).obj S.X₁).genericRank + ((toModules X).obj S.X₃).genericRank :=
  have : Module.Finite X.functionField ((S.map (toModules X)).X₂.presheaf.stalk (genericPoint X)) :=
    ((toModules X).obj S.X₂).finite_stalk (genericPoint X)
  Scheme.Modules.genericRank_eq_add_of_shortExact (hS.map_of_exact (toModules X))

/-- On a locally Noetherian integral scheme, a coherent subsheaf of rank zero of a vector bundle is
zero. -/
theorem isZero_of_mono_of_genericRank_eq_zero {F : FinitelyPresentedSheaf X}
    (E : FiniteLocallyFreeSheaf X) (i : F ⟶ (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E)
    [Mono i] (h : ((toModules X).obj F).genericRank = 0) : Limits.IsZero F := by
  rw [Scheme.Modules.genericRank_eq_zero_iff] at h
  have : Mono (Y := E.obj) ((toModules X).map i) := (toModules X).map_mono i
  exact (toModules X).isZero_of_isZero_obj <| E.isZero_of_mono_of_subsingleton_stalk
    (dense_iff_closure_eq.2 (genericPoint_closure X)) ((toModules X).map i)
    fun _ hx ↦ Set.mem_singleton_iff.1 hx ▸ h

end Additive

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
  [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- The generic rank, as a homomorphism on the Grothendieck group of coherent sheaves on a locally
Noetherian integral scheme. -/
noncomputable def rankHom : AbelianK0.{w} (FinitelyPresentedSheaf X) →+ ℤ :=
  AbelianK0.lift
    { obj F := ((toModules X).obj F).genericRank
      map_shortExact _ hS := by exact_mod_cast genericRank_eq_add_of_shortExact hS }

variable {X}

/-- The value of `rankHom` on the class of a coherent sheaf is its generic rank. -/
@[simp]
lemma rankHom_of (F : FinitelyPresentedSheaf X) :
    rankHom X (AbelianK0.of F) = ((toModules X).obj F).genericRank :=
  AbelianK0.lift_of _ F

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
