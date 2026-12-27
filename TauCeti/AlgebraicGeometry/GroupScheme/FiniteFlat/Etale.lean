/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Étale finite flat commutative group schemes

Étaleness of a finite locally free commutative group scheme is preserved by base change
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etale_structureMap_baseChange`), and every
homomorphism from a connected finite locally free commutative group scheme to an étale one is
trivial (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.hom_eq_zero_of_etale`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S T : Scheme.{u}} {H Q : FiniteFlatCommGroupScheme S}

/-- The base change of an étale finite flat group scheme is étale. -/
instance etale_structureMap_baseChange (G : FiniteFlatCommGroupScheme S) (f : T ⟶ S)
    [Etale G.structureMap] :
    Etale (G.baseChange f).structureMap :=
  MorphismProperty.of_isPullback (P := @Etale) (G.isPullback_baseChangeπ f) inferInstance

/-- A homomorphism from a connected finite flat group scheme to an étale one is trivial. -/
theorem hom_eq_zero_of_etale [PreconnectedSpace H.carrier] [Etale Q.structureMap] (f : H ⟶ Q) :
    f.hom = 0 := by
  have hzero : (0 : Grp.mk H.toOver ⟶ Grp.mk Q.toOver).hom.hom = toUnit _ ≫ η[Q.toOver] := by
    rw [Grp.zero_hom, Mon.zero_hom]
  apply Grp.hom_ext
  rw [hzero]
  apply Over.OverMorphism.ext
  cases isEmpty_or_nonempty S with
  | inl _ =>
    have : IsEmpty H.carrier := Function.isEmpty H.structureMap
    exact (isInitialOfIsEmpty (X := H.carrier)).hom_ext _ _
  | inr _ =>
    -- Both homomorphisms agree on the unit section of `H`.
    exact ext_of_preconnectedSpace_of_formallyUnramified (X := H.carrier) Q.structureMap
      ((Over.w f.hom.hom.hom).trans (Over.w (toUnit H.toOver ≫ η[Q.toOver])).symm)
      η[H.toOver].left (by
        rw [← Over.comp_left, ← Over.comp_left, IsMonHom.one_hom, ← Category.assoc,
          toUnit_unique (η[H.toOver] ≫ toUnit _) (𝟙 _), Category.id_comp])

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
