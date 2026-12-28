/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Trace
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# The categorical trace in the category of finite projective comodules

Let `H` be a commutative bialgebra over a commutative ring `R`. The comodules over `H` whose module
is finite projective form a full monoidal subcategory of the finitely generated comodules. The
inclusion preserves the traces `TauCeti.braidedTrace`. So the formulas of
`TauCeti/Algebra/Coalgebra/Comodule/Finite/Trace.lean` hold for exact pairings in this category.

## Main results

* `TauCeti.FGComoduleCat.isProjective_braidedTrace_eq_projectiveTrace_smul` and
  `TauCeti.FGComoduleCat.isProjective_braidedDim_eq_projectiveTrace_smul`: the trace and the
  dimension are given by `LinearMap.projectiveTrace`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.FGComoduleCat

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {M : (isProjective.{u, v, u} R H).FullSubcategory}

/-- The categorical trace of an endomorphism in the category of finite projective comodules is its
trace as an endomorphism of a finite projective module, as a scalar endomorphism of the unit
object. -/
theorem isProjective_braidedTrace_eq_projectiveTrace_smul
    (Y : (isProjective.{u, v, u} R H).FullSubcategory) [ExactPairing M Y] (f : M ⟶ M) :
    braidedTrace Y f = LinearMap.projectiveTrace R M.obj f.hom.hom.toLinearMap • 𝟙 (𝟙_ _) := by
  let F := (isProjective.{u, v, u} R H).ι
  let := F.mapExactPairing M Y
  -- The inclusion `F` keeps the comodules and the maps, by `ObjectProperty.ι_obj` and
  -- `ObjectProperty.ι_map`.
  have : Module.Projective R (F.obj M) := inferInstanceAs (Module.Projective R M.obj)
  have h : braidedTrace (F.obj Y) (F.map f) =
      LinearMap.projectiveTrace R M.obj f.hom.hom.toLinearMap • 𝟙 (𝟙_ _) :=
    braidedTrace_eq_projectiveTrace_smul (F.obj Y) (F.map f)
  apply F.map_injective
  rw [F.map_braidedTrace Y (F.obj Y) f, h, F.map_smul, F.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]

/-- The dimension in the category of finite projective comodules is the trace of the identity of the
module, as a scalar endomorphism of the unit object. -/
theorem isProjective_braidedDim_eq_projectiveTrace_smul
    (Y : (isProjective.{u, v, u} R H).FullSubcategory) [ExactPairing M Y] :
    braidedDim M Y = LinearMap.projectiveTrace R M.obj LinearMap.id • 𝟙 (𝟙_ _) := by
  rw [← braidedTrace_id, isProjective_braidedTrace_eq_projectiveTrace_smul,
    ObjectProperty.FullSubcategory.id_hom, toLinearMap_id]

end TauCeti.FGComoduleCat
