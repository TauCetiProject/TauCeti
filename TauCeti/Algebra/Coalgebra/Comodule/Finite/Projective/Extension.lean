/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Extensions of finite projective comodules

Let `C` be a coalgebra over a commutative Noetherian ring `R` which is flat as a module. In a short
exact sequence of finitely generated `C`-comodules whose outer terms are projective over `R`, the
middle term is projective over `R`. The zero comodule is projective too.

## Main results

* `TauCeti.FGComoduleCat.containsZero_isProjective`: the zero comodule is projective.
* `TauCeti.FGComoduleCat.isClosedUnderExtensions_isProjective`: finite projective comodules are
  closed under extensions.
-/

public section

open CategoryTheory
open scoped ZeroObject

namespace TauCeti.FGComoduleCat

universe u v w

/-- The zero comodule is projective over the ring. -/
instance containsZero_isProjective {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C]
    [Module R C] [Coalgebra R C] : (isProjective.{u, v, w} R C).ContainsZero where
  exists_zero := by
    have := isZero_iff_subsingleton.mp (Limits.isZero_zero (FGComoduleCat.{u, v, w} R C))
    exact ⟨0, Limits.isZero_zero _, (isProjective_iff _).mpr inferInstance⟩

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Type v} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [Module.Flat R C]

/-- Finite projective comodules over a flat coalgebra over a commutative Noetherian ring are closed
under extensions: the underlying module of an extension is a direct sum. -/
instance isClosedUnderExtensions_isProjective :
    (isProjective.{u, v, w} R C).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [isProjective_iff] at h₁ h₃ ⊢
    obtain ⟨hf, hfg, hg⟩ := (shortExact_iff S).mp hS
    obtain ⟨e, -⟩ := Function.Exact.exists_linearEquiv_prod_of_projective
      (f := S.f.hom.toLinearMap) (g := S.g.hom.toLinearMap) hfg hf hg
    exact .of_equiv e.symm

end TauCeti.FGComoduleCat
