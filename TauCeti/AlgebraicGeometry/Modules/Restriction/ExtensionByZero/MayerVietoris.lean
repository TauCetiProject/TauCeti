/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# The short exact sequence of extension by zero over two opens

For opens `U` and `V` of a scheme, extend the restrictions of a module sheaf on the intersection,
the two opens and the union by zero to the ambient scheme. The resulting Mayer–Vietoris square
gives a short exact sequence with maps `(a, -b)` and `(c, d)`. On the intersection the stalk
sequence is split exact, with the signed diagonal followed by addition. At a point in just one
open, the second map identifies that open's summand with the last term. Outside the union all
stalks vanish.

* [Stacks, Lemma 20.33.1](https://stacks.math.columbia.edu/tag/08BU).
-/

public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U V W : X.Opens}

/-- The Mayer–Vietoris square of the extensions of a module sheaf restricted to the intersection,
the two opens and their union. -/
lemma restrictExtendByZero_commSq (U V : X.Opens) (M : X.Modules) :
    CommSq ((restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app M)
      ((restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app M)
      ((restrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app M)
      ((restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app M) :=
  ⟨by simp⟩

private lemma isIso_stalkFunctor_map_restrictExtendByZeroMap (h : U ≤ V) (M : X.Modules)
    (x : X) (hx : x ∈ V → x ∈ U) :
    IsIso ((stalkFunctor x).map ((restrictExtendByZeroMap h).app M)) := by
  by_cases hV : x ∈ V
  · have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M (hx hV)
    have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M hV
    have hcomp : (stalkFunctor x).map ((restrictExtendByZeroMap h).app M) ≫
        (stalkFunctor x).map ((extendByZeroAdjunction V).counit.app M) =
          (stalkFunctor x).map ((extendByZeroAdjunction U).counit.app M) := by
      rw [← Functor.map_comp, restrictExtendByZeroMap_app_counit]
    exact IsIso.of_isIso_fac_right hcomp
  · exact (isZero_stalkFunctor_obj_extendByZero U _ (fun hU ↦ hV (h hU))).isIso
      (isZero_stalkFunctor_obj_extendByZero V _ hV) _

/-- The extension-by-zero short complex of two opens is short exact for every module sheaf. -/
theorem restrictExtendByZero_shortExact (U V : X.Opens) (M : X.Modules) :
    (restrictExtendByZero_commSq U V M).shortComplex.ShortExact := by
  refine shortExact_shortComplex_of_forall_isIso_stalkFunctor_map _ fun x ↦ ?_
  by_cases hx : x ∈ V
  · exact .inl ⟨isIso_stalkFunctor_map_restrictExtendByZeroMap _ M x fun hU ↦ ⟨hU, hx⟩,
      isIso_stalkFunctor_map_restrictExtendByZeroMap _ M x fun _ ↦ hx⟩
  · exact .inr ⟨isIso_stalkFunctor_map_restrictExtendByZeroMap _ M x fun hV ↦ (hx hV).elim,
      isIso_stalkFunctor_map_restrictExtendByZeroMap _ M x fun hUV ↦ hUV.resolve_right hx⟩

end AlgebraicGeometry.Scheme.Modules
