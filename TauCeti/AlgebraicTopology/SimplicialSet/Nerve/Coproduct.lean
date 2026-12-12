/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.CategoryTheory.Sigma.Coproduct
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The nerve preserves coproducts

Every simplex of the nerve of a disjoint union lies in exactly one summand, because the
ordinal that indexes its string of arrows is connected. Thus the nerve takes a coproduct
of small categories to a degreewise coproduct of simplicial sets.
-/

public section

open CategoryTheory Limits

universe u

namespace CategoryTheory.nerveFunctor

variable {I : Type u} (C : I → Type u) [∀ i, SmallCategory (C i)]

private noncomputable def isColimit_sigmaCofan :
    IsColimit (nerveFunctor.mapCocone (Sigma.cofan C)) := by
  refine evaluationJointlyReflectsColimits _ fun Δ ↦ ?_
  let E := (evaluation _ (Type u)).obj Δ
  let c := Cofan.mk ((nerve (Σ i, C i)).obj Δ)
    (fun i ↦ (nerveMap (Sigma.incl (C := C) i)).app Δ)
  refine (isColimitMapCoconeCofanMkEquiv (nerveFunctor ⋙ E) _ _).symm ?_
  refine ((Cofan.nonempty_isColimit_iff_bijective_fromSigma c).2 ?_).some
  let : IsConnected (Fin (Δ.unop.len + 1)) :=
    isConnected_of_isInitial _ (Fin.isInitialZero _)
  let e : (Σ i, (nerve (C i)).obj Δ) ≃ (nerve (Σ i, C i)).obj Δ := Sigma.functorEquiv
  have he : (e : (Σ i, (nerve (C i)).obj Δ) → (nerve (Σ i, C i)).obj Δ) =
      c.cofanTypes.fromSigma := by
    funext ⟨i, σ⟩
    exact Sigma.functorEquiv_apply i σ
  rw [← he]
  exact e.bijective

/-- The nerve functor on small categories preserves small coproducts. -/
instance preservesColimitsOfShape_discrete :
    PreservesColimitsOfShape (Discrete I) nerveFunctor.{u, u} where
  preservesColimit {F} := by
    let C (i : I) : Type u := F.obj ⟨i⟩
    let : PreservesColimit (Discrete.functor fun i ↦ Cat.of (C i)) nerveFunctor.{u, u} :=
      preservesColimit_of_preserves_colimit_cocone (F := nerveFunctor.{u, u})
        (Sigma.isColimitCofan C) (isColimit_sigmaCofan C)
    exact preservesColimit_of_iso_diagram _
      (Discrete.natIso (F := Discrete.functor fun i ↦ Cat.of (C i)) (G := F) fun _ ↦ Iso.refl _)

end CategoryTheory.nerveFunctor
