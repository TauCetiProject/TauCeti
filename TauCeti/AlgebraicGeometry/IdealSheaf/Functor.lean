/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.CategoryTheory.Comma.Over

/-!
# The functor of ideal sheaves on base changes

Let `f : X ⟶ S` be a morphism of schemes. For a scheme `T` over `S`, write `X_T = T ×_S X` for
the base change of `X`. A morphism `T' ⟶ T` over `S` induces `X_{T'} ⟶ X_T`, and pulling back
ideal sheaves along it makes `T ↦ {ideal sheaves on X_T}` a functor `(Over S)ᵒᵖ ⥤ Type`.

The base change `X_T = T ×_S X` and the induced morphisms `((Over.pullback f).map φ).left` are
those used by `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`. Ideal sheaves on `X_T` which
agree over the members of an open cover of `T` are equal
(`TauCeti.AlgebraicGeometry.baseChangeIdealSheaf_ext_of_forall_exists`).

## Main declarations

* `TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor`: the functor `T ↦ IdealSheafData X_T`
  of closed subschemes of the base changes of `X`, acting by pullback of ideal sheaves.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The functor of closed subschemes of the base changes of `f : X ⟶ S`: it sends a scheme `T`
over `S` to the ideal sheaves on `X_T = T ×_S X`, and a morphism `T' ⟶ T` over `S` to pullback
of ideal sheaves along the induced morphism `X_{T'} ⟶ X_T`. -/
-- Expose the object type so that values of the functor and its subfunctors can be used
-- directly as ideal sheaves. Implicit reducibility also lets simplification identify these types.
@[expose, implicit_reducible]
def baseChangeIdealSheafFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := (pullback T.unop.hom f).IdealSheafData
  map φ := TypeCat.ofHom fun I ↦ I.comap ((Over.pullback f).map φ.unop).left

/-- The value of `baseChangeIdealSheafFunctor f` at `T` is the type of ideal sheaves on
`T ×_S X`. -/
lemma baseChangeIdealSheafFunctor_obj (T : (Over S)ᵒᵖ) :
    (baseChangeIdealSheafFunctor f).obj T = (pullback T.unop.hom f).IdealSheafData :=
  rfl

/-- The ideal sheaves on a base change retain their complete lattice structure when viewed as
values of `baseChangeIdealSheafFunctor`. The delegate lets typeclass search use the inclusion
order and lattice operations through the functor's object presentation. -/
instance (T : (Over S)ᵒᵖ) : CompleteLattice ((baseChangeIdealSheafFunctor f).obj T) :=
  inferInstanceAs (CompleteLattice (pullback T.unop.hom f).IdealSheafData)

/-- Ideal-sheaf values of the base-change functor retain their native commutative semiring
structure, with multiplication given by products of ideals. -/
instance (T : (Over S)ᵒᵖ) : CommSemiring ((baseChangeIdealSheafFunctor f).obj T) :=
  inferInstanceAs (CommSemiring (pullback T.unop.hom f).IdealSheafData)

/-- `baseChangeIdealSheafFunctor f` acts by pullback of ideal sheaves along the induced morphism
of base changes. -/
@[simp]
lemma baseChangeIdealSheafFunctor_map_apply {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (I : (baseChangeIdealSheafFunctor f).obj T) :
    (baseChangeIdealSheafFunctor f).map φ I =
      Scheme.IdealSheafData.comap I ((Over.pullback f).map φ.unop).left :=
  rfl

/-- Base change preserves the unit ideal sheaf, that is, the empty closed subscheme. -/
-- Apply before the map-application lemma changes the presentation of the underlying sheaves.
@[simp↓]
lemma baseChangeIdealSheafFunctor_map_top {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    (baseChangeIdealSheafFunctor f).map φ (⊤ : (baseChangeIdealSheafFunctor f).obj T) = ⊤ :=
  Scheme.IdealSheafData.comap_top _

/-- Ideal sheaves on a base change `X_T` are equal if they agree over the members of an open cover
of `T`. -/
theorem baseChangeIdealSheaf_ext_of_forall_exists {T : Over S}
    {I J : (pullback T.hom f).IdealSheafData}
    (h : ∀ t : T.left, ∃ (T' : Over S) (j : T' ⟶ T), IsOpenImmersion j.left ∧
      t ∈ Set.range j.left ∧ I.comap ((Over.pullback f).map j).left =
        J.comap ((Over.pullback f).map j).left) : I = J := by
  choose T' j hj htj hIJ using h
  let u (t : T.left) := ((Over.pullback f).map (j t)).left
  have hu (t : T.left) : IsPullback (u t) (pullback.fst (T' t).hom f) (pullback.fst T.hom f)
    (j t).left := Over.isPullback_pullback_map_left f (j t)
  have hopen (t : T.left) : IsOpenImmersion (u t) :=
    MorphismProperty.of_isPullback (hu t).flip (hj t)
  refine Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top u ?_ hIJ
  rw [eq_top_iff]
  intro x _
  let t := pullback.fst T.hom f x
  obtain ⟨y, hy⟩ := htj t
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (hu t) x y hy.symm
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, z, hz⟩

end

end AlgebraicGeometry

end TauCeti
