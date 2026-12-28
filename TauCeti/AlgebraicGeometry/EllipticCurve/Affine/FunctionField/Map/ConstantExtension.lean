/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified

/-!
# Weierstrass function fields under constant field extension

Let `W` be a Weierstrass curve over a field `k` and let `k' / k` be a field extension. The map
`WeierstrassCurve.Affine.FunctionField.map` makes the function field `k'(W)` of the base change an
extension of `k(W)`, and `k'(W)` is the compositum of `k(W)` and the constants `k'`, since both
coordinate functions are defined over `k`. This makes the theory of constant field extensions
available for Weierstrass curves.

## Main definitions

* `WeierstrassCurve.functionFieldBaseChangeAlgebra`: the structure of a `k(W)`-algebra on `k'(W)`,
  to be installed as a local instance.

## Main results

* `WeierstrassCurve.isScalarTower_functionFieldBaseChangeAlgebra`: it extends the structure of a
  `k`-algebra.
* `WeierstrassCurve.constantCompositum_functionField_eq_top`: `k'(W) = k(W) · k'`.
* `WeierstrassCurve.constantCompositum_eq_top_of_adjoin_algebraMap_eq_top`: `E = L · k'` for `L`
  over `k(W)` and `E` generated over `k'(W)` by the image of an element of `L`.
* `WeierstrassCurve.finrank_functionFieldBaseChange`: `[k'(W) : k(W)] = [k' : k]`.
* `WeierstrassCurve.finiteDimensional_functionFieldBaseChange` and
  `WeierstrassCurve.isGalois_functionFieldBaseChange`: `k'(W) / k(W)` is finite, respectively
  Galois, if `k' / k` is.
* `WeierstrassCurve.ramificationIdx_functionFieldBaseChange`: every place of `k'(W)` is unramified
  over `k(W)` if `k' / k` is separable.
-/

public section

open TauCeti

open scoped IntermediateField RatFunc WeierstrassCurve

namespace WeierstrassCurve

variable {k : Type*} (k' : Type*) [Field k] [Field k'] [Algebra k k'] (W : WeierstrassCurve k)

/-- The function field `k'(W)` of `W` over an extension `k'` of `k`, as an algebra over the function
field `k(W)`. It is not a global instance, since for `k' = k` it would compete with the action of
the function field on itself. -/
noncomputable abbrev functionFieldBaseChangeAlgebra :
    Algebra W.toAffine.FunctionField (W⁄k').toAffine.FunctionField :=
  (Affine.FunctionField.map W.toAffine (algebraMap k k')).toAlgebra

attribute [local instance] functionFieldBaseChangeAlgebra

/-- The algebra map of `WeierstrassCurve.functionFieldBaseChangeAlgebra` is
`WeierstrassCurve.Affine.FunctionField.map`. -/
theorem algebraMap_functionFieldBaseChangeAlgebra :
    algebraMap W.toAffine.FunctionField (W⁄k').toAffine.FunctionField =
      Affine.FunctionField.map W.toAffine (algebraMap k k') :=
  RingHom.algebraMap_toAlgebra _

/-- The embedding `k(W) → k'(W)` is linear over `k`. -/
theorem isScalarTower_functionFieldBaseChangeAlgebra :
    IsScalarTower k W.toAffine.FunctionField (W⁄k').toAffine.FunctionField :=
  .of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply k k' (W⁄k').toAffine.FunctionField c).trans
      (Affine.FunctionField.map_algebraMap W.toAffine (algebraMap k k') c).symm

/-- **The function field of a base change is the compositum with the constants**:
`k'(W) = k(W) · k'`, because both coordinate functions are defined over `k`. -/
theorem constantCompositum_functionField_eq_top :
    constantCompositum W.toAffine.FunctionField k' (W⁄k').toAffine.FunctionField = ⊤ := by
  rw [constantCompositum_eq_top_iff_adjoin_range_eq_top, eq_top_iff,
    ← (W⁄k').toAffine.adjoin_genericX_genericY_eq_top]
  exact IntermediateField.adjoin.mono _ _ _ <| Set.pair_subset
    ⟨_, Affine.FunctionField.map_genericX W.toAffine (algebraMap k k')⟩
    ⟨_, Affine.FunctionField.map_genericY W.toAffine (algebraMap k k')⟩

variable {k' W} in
/-- **Extensions of `k(W)` after extending constants**: let `L` be an extension of `k(W)` and `E` an
extension of `L` and of `k'(W)`, compatible with the embedding `k(W) → k'(W)`. If `E` is generated
over `k'(W)` by the image of an element `y` of `L`, then `E = L · k'`. -/
theorem constantCompositum_eq_top_of_adjoin_algebraMap_eq_top {L E : Type*} [Field L] [Field E]
    [Algebra W.toAffine.FunctionField L] [Algebra L E]
    [Algebra (W.toAffine.map (algebraMap k k')).FunctionField E] [Algebra k' E]
    [IsScalarTower k' (W.toAffine.map (algebraMap k k')).FunctionField E] {y : L}
    (hLE : ∀ g, algebraMap L E (algebraMap W.toAffine.FunctionField L g) =
      algebraMap (W.toAffine.map (algebraMap k k')).FunctionField E
        (Affine.FunctionField.map W.toAffine (algebraMap k k') g))
    (hgen : (W.toAffine.map (algebraMap k k')).FunctionField⟮algebraMap L E y⟯ = ⊤) :
    constantCompositum L k' E = ⊤ := by
  rw [constantCompositum_eq_top_iff_adjoin_range_eq_top]
  set M := IntermediateField.adjoin k' (Set.range (algebraMap L E))
  have hLM (x : L) : algebraMap L E x ∈ M := IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  -- `M` contains `k'(W)`, which is generated over `k'` by `k(W)`.
  have hW : IntermediateField.adjoin k'
      (Set.range (Affine.FunctionField.map W.toAffine (algebraMap k k'))) = ⊤ := by
    have h := constantCompositum_functionField_eq_top k' W
    rwa [constantCompositum_eq_top_iff_adjoin_range_eq_top,
      algebraMap_functionFieldBaseChangeAlgebra] at h
  have hM : (⊤ : IntermediateField k' (W.toAffine.map (algebraMap k k')).FunctionField) ≤
      M.comap (IsScalarTower.toAlgHom k' (W.toAffine.map (algebraMap k k')).FunctionField E) := by
    refine hW.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨g, rfl⟩
    simpa [hLE] using hLM (algebraMap W.toAffine.FunctionField L g)
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ (W.toAffine.map (algebraMap k k')).FunctionField⟮algebraMap L E y⟯ :=
    hgen ▸ IntermediateField.mem_top
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact Set.mem_singleton_iff.1 hx ▸ hLM y
  | algebraMap x => exact hM IntermediateField.mem_top
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | inv _ _ hx => exact inv_mem hx
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

/-- **Extending the constants keeps the degree**: `[k'(W) : k(W)] = [k' : k]` for every field
extension `k' / k`. -/
theorem finrank_functionFieldBaseChange :
    Module.finrank W.toAffine.FunctionField (W⁄k').toAffine.FunctionField =
      Module.finrank k k' := by
  have := isScalarTower_functionFieldBaseChangeAlgebra k' W
  have hcomp := constantCompositum_functionField_eq_top k' W
  -- Both function fields have degree two over the rational functions in `x`.
  have H := linearDisjoint_of_finrank_ratFunc_eq (k := k) hcomp
    (by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X,
        ← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k'),
        algebraMap_functionFieldBaseChangeAlgebra]
      exact Affine.FunctionField.map_algebraMap_X W.toAffine (algebraMap k k'))
    (by rw [Affine.finrank_functionField, Affine.finrank_functionField])
  rw [← finrank_constantCompositum_eq_finrank_of_linearDisjoint _ _ _ H, hcomp,
    IntermediateField.finrank_top']

/-- `k'(W) / k(W)` is finite if `k' / k` is. -/
theorem finiteDimensional_functionFieldBaseChange [FiniteDimensional k k'] :
    FiniteDimensional W.toAffine.FunctionField (W⁄k').toAffine.FunctionField :=
  have := isScalarTower_functionFieldBaseChangeAlgebra k' W
  finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constantCompositum_functionField_eq_top k' W)

/-- `k'(W) / k(W)` is Galois if `k' / k` is. -/
theorem isGalois_functionFieldBaseChange [IsGalois k k'] :
    IsGalois W.toAffine.FunctionField (W⁄k').toAffine.FunctionField :=
  have := isScalarTower_functionFieldBaseChangeAlgebra k' W
  isGalois_of_constantCompositum_eq_top (k := k) (constantCompositum_functionField_eq_top k' W)

variable {k'} in
/-- **Every place of `k'(W)` is unramified over `k(W)`** if `k' / k` is separable. -/
theorem ramificationIdx_functionFieldBaseChange [Algebra.IsSeparable k k']
    (P' : Place k' (W⁄k').toAffine.FunctionField) :
    P'.ramificationIdx W.toAffine.FunctionField = 1 :=
  have := isScalarTower_functionFieldBaseChangeAlgebra k' W
  Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k)
    (constantCompositum_functionField_eq_top k' W) P'

end WeierstrassCurve
