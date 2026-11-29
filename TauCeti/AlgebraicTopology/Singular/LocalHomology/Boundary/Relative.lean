/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Self-homeomorphisms acting on homology relative to the boundary

Let `M` be a charted space modelled with corners on a finite-dimensional space. Its homology
`Hₙ(M, ∂M; R)` relative to the boundary is the local homology of `M` along the interior
`I.interior M`, the complement of the boundary. A self-homeomorphism of `M` preserves the interior
(`Homeomorph.isInteriorPoint_iff`), so it induces an endomorphism of `Hₙ(M, ∂M; R)`.

## Main declarations

* `Homeomorph.boundaryRelHomologyMap`: the endomorphism of `Hₙ(M, ∂M; R)` induced by a
  self-homeomorphism of `M`.
* `Homeomorph.boundaryRelHomologyMap_one`, `Homeomorph.boundaryRelHomologyMap_mul`: the action
  of the group of self-homeomorphisms is functorial.
* `Homeomorph.boundaryRelHomologyEndHom`: for coefficients in a concrete category, the resulting
  action of the group of self-homeomorphisms on the elements of `Hₙ(M, ∂M; R)`.
* `TauCeti.AmbientIsotopy.boundaryRelHomologyMap_finalHomeomorph`: the end of an ambient isotopy
  acts as the identity, since every stage of the isotopy preserves the boundary.
-/

public section

open CategoryTheory Limits Set

universe w v u

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type w}
  [TopologicalSpace M] [ChartedSpace H M] (n : ℕ)

namespace Homeomorph

open TauCeti

/-- The endomorphism of the homology `Hₙ(M, ∂M; R)` of `M` relative to its boundary induced by a
self-homeomorphism `e`. The relative homology is the local homology along the interior of `M`. -/
noncomputable def boundaryRelHomologyMap (e : M ≃ₜ M) :
    localHomology R (range (Subtype.val : I.interior M → M)) n ⟶
      localHomology R (range (Subtype.val : I.interior M → M)) n :=
  localHomologyMap R (e : C(M, M)) (e.preimage_range_interior_subset I) n

/-- The action on homology relative to the boundary is the map of local homology along the
interior induced by the homeomorphism. -/
theorem boundaryRelHomologyMap_def (e : M ≃ₜ M) :
    e.boundaryRelHomologyMap R I n =
      localHomologyMap R (e : C(M, M)) (e.preimage_range_interior_subset I) n :=
  (rfl)

/-- The identity homeomorphism acts as the identity on homology relative to the boundary. -/
@[simp]
theorem boundaryRelHomologyMap_one : (1 : M ≃ₜ M).boundaryRelHomologyMap R I n = 𝟙 _ :=
  localHomologyMap_eq_id R (ContinuousMap.ext fun _ ↦ rfl) _ n

/-- The action on homology relative to the boundary respects composition of homeomorphisms. -/
theorem boundaryRelHomologyMap_mul (e f : M ≃ₜ M) :
    (e * f).boundaryRelHomologyMap R I n =
      f.boundaryRelHomologyMap R I n ≫ e.boundaryRelHomologyMap R I n := by
  rw [boundaryRelHomologyMap_def, boundaryRelHomologyMap_def, boundaryRelHomologyMap_def,
    localHomologyMap_comp]
  -- The product `e * f` is the homeomorphism `x ↦ e (f x)`.
  exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ n

section Concrete

variable {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory A FA]

/-- The action of the self-homeomorphisms of `M` on the elements of `Hₙ(M, ∂M; R)`, for
coefficients in a concrete category. -/
noncomputable def boundaryRelHomologyEndHom :
    (M ≃ₜ M) →* Function.End (ToType (localHomology R (range (Subtype.val : I.interior M → M)) n))
    where
  toFun e := ⇑(e.boundaryRelHomologyMap R I n)
  map_one' := by
    funext c
    rw [boundaryRelHomologyMap_one, ConcreteCategory.id_apply, Function.End.one_def, id_eq]
  map_mul' e f := by
    funext c
    rw [boundaryRelHomologyMap_mul, ConcreteCategory.comp_apply]
    exact (congrFun (Function.End.mul_def _ _) c).symm

/-- A self-homeomorphism acts on `Hₙ(M, ∂M; R)` through the map it induces. -/
@[simp]
theorem boundaryRelHomologyEndHom_apply (e : M ≃ₜ M) :
    boundaryRelHomologyEndHom R I n e = ⇑(e.boundaryRelHomologyMap R I n) :=
  (rfl)

end Concrete

end Homeomorph

namespace TauCeti.AmbientIsotopy

/-- **Ambient isotopies act trivially on homology relative to the boundary.** Every stage of an
ambient isotopy of `M` is a homeomorphism, so it keeps the boundary in the boundary; the isotopy
is then a homotopy of pairs from the identity to its final homeomorphism. -/
theorem boundaryRelHomologyMap_finalHomeomorph (Φ : AmbientIsotopy M) :
    Φ.finalHomeomorph.boundaryRelHomologyMap R I n = 𝟙 _ := by
  let F : (ContinuousMap.id M).Homotopy (Φ.finalHomeomorph : C(M, M)) :=
    { toContinuousMap := Φ.toContinuousMap
      map_zero_left := Φ.map_zero_left
      map_one_left := fun x ↦ ((Φ.finalHomeomorph_apply x).trans (Φ.final_apply x)).symm }
  have hF (t : unitInterval) (x : M) (hx : x ∉ range (Subtype.val : I.interior M → M)) :
      F (t, x) ∉ range (Subtype.val : I.interior M → M) := by
    simp only [Subtype.range_coe] at hx ⊢
    -- The homotopy is the continuous map underlying the ambient isotopy.
    change ¬I.IsInteriorPoint (Φ.toContinuousMap (t, x))
    rwa [← AmbientIsotopy.homeomorph_apply, (Φ.homeomorph t).isInteriorPoint_iff I x]
  rw [Homeomorph.boundaryRelHomologyMap_def]
  exact (localHomologyMap_eq_of_homotopy R F hF subset_rfl _ n).symm.trans
    (localHomologyMap_eq_id R rfl _ n)

end TauCeti.AmbientIsotopy
