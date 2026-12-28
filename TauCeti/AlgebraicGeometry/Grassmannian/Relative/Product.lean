/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic

/-!
# Products of relative Grassmannians

For a quasi-coherent module sheaf `E` on `X` and quotient ranks `q : Fin n → ℕ`,
`AlgebraicGeometry.Scheme.Modules.grassmannianProduct` is the product over `X` of the
corresponding relative Grassmannians. It parametrizes tuples of steps before imposing
incidence conditions.

`AlgebraicGeometry.Scheme.Modules.grassmannianProductLift` and
`AlgebraicGeometry.Scheme.Modules.grassmannianProduct_hom_ext` give the universal property
for morphisms of schemes. The map to the base matters for the empty tuple, when the product
is `X`. For a singleton, the sole projection is an isomorphism.
`AlgebraicGeometry.Scheme.Modules.grassmannianProductIsLimit` states the universal property as a
limit in `Over X`, for use with general results about products.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)

/-- The product over `X` of the relative Grassmannians of quotients of ranks `q i` of `E`. -/
noncomputable def grassmannianProduct : Over X :=
  ∏ᶜ fun i ↦ Over.mk (E.grassmannianToBase (q i))

/-- The relative product is taken in the category of schemes over `X`. -/
theorem grassmannianProduct_def :
    E.grassmannianProduct q = ∏ᶜ fun i ↦ Over.mk (E.grassmannianToBase (q i)) :=
  (rfl)

/-- The projection to the relative Grassmannian of quotients of rank `q i`. -/
noncomputable def grassmannianProductπ (i : Fin n) :
    (E.grassmannianProduct q).left ⟶ E.grassmannian (q i) :=
  (Pi.π (fun j ↦ Over.mk (E.grassmannianToBase (q j))) i).left

/-- Each projection lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianProductπ_toBase (i : Fin n) :
    E.grassmannianProductπ q i ≫ E.grassmannianToBase (q i) = (E.grassmannianProduct q).hom := by
  unfold grassmannianProductπ grassmannianProduct
  exact Over.w _

section Lift

variable {Y : Scheme.{u}} (p : Y ⟶ X) (f : ∀ i, Y ⟶ E.grassmannian (q i))
  (hf : ∀ i, f i ≫ E.grassmannianToBase (q i) = p)

/-- The morphism to the product with base map `p` and components `f`. -/
noncomputable def grassmannianProductLift : Y ⟶ (E.grassmannianProduct q).left :=
  (Pi.lift (P := Over.mk p) (f := fun i ↦ Over.mk (E.grassmannianToBase (q i)))
    fun i ↦ Over.homMk (f i) (hf i)).left

/-- The lift has the specified base map, even for the empty product. -/
@[reassoc (attr := simp)]
theorem grassmannianProductLift_hom :
    E.grassmannianProductLift q p f hf ≫ (E.grassmannianProduct q).hom = p := by
  unfold grassmannianProductLift grassmannianProduct
  exact Over.w _

/-- The projections of the lift recover the given components. -/
@[reassoc (attr := simp)]
theorem grassmannianProductLift_π (i : Fin n) :
    E.grassmannianProductLift q p f hf ≫ E.grassmannianProductπ q i = f i := by
  unfold grassmannianProductLift grassmannianProductπ grassmannianProduct
  simp only [← Over.comp_left, Pi.lift_comp_π, Over.homMk_left]

variable {E q} in
/-- Morphisms into the product agree if they agree over the base and on all projections. -/
theorem grassmannianProduct_hom_ext {a b : Y ⟶ (E.grassmannianProduct q).left}
    (h : a ≫ (E.grassmannianProduct q).hom = b ≫ (E.grassmannianProduct q).hom)
    (hπ : ∀ i, a ≫ E.grassmannianProductπ q i = b ≫ E.grassmannianProductπ q i) :
    a = b := by
  unfold grassmannianProductπ grassmannianProduct at *
  let F := fun i ↦ Over.mk (E.grassmannianToBase (q i))
  let T := Over.mk (b ≫ (∏ᶜ F).hom)
  let a' : T ⟶ ∏ᶜ F := Over.homMk a h
  let b' : T ⟶ ∏ᶜ F := Over.homMk b rfl
  have he : a' = b' := by
    apply Pi.hom_ext (f := F)
    intro i
    apply Over.OverMorphism.ext
    simpa only [a', b', Over.comp_left, Over.homMk_left] using hπ i
  simpa only [a', b', Over.homMk_left] using congrArg Over.Hom.left he

end Lift

/-- The projections exhibit `E.grassmannianProduct q` as the product of the relative
Grassmannians in `Over X`. -/
noncomputable def grassmannianProductIsLimit :
    IsLimit (Fan.mk (E.grassmannianProduct q) fun i ↦
      (Over.homMk (E.grassmannianProductπ q i) (E.grassmannianProductπ_toBase q i) :
        E.grassmannianProduct q ⟶ Over.mk (E.grassmannianToBase (q i)))) :=
  productIsProduct fun i ↦ Over.mk (E.grassmannianToBase (q i))

/-- The structure map identifies the empty product with the base. -/
instance isIso_grassmannianProduct_hom_empty (q : Fin 0 → ℕ) :
    IsIso (E.grassmannianProduct q).hom := by
  refine ⟨E.grassmannianProductLift q (𝟙 X) (fun i ↦ i.elim0) (fun i ↦ i.elim0),
    grassmannianProduct_hom_ext ?_ (fun i ↦ i.elim0), ?_⟩ <;> simp

/-- The sole projection identifies a singleton product with its Grassmannian. -/
instance isIso_grassmannianProductπ_singleton (q : Fin 1 → ℕ) :
    IsIso (E.grassmannianProductπ q 0) := by
  let F := fun i ↦ Over.mk (E.grassmannianToBase (q i))
  have h := (Over.forget X).map_isIso (productUniqueIso F).hom
  rw [Over.forget_map, productUniqueIso_hom, Subsingleton.elim (default : Fin 1) 0] at h
  unfold grassmannianProductπ grassmannianProduct
  exact h

end AlgebraicGeometry.Scheme.Modules
