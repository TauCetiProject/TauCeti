/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Product

/-!
# The fundamental group of a product space

Mathlib knows that the fundamental *groupoid* preserves products
(`FundamentalGroupoidFunctor.prodIso`, `FundamentalGroupoidFunctor.piIso`). This file records
the group-level statement: the fundamental *group* of a product is the product of the
fundamental groups, both for binary and for indexed products. It also records the simplest
consequence for path classes: a product of two simply connected spaces, or subsets, is simply
connected, and conversely each factor of a simply connected product is simply connected.

In both equivalences the forward map is the product of the homomorphisms `FundamentalGroup.map`
induced by the coordinate projections, and the inverse assembles a loop class in the product
from its coordinate loop classes by `Path.Homotopic.prod`, respectively `Path.Homotopic.pi`.

## Main declarations

* `FundamentalGroup.prodMulEquiv`: `π₁(X × Y, (x, y)) ≃* π₁(X, x) × π₁(Y, y)`.
* `FundamentalGroup.mapSndMulEquiv`, `FundamentalGroup.mapFstMulEquiv`: a coordinate projection
  away from a simply connected factor induces an isomorphism of fundamental groups.
* `FundamentalGroup.prodMulEquiv_fromPath_cast_map_prodMap`: the coordinates of the class of the
  image of a path class under a product map `θ₁ × θ₂`.
* `FundamentalGroup.commute_mapOfEq_of_prod`: the images in `π₁(Z, z)` of the two factors of a
  product mapping to `Z` commute.
* `FundamentalGroup.piMulEquiv`: `π₁(Π i, X i, x) ≃* Π i, π₁(X i, x i)`.
* `TauCeti.instSimplyConnectedSpaceProd`: a product of two simply connected spaces is simply
  connected, and `IsSimplyConnected.prod` is its form for subsets.
* `TauCeti.simplyConnectedSpace_prod_iff`: a product is simply connected exactly when both
  factors are.
* `TauCeti.simplyConnectedSpace_iff_univ`: a space is simply connected exactly when the whole
  space is a simply connected set.
-/

public section

open Path.Homotopic

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fundamental group of a binary product is the product of the fundamental groups:
`π₁(X × Y, (x, y)) ≃* π₁(X, x) × π₁(Y, y)`. The forward map is the pair of the maps induced
by the two coordinate projections; the inverse sends a pair of loop classes to their product
`Path.Homotopic.prod`. -/
def prodMulEquiv (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  __ := (map (.fst : C(X × Y, X)) (x, y)).prod (map (.snd : C(X × Y, Y)) (x, y))
  invFun γ := .of (prod γ.1.asHom γ.2.asHom)
  left_inv γ := CategoryTheory.End.ext (prod_projLeft_projRight γ.asHom)
  right_inv γ := Prod.ext (CategoryTheory.End.ext (projLeft_prod γ.1.asHom γ.2.asHom))
    (CategoryTheory.End.ext (projRight_prod γ.1.asHom γ.2.asHom))

@[simp]
theorem prodMulEquiv_apply (x : X) (y : Y) (γ : FundamentalGroup (X × Y) (x, y)) :
    prodMulEquiv x y γ =
      (map (.fst : C(X × Y, X)) (x, y) γ, map (.snd : C(X × Y, Y)) (x, y) γ) :=
  (rfl)

@[simp]
theorem prodMulEquiv_symm_apply (x : X) (y : Y)
    (γ : FundamentalGroup X x × FundamentalGroup Y y) :
    (prodMulEquiv x y).symm γ = .of (prod γ.1.asHom γ.2.asHom) :=
  (rfl)

section SimplyConnected

/-- **Projecting away a simply connected first factor.** When `X` is simply connected, the second
projection induces `π₁(X × Y, (x, y)) ≃* π₁(Y, y)`. -/
def mapSndMulEquiv [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  letI : Unique (FundamentalGroup X x) := uniqueOfSubsingleton 1
  (prodMulEquiv x y).trans MulEquiv.uniqueProd

@[simp]
theorem coe_mapSndMulEquiv [SimplyConnectedSpace X] (x : X) (y : Y) :
    ⇑(mapSndMulEquiv x y) = map (.snd : C(X × Y, Y)) (x, y) :=
  (rfl)

@[simp]
theorem mapSndMulEquiv_symm_apply [SimplyConnectedSpace X] (x : X) (y : Y)
    (γ : FundamentalGroup Y y) :
    (mapSndMulEquiv x y).symm γ = (prodMulEquiv x y).symm (1, γ) :=
  (rfl)

/-- **Projecting away a simply connected second factor.** When `Y` is simply connected, the first
projection induces `π₁(X × Y, (x, y)) ≃* π₁(X, x)`. -/
def mapFstMulEquiv [SimplyConnectedSpace Y] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x :=
  letI : Unique (FundamentalGroup Y y) := uniqueOfSubsingleton 1
  (prodMulEquiv x y).trans MulEquiv.prodUnique

@[simp]
theorem coe_mapFstMulEquiv [SimplyConnectedSpace Y] (x : X) (y : Y) :
    ⇑(mapFstMulEquiv x y) = map (.fst : C(X × Y, X)) (x, y) :=
  (rfl)

@[simp]
theorem mapFstMulEquiv_symm_apply [SimplyConnectedSpace Y] (x : X) (y : Y)
    (γ : FundamentalGroup X x) :
    (mapFstMulEquiv x y).symm γ = (prodMulEquiv x y).symm (γ, 1) :=
  (rfl)

end SimplyConnected

section Image

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (θ₁ : C(M, X)) (θ₂ : C(N, Y))
  {x : X} {y : Y}

/-- **The coordinates of the class of an image in a product.** Let `P` be a path class in `M × N`
whose end points are sent to `(x, y)` by `θ₁ × θ₂`. The coordinates in `π₁(X, x) × π₁(Y, y)` of
the class of its image are the classes of the images of its coordinate path classes under `θ₁` and
`θ₂`. -/
theorem prodMulEquiv_fromPath_cast_map_prodMap {a a' : M} {b b' : N}
    (P : Path.Homotopic.Quotient (a, b) (a', b')) (h : θ₁.prodMap θ₂ (a, b) = (x, y))
    (h' : θ₁.prodMap θ₂ (a', b') = (x, y)) :
    prodMulEquiv x y (fromPath ((P.map (θ₁.prodMap θ₂)).cast h.symm h'.symm)) =
      (fromPath (((P.map .fst).map θ₁).cast (congrArg Prod.fst h).symm
          (congrArg Prod.fst h').symm),
        fromPath (((P.map .snd).map θ₂).cast (congrArg Prod.snd h).symm
          (congrArg Prod.snd h').symm)) := by
  induction P using Path.Homotopic.Quotient.ind
  rw [prodMulEquiv_apply]
  -- For a path `γ`, both sides of each coordinate are the class of the same path `θ₁ ∘ fst ∘ γ`,
  -- respectively `θ₂ ∘ snd ∘ γ`, as `Path.map` and `Path.Homotopic.Quotient.cast` act on the
  -- underlying function. Closing by definitional unfolding is the intended route: rewriting
  -- `fst ∘ (θ₁ × θ₂)` to `θ₁ ∘ fst` inside `Path.Homotopic.Quotient.map` would change the end
  -- points in the type of the class, which `rw` cannot do.
  exact Prod.ext rfl rfl

end Image

/-- **Loops coming from the two factors of a product commute.** If `f : X → Z` and `g : Y → Z` are
the restrictions of a map `m : X × Y → Z` to `X × {y}` and `{x} × Y`, then the images of `π₁(X, x)`
and `π₁(Y, y)` in `π₁(Z, z)` commute elementwise. -/
theorem commute_mapOfEq_of_prod {Z : Type*} [TopologicalSpace Z] (m : C(X × Y, Z)) {f : C(X, Z)}
    {g : C(Y, Z)} {x : X} {y : Y} {z : Z} (hf : ∀ x', m (x', y) = f x')
    (hg : ∀ y', m (x, y') = g y') (hx : f x = z) (hy : g y = z)
    (a : FundamentalGroup X x) (b : FundamentalGroup Y y) :
    Commute (mapOfEq f hx a) (mapOfEq g hy b) := by
  have hm : m (x, y) = z := (hf x).trans hx
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective b.asHom
  obtain ⟨ha, hb⟩ : mapOfEq m hm ((prodMulEquiv x y).symm (a, 1)) = mapOfEq f hx a ∧
      mapOfEq m hm ((prodMulEquiv x y).symm (1, b)) = mapOfEq g hy b := by
    constructor <;>
    · simp only [mapOfEq_apply, prodMulEquiv_symm_apply, one_def, ← hγ, ← hδ, ← Quotient.mk_refl,
        prod_lift, ← Quotient.mk_map, ← Quotient.mk_cast]
      congr 2
      ext t
      simp [hf, hg]
  rw [← ha, ← hb]
  exact ((MonoidHom.commute_inl_inr a b).map (prodMulEquiv x y).symm).map (mapOfEq m hm)

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The fundamental group of an indexed product is the product of the fundamental groups:
`π₁(Π i, X i, x) ≃* Π i, π₁(X i, x i)`. The forward map records the loop's image under each
coordinate projection; the inverse assembles a loop from its coordinate loops via
`Path.Homotopic.pi`. -/
def piMulEquiv (x : ∀ i, X i) :
    FundamentalGroup (∀ i, X i) x ≃* ∀ i, FundamentalGroup (X i) (x i) where
  __ := MonoidHom.pi fun i ↦ map (.eval i) x
  invFun γ := .of (pi fun i ↦ (γ i).asHom)
  left_inv γ := CategoryTheory.End.ext (pi_proj γ.asHom)
  right_inv γ := funext fun i ↦ CategoryTheory.End.ext (proj_pi i fun i ↦ (γ i).asHom)

@[simp]
theorem piMulEquiv_apply (x : ∀ i, X i) (γ : FundamentalGroup (∀ i, X i) x) (i : ι) :
    piMulEquiv x γ i = map (.eval i) x γ :=
  (rfl)

@[simp]
theorem piMulEquiv_symm_apply (x : ∀ i, X i) (γ : ∀ i, FundamentalGroup (X i) (x i)) :
    (piMulEquiv x).symm γ = .of (pi fun i ↦ (γ i).asHom) :=
  (rfl)

end FundamentalGroup

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A product of two simply connected spaces is simply connected.** A path class in `X × Y`
is the product of its two coordinate classes (`Path.Homotopic.prod_projLeft_projRight`), and
those are unique. -/
instance instSimplyConnectedSpaceProd [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, fun a b ↦ ⟨fun p q ↦ ?_⟩⟩
  rw [← prod_projLeft_projRight p, ← prod_projLeft_projRight q,
    Subsingleton.elim (projLeft p) (projLeft q), Subsingleton.elim (projRight p) (projRight q)]

/-- **A product is simply connected exactly when both factors are.** A path class in a factor is
the coordinate class of its product with a constant path in the other factor
(`Path.Homotopic.projLeft_prod`), so uniqueness of path classes in `X × Y` gives it in each
factor. -/
theorem simplyConnectedSpace_prod_iff :
    SimplyConnectedSpace (X × Y) ↔ SimplyConnectedSpace X ∧ SimplyConnectedSpace Y := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨⟨x₀, y₀⟩⟩ := (inferInstance : Nonempty (X × Y))
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have hX := (Prod.fst_surjective (α := X) (β := Y)).pathConnectedSpace continuous_fst
  have hY := (Prod.snd_surjective (α := X) (β := Y)).pathConnectedSpace continuous_snd
  refine ⟨simply_connected_iff_paths_homotopic.mpr ⟨hX, fun _ _ ↦ ⟨fun p q ↦ ?_⟩⟩,
    simply_connected_iff_paths_homotopic.mpr ⟨hY, fun _ _ ↦ ⟨fun p q ↦ ?_⟩⟩⟩
  · let hy := Path.Homotopic.Quotient.mk (Path.refl y₀)
    rw [← projLeft_prod p hy, ← projLeft_prod q hy, Subsingleton.elim (prod p hy) (prod q hy)]
  · let hx := Path.Homotopic.Quotient.mk (Path.refl x₀)
    rw [← projRight_prod hx p, ← projRight_prod hx q, Subsingleton.elim (prod hx p) (prod hx q)]

/-- A space is simply connected exactly when the whole space is a simply connected set. -/
theorem simplyConnectedSpace_iff_univ :
    SimplyConnectedSpace X ↔ IsSimplyConnected (Set.univ : Set X) :=
  (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace_iff.symm

end TauCeti

/-- **A product of two simply connected sets is simply connected.** -/
theorem IsSimplyConnected.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsSimplyConnected s) (ht : IsSimplyConnected t) :
    IsSimplyConnected (s ×ˢ t) :=
  have := hs.simplyConnectedSpace
  have := ht.simplyConnectedSpace
  (Homeomorph.Set.prod s t).toHomotopyEquiv.simplyConnectedSpace

end
