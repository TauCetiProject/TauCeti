/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Tensor

/-!
# Cones over simplices as families of simplices

Let `p : Δ[n] ⟶ X` be a simplex. An `m`-simplex of the slice `X_{/p}` is a map `Δ[m] ⋆ Δ[n] ⟶ X`,
and restriction along the comparison `Δ[n + 1] ⊗ Δ[m] ⟶ Δ[m] ⋆ Δ[n]` of `SSet.join.coneTensor` makes
it an `m`-simplex of `Fun(Δ[n + 1], X)`. This gives a map `X_{/p} ⟶ Fun(Δ[n + 1], X)`, whose faces
opposite to the vertices of `Δ[n]` are the corresponding maps for the faces of `p`, and whose face
opposite to the cone point is constant at `p`.

For `n = 0` its restriction to the fibers is the comparison of the right mapping space
`Hom^R_X(x, y)` with `Hom_X(x, y)`. For `n = 1` it compares the two spaces of composition triangles
used to define postcomposition with an edge `g : y ⟶ z`.

## Main definitions and results

* `SSet.slice.toIhom p`: the map `X_{/p} ⟶ Fun(Δ[n + 1], X)`, with its faces
  `SSet.slice.toIhom_comp_pre_δ_succ` and `SSet.slice.toIhom_comp_pre_δ_zero`.
* `SSet.rightMappingSpace.sliceFiberIso_inv_ι_toIhom`: for `n = 0` it restricts to
  `SSet.rightMappingSpace.toMappingSpace`.
* `SSet.rightMappingSpace.postcompSpace.toTriangleSpace x g`: the map from the space `Hom^R_X(x, g)`
  of cones over `g` to the space of triangles on `x`, `y`, `z`, with its three edges.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace slice

variable {n : ℕ}

/-- The map `X_{/p} ⟶ Fun(Δ[n + 1], X)` sending a cone over a simplex `p : Δ[n] ⟶ X` with base
`Δ[m]` to the family of `(n + 1)`-simplices of `X` parametrized by `Δ[m]`. -/
noncomputable def toIhom (p : Δ[n] ⟶ X) : slice p ⟶ (ihom Δ[n + 1]).obj X :=
  curry ((join.coneIso n).inv ▷ _ ≫ join.coneTensor _ Δ[n] ≫ (homEquiv (𝟙 (slice p))).val)

/-- The family of simplices associated with a map `F : Z ⟶ X_{/p}`, in terms of the corresponding
map `Z ⋆ Δ[n] ⟶ X`. -/
lemma comp_toIhom (p : Δ[n] ⟶ X) {Z : SSet.{u}} (F : Z ⟶ slice p) :
    F ≫ toIhom p = curry ((join.coneIso n).inv ▷ Z ≫ join.coneTensor Z Δ[n] ≫
      (homEquiv F).val) := by
  have h := homEquiv_comp_coe F (𝟙 _)
  rw [Category.comp_id] at h
  rw [toIhom, ← curry_natural_left, whisker_exchange_assoc, join.whiskerLeft_coneTensor_assoc, h]

/-- The value of `SSet.slice.toIhom p` at a simplex of the slice, as a map
`Δ[n + 1] ⊗ Δ[m] ⟶ X`. -/
lemma ihomObjEquiv_toIhom_app (p : Δ[n] ⟶ X) {m : ℕ} (σ : (slice p) _⦋m⦌) :
    ihomObjEquiv _ X ((toIhom p).app _ σ) =
      (join.coneIso n).inv ▷ _ ≫ join.coneTensor _ _ ≫ (objEquiv σ).val := by
  have h := objEquiv_app_coe (yonedaEquiv.symm σ) (yonedaEquiv (𝟙 _))
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    join.map_id, Category.id_comp] at h
  rw [ihomObjEquiv_apply, ← yonedaEquiv_symm_comp, comp_toIhom, uncurry_curry, h]

/-- The face of `SSet.slice.toIhom p` opposite to a vertex of `Δ[n]` is the corresponding map for a
face of `p`. -/
@[reassoc]
lemma toIhom_comp_pre_δ_succ {p : Δ[n + 1] ⟶ X} {q : Δ[n] ⟶ X} (i : Fin (n + 2))
    (h : stdSimplex.δ i ≫ p ≫ 𝟙 X = q) :
    toIhom p ≫ (pre (stdSimplex.δ i.succ)).app X = map (stdSimplex.δ i) (𝟙 X) h ≫ toIhom q := by
  rw [comp_toIhom, toIhom, curry_pre_app, homEquiv_map_coe, Category.comp_id,
    ← comp_whiskerRight_assoc, join.δ_succ_comp_coneIso_inv, comp_whiskerRight_assoc,
    join.map_whiskerRight_coneTensor_assoc]

/-- The face of `SSet.slice.toIhom p` opposite to the cone point is constant at `p`. -/
@[reassoc]
lemma toIhom_comp_pre_δ_zero (p : Δ[n] ⟶ X) :
    toIhom p ≫ (pre (stdSimplex.δ 0)).app X = const ((ihomObj₀Equiv _ X).symm p) := by
  rw [toIhom, curry_pre_app, ← comp_whiskerRight_assoc, join.δ_zero_comp_coneIso_inv,
    join.inr_whiskerRight_coneTensor_assoc, (homEquiv (𝟙 (slice p))).property,
    const_ihomObj₀Equiv_symm]

end slice

namespace rightMappingSpace

variable {x y z : X _⦋0⦌}

/-- On the fiber of `X_{/y} ⟶ X` over `x`, the map `X_{/y} ⟶ Fun(Δ[1], X)` is the comparison
`Hom^R_X(x, y) ⟶ Hom_X(x, y)`. -/
lemma sliceFiberIso_inv_ι_toIhom (x y : X _⦋0⦌) :
    (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι ≫
      slice.toIhom (yonedaEquiv.symm y) = toMappingSpace x y ≫ (X.mappingSpace x y).ι := by
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  apply (ihomObjEquiv _ X).injective
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  -- The inclusion `ι` of a subcomplex sends a simplex to its underlying simplex, by definition.
  change ihomObjEquiv _ X ((slice.toIhom _).app _ ((sliceFiberIso x y).inv.app _ s).val) =
    ihomObjEquiv _ X ((toMappingSpace x y).app _ s).val
  rw [slice.ihomObjEquiv_toIhom_app, ihomObjEquiv_toMappingSpace_app_coe,
    sliceFiberIso_inv_app_coe, ← join.coneIso_inv_whiskerRight_coneTensor_joinVertexIso_hom]
  -- The two sides differ by associativity. It is not a rewrite, since the composites meet at
  -- `stdSimplex.obj (joinVertex.obj ⦋m⦌)`, which is `Δ[m + 1]` only by definition.
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

namespace postcompSpace

variable (x) (g : Edge y z)

private lemma ι_toIhom_pre_δ_two :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 2)).app X = (src x g ≫ toMappingSpace x y) ≫ (X.mappingSpace x y).ι := by
  have h := slice.toIhom_comp_pre_δ_succ (p := yonedaEquiv.symm g.edge) (q := yonedaEquiv.symm y) 1
    (by simp)
  rw [Category.assoc, Category.assoc, ← sliceFiberIso_inv_ι_toIhom,
    src_comp_sliceFiberIso_inv_ι_assoc, ← h, Fin.succ_one_eq_two]

private lemma ι_toIhom_pre_δ_one :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 1)).app X = (tgt x g ≫ toMappingSpace x z) ≫ (X.mappingSpace x z).ι := by
  have h := slice.toIhom_comp_pre_δ_succ (p := yonedaEquiv.symm g.edge) (q := yonedaEquiv.symm z) 0
    (by simp)
  rw [Category.assoc, Category.assoc, ← sliceFiberIso_inv_ι_toIhom,
    tgt_comp_sliceFiberIso_inv_ι_assoc, ← h, Fin.succ_zero_eq_one]

private lemma ι_toIhom_pre_δ_zero :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 0)).app X =
        const (mappingSpace.obj₀Equiv.symm g) ≫ (X.mappingSpace y z).ι := by
  rw [Category.assoc, slice.toIhom_comp_pre_δ_zero, comp_const, const_comp]
  exact congrArg const (mappingSpace.obj₀Equiv_symm_apply_coe g).symm

private lemma exists_toTriangleSpace :
    ∃ τ : (postcompSpace x g : SSet.{u}) ⟶ (X.triangleSpace x y z : SSet.{u}),
      τ ≫ (X.triangleSpace x y z).ι =
          (postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge) ∧
        τ ≫ triangleSpace.edge₀₁ x y z = src x g ≫ toMappingSpace x y ∧
        τ ≫ triangleSpace.edge₁₂ x y z = const (mappingSpace.obj₀Equiv.symm g) ∧
        τ ≫ triangleSpace.edge₀₂ x y z = tgt x g ≫ toMappingSpace x z :=
  triangleSpace.exists_lift _ _ _ _ (ι_toIhom_pre_δ_two x g) (ι_toIhom_pre_δ_zero x g)
    (ι_toIhom_pre_δ_one x g)

/-- The map sending a cone over an edge `g : y ⟶ z` with cone point `x` to the associated family of
triangles on `x`, `y`, `z`. Its last edge is constant at `g`, and its other edges are the
restrictions to the source and to the target of `g`. It is determined by its composite with the
inclusion into `Fun(Δ[2], X)` (`toTriangleSpace_ι`). -/
noncomputable def toTriangleSpace :
    (postcompSpace x g : SSet.{u}) ⟶ (X.triangleSpace x y z : SSet.{u}) :=
  (exists_toTriangleSpace x g).choose

/-- The family of triangles of `toTriangleSpace x g` is the restriction to the cones over `g` with
cone point `x` of the map from the slice to `Fun(Δ[2], X)`. -/
@[reassoc (attr := simp)]
lemma toTriangleSpace_ι :
    toTriangleSpace x g ≫ (X.triangleSpace x y z).ι =
      (postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge) :=
  (exists_toTriangleSpace x g).choose_spec.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₀₁ :
    toTriangleSpace x g ≫ triangleSpace.edge₀₁ x y z = src x g ≫ toMappingSpace x y :=
  (exists_toTriangleSpace x g).choose_spec.2.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₁₂ :
    toTriangleSpace x g ≫ triangleSpace.edge₁₂ x y z =
      const (mappingSpace.obj₀Equiv.symm g) :=
  (exists_toTriangleSpace x g).choose_spec.2.2.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₀₂ :
    toTriangleSpace x g ≫ triangleSpace.edge₀₂ x y z = tgt x g ≫ toMappingSpace x z :=
  (exists_toTriangleSpace x g).choose_spec.2.2.2

end postcompSpace

end rightMappingSpace

end SSet
