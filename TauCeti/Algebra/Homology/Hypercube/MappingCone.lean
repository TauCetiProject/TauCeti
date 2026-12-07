/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Homology.Hypercube.Hom
public import TauCeti.Algebra.Homology.SquareZero.ShortExact
public import TauCeti.Data.Finset.SubtypeNe

/-!
# The total complex of a hypercube as a mapping cone

Let `H` be a hypercube of chain complexes with modules `C S` at the subsets `S` of a finite set
`ι` of directions, and fix a direction `a`. The vertices of `H` split into the `0`-face, the
vertices avoiding `a`, and the `1`-face, the vertices containing `a`. Both are hypercubes indexed
by the other directions `{b // b ≠ a}`, and the arrows of `H` from the `0`-face to the `1`-face
form a map of hypercubes between them, up to a sign. The total complex of `H` is the mapping cone
of the total map of this face map.

Precisely, write `↑S` for a set `S` of the other directions read in `ι`, and `a ↑S` for it with
`a` inserted. The hypercube relation of `H` from `↑S` to `a ↑T` reads

`∑_V D_{a ↑V, a ↑T} ∘ D_{↑S, a ↑V} + ∑_V D_{↑V, a ↑T} ∘ D_{↑S, ↑V} = 0`,

so the arrows `F_{S,T} = D_{↑S, a ↑T}` are a map from the negative of the `0`-face
(`TauCeti.ChainHypercube.faceZero`), with the arrows `-D_{↑S, ↑T}`, to the `1`-face
(`TauCeti.ChainHypercube.faceOne`). This is the face map `TauCeti.ChainHypercube.faceMap`.
Splitting `Π S, C S` into the products over the two faces
(`TauCeti.ChainHypercube.vertexEquivProd`), the total differential of `H` becomes
`(m, n) ↦ (D⁰ m, F m + D¹ n)`, the mapping cone of `F` in the convention of
`LinearMap.mappingCone` (`TauCeti.ChainHypercube.total_eq_symm_comp_mappingCone_comp`).

Equivalently, the total complex of the `1`-face is a subcomplex of the total complex of `H` with
quotient the total complex of the `0`-face, through the inclusion
`TauCeti.ChainHypercube.inclFaceOne` and the projection `TauCeti.ChainHypercube.projFaceZero`
(`TauCeti.ChainHypercube.isShortExactDifferential_inclFaceOne_projFaceZero`), and the maps they
induce on homology are exact at the homology of `H`
(`TauCeti.ChainHypercube.exact_homologyMap_inclFaceOne_homologyMap_projFaceZero`). For a
one-dimensional hypercube, whose edge `D_{∅,{a}}` is a chain map from `C ∅` with its differential
negated to `C {a}`, the total complex is the mapping cone of that edge map. For the surgery
hypercubes of a link, splitting along one component compares the total complex with the total
complexes of the two faces, which are hypercubes for the remaining components.

A hypercube is determined by its two faces and its face map in any direction
(`TauCeti.ChainHypercube.ext_face`). Conversely, any two hypercubes `H₀` and `H₁` in the other
directions, on the modules at the vertices `↑S` and `a ↑S`, together with a map of hypercubes `F`
from `-H₀` to `H₁`, are the faces and the face map of a hypercube in the directions `ι`
(`TauCeti.ChainHypercube.ofFaceMap`), whose total complex is the mapping cone of the total map of
`F`. So a map of hypercubes is the same as a hypercube of one dimension more, as in Manolescu and
Ozsváth: the hypercubes in the directions `ι` correspond to the triples `(H₀, H₁, F)`, through
`TauCeti.ChainHypercube.ofFaceMap` and its inverse `H ↦ (faceZero H a, faceOne H a, faceMap H a)`
(`TauCeti.ChainHypercube.ofFaceMap_faceMap`, `TauCeti.ChainHypercube.faceZero_ofFaceMap`,
`TauCeti.ChainHypercube.faceOne_ofFaceMap`, `TauCeti.ChainHypercube.arrow_faceMap_ofFaceMap`).

## Main definitions

* `TauCeti.ChainHypercube.vertexEquivProd R C a`: the splitting of `Π S, C S` into the products
  over the two faces in the direction `a`.
* `TauCeti.ChainHypercube.faceZero H a`, `TauCeti.ChainHypercube.faceOne H a`: the faces of `H`
  avoiding and containing `a`, as hypercubes indexed by `{b // b ≠ a}`.
* `TauCeti.ChainHypercube.faceMap H a`: the map of hypercubes from `-faceZero H a` to
  `faceOne H a` given by the arrows of `H` from the `0`-face to the `1`-face.
* `TauCeti.ChainHypercube.inclFaceOne R C a`, `TauCeti.ChainHypercube.projFaceZero R C a`: the
  inclusion of the product over the `1`-face and the projection onto the product over the
  `0`-face.
* `TauCeti.ChainHypercube.ofFaceMap F`: the hypercube whose faces in the direction `a` are `H₀` and
  `H₁` and whose face map is `F : Hom (-H₀) H₁`.

## Main results

* `TauCeti.ChainHypercube.total_eq_symm_comp_mappingCone_comp`: the total differential of `H` is
  the mapping cone of the total map of the face map, read through the splitting along `a`.
* `TauCeti.ChainHypercube.isShortExactDifferential_inclFaceOne_projFaceZero`: the total complexes
  of the `1`-face, of `H` and of the `0`-face form a short exact sequence.
* `TauCeti.ChainHypercube.exact_homologyMap_inclFaceOne_homologyMap_projFaceZero`: the induced
  maps on homology are exact at the homology of `H`.
* `TauCeti.ChainHypercube.ext_face`: a hypercube is determined by its faces and its face map.
* `TauCeti.ChainHypercube.faceZero_ofFaceMap`, `TauCeti.ChainHypercube.faceOne_ofFaceMap`,
  `TauCeti.ChainHypercube.arrow_faceMap_ofFaceMap`: the faces and the face map of `ofFaceMap F` are
  `H₀`, `H₁` and `F`.
* `TauCeti.ChainHypercube.ofFaceMap_faceMap`: every hypercube is the hypercube of its face map.
* `TauCeti.ChainHypercube.total_ofFaceMap`: the total complex of `ofFaceMap F` is the mapping
  cone of the total map of `F`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes, and maps of hypercubes as hypercubes of one
  dimension more).
-/

public section

open Finset Function LinearMap

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [DecidableEq ι] {C : Finset ι → Type*}

section AddCommMonoid

variable [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]

/-! ### Splitting the vertices along a direction -/

section Splitting

variable (a : ι)

variable (R C) in
/-- The splitting of `Π S, C S` along the direction `a` into the product over the vertices `↑S`
of the `0`-face and the product over the vertices `a ↑S` of the `1`-face. -/
noncomputable def vertexEquivProd : ((S : Finset ι) → C S) ≃ₗ[R]
    ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) ×
      ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))) :=
  (LinearEquiv.piCongrLeft R C (subtypeNeSumEquiv a)).symm ≪≫ₗ
    LinearEquiv.sumPiEquivProdPi R _ _ fun s ↦ C (subtypeNeSumEquiv a s)

@[simp]
theorem vertexEquivProd_apply (x : (S : Finset ι) → C S) :
    vertexEquivProd R C a x =
      (fun S : Finset {b // b ≠ a} ↦ x (S.map (Embedding.subtype _)),
        fun S : Finset {b // b ≠ a} ↦ x (insert a (S.map (Embedding.subtype _)))) :=
  (rfl)

@[simp]
theorem vertexEquivProd_symm_apply_map_subtype
    (y : ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) ×
      ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))))
    (S : Finset {b // b ≠ a}) :
    (vertexEquivProd R C a).symm y (S.map (Embedding.subtype _)) = y.1 S :=
  congr_fun congr($((vertexEquivProd R C a).apply_symm_apply y).1) S

@[simp]
theorem vertexEquivProd_symm_apply_insert_map_subtype
    (y : ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) ×
      ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))))
    (S : Finset {b // b ≠ a}) :
    (vertexEquivProd R C a).symm y (insert a (S.map (Embedding.subtype _))) = y.2 S :=
  congr_fun congr($((vertexEquivProd R C a).apply_symm_apply y).2) S

variable (R C) in
/-- The inclusion of the product over the vertices `a ↑S` of the `1`-face into `Π S, C S`, by
zero on the `0`-face. -/
noncomputable def inclFaceOne :
    ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))) →ₗ[R]
      ((S : Finset ι) → C S) :=
  (vertexEquivProd R C a).symm.toLinearMap ∘ₗ inr R _ _

variable (R C) in
/-- The projection of `Π S, C S` onto the product over the vertices `↑S` of the `0`-face. -/
noncomputable def projFaceZero :
    ((S : Finset ι) → C S) →ₗ[R] ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) :=
  fst R _ _ ∘ₗ (vertexEquivProd R C a).toLinearMap

theorem inclFaceOne_apply
    (y : (S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))) :
    inclFaceOne R C a y = (vertexEquivProd R C a).symm (0, y) :=
  (rfl)

@[simp]
theorem inclFaceOne_apply_map_subtype
    (y : (S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _))))
    (S : Finset {b // b ≠ a}) : inclFaceOne R C a y (S.map (Embedding.subtype _)) = 0 := by
  simp [inclFaceOne_apply]

@[simp]
theorem inclFaceOne_apply_insert_map_subtype
    (y : (S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _))))
    (S : Finset {b // b ≠ a}) :
    inclFaceOne R C a y (insert a (S.map (Embedding.subtype _))) = y S := by
  simp [inclFaceOne_apply]

@[simp]
theorem projFaceZero_apply (x : (S : Finset ι) → C S) :
    projFaceZero R C a x = fun S : Finset {b // b ≠ a} ↦ x (S.map (Embedding.subtype _)) :=
  (rfl)

/-- The splitting along `a` sends an element at a vertex `↑S` of the `0`-face to that element at
the vertex `S` of the product over the `0`-face. -/
theorem vertexEquivProd_single_map_subtype (S : Finset {b // b ≠ a})
    (x : C (S.map (Embedding.subtype _))) :
    vertexEquivProd R C a (Pi.single (S.map (Embedding.subtype _)) x) = (Pi.single S x, 0) := by
  rw [vertexEquivProd_apply]
  -- `Pi.single` is `Function.update 0`.
  exact Prod.ext (funext fun T ↦ update_apply_of_injective _ (map_injective _) S x T)
    (funext fun T ↦
      Pi.single_eq_of_ne (fun h ↦ not_insert_map_subtype_subset_map_subtype h.subset) x)

/-- The splitting along `a` sends an element at a vertex `a ↑S` of the `1`-face to that element at
the vertex `S` of the product over the `1`-face. -/
theorem vertexEquivProd_single_insert_map_subtype (S : Finset {b // b ≠ a})
    (x : C (insert a (S.map (Embedding.subtype _)))) :
    vertexEquivProd R C a (Pi.single (insert a (S.map (Embedding.subtype _))) x) =
      (0, Pi.single S x) := by
  rw [vertexEquivProd_apply]
  -- `Pi.single` is `Function.update 0`, and `S ↦ a ↑S` is injective as a part of the bijection
  -- `subtypeNeSumEquiv a`.
  exact Prod.ext
    (funext fun T ↦
      Pi.single_eq_of_ne (fun h ↦ not_insert_map_subtype_subset_map_subtype h.symm.subset) x)
    (funext fun T ↦ update_apply_of_injective _
      ((subtypeNeSumEquiv a).injective.comp Sum.inr_injective) S x T)

end Splitting

variable [Fintype ι] (H : ChainHypercube R C) (a : ι)

/-! ### The two faces and the face map -/

/-- The **`0`-face** of `H` in the direction `a`: the vertices `↑S` avoiding `a`, for the sets
`S` of the other directions, with the arrows `D_{↑S, ↑T}` of `H`. -/
def faceZero : ChainHypercube R fun S : Finset {b // b ≠ a} ↦ C (S.map (Embedding.subtype _)) where
  arrow S T := H.arrow _ _
  arrow_eq_zero S T h := H.arrow_eq_zero (by rwa [map_subset_map])
  sum_arrow_comp_arrow_of_subset S T _ := by
    have h := H.sum_arrow_comp_arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _))
    -- The vertices containing `a` do not lie below `↑T`.
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a] at h
    simpa [H.arrow_eq_zero not_insert_map_subtype_subset_map_subtype] using h

@[simp]
theorem arrow_faceZero (S T : Finset {b // b ≠ a}) :
    (H.faceZero a).arrow S T =
      H.arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) :=
  (rfl)

/-- The **`1`-face** of `H` in the direction `a`: the vertices `a ↑S` containing `a`, for the sets
`S` of the other directions, with the arrows `D_{a ↑S, a ↑T}` of `H`. -/
def faceOne :
    ChainHypercube R fun S : Finset {b // b ≠ a} ↦ C (insert a (S.map (Embedding.subtype _))) where
  arrow S T := H.arrow _ _
  arrow_eq_zero S T h := H.arrow_eq_zero (by rwa [insert_map_subtype_subset_insert_map_subtype_iff])
  sum_arrow_comp_arrow_of_subset S T _ := by
    have h := H.sum_arrow_comp_arrow (insert a (S.map (Embedding.subtype _)))
      (insert a (T.map (Embedding.subtype _)))
    -- The vertices avoiding `a` do not lie above `a ↑S`.
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a] at h
    simpa [H.arrow_eq_zero not_insert_map_subtype_subset_map_subtype] using h

@[simp]
theorem arrow_faceOne (S T : Finset {b // b ≠ a}) :
    (H.faceOne a).arrow S T =
      H.arrow (insert a (S.map (Embedding.subtype _))) (insert a (T.map (Embedding.subtype _))) :=
  (rfl)

/-! ### The inclusion and the projection as chain maps -/

/-- The inclusion of the `1`-face is a chain map from the total complex of the `1`-face to the
total complex of `H`. -/
theorem inclFaceOne_comp_total :
    inclFaceOne R C a ∘ₗ (H.faceOne a).total = H.total ∘ₗ inclFaceOne R C a := by
  refine LinearMap.ext fun y ↦ (vertexEquivProd R C a).injective <|
    Prod.ext (funext fun T ↦ ?_) (funext fun T ↦ ?_)
  · -- The vertices containing `a` do not lie below `↑T`.
    simp only [LinearMap.comp_apply, vertexEquivProd_apply, total_apply,
      inclFaceOne_apply_map_subtype]
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a]
    simp [H.arrow_eq_zero not_insert_map_subtype_subset_map_subtype]
  · simp only [LinearMap.comp_apply, vertexEquivProd_apply, total_apply,
      inclFaceOne_apply_insert_map_subtype]
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a]
    simp

/-- The projection onto the `0`-face is a chain map from the total complex of `H` to the total
complex of the `0`-face. -/
theorem projFaceZero_comp_total :
    projFaceZero R C a ∘ₗ H.total = (H.faceZero a).total ∘ₗ projFaceZero R C a := by
  refine LinearMap.ext fun x ↦ funext fun T ↦ ?_
  -- The vertices containing `a` do not lie below `↑T`.
  simp only [LinearMap.comp_apply, projFaceZero_apply, total_apply, arrow_faceZero]
  rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a]
  simp [H.arrow_eq_zero not_insert_map_subtype_subset_map_subtype]

end AddCommMonoid

section AddCommGroup

variable [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)] [Fintype ι] (H : ChainHypercube R C)
  (a : ι)

/-- The **face map** of `H` in the direction `a`: the arrows `D_{↑S, a ↑T}` of `H` from the
`0`-face to the `1`-face, as a map of hypercubes from the negative of the `0`-face to the
`1`-face. The sign makes the hypercube relation of `H` between the two faces the chain map
relation; over a ring of characteristic two it plays no role. -/
def faceMap : Hom (-H.faceZero a) (H.faceOne a) where
  arrow S T := H.arrow (S.map (Embedding.subtype _)) (insert a (T.map (Embedding.subtype _)))
  arrow_eq_zero S T h := H.arrow_eq_zero (by rwa [map_subtype_subset_insert_map_subtype_iff])
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T _ := by
    have h := H.sum_arrow_comp_arrow (S.map (Embedding.subtype _))
      (insert a (T.map (Embedding.subtype _)))
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a, add_comm] at h
    simp only [arrow_neg, arrow_faceZero, arrow_faceOne, comp_neg, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem arrow_faceMap (S T : Finset {b // b ≠ a}) :
    (H.faceMap a).arrow S T =
      H.arrow (S.map (Embedding.subtype _)) (insert a (T.map (Embedding.subtype _))) :=
  (rfl)

/-! ### The total complex as a mapping cone -/

/-- The splitting along `a` carries the total differential of `H` to the mapping cone
`(m, n) ↦ (D⁰ m, F m + D¹ n)` of the total map `F` of the face map. -/
theorem mappingCone_comp_vertexEquivProd :
    mappingCone (-H.faceZero a).total (H.faceOne a).total (H.faceMap a).total ∘ₗ
        (vertexEquivProd R C a).toLinearMap =
      (vertexEquivProd R C a).toLinearMap ∘ₗ H.total := by
  refine LinearMap.ext fun x ↦ Prod.ext (funext fun T ↦ ?_) (funext fun T ↦ ?_)
  · -- The vertices containing `a` do not lie below `↑T`.
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, vertexEquivProd_apply,
      mappingCone_apply, total_neg, total_apply]
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a]
    simp [H.arrow_eq_zero not_insert_map_subtype_subset_map_subtype]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, vertexEquivProd_apply,
      mappingCone_apply, Pi.add_apply, Hom.total_apply, total_apply, arrow_faceMap,
      arrow_faceOne]
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert a]

/-- **The total complex of a hypercube is a mapping cone.** Under the splitting of `Π S, C S`
along the direction `a`, the total differential of `H` is the mapping cone
`(m, n) ↦ (D⁰ m, F m + D¹ n)` of the total map `F` of the face map, from the total complex of the
`0`-face, with its differential negated, to the total complex of the `1`-face. -/
theorem total_eq_symm_comp_mappingCone_comp :
    H.total = (vertexEquivProd R C a).symm.toLinearMap ∘ₗ
      mappingCone (-H.faceZero a).total (H.faceOne a).total (H.faceMap a).total ∘ₗ
        (vertexEquivProd R C a).toLinearMap := by
  rw [mappingCone_comp_vertexEquivProd, ← LinearMap.comp_assoc, LinearEquiv.symm_comp,
    LinearMap.id_comp]

/-- **A hypercube is determined by its faces and its face map** in any direction `a`. -/
theorem ext_face {H H' : ChainHypercube R C} (h₀ : H.faceZero a = H'.faceZero a)
    (h₁ : H.faceOne a = H'.faceOne a)
    (hF : ∀ S T, (H.faceMap a).arrow S T = (H'.faceMap a).arrow S T) : H = H' := by
  have hF' : (H.faceMap a).arrow = (H'.faceMap a).arrow := funext₂ hF
  refine total_injective ?_
  rw [H.total_eq_symm_comp_mappingCone_comp a, H'.total_eq_symm_comp_mappingCone_comp a,
    Hom.total_def, Hom.total_def, hF', h₀, h₁]

/-! ### The hypercube of a map of hypercubes -/

section OfFaceMap

variable {a}

omit [Fintype ι] in
/-- The endomorphism of `Π S, C S` which the splitting along `a` carries to the mapping cone
`(m, n) ↦ (-d m, f m + e n)`. -/
private noncomputable def coneTotal
    (d : Module.End R ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))))
    (e : Module.End R ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))))
    (f : ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) →ₗ[R]
      ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _))))) :
    Module.End R ((S : Finset ι) → C S) :=
  (vertexEquivProd R C a).symm.toLinearMap ∘ₗ mappingCone d e f ∘ₗ
    (vertexEquivProd R C a).toLinearMap

omit [Fintype ι] in
/-- `coneTotal d e f` squares to the conjugate of the square of the mapping cone. -/
private theorem coneTotal_comp_coneTotal
    (d : Module.End R ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))))
    (e : Module.End R ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _)))))
    (f : ((S : Finset {b // b ≠ a}) → C (S.map (Embedding.subtype _))) →ₗ[R]
      ((S : Finset {b // b ≠ a}) → C (insert a (S.map (Embedding.subtype _))))) :
    coneTotal d e f ∘ₗ coneTotal d e f = (vertexEquivProd R C a).symm.toLinearMap ∘ₗ
      (mappingCone d e f ∘ₗ mappingCone d e f) ∘ₗ (vertexEquivProd R C a).toLinearMap := by
  simp only [coneTotal, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (vertexEquivProd R C a).symm.toLinearMap,
    LinearEquiv.comp_symm, LinearMap.id_comp]

variable {H₀ : ChainHypercube R fun S : Finset {b // b ≠ a} ↦ C (S.map (Embedding.subtype _))}
  {H₁ : ChainHypercube R fun S : Finset {b // b ≠ a} ↦ C (insert a (S.map (Embedding.subtype _)))}
  (F : Hom (-H₀) H₁)

/-- Within the `0`-face, the components of the cone of `F` are the arrows of `H₀`. -/
private theorem proj_comp_coneTotal_comp_single_map_subtype_map_subtype
    (S T : Finset {b // b ≠ a}) :
    proj (T.map (Embedding.subtype _)) ∘ₗ coneTotal (-H₀).total H₁.total F.total ∘ₗ
        single R C (S.map (Embedding.subtype _)) =
      H₀.arrow S T := by
  rw [← proj_comp_total_comp_single]
  ext x
  simp [coneTotal, -vertexEquivProd_apply, vertexEquivProd_single_map_subtype,
    -proj_comp_total_comp_single]

/-- From the `0`-face to the `1`-face, the components of the cone of `F` are those of `F`. -/
private theorem proj_comp_coneTotal_comp_single_map_subtype_insert_map_subtype
    (S T : Finset {b // b ≠ a}) :
    proj (insert a (T.map (Embedding.subtype _))) ∘ₗ coneTotal (-H₀).total H₁.total F.total ∘ₗ
        single R C (S.map (Embedding.subtype _)) =
      F.arrow S T := by
  rw [← Hom.proj_comp_total_comp_single]
  ext x
  simp [coneTotal, -vertexEquivProd_apply, vertexEquivProd_single_map_subtype,
    -Hom.proj_comp_total_comp_single]

/-- From the `1`-face to the `0`-face, the components of the cone of `F` vanish. -/
private theorem proj_comp_coneTotal_comp_single_insert_map_subtype_map_subtype
    (S T : Finset {b // b ≠ a}) :
    proj (T.map (Embedding.subtype _)) ∘ₗ coneTotal (-H₀).total H₁.total F.total ∘ₗ
        single R C (insert a (S.map (Embedding.subtype _))) = 0 := by
  ext x
  simp [coneTotal, -vertexEquivProd_apply, vertexEquivProd_single_insert_map_subtype]

/-- Within the `1`-face, the components of the cone of `F` are the arrows of `H₁`. -/
private theorem proj_comp_coneTotal_comp_single_insert_map_subtype_insert_map_subtype
    (S T : Finset {b // b ≠ a}) :
    proj (insert a (T.map (Embedding.subtype _))) ∘ₗ coneTotal (-H₀).total H₁.total F.total ∘ₗ
        single R C (insert a (S.map (Embedding.subtype _))) =
      H₁.arrow S T := by
  rw [← proj_comp_total_comp_single]
  ext x
  simp [coneTotal, -vertexEquivProd_apply, vertexEquivProd_single_insert_map_subtype,
    -proj_comp_total_comp_single]

/-- **The hypercube of a map of hypercubes.** Given hypercubes `H₀` and `H₁` in the directions
other than `a`, on the modules at the vertices `↑S` and `a ↑S` respectively, and a map `F` from
`-H₀` to `H₁`, this is the hypercube in the directions `ι` whose `0`-face in the direction `a` is
`H₀`, whose `1`-face is `H₁`, and whose face map is `F`: its arrows are `D_{↑S, ↑T} = D⁰_{S,T}`,
`D_{a ↑S, a ↑T} = D¹_{S,T}` and `D_{↑S, a ↑T} = F_{S,T}`. Its total complex is the mapping cone of
the total map of `F` (`TauCeti.ChainHypercube.total_ofFaceMap`). This is the converse of
`TauCeti.ChainHypercube.faceMap`: a map of hypercubes is a hypercube of one dimension more. -/
noncomputable def ofFaceMap : ChainHypercube R C :=
  ofTotal (coneTotal (-H₀).total H₁.total F.total)
    (by
      intro S T hST
      obtain ⟨S | S, rfl⟩ := (subtypeNeSumEquiv a).surjective S <;>
        obtain ⟨T | T, rfl⟩ := (subtypeNeSumEquiv a).surjective T <;>
        simp only [subtypeNeSumEquiv_inl, subtypeNeSumEquiv_inr] at hST
      · rw [subtypeNeSumEquiv_inl, subtypeNeSumEquiv_inl,
          proj_comp_coneTotal_comp_single_map_subtype_map_subtype,
          H₀.arrow_eq_zero (by simpa using hST)]
      · rw [subtypeNeSumEquiv_inl, subtypeNeSumEquiv_inr,
          proj_comp_coneTotal_comp_single_map_subtype_insert_map_subtype,
          F.arrow_eq_zero (by simpa using hST)]
      · rw [subtypeNeSumEquiv_inr, subtypeNeSumEquiv_inl,
          proj_comp_coneTotal_comp_single_insert_map_subtype_map_subtype]
      · rw [subtypeNeSumEquiv_inr, subtypeNeSumEquiv_inr,
          proj_comp_coneTotal_comp_single_insert_map_subtype_insert_map_subtype,
          H₁.arrow_eq_zero (insert_map_subtype_subset_insert_map_subtype_iff.not.1 hST)])
    (by
      rw [coneTotal_comp_coneTotal, mappingCone_comp_self F.total (-H₀).total_comp_total
        H₁.total_comp_total F.total_comm.symm, LinearMap.zero_comp, LinearMap.comp_zero])

/-- **The total complex of the hypercube of a map is its mapping cone**: under the splitting along
`a`, the total differential of `ofFaceMap F` is the mapping cone `(m, n) ↦ (D⁰ m, F m + D¹ n)` of
the total map of `F`. -/
theorem total_ofFaceMap :
    (ofFaceMap F).total = (vertexEquivProd R C a).symm.toLinearMap ∘ₗ
      mappingCone (-H₀).total H₁.total F.total ∘ₗ (vertexEquivProd R C a).toLinearMap :=
  total_ofTotal _ _ _

/-- Within the `0`-face, the arrows of `ofFaceMap F` are those of `H₀`. -/
@[simp]
theorem arrow_ofFaceMap_map_subtype_map_subtype (S T : Finset {b // b ≠ a}) :
    (ofFaceMap F).arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) =
      H₀.arrow S T := by
  rw [ofFaceMap, arrow_ofTotal, proj_comp_coneTotal_comp_single_map_subtype_map_subtype]

/-- From the `0`-face to the `1`-face, the arrows of `ofFaceMap F` are the components of `F`. -/
@[simp]
theorem arrow_ofFaceMap_map_subtype_insert_map_subtype (S T : Finset {b // b ≠ a}) :
    (ofFaceMap F).arrow (S.map (Embedding.subtype _)) (insert a (T.map (Embedding.subtype _))) =
      F.arrow S T := by
  rw [ofFaceMap, arrow_ofTotal, proj_comp_coneTotal_comp_single_map_subtype_insert_map_subtype]

/-- Within the `1`-face, the arrows of `ofFaceMap F` are those of `H₁`. -/
@[simp]
theorem arrow_ofFaceMap_insert_map_subtype_insert_map_subtype (S T : Finset {b // b ≠ a}) :
    (ofFaceMap F).arrow (insert a (S.map (Embedding.subtype _)))
        (insert a (T.map (Embedding.subtype _))) =
      H₁.arrow S T := by
  rw [ofFaceMap, arrow_ofTotal,
    proj_comp_coneTotal_comp_single_insert_map_subtype_insert_map_subtype]

/-- The `0`-face of `ofFaceMap F` in the direction `a` is `H₀`. -/
@[simp]
theorem faceZero_ofFaceMap : (ofFaceMap F).faceZero a = H₀ := by
  ext S T : 3
  simp

/-- The `1`-face of `ofFaceMap F` in the direction `a` is `H₁`. -/
@[simp]
theorem faceOne_ofFaceMap : (ofFaceMap F).faceOne a = H₁ := by
  ext S T : 3
  simp

/-- The face map of `ofFaceMap F` in the direction `a` has the components of `F`. -/
theorem arrow_faceMap_ofFaceMap (S T : Finset {b // b ≠ a}) :
    ((ofFaceMap F).faceMap a).arrow S T = F.arrow S T := by
  simp

/-- A map of hypercubes is determined by its hypercube. -/
theorem ofFaceMap_injective : Function.Injective (ofFaceMap : Hom (-H₀) H₁ → ChainHypercube R C) :=
  fun F G h ↦ Hom.ext <| funext₂ fun S T ↦ by
    rw [← arrow_ofFaceMap_map_subtype_insert_map_subtype F,
      ← arrow_ofFaceMap_map_subtype_insert_map_subtype G, h]

/-- **A hypercube is the hypercube of its face map** in any direction `a`. -/
@[simp]
theorem ofFaceMap_faceMap (H : ChainHypercube R C) (a : ι) : ofFaceMap (H.faceMap a) = H :=
  total_injective <| by rw [total_ofFaceMap, ← total_eq_symm_comp_mappingCone_comp]

end OfFaceMap

/-! ### The short exact sequence of the faces -/

/-- **The faces of a hypercube form a short exact sequence** of total complexes
`0 → Tot(faceOne H a) → Tot(H) → Tot(faceZero H a) → 0`, through the inclusion of the `1`-face and
the projection onto the `0`-face. -/
theorem isShortExactDifferential_inclFaceOne_projFaceZero :
    (inclFaceOne R C a).toAddMonoidHom.IsShortExactDifferential
      (projFaceZero R C a).toAddMonoidHom (H.faceOne a).total.toAddMonoidHom
      H.total.toAddMonoidHom (H.faceZero a).total.toAddMonoidHom where
  square_zero := H.total_comp_total_apply
  injective := (vertexEquivProd R C a).symm.injective.comp (inr_injective (R := R))
  exact x := by
    refine ⟨fun h ↦ ⟨(vertexEquivProd R C a x).2, (vertexEquivProd R C a).injective ?_⟩, ?_⟩
    · refine Prod.ext ?_ (by simp [inclFaceOne_apply])
      simpa [inclFaceOne_apply] using h.symm
    · rintro ⟨y, rfl⟩
      exact funext fun S ↦ by simp
  surjective m := ⟨(vertexEquivProd R C a).symm (m, 0), by simp⟩
  comm_left y := congr($(H.inclFaceOne_comp_total a) y).symm
  comm_right x := congr($(H.projFaceZero_comp_total a) x)

/-- **The long exact sequence of the faces is exact at the total complex of `H`**: a class in the
homology of the total complex of `H` projects to zero in the homology of the `0`-face exactly
when it comes from the homology of the `1`-face. -/
theorem exact_homologyMap_inclFaceOne_homologyMap_projFaceZero {R : Type*} [Ring R]
    {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
    (H : ChainHypercube R C) (a : ι) :
    Function.Exact
      (homologyMap (inclFaceOne R C a) (H.faceOne a).total_comp_total H.total_comp_total
        (H.inclFaceOne_comp_total a))
      (homologyMap (projFaceZero R C a) H.total_comp_total (H.faceZero a).total_comp_total
        (H.projFaceZero_comp_total a)) :=
  exact_homologyMap_of_isShortExactDifferential _ _ _ _ _ _ _
    (H.isShortExactDifferential_inclFaceOne_projFaceZero a)

end AddCommGroup

end TauCeti.ChainHypercube
