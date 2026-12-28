/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# Partial tensor inclusions of enriched categories

Let `C` and `D` be categories enriched in a braided monoidal category `V`, and give `C × D` the
tensor product enrichment `TauCeti.tensorEnrichedCategory`. Fixing either object defines an
enriched inclusion, the enriched analogue of `CategoryTheory.Prod.sectL` and
`CategoryTheory.Prod.sectR`: its hom map inserts the enriched identity of the fixed object after an
inverse unitor.

The two orders of composing these hom maps recover the whole tensor hom object
`(x ⟶[V] x') ⊗ (y ⟶[V] y')`. Through `(x', y)`, the first coordinate changes first, and the
composite is the identity over a braided base. Through `(x, y')`, the second coordinate changes
first. That composite starts from `(y ⟶[V] y') ⊗ (x ⟶[V] x')` and equals the braiding to
`(x ⟶[V] x') ⊗ (y ⟶[V] y')` over a braided base. Over a symmetric base, precomposing it with the
forward braiding therefore gives the identity. Composing with the hom map of any enriched functor
`H` on `C × D` recovers `H.map` on the whole tensor hom object.

## Main definitions

* `TauCeti.tensorEnrichedSectL`, `TauCeti.tensorEnrichedSectR`: the enriched inclusions fixing the
  second, respectively first, coordinate.
* `TauCeti.tensorEnrichedSectLMap`, `TauCeti.tensorEnrichedSectRMap`: their hom maps.

## Main results

* `TauCeti.tensorEnrichedSectLMap_sectRMap_comp_eComp_eq_id`: the path through `(x', y)` is the
  identity.
* `TauCeti.tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_braiding`: the path through `(x, y')` is
  the braiding, and `TauCeti.braiding_comp_tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_id` is its
  symmetric specialization.
* `CategoryTheory.EnrichedFunctor.sectL_sectR_comp_eq_map`,
  `CategoryTheory.EnrichedFunctor.sectR_sectL_comp_eq_braiding_comp_map` and
  `CategoryTheory.EnrichedFunctor.braiding_comp_sectR_sectL_comp_eq_map`: the same paths followed
  by the hom maps of an enriched functor `H : C × D → E` recover `H.map`.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Reprints in Theory and Applications of
  Categories No. 10 (2005), Section 1.4, printed pages 12–13. The tensor product enrichment is
  (1.17)–(1.18), the partial functors with a fixed object are (1.20), and the two paths of the
  diagram (1.21), through `(A, B′)` and through `(A′, B)`, are the two whole hom factorizations
  proved here. Kelly composes the later arrow first. Translated to the earlier-first `eComp`, with
  input ordered as the `C` hom tensor the `D` hom, the path through `(x′, y)` needs no braiding and
  the path through `(x, y′)` starts with the forward braiding.

Contributed by Jin-Cheng Guu (jcguu95@gmail.com), aided by Muse Spark and Codex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u u₁ u₂ u₃

namespace TauCeti

section Braided

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Composition in the tensor product enrichment of tensor products of maps into the two
factors' hom objects: interchange the domains with `tensorμ`, then compose in each factor. This
normalizes the enrichment boundary `eComp_tensor_eq` once for every proof below. -/
@[reassoc]
private theorem tensorHom_tensorHom_comp_eComp {P₁ Q₁ P₂ Q₂ : V} {x x' x'' : C}
    {y y' y'' : D} (f₁ : P₁ ⟶ (x ⟶[V] x')) (g₁ : Q₁ ⟶ (y ⟶[V] y'))
    (f₂ : P₂ ⟶ (x' ⟶[V] x'')) (g₂ : Q₂ ⟶ (y' ⟶[V] y'')) :
    ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ eComp V ((x, y) : C × D) (x', y') (x'', y'') =
      tensorμ P₁ Q₁ P₂ Q₂ ≫
        (((f₁ ⊗ₘ f₂) ≫ eComp V x x' x'') ⊗ₘ ((g₁ ⊗ₘ g₂) ≫ eComp V y y' y'')) := by
  rw [eComp_tensor_eq]
  exact (tensorμ_natural_assoc _ _ _ _ _).trans (by rw [tensorHom_comp_tensorHom])

/-- The hom map of `TauCeti.tensorEnrichedSectL`: insert the enriched identity of the fixed second
coordinate `y` after the inverse right unitor. -/
def tensorEnrichedSectLMap (y : D) (x x' : C) :
    (x ⟶[V] x') ⟶ ((x, y) : C × D) ⟶[V] (x', y) :=
  (ρ_ (x ⟶[V] x')).inv ≫ (x ⟶[V] x') ◁ eId V y

/-- The hom map of `TauCeti.tensorEnrichedSectR`: insert the enriched identity of the fixed first
coordinate `x` after the inverse left unitor. -/
def tensorEnrichedSectRMap (x : C) (y y' : D) :
    (y ⟶[V] y') ⟶ ((x, y) : C × D) ⟶[V] (x, y') :=
  (λ_ (y ⟶[V] y')).inv ≫ eId V x ▷ (y ⟶[V] y')

/-- The inverse right unitor formula for `TauCeti.tensorEnrichedSectLMap`. -/
theorem tensorEnrichedSectLMap_def (y : D) (x x' : C) :
    tensorEnrichedSectLMap (V := V) y x x' = (ρ_ (x ⟶[V] x')).inv ≫ (x ⟶[V] x') ◁ eId V y :=
  rfl

/-- The inverse left unitor formula for `TauCeti.tensorEnrichedSectRMap`. -/
theorem tensorEnrichedSectRMap_def (x : C) (y y' : D) :
    tensorEnrichedSectRMap (V := V) x y y' = (λ_ (y ⟶[V] y')).inv ≫ eId V x ▷ (y ⟶[V] y') :=
  rfl

/-- The enriched inclusion `C → C × D` fixing the second coordinate `y`, the enriched analogue of
`CategoryTheory.Prod.sectL` and the partial functor with fixed object of Kelly's (1.20). -/
@[simps]
def tensorEnrichedSectL (y : D) : EnrichedFunctor V C (C × D) where
  obj x := (x, y)
  map := tensorEnrichedSectLMap y
  map_id x := by
    rw [tensorEnrichedSectLMap_def, ← rightUnitor_inv_comp_tensorHom, eId_tensor_eq,
      unitors_inv_equal]
  map_comp x x' x'' := by
    rw [tensorEnrichedSectLMap_def, tensorEnrichedSectLMap_def, tensorEnrichedSectLMap_def,
      ← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← tensorHom_comp_tensorHom,
      Category.assoc, tensorHom_tensorHom_comp_eComp,
      rightUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ_assoc, id_tensorHom_id,
      Category.id_comp, eId_tensorHom_eId_comp_eComp, whiskerLeft_comp_tensorHom,
      Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom (eComp V x x' x''), id_tensorHom]

/-- The enriched inclusion `D → C × D` fixing the first coordinate `x`, the enriched analogue of
`CategoryTheory.Prod.sectR` and the partial functor with fixed object of Kelly's (1.20). -/
@[simps]
def tensorEnrichedSectR (x : C) : EnrichedFunctor V D (C × D) where
  obj y := (x, y)
  map := tensorEnrichedSectRMap x
  map_id y := by
    rw [tensorEnrichedSectRMap_def, ← leftUnitor_inv_comp_tensorHom, eId_tensor_eq]
  map_comp y y' y'' := by
    rw [tensorEnrichedSectRMap_def, tensorEnrichedSectRMap_def, tensorEnrichedSectRMap_def,
      ← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← tensorHom_comp_tensorHom,
      Category.assoc, tensorHom_tensorHom_comp_eComp,
      leftUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ_assoc, id_tensorHom_id,
      Category.id_comp, eId_tensorHom_eId_comp_eComp, whiskerRight_comp_tensorHom,
      Iso.inv_hom_id_assoc, leftUnitor_inv_comp_tensorHom (g := eComp V y y' y''), tensorHom_id]

/-- The path through `(x', y)` of Kelly's diagram (1.21): changing the first coordinate and then
the second is the identity on the whole tensor hom object. -/
@[reassoc (attr := simp)]
theorem tensorEnrichedSectLMap_sectRMap_comp_eComp_eq_id (x x' : C) (y y' : D) :
    (tensorEnrichedSectLMap y x x' ⊗ₘ tensorEnrichedSectRMap x' y y') ≫
      eComp V ((x, y) : C × D) (x', y) (x', y') = 𝟙 ((x ⟶[V] x') ⊗ (y ⟶[V] y')) := by
  rw [tensorEnrichedSectLMap_def, tensorEnrichedSectRMap_def, ← id_tensorHom, ← tensorHom_id,
    ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_tensorHom_comp_eComp,
    rightUnitor_inv_tensorHom_leftUnitor_inv_comp_tensorμ_assoc, tensorHom_comp_tensorHom,
    id_tensorHom, tensorHom_id, e_comp_id, e_id_comp, id_tensorHom_id]

/-- The path through `(x, y')` of Kelly's diagram (1.21): changing the second coordinate and then
the first, on `(y ⟶[V] y') ⊗ (x ⟶[V] x')`, is the braiding to `(x ⟶[V] x') ⊗ (y ⟶[V] y')`. -/
@[reassoc (attr := simp)]
theorem tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_braiding (x x' : C) (y y' : D) :
    (tensorEnrichedSectRMap x y y' ⊗ₘ tensorEnrichedSectLMap y' x x') ≫
      eComp V ((x, y) : C × D) (x, y') (x', y') = (β_ (y ⟶[V] y') (x ⟶[V] x')).hom := by
  rw [tensorEnrichedSectLMap_def, tensorEnrichedSectRMap_def, ← id_tensorHom, ← tensorHom_id,
    ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_tensorHom_comp_eComp,
    leftUnitor_inv_tensorHom_rightUnitor_inv_comp_tensorμ_assoc, tensorHom_comp_tensorHom,
    tensorHom_id, id_tensorHom, e_id_comp, e_comp_id, id_tensorHom_id, Category.comp_id]

end Braided

section Symmetric

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Over a symmetric base, the path through `(x, y')` of Kelly's diagram (1.21), preceded by the
forward braiding, is the identity on `(x ⟶[V] x') ⊗ (y ⟶[V] y')`. -/
@[reassoc]
theorem braiding_comp_tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_id (x x' : C) (y y' : D) :
    (β_ (x ⟶[V] x') (y ⟶[V] y')).hom ≫
      (tensorEnrichedSectRMap x y y' ⊗ₘ tensorEnrichedSectLMap y' x x') ≫
        eComp V ((x, y) : C × D) (x, y') (x', y') = 𝟙 ((x ⟶[V] x') ⊗ (y ⟶[V] y')) := by
  rw [tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_braiding, SymmetricCategory.symmetry]

end Symmetric

end TauCeti

namespace CategoryTheory.EnrichedFunctor

open TauCeti

section Braided

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  {E : Type u₃} [EnrichedCategory V E]

/-- The path through `(x', y)` of Kelly's diagram (1.21) for an enriched functor `H` on the
tensor product: composing its partial hom maps recovers `H.map` on the whole tensor hom object. -/
@[reassoc (attr := simp)]
theorem sectL_sectR_comp_eq_map (H : EnrichedFunctor V (C × D) E) (x x' : C) (y y' : D) :
    ((tensorEnrichedSectLMap y x x' ≫ H.map (x, y) (x', y)) ⊗ₘ
      (tensorEnrichedSectRMap x' y y' ≫ H.map (x', y) (x', y'))) ≫
        eComp V (H.obj (x, y)) (H.obj (x', y)) (H.obj (x', y')) = H.map (x, y) (x', y') := by
  rw [← tensorHom_comp_tensorHom_assoc, ← H.map_comp (x, y),
    tensorEnrichedSectLMap_sectRMap_comp_eComp_eq_id_assoc]

/-- The path through `(x, y')` of Kelly's diagram (1.21) for an enriched functor `H` on the
tensor product: composing its partial hom maps is the braiding followed by `H.map`. -/
@[reassoc (attr := simp)]
theorem sectR_sectL_comp_eq_braiding_comp_map (H : EnrichedFunctor V (C × D) E)
    (x x' : C) (y y' : D) :
    ((tensorEnrichedSectRMap x y y' ≫ H.map (x, y) (x, y')) ⊗ₘ
      (tensorEnrichedSectLMap y' x x' ≫ H.map (x, y') (x', y'))) ≫
        eComp V (H.obj (x, y)) (H.obj (x, y')) (H.obj (x', y')) =
          (β_ (y ⟶[V] y') (x ⟶[V] x')).hom ≫ H.map (x, y) (x', y') := by
  rw [← tensorHom_comp_tensorHom_assoc, ← H.map_comp (x, y),
    tensorEnrichedSectRMap_sectLMap_comp_eComp_eq_braiding_assoc]

end Braided

section Symmetric

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  {E : Type u₃} [EnrichedCategory V E]

/-- Over a symmetric base, the path through `(x, y')` of Kelly's diagram (1.21) for an enriched
functor `H`, preceded by the forward braiding, recovers `H.map` on the whole tensor hom object. -/
@[reassoc]
theorem braiding_comp_sectR_sectL_comp_eq_map (H : EnrichedFunctor V (C × D) E)
    (x x' : C) (y y' : D) :
    (β_ (x ⟶[V] x') (y ⟶[V] y')).hom ≫
      ((tensorEnrichedSectRMap x y y' ≫ H.map (x, y) (x, y')) ⊗ₘ
        (tensorEnrichedSectLMap y' x x' ≫ H.map (x, y') (x', y'))) ≫
          eComp V (H.obj (x, y)) (H.obj (x, y')) (H.obj (x', y')) = H.map (x, y) (x', y') := by
  rw [sectR_sectL_comp_eq_braiding_comp_map, SymmetricCategory.symmetry_assoc]

end Symmetric

end CategoryTheory.EnrichedFunctor
