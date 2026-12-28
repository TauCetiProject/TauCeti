/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn.Boundary
import TauCeti.CategoryTheory.Monoidal.Mono
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Prisms

The prism on a simplicial set `P` is the product `P ⊗ Δ[n]`. This file describes its end over the
last vertex of `Δ[n]` and its face over the face of `Δ[n]` opposite to a vertex.

Let `S` be a subcomplex of a simplicial set `P`. The part `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` of the
prism `P ⊗ Δ[n + 1]` is obtained from its part `(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, i])` by gluing the
prism `P ⊗ Δ[n]` over the face opposite to the vertex `i`, along `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`.

## Main definitions

* `SSet.prismLast P n`: the end `P ⟶ P ⊗ Δ[n]` of a prism over the last vertex of `Δ[n]`.
* `SSet.prismFace S i`: the prism over the face opposite to the vertex `i`, as a map to
  `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])`.

## Main results

* `SSet.prismLast_whiskerRight`, `SSet.prismLast_whiskerLeft_δ_zero`: the last end is compatible
  with maps of the base and with the face opposite to the vertex `0`.
* `SSet.preimage_fstStdSimplexZeroIso_hom`: the part `(S ⊗ Δ[0]) ∪ (P ⊗ ∂Δ[0])` of the prism over
  `Δ[0]` is the preimage of `S`.
* `SSet.preimage_unionProd_horn`, `SSet.range_whiskerLeft_δ_sup_unionProd_horn`: the intersection
  and the union of the part over the horn with the prism over the missing face.
* `SSet.isPushout_prismFace`: the gluing square.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet.Subcomplex

namespace SSet

/-- The end `P ⊗ {n}` of the prism `P ⊗ Δ[n]` over its last vertex. -/
noncomputable def prismLast (P : SSet.{u}) (n : ℕ) : P ⟶ P ⊗ Δ[n] :=
  lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm (Fin.last n)))

/-- The defining formula for the last end of a prism. -/
lemma prismLast_def (P : SSet.{u}) (n : ℕ) :
    prismLast P n = lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) :=
  (rfl)

/-- The last end of the prism is natural in the base. -/
@[reassoc]
lemma prismLast_whiskerRight {P Q : SSet.{u}} (f : P ⟶ Q) (n : ℕ) :
    prismLast P n ≫ f ▷ Δ[n] = f ≫ prismLast Q n := by
  rw [prismLast, prismLast, lift_whiskerRight, comp_lift, comp_const, Category.comp_id,
    Category.id_comp]

/-- The last end of a prism, followed by the face opposite to the vertex `0`, is the last end of the
next prism. -/
@[reassoc (attr := simp)]
lemma prismLast_whiskerLeft_δ_zero {P : SSet.{u}} (n : ℕ) :
    prismLast P n ≫ P ◁ stdSimplex.δ 0 = prismLast P (n + 1) := by
  rw [prismLast, prismLast, lift_whiskerLeft, const_comp, stdSimplex.hom_app_obj₀Equiv_symm,
    CosimplicialObject.δ, yonedaEquiv_map, stdSimplex.objEquiv_symm_δ_apply,
    Fin.succAbove_zero, Fin.succ_last]

/-- The last end of the prism over `Δ[0]` is the inverse of the projection `P ⊗ Δ[0] ≅ P`. -/
lemma fstStdSimplexZeroIso_inv_eq_prismLast {P : SSet.{u}} :
    (fstStdSimplexZeroIso P).inv = prismLast P 0 := by
  rw [fstStdSimplexZeroIso_inv, prismLast]
  exact congrArg (CartesianMonoidalCategory.lift (𝟙 P)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {P : SSet.{u}} (S : P.Subcomplex) {n : ℕ} (i : Fin (n + 2))

/-- Under the projection `P ⊗ Δ[0] ≅ P`, a subcomplex `S` of `P` corresponds to the part
`(S ⊗ Δ[0]) ∪ (P ⊗ ∂Δ[0])` of the prism over `Δ[0]`. -/
lemma preimage_fstStdSimplexZeroIso_hom :
    S.preimage (fstStdSimplexZeroIso P).hom = unionProd S ∂Δ[0] := by
  ext d x
  rw [mem_unionProd_iff, boundary_zero, fstStdSimplexZeroIso_hom]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (by simp)⟩

/-- The part of a prism over a horn lies in its part over the boundary. -/
lemma unionProd_horn_le_unionProd_boundary :
    unionProd S Λ[n + 1, i] ≤ unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_sup_horn i]
  exact sup_le_sup_right (Subcomplex.prod_monotone le_rfl le_sup_right) _

/-- The part of a prism over a horn meets the prism over the missing face in the part over the
boundary of this face. -/
lemma preimage_unionProd_horn :
    (unionProd S Λ[n + 1, i]).preimage (P ◁ stdSimplex.δ i) = unionProd S ∂Δ[n] := by
  rw [← id_tensorHom, preimage_unionProd, preimage_horn_δ, preimage_id]

/-- The part of a prism over a horn and the prism over the missing face cover the part over the
boundary. -/
lemma range_whiskerLeft_δ_sup_unionProd_horn :
    Subcomplex.range (P ◁ stdSimplex.δ i) ⊔ unionProd S Λ[n + 1, i] = unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_sup_horn i, ← id_tensorHom, Subcomplex.range_tensorHom]
  ext d x
  simp [unionProd, Set.mem_prod (α := P.obj d), or_assoc]

/-- The face of the prism `P ⊗ Δ[n + 1]` over the face of `Δ[n + 1]` opposite to the vertex `i`, as
a part of `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])`. -/
noncomputable def prismFace : P ⊗ Δ[n] ⟶ (unionProd S ∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.lift (P ◁ stdSimplex.δ i)
    (le_sup_left.trans (range_whiskerLeft_δ_sup_unionProd_horn S i).le)

/-- The face of the prism, included in the prism, is induced by the face of `Δ[n + 1]`. -/
@[reassoc (attr := simp)]
lemma prismFace_ι : prismFace S i ≫ (unionProd S ∂Δ[n + 1]).ι = P ◁ stdSimplex.δ i :=
  Subcomplex.lift_ι _ _

/-- `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` is obtained from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, i])` by
gluing the face `P ⊗ Δ[n]` along `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`. -/
lemma isPushout_prismFace :
    IsPushout (unionProd S ∂Δ[n]).ι
      (Subcomplex.lift ((unionProd S ∂Δ[n]).ι ≫ P ◁ stdSimplex.δ i)
        (B := unionProd S Λ[n + 1, i]) (by
        rw [Subcomplex.range_comp, Subcomplex.image_le_iff, preimage_unionProd_horn]
        exact (Subfunctor.range_ι _).le))
      (prismFace S i) (homOfLE (unionProd_horn_le_unionProd_boundary S i)) :=
  Subfunctor.isPushout_of_preimage_eq _
    (fun d ↦ ((mono_iff_injective ((P ◁ stdSimplex.{u}.δ i).app d)).1 inferInstance).injOn)
    (preimage_unionProd_horn S i) (range_whiskerLeft_δ_sup_unionProd_horn S i)

end SSet
