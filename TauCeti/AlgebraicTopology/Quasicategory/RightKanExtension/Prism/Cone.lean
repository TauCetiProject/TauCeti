/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Restricting cones along the boundary of a prism

Let `S` be a subcomplex of a simplicial set `P`, let `Φ` be a diagram on the prism `P ⊗ Δ[n]` in a
quasicategory, and suppose that over the last vertex of `Δ[n]` the restriction of cones from `P` to
`S` is a trivial fibration. Then the restriction of cones over `Φ` to `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])` is
a trivial fibration too. The proof is an induction on `n`: the union over `∂Δ[n + 1]` is obtained
from the union over the horn `Λ[n + 1, 0]`, whose inclusion into the prism is left anodyne, by
gluing the prism over the face opposite to the vertex `0`.

As a consequence, for a diagram on `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` and a vertex `p` of `P` whose
inclusion is left anodyne, cones restrict to the vertex `(p, 0)` by a trivial fibration.

## Main definitions

* `SSet.prismLast`: the end `P ⟶ P ⊗ Δ[n]` of a prism over the last vertex of `Δ[n]`.

## Main results

* `SSet.slice.rlp_map_unionProd_boundary_ι`: the restriction of cones over a prism.
* `SSet.slice.rlp_map_const_unionProd_boundary`: the restriction of cones to a vertex over the
  vertex `0` of `Δ[n + 1]`.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet.Subcomplex

namespace SSet

variable {C : SSet.{u}}

section prism

variable {P : SSet.{u}} (S : P.Subcomplex)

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

private lemma unionProd_horn_le (n : ℕ) : unionProd S Λ[n + 1, 0] ≤ unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_sup_horn 0]
  exact sup_le_sup_right (Subcomplex.prod_monotone le_rfl le_sup_right) _

private lemma preimage_unionProd_horn (n : ℕ) :
    (unionProd S Λ[n + 1, 0]).preimage (P ◁ stdSimplex.δ 0) = unionProd S ∂Δ[n] := by
  rw [← id_tensorHom, preimage_unionProd, preimage_horn_δ, preimage_id]

private lemma range_whiskerLeft_δ_zero_sup (n : ℕ) :
    Subcomplex.range (P ◁ stdSimplex.δ (0 : Fin (n + 2))) ⊔ unionProd S Λ[n + 1, 0] =
      unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_sup_horn 0, ← id_tensorHom, Subcomplex.range_tensorHom]
  ext d x
  simp [unionProd, Set.mem_prod (α := P.obj d), or_assoc]

/-- The face of the prism `P ⊗ Δ[n + 1]` over the face of `Δ[n + 1]` opposite to the vertex `0`, as
a part of `(P ⊗ ∂Δ[n + 1]) ∪ (S ⊗ Δ[n + 1])`. -/
private noncomputable def prismFace (n : ℕ) : P ⊗ Δ[n] ⟶ (unionProd S ∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.lift (P ◁ stdSimplex.δ 0) (le_sup_left.trans (range_whiskerLeft_δ_zero_sup S n).le)

/-- `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` is obtained from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, 0])` by
gluing the face `P ⊗ Δ[n]` along `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`. -/
private lemma isPushout_prismFace (n : ℕ) :
    IsPushout (unionProd S ∂Δ[n]).ι
      (Subcomplex.lift ((unionProd S ∂Δ[n]).ι ≫ P ◁ stdSimplex.δ 0)
        (B := unionProd S Λ[n + 1, 0]) (by
        rw [Subcomplex.range_comp, Subcomplex.image_le_iff, preimage_unionProd_horn]
        exact (Subfunctor.range_ι _).le))
      (prismFace S n) (homOfLE (unionProd_horn_le S n)) :=
  have : Mono (P ◁ stdSimplex.{u}.δ (0 : Fin (n + 2))) := ⟨fun f g h ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simpa using h =≫ fst _ _)
      ((cancel_mono (stdSimplex.δ 0)).1 (by simpa using h =≫ snd _ _))⟩
  Subfunctor.isPushout_of_preimage_eq _
    (fun d ↦ ((mono_iff_injective ((P ◁ stdSimplex.{u}.δ (0 : Fin (n + 2))).app d)).1
      inferInstance).injOn)
    (preimage_unionProd_horn S n) (range_whiskerLeft_δ_zero_sup S n) _
    (le_sup_left.trans (range_whiskerLeft_δ_zero_sup S n).le) _

variable {S}

/-- Restricting cones from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` to
`(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, 0])` is a base change of restricting them from the missing face to
its boundary part. -/
private lemma rlp_map_homOfLE_horn (n : ℕ) (Φ : (unionProd S ∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (h : (monomorphisms SSet.{u}).rlp (slice.map (unionProd S ∂Δ[n]).ι (𝟙 C) (by simp) :
      slice (prismFace S n ≫ Φ) ⟶ slice ((unionProd S ∂Δ[n]).ι ≫ prismFace S n ≫ Φ))) :
    (monomorphisms SSet.{u}).rlp (slice.map (homOfLE (unionProd_horn_le S n)) (𝟙 C) (by simp) :
      slice Φ ⟶ slice (homOfLE (unionProd_horn_le S n) ≫ Φ)) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (slice.isPullback_map_of_isPushout (isPushout_prismFace S n) (by simp) (by simp) (by simp)
      (by simp [← (isPushout_prismFace S n).w_assoc])) h

private lemma leftAnodyneExtensions_unionProd_horn_ι (n : ℕ) :
    leftAnodyneExtensions (unionProd S Λ[n + 1, 0]).ι :=
  leftAnodyneExtensions_unionProd_ι _ _ (.horn_ι (Fin.last_pos))

/-- The last end of a prism, followed by the face opposite to the vertex `0`, is the last end of the
next prism. -/
@[reassoc (attr := simp)]
lemma prismLast_whiskerLeft_δ_zero (n : ℕ) :
    prismLast P n ≫ P ◁ stdSimplex.δ 0 = prismLast P (n + 1) := by
  rw [prismLast, prismLast, lift_whiskerLeft, const_comp, stdSimplex.hom_app_obj₀Equiv_symm,
    CosimplicialObject.δ, yonedaEquiv_map, stdSimplex.objEquiv_symm_δ_apply,
    Fin.succAbove_zero, Fin.succ_last]

@[reassoc (attr := simp)]
private lemma prismFace_ι (n : ℕ) :
    prismFace S n ≫ (unionProd S ∂Δ[n + 1]).ι = P ◁ stdSimplex.δ 0 := by
  simp [prismFace]

/-- The last end of the prism over `Δ[0]` is the inverse of the projection `P ⊗ Δ[0] ≅ P`. -/
lemma fstStdSimplexZeroIso_inv_eq_prismLast :
    (fstStdSimplexZeroIso P).inv = prismLast P 0 := by
  rw [fstStdSimplexZeroIso_inv, prismLast]
  exact congrArg (CartesianMonoidalCategory.lift (𝟙 P)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma preimage_fstStdSimplexZeroIso_hom :
    S.preimage (fstStdSimplexZeroIso P).hom = unionProd S ∂Δ[0] := by
  ext d x
  rw [mem_unionProd_iff, boundary_zero, fstStdSimplexZeroIso_hom]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (by simp)⟩

variable [Quasicategory C]

/-- **Cones over a prism.** Let `S` be a subcomplex of `P` and `Φ : P ⊗ Δ[n] ⟶ C` a diagram in a
quasicategory. If, over the last vertex of `Δ[n]`, restricting cones from `P` to `S` is a trivial
fibration, then so is the restriction of cones over `Φ` to `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`. -/
theorem slice.rlp_map_unionProd_boundary_ι (n : ℕ) (Φ : P ⊗ Δ[n] ⟶ C)
    (h : (monomorphisms SSet.{u}).rlp (slice.map S.ι (𝟙 C) (by simp) :
      slice (prismLast P n ≫ Φ) ⟶ slice (S.ι ≫ prismLast P n ≫ Φ))) :
    (monomorphisms SSet.{u}).rlp (slice.map (unionProd S ∂Δ[n]).ι (𝟙 C) (by simp) :
      slice Φ ⟶ slice ((unionProd S ∂Δ[n]).ι ≫ Φ)) := by
  induction n with
  | zero =>
    let e := Subcomplex.isoOfPreimageEq (fstStdSimplexZeroIso P).symm
      (preimage_fstStdSimplexZeroIso_hom (S := S))
    have he : e.hom ≫ (unionProd S ∂Δ[0]).ι = S.ι ≫ prismLast P 0 := by
      rw [Subcomplex.isoOfPreimageEq_hom_ι, Iso.symm_hom, fstStdSimplexZeroIso_inv_eq_prismLast]
    have : IsIso (prismLast P 0) := by
      rw [← fstStdSimplexZeroIso_inv_eq_prismLast]
      infer_instance
    refine slice.rlp_map_of_comp_right (i := e.hom) (r := S.ι ≫ prismLast P 0 ≫ Φ) _
      (by simp [reassoc_of% he]) (by simp [reassoc_of% he])
      (rlp_of_isIso _ _) ?_
    have := slice.rlp_map_comp (i := S.ι) (j := prismLast P 0) (p := Φ) (by simp) (by simp)
      (by simp) (of_isIso _ _) h
    simpa only [he] using this
  | succ n ih =>
    have h' := rlp_map_homOfLE_horn n ((unionProd S ∂Δ[n + 1]).ι ≫ Φ) (by
      refine (slice.rlp_map_iff_of_eq _ _ (prismFace_ι_assoc n Φ).symm _ _).1
        (ih (P ◁ stdSimplex.δ 0 ≫ Φ) ?_)
      exact (slice.rlp_map_iff_of_eq _ _ (prismLast_whiskerLeft_δ_zero_assoc n Φ).symm _ _).1 h)
    exact slice.rlp_map_of_comp_right (i := homOfLE (unionProd_horn_le S n)) _ _ (by simp) h'
      ((slice.map_mem_iff _ _ _).2
        (slice.rlp_map_of_leftAnodyneExtensions _ (leftAnodyneExtensions_unionProd_horn_ι n)))

/-- Let `S` be a subcomplex of `P` and `Φ` a diagram on `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` in a
quasicategory. Suppose that, over the last vertex of `Δ[n + 1]`, restricting cones from `P` to `S`
is a trivial fibration, and that the inclusion of the vertex `p` of `P` is left anodyne. Then the
restriction of cones over `Φ` to the vertex `(p, 0)` is a trivial fibration. -/
theorem slice.rlp_map_const_unionProd_boundary {n : ℕ} (Φ : (unionProd S ∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (e : P ⟶ (unionProd S ∂Δ[n + 1] : SSet)) (he : e ≫ (unionProd S ∂Δ[n + 1]).ι = prismLast P _)
    (h : (monomorphisms SSet.{u}).rlp (slice.map S.ι (𝟙 C) (by simp) :
      slice (e ≫ Φ) ⟶ slice (S.ι ≫ e ≫ Φ)))
    {p : P _⦋0⦌} (hp : leftAnodyneExtensions (const p : Δ[0] ⟶ P))
    (v : (unionProd S ∂Δ[n + 1] : SSet) _⦋0⦌) (hv : v.val = (p, stdSimplex.obj₀Equiv.symm 0)) :
    (monomorphisms SSet.{u}).rlp (slice.map (const v : Δ[0] ⟶ _) (𝟙 C) (by simp) :
      slice Φ ⟶ slice (const v ≫ Φ)) := by
  have hf : prismLast P n ≫ prismFace S n = e := by
    rw [← cancel_mono (unionProd S ∂Δ[n + 1]).ι, Category.assoc, prismFace_ι,
      prismLast_whiskerLeft_δ_zero, he]
  have h₁ := rlp_map_homOfLE_horn n Φ (slice.rlp_map_unionProd_boundary_ι n (prismFace S n ≫ Φ)
    ((slice.rlp_map_iff_of_eq _ _ (by rw [reassoc_of% hf]) _ _).1 h))
  -- The inclusion of `v` in the union of `S ⊗ Δ[n + 1]` and `P ⊗ Λ[n + 1, 0]`.
  let w : Δ[0] ⟶ (unionProd S Λ[n + 1, 0] : SSet) :=
    const p ≫ lift (𝟙 P) (const (horn.vertex n 0)) ≫ unionProd.ι₁ _ _
  have hw : leftAnodyneExtensions w := by
    refine leftAnodyneExtensions.comp_mem _ _ hp (leftAnodyneExtensions.comp_mem _ _ ?_ ?_)
    · have h : lift (𝟙 P) (const (horn.vertex n 0)) =
          (fstStdSimplexZeroIso P).inv ≫ P ◁ const (horn.vertex n 0) := by
        simp
      rw [h, cancel_left_of_respectsIso leftAnodyneExtensions.{u}]
      exact (leftAnodyneExtensions_const_horn_vertex_zero n).whiskerLeft P
    · exact MorphismProperty.of_isPushout (unionProd.isPushout S Λ[n + 1, 0])
        ((leftAnodyneExtensions.horn_ι Fin.last_pos).whiskerLeft _)
  have hwv : w ≫ homOfLE (unionProd_horn_le S n) = const v := by
    have h : lift (𝟙 P) (const (horn.vertex n 0)) ≫ unionProd.ι₁ _ _ ≫
        (unionProd S Λ[n + 1, 0]).ι = lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [unionProd.ι₁_ι, lift_whiskerLeft, const_comp, Subfunctor.ι_app]
      exact congrArg (fun y ↦ CartesianMonoidalCategory.lift (𝟙 P) (const y)) (horn.vertex_val n 0)
    rw [← cancel_mono (unionProd S ∂Δ[n + 1]).ι, Category.assoc, homOfLE_ι, Category.assoc,
      Category.assoc, h, const_comp, lift_id_const_app_zero, const_comp, Subfunctor.ι_app, ← hv,
      TypeCat.ofHom_apply]
  have h₂ := slice.rlp_map_comp (i := w) (j := homOfLE (unionProd_horn_le S n)) (p := Φ)
    (r := const v ≫ Φ) (by simp) (by simp [← hwv]) (by simp [← hwv]) h₁
    ((slice.map_mem_iff _ _ _).2 (slice.rlp_map_of_leftAnodyneExtensions _ hw))
  simpa only [hwv] using h₂

end prism

end SSet
