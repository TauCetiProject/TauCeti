/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Prism.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Restricting cones along the boundary of a prism

Let `S` be a subcomplex of a simplicial set `P`, let `Φ` be a diagram on the prism `P ⊗ Δ[n]` in a
quasicategory, and suppose that over the last vertex of `Δ[n]` the restriction of cones from `P` to
`S` is a trivial fibration. Then the restriction of cones over `Φ` to `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])` is
a trivial fibration too. The proof is an induction on `n`: the union over `∂Δ[n + 1]` is obtained
from the union over the horn `Λ[n + 1, 0]`, whose inclusion into the prism is left anodyne, by
gluing the prism over the face opposite to the vertex `0` (`SSet.isPushout_prismFace`).

As a consequence, for a diagram on `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` and a vertex `p` of `P` whose
inclusion is left anodyne, cones restrict to the vertex `(p, 0)` by a trivial fibration.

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

variable {P : SSet.{u}} {S : P.Subcomplex}

/-- Restricting cones from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` to
`(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, 0])` is a base change of restricting them from the missing face to
its boundary part. -/
private lemma rlp_map_homOfLE_horn (n : ℕ) (Φ : (unionProd S ∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (h : (monomorphisms SSet.{u}).rlp (slice.map (unionProd S ∂Δ[n]).ι (𝟙 C) (by simp) :
      slice (prismFace S 0 ≫ Φ) ⟶ slice ((unionProd S ∂Δ[n]).ι ≫ prismFace S 0 ≫ Φ))) :
    (monomorphisms SSet.{u}).rlp
      (slice.map (homOfLE (unionProd_horn_le_unionProd_boundary S 0)) (𝟙 C) (by simp) :
        slice Φ ⟶ slice (homOfLE (unionProd_horn_le_unionProd_boundary S 0) ≫ Φ)) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (slice.isPullback_map_of_isPushout (isPushout_prismFace S 0) (by simp) (by simp) (by simp)
      (by simp [← (isPushout_prismFace S 0).w_assoc])) h

private lemma leftAnodyneExtensions_unionProd_horn_ι (n : ℕ) :
    leftAnodyneExtensions (unionProd S Λ[n + 1, 0]).ι :=
  leftAnodyneExtensions_unionProd_ι _ _ (.horn_ι (Fin.last_pos))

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
      (by simp [reassoc_of% he]) (rlp_of_isIso _ _) ?_
    have := slice.rlp_map_comp (i := S.ι) (j := prismLast P 0) (p := Φ) (by simp) (by simp)
      (of_isIso _ _) h
    simpa only [he] using this
  | succ n ih =>
    have h' := rlp_map_homOfLE_horn n ((unionProd S ∂Δ[n + 1]).ι ≫ Φ) (by
      refine (slice.rlp_map_iff_of_eq _ _ (prismFace_ι_assoc S 0 Φ).symm _ _).1
        (ih (P ◁ stdSimplex.δ 0 ≫ Φ) ?_)
      exact (slice.rlp_map_iff_of_eq _ _ (prismLast_whiskerLeft_δ_zero_assoc n Φ).symm _ _).1 h)
    exact slice.rlp_map_of_comp_right (i := homOfLE (unionProd_horn_le_unionProd_boundary S 0))
      _ _ h' ((slice.map_mem_iff _ _ _).2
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
  have hf : prismLast P n ≫ prismFace S 0 = e := by
    rw [← cancel_mono (unionProd S ∂Δ[n + 1]).ι, Category.assoc, prismFace_ι,
      prismLast_whiskerLeft_δ_zero, he]
  have h₁ := rlp_map_homOfLE_horn n Φ (slice.rlp_map_unionProd_boundary_ι n (prismFace S 0 ≫ Φ)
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
  have hwv : w ≫ homOfLE (unionProd_horn_le_unionProd_boundary S 0) = const v := by
    have h : lift (𝟙 P) (const (horn.vertex n 0)) ≫ unionProd.ι₁ _ _ ≫
        (unionProd S Λ[n + 1, 0]).ι = lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [unionProd.ι₁_ι, lift_whiskerLeft, const_comp, Subfunctor.ι_app]
      exact congrArg (fun y ↦ CartesianMonoidalCategory.lift (𝟙 P) (const y)) (horn.vertex_val n 0)
    rw [← cancel_mono (unionProd S ∂Δ[n + 1]).ι, Category.assoc, homOfLE_ι, Category.assoc,
      Category.assoc, h, const_comp, lift_id_const_app_zero, const_comp, Subfunctor.ι_app, ← hv,
      TypeCat.ofHom_apply]
  have h₂ := slice.rlp_map_comp (i := w)
    (j := homOfLE (unionProd_horn_le_unionProd_boundary S 0)) (p := Φ)
    (r := const v ≫ Φ) (by simp) (by simp [← hwv]) h₁
    ((slice.map_mem_iff _ _ _).2 (slice.rlp_map_of_leftAnodyneExtensions _ hw))
  simpa only [hwv] using h₂

end prism

end SSet
